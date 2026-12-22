"""Checks every network of this repository against the published coordinates (Python 3.8 or later, standard library only).

usage: python scripts/verify_solutions.py FOLDER [--workers N]

FOLDER holds the source files listed in data/sources.csv, in any subfolder; the .sqlite.xz archives can stay compressed.
Checks that need a missing file are skipped and reported. For every network, the script
1. follows the cables from every turbine to a substation and checks that there is no cycle, that no circuit has more
   turbines than the capacity and that the number of circuits is within the limit;
2. recomputes the length (or the cost, with several cable types) from the coordinates; in the case study, the cost, the
   losses and the energy not supplied in every setting, from the prices per meter in data/h2_magallanes_settings.csv;
3. checks that no two cables cross, neither between vertices nor at a vertex or along a stretch that they share;
4. checks that no cable leaves the site border or enters an exclusion zone. As in RouteSets, the border is extended to the
   substations that lie outside it. In one farm (He Dreiht) RouteSets offers links that leave the border, and its published
   networks use them: such links are accepted only if a published network of the same layout uses them;
5. recomputes the length of the published network used as reference, and checks that RouteSets holds no shorter one;
6. checks that the tables in data/ agree with the networks and with the values of the runs.
The case study needs no source file: its positions are in data/h2_magallanes_layout.json, and the cable that lies outside its
property boundary is measured and compared with the stated value. No cable may leave the boundary in the networks of
solutions/h2_magallanes_boundary.jsonl, and those of the designs must keep the connections of the design. In the case study and in the test of the size limit in built
farms, it also recomputes the reference of each list of prices (the cheapest of all networks), the lowest-price size, the estimate
with distances and the extra cost of designing for minimum length. The lower bounds are not recomputed. They are compared with the
networks, and those of the case study are also checked against their dual prices, for some groups of turbines (see check_bound).
The values in data/experiments are not checked, because their networks are not in this repository.
It exits with status 1 if any check fails.
"""
import argparse
import ast
import bisect
import collections
import csv
import hashlib
import json
import lzma
import math
import os
import sqlite3
import statistics
import struct
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROUTESETS = "optiwindnet-routesets-r26.10-v4.sqlite"
COMPARISON = "MILP_model_comparison.v4.sqlite"
PAPERDB = "paperdb.v4.sqlite"
SAME = 1e-4  # percent; a network is shorter or longer than the reference beyond this difference
CABLES = [(5, 430.0), (7, 480.0), (12, 610.0)]  # turbines carried and price per meter, farms derived from RouteSets


# ---------------------------------------------------------------------------------------------- reading
def read_points(blob):
    """points of an array of shape (n, 2) stored in the NumPy file format"""
    if blob[6] == 1:
        size, start = struct.unpack("<H", blob[8:10])[0], 10
    else:
        size, start = struct.unpack("<I", blob[8:12])[0], 12
    head = ast.literal_eval(blob[start:start + size].decode("latin1"))
    if head["descr"] != "<f8" or head["fortran_order"] or head["shape"][1] != 2:
        raise ValueError("unexpected array format")
    n = head["shape"][0]
    v = struct.unpack("<%dd" % (2 * n), blob[start + size:start + size + 16 * n])
    return list(zip(v[::2], v[1::2]))


class Layout:
    """turbines 0..T-1, border vertices T..T+B-1 and substations -R..-1 (the last R points)"""

    def __init__(self, row):
        self.name, self.T, self.R, self.B, blob, groups, vertices = row
        self.points = read_points(blob)
        groups, vertices, zones, i = json.loads(groups), json.loads(vertices), [], 0
        for size in groups:
            zones.append([self.points[v] for v in vertices[i:i + size]])
            i += size
        self.border, self.zones = (zones[0] if zones else []), zones[1:]
        xs, ys = zip(*self.points)
        self.width = max(max(xs) - min(xs), max(ys) - min(ys))
        self.allowed = [self.border] + annexes(self) if len(self.border) > 2 else []


class Source:
    """one of the published databases"""

    def __init__(self, path):
        self.con = sqlite3.connect("file:%s?mode=ro" % path.replace("\\", "/").replace("?", "%3f"), uri=True)
        self.layouts = {}

    def layout(self, digest):
        if digest not in self.layouts:
            self.layouts[digest] = Layout(self.con.execute(
                "select name, T, R, B, VertexC, constraint_groups, constraint_vertices from nodeset where digest=?",
                (bytes.fromhex(digest),)).fetchone())
        return self.layouts[digest]

    def published(self, digest, capacity):
        """(id, stored length) of the published networks of an instance"""
        return self.con.execute("select id, length from routeset where nodes_id=? and capacity=?",
                                (bytes.fromhex(digest), capacity)).fetchall()

    def network(self, routeset):
        edges, clones = self.con.execute("select edges, clone2prime from routeset where id=?", (routeset,)).fetchone()
        return json.loads(edges), json.loads(clones or "[]")


# ---------------------------------------------------------------------------------------------- networks
class Network:
    """edges[i] is the node that follows node i on its way to a substation. Nodes 0..T-1 are the turbines; the others are
    the bends of the cables, numbered from T+B, and clones[j] is the vertex at which bend T+B+j stands."""

    def __init__(self, layout, edges, clones):
        first = layout.T + layout.B
        self.layout, self.first = layout, first
        self.next = {i if i < layout.T else i + layout.B: j for i, j in enumerate(edges)}
        if len(edges) != layout.T + len(clones):
            raise ValueError("wrong number of links")
        if any(j not in self.next and not -layout.R <= j < 0 for j in edges):
            raise ValueError("a cable leads to an unknown node")
        self.vertex = {n: n for n in self.next if n < layout.T}
        self.vertex.update({first + j: v for j, v in enumerate(clones)})
        self.vertex.update({r: len(layout.points) + r for r in range(-layout.R, 0)})
        self.xy = {n: layout.points[v] for n, v in self.vertex.items()}

    def loads(self):
        """turbines whose output passes through the cable that leaves each node"""
        load = dict.fromkeys(self.next, 0)
        for t in range(self.layout.T):
            n, steps = t, 0
            while n >= 0:
                load[n] += 1
                n, steps = self.next[n], steps + 1
                if steps > len(self.next):
                    raise ValueError("cycle")
        entries = collections.Counter(self.next.values())
        if any(entries[n] != 1 for n in self.next if n >= self.first):
            raise ValueError("a bend does not have exactly one cable on each side")
        return load

    def length(self):
        return math.fsum(math.dist(self.xy[u], self.xy[v]) for u, v in self.next.items())

    def circuits(self):
        return sum(v < 0 for v in self.next.values())

    def groups(self, load):
        """the circuits, as (turbines, {turbines carried: meters of cable})"""
        out = {}
        for n in self.next:
            last = n
            while self.next[last] >= 0:
                last = self.next[last]
            turbines, meters = out.setdefault(last, ([], collections.defaultdict(float)))
            if n < self.layout.T:
                turbines.append(n)
            meters[load[n]] += math.dist(self.xy[n], self.xy[self.next[n]])
        return [(a, dict(b)) for a, b in out.values()]


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def crossings(net):
    """(crossings between vertices, crossings at shared vertices or stretches, cables that pass over a vertex)"""
    tol = 1e-9 * net.layout.width
    xy, nxt = dict(net.xy), dict(net.next)
    # a cable that passes exactly over a used vertex gets a bend there, so that the rule for shared vertices applies
    used = sorted({xy[n] for n in xy})
    xs, over, new = [p[0] for p in used], 0, max(xy) + 1
    for u, v in list(nxt.items()):
        p, q = xy[u], xy[v]
        d = math.dist(p, q)
        inside = []
        lo, hi = sorted((p[1], q[1]))
        for r in used[bisect.bisect_left(xs, min(p[0], q[0]) - tol):bisect.bisect_right(xs, max(p[0], q[0]) + tol)]:
            if d and lo - tol <= r[1] <= hi + tol and r != p and r != q and abs(cross(p, q, r)) <= tol * d:
                t = ((r[0] - p[0]) * (q[0] - p[0]) + (r[1] - p[1]) * (q[1] - p[1])) / d ** 2
                if 0 < t < 1:
                    inside.append((t, r))
        for _, r in sorted(inside):
            xy[new], nxt[u], nxt[new] = r, new, v
            u, new, over = new, new + 1, over + 1
    # strict crossings, by a sweep in x
    seg = []
    for u, v in nxt.items():
        p, q = xy[u], xy[v]
        seg.append((min(p[0], q[0]), max(p[0], q[0]), min(p[1], q[1]), max(p[1], q[1]), p, q, tol * math.dist(p, q)))
    seg.sort(key=lambda s: s[0])
    strict = 0
    for i, (_, x1, y0, y1, p, q, e) in enumerate(seg):
        for j in range(i + 1, len(seg)):
            a0, _, b0, b1, r, s, f = seg[j]
            if a0 > x1:
                break
            if b0 > y1 or b1 < y0 or p == r or p == s or q == r or q == s:
                continue
            a, b = cross(p, q, r), cross(p, q, s)
            if (a > e and b < -e) or (a < -e and b > e):
                a, b = cross(r, s, p), cross(r, s, q)
                strict += (a > f and b < -f) or (a < -f and b > f)
    # shared vertices: the other cables at a bend must all leave on the same side of the cable that bends there; along a
    # shared stretch, the side must be the same at both ends
    near, at = collections.defaultdict(list), collections.defaultdict(list)
    for u, v in nxt.items():
        near[u].append(v)
        near[v].append(u)
    before = {v: u for u, v in nxt.items()}
    for n, p in xy.items():
        at[p].append(n)
    parent, sides = {}, collections.defaultdict(set)

    def find(k):
        while parent.setdefault(k, k) != k:
            k = parent[k]
        return k

    for c in nxt:
        if c < net.first or len(at[xy[c]]) < 2:
            continue
        p, a, b = xy[c], before[c], nxt[c]
        angle = math.atan2(xy[b][1] - p[1], xy[b][0] - p[0])
        left = (math.atan2(xy[a][1] - p[1], xy[a][0] - p[0]) - angle) % (2 * math.pi)
        for n in at[p]:
            if n == c:
                continue
            for m in near[n]:
                w = a if xy[m] == xy[a] else b if xy[m] == xy[b] else None
                if w is None:
                    z = (math.atan2(xy[m][1] - p[1], xy[m][0] - p[0]) - angle) % (2 * math.pi)
                    sides[(c, n)].add(z < left)
                elif w >= net.first:
                    parent[find((c, n))] = find((w, m))
    joined = collections.defaultdict(set)
    for k, s in sides.items():
        joined[find(k)] |= s
    return strict, sum(len(s) == 2 for s in joined.values()), over


def near_line(p, zone, tol):
    """whether p is closer than tol to the outline of a zone"""
    for a, b in zip(zone, zone[1:] + zone[:1]):
        d2 = (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2
        t = 0 if d2 == 0 else max(0, min(1, ((p[0] - a[0]) * (b[0] - a[0]) + (p[1] - a[1]) * (b[1] - a[1])) / d2))
        if math.dist(p, (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))) <= tol:
            return True
    return False


def within(p, zone):
    inside = False
    for a, b in zip(zone, zone[1:] + zone[:1]):
        if (a[1] > p[1]) != (b[1] > p[1]) and p[0] < (b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1]) + a[0]:
            inside = not inside
    return inside


def hull(points):
    """convex hull, counterclockwise"""
    points, half = sorted(set(points)), []
    for seq in (points, points[::-1]):
        h = []
        for p in seq:
            while len(h) > 1 and cross(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        half.append(h[:-1])
    return half[0] + half[1]


def annexes(layout):
    """areas that extend the border to the substations outside it, with the rule of RouteSets: the pockets between the border
    and the convex hull of the border and those substations, if they hold one of them"""
    ring, tol = list(layout.border), 1e-6 * layout.width
    outer = [p for p in layout.points[-layout.R:] if not within(p, ring) and not near_line(p, ring, tol)]
    if not outer:
        return []
    if sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(ring, ring[1:] + ring[:1])) < 0:
        ring.reverse()
    place, h, areas = {p: i for i, p in enumerate(ring)}, hull(ring + outer), []
    start = next(i for i, p in enumerate(h) if p in place)
    a, between = h[start], []
    for p in h[start + 1:] + h[:start + 1]:
        if p not in place:
            between.append(p)
            continue
        i, j = place[a], place[p]
        chain = ring[i:j + 1] if i < j else ring[i:] + ring[:j + 1]
        pocket = chain + between[::-1]
        if len(pocket) > 2 and (between or any(within(s, pocket) for s in outer)):
            areas.append(pocket)
        a, between = p, []
    return areas


def pieces(p, q, zones, tol):
    """(midpoint, length) of the pieces into which the outlines of the zones cut the segment p-q"""
    d, cuts = math.dist(p, q), [0.0, 1.0]
    for a, b in (side for zone in zones for side in zip(zone, zone[1:] + zone[:1])):
        den = (q[0] - p[0]) * (b[1] - a[1]) - (q[1] - p[1]) * (b[0] - a[0])
        if den:
            t = ((a[0] - p[0]) * (b[1] - a[1]) - (a[1] - p[1]) * (b[0] - a[0])) / den
            u = ((a[0] - p[0]) * (q[1] - p[1]) - (a[1] - p[1]) * (q[0] - p[0])) / den
            if 0 < t < 1 and -1e-9 <= u <= 1 + 1e-9:
                cuts.append(t)
        if d and abs(cross(p, q, a)) <= tol * d:
            t = ((a[0] - p[0]) * (q[0] - p[0]) + (a[1] - p[1]) * (q[1] - p[1])) / d ** 2
            if 0 < t < 1:
                cuts.append(t)
    cuts.sort()
    return [((p[0] + (s + t) / 2 * (q[0] - p[0]), p[1] + (s + t) / 2 * (q[1] - p[1])), (t - s) * d)
            for s, t in zip(cuts, cuts[1:]) if (t - s) * d > tol]


def out_of_bounds(net):
    """{pair of vertices: length outside the border}, length inside the exclusion zones"""
    lay, tol, out, inner = net.layout, 1e-6 * net.layout.width, {}, 0.0
    for u, v in net.next.items():
        p, q = net.xy[u], net.xy[v]
        x = sum(d for m, d in pieces(p, q, lay.allowed, tol)
                if lay.allowed and not any(within(m, z) or near_line(m, z, tol) for z in lay.allowed))
        if x:
            out[tuple(sorted((net.vertex[u], net.vertex[v])))] = x
        for zone in lay.zones:
            inner += sum(d for m, d in pieces(p, q, [zone], tol) if within(m, zone) and not near_line(m, zone, tol))
    return out, inner


# ---------------------------------------------------------------------------------------------- checks
SRC = {}


def start(paths):
    SRC.update({k: Source(p) for k, p in paths.items()})


def check_network(job):
    """errors and figures of one network of RouteSets or of the collection-system set"""
    key, rec, limit = job
    src, err = SRC[key], []
    try:
        lay = src.layout(rec["layout"])
        net = Network(lay, rec["edges"], rec["clone2prime"])
        load, meters = net.loads(), collections.defaultdict(list)
        if max(load.values()) > rec["capacity"]:
            err.append("a circuit exceeds the capacity")
        for u, w in net.next.items():
            meters[load[u]].append(math.dist(net.xy[u], net.xy[w]))
        if net.circuits() > limit:
            err.append("too many circuits")
        if abs(net.length() / rec["length"] - 1) > 1e-9:
            err.append("the length differs from the stated one")
        strict, shared, over = crossings(net)
        if strict or shared:
            err.append("%d crossings" % (strict + shared))
        out, inner = out_of_bounds(net)
        if inner:
            err.append("a cable enters an exclusion zone")
        if out:
            allowed = set()
            for (i,) in src.con.execute("select id from routeset where nodes_id=?", (bytes.fromhex(rec["layout"]),)):
                e, c = src.network(i)
                pub = Network(lay, e, c)
                allowed |= {tuple(sorted((pub.vertex[u], pub.vertex[v]))) for u, v in pub.next.items()}
            if not set(out) <= allowed:
                err.append("a cable leaves the border")
        return rec["instance"], err, dict(circuits=net.circuits(), over=over, bends=len(rec["clone2prime"]), farm=lay.name,
                                          outside=max(out.values()) if out else 0.0, extended=len(lay.allowed) > 1,
                                          meters={k: math.fsum(v) for k, v in meters.items()})
    except (ValueError, KeyError, IndexError, TypeError) as e:
        return rec["instance"], ["%s: %s" % (type(e).__name__, e)], {}


def check_reference(job):
    """errors of the published network used as reference of one instance"""
    key, digest, capacity, routeset, value, name = job
    src, err = SRC[key], []
    try:
        lay = src.layout(digest)
        e, c = src.network(routeset)
        length = Network(lay, e, c).length()
        if abs(length / value - 1) > 1e-6:
            err.append("reference %s: length %.6f, stated %.6f" % (routeset, length, value))
        rows = dict(src.published(digest, capacity))
        if routeset not in rows:
            err.append("reference %s belongs to another instance" % routeset)
        if key == "RouteSets" and min(rows.values()) < value * (1 - 1e-9):
            err.append("RouteSets holds a shorter network")
        return name, err, abs(length / value - 1)
    except (ValueError, KeyError, IndexError, TypeError) as e:
        return name, ["reference: %s" % e], 0.0


class Free:
    """layout given by coordinates only, with one substation at the end of the list"""

    def __init__(self, points):
        self.points, self.T, self.R, self.B, self.zones, self.allowed = points, len(points) - 1, 1, 0, [], []
        xs, ys = zip(*points)
        self.width = max(max(xs) - min(xs), max(ys) - min(ys))


def check_cables(job):
    """errors and cost of one network with three cable types: straight cables, and none may touch another one"""
    rec, row, folder = job
    err = []
    try:
        if row["source"] == "tr-wfcrp":
            with open(os.path.join(folder, rec["instance"] + ".turb"), encoding="utf-8") as f:
                lines = [ln.split() for ln in f if ln.strip()]
            points = [(float(a[0]), float(a[1])) for a in lines[1:]] + [(float(lines[0][0]), float(lines[0][1]))]
            limit = -int(float(lines[0][2]))
            with open(os.path.join(folder, rec["instance"] + ".cable"), encoding="utf-8") as f:
                cables = sorted((int(a[0]), float(a[1])) for a in (ln.split() for ln in f if ln.strip()))
        else:  # the substation is the origin and the turbines span 10 km
            lay = SRC["RouteSets"].layout(row["layout"])
            t, s = lay.points[:lay.T], lay.points[-1]
            xs, ys = zip(*t)
            k = 1e4 / max(max(xs) - min(xs), max(ys) - min(ys))
            points = [((x - s[0]) * k, (y - s[1]) * k) for x, y in t] + [(0.0, 0.0)]
            cables, limit = CABLES, math.ceil(len(t) / 12) + 1
        net = Network(Free(points), rec["edges"], [])
        load = net.loads()
        if max(load.values()) > cables[-1][0]:
            err.append("a circuit exceeds the capacity")
        if limit != int(row["circuit_limit"]) or net.circuits() > limit:
            err.append("too many circuits")
        cost = math.fsum(min(p for c, p in cables if c >= load[u]) * math.dist(net.xy[u], net.xy[v])
                         for u, v in net.next.items() if load[u] <= cables[-1][0])
        if abs(cost / rec["cost"] - 1) > 1e-9:
            err.append("the cost differs from the stated one")
        strict, shared, over = crossings(net)
        if strict or shared or over:
            err.append("cables cross or touch")
        return rec["instance"], err, dict(circuits=net.circuits())
    except (ValueError, KeyError, IndexError, TypeError, OSError) as e:
        return rec["instance"], ["%s: %s" % (type(e).__name__, e)], {}


class CaseLayout:
    """layout of the case study, read from data/h2_magallanes_layout.json: the turbines and then the substations, with the
    vertices of the property boundary between them if border is true; the cable that lies outside the boundary is measured"""

    def __init__(self, path, border=False):
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        self.name = d["name"]
        ring = [tuple(p) for p in d["boundary"][:-1]] if border else []
        self.points = [(p["x"], p["y"]) for p in d["turbines"]] + ring + [(p["x"], p["y"]) for p in d["substations"]]
        self.T, self.R, self.B = len(d["turbines"]), len(d["substations"]), len(ring)
        self.zones, self.allowed = [], [[tuple(p) for p in d["boundary"]]]
        xs, ys = zip(*self.points)
        self.width = max(max(xs) - min(xs), max(ys) - min(ys))


def check_case(job):
    """errors and figures of one network of the case study: tree, capacity, circuits, crossings, length, cable outside the
    boundary, and its cost, losses and energy not supplied in every setting, from the prices per meter of each setting"""
    rec, row, settings, lay = job
    err = []
    try:
        net = Network(lay, rec["edges"], rec["clone2prime"])
        load = net.loads()
        if max(load.values()) > rec["capacity"]:
            err.append("a circuit exceeds the capacity")
        if rec["capacity"] > int(settings[rec["setting"]]["max_turbines"]):
            err.append("the capacity is above that of the setting")
        sizes = collections.Counter(load[u] for u, v in net.next.items() if v < 0)
        if net.circuits() != int(row["circuits"]) or ";".join("%d:%d" % kv for kv in sorted(sizes.items())) != row["circuits_by_size"]:
            err.append("the circuits differ from the stated ones")
        if abs(net.length() / rec["length"] - 1) > 1e-9 or float(row["length_m"]) != rec["length"]:
            err.append("the length differs from the stated one")
        strict, shared, over = crossings(net)
        if strict or shared:
            err.append("%d crossings" % (strict + shared))
        out = math.fsum(out_of_bounds(net)[0].values())
        if abs(out - float(row["cable_outside_boundary_m"])) > 1e-6 * max(1.0, out):
            err.append("the cable outside the boundary differs from the stated one")
        for name, s in settings.items():
            for col, per in (("cost_eur_", "price_eur_per_m_"), ("losses_mwh_year_", "losses_mwh_per_m_year_"),
                             ("not_supplied_mwh_year_", "not_supplied_mwh_per_m_year_")):
                if col + name not in row:
                    if col == "cost_eur_" and not name.startswith("length"):
                        err.append("%s%s is missing" % (col, name))
                    continue
                if max(load.values()) > int(s["max_turbines"]):  # no cable of this setting carries the largest circuit
                    if row[col + name]:
                        err.append("%s%s should be empty" % (col, name))
                    continue
                v = math.fsum(float(s[per + str(load[u])]) * math.dist(net.xy[u], net.xy[w]) for u, w in net.next.items())
                if abs(v / float(row[col + name] or "inf") - 1) > 1e-9:
                    err.append("%s%s differs from the stated value" % (col, name))
        return rec["instance"], err, dict(circuits=net.circuits(), over=over, bends=len(rec["clone2prime"]), outside=out, groups=net.groups(load))
    except (ValueError, KeyError, IndexError, TypeError, ZeroDivisionError) as e:
        return rec["instance"], ["%s: %s" % (type(e).__name__, e)], {}


def connections(rec, lay):
    """the turbine or substation that follows each turbine, without the bends of the cables"""
    out = []
    for j in rec["edges"][:lay.T]:
        while j >= lay.T:
            j = rec["edges"][j - lay.B]
        out.append(j)
    return out


def distances(turbines, substations):
    """mean distance to the nearest substation and median distance to the nearest turbine"""
    mean = math.fsum(min(math.dist(t, s) for s in substations) for t in turbines) / len(turbines)
    return mean, statistics.median(min(math.dist(t, u) for u in turbines if u is not t) for t in turbines)


def lowest_price_size(prices):
    """number of turbines per circuit with the lowest price per meter and per turbine; prices[f - 1] is the price per meter of a
    cable that carries f turbines, with its trench"""
    return min(range(1, len(prices) + 1), key=lambda n: prices[n - 1] / n)


def estimated_size(mean, gap, prices):
    """number of turbines per circuit with the lowest cost per turbine, when a circuit is a straight chain that points to the
    substation. The cable from the chain to the substation measures mean - (n - 1) * gap / 2, and only sizes that make it at least as long as the gap between
    turbines are considered"""
    cost = {n: ((mean - (n - 1) * gap / 2) * prices[n - 1] + gap * math.fsum(prices[:n - 1])) / n
            for n in range(1, len(prices) + 1) if n == 1 or n <= 2 * mean / gap - 1}
    return min(cost, key=cost.get)


def buried_list(name):
    """a setting of the case study whose prices are also used in the built farms: a trench cost, with 100, 90 or 80% of the capacity"""
    trench, _, capacity = name[len("trench_"):].partition("_capacity")
    return name.startswith("trench_") and trench.isdigit() and (capacity.isdigit() or "_capacity" not in name)


def prices_of(setting):
    """prices per meter of one row of data/h2_magallanes_settings.csv or data/submarine_cable_prices.csv"""
    return [float(setting["price_eur_per_m_%d" % f]) for f in range(1, int(setting["max_turbines"]) + 1)]


def check_setting(row, runs, two):
    """errors of one row of data/h2_magallanes_settings.csv: its best run, its reference (the cheapest of all the runs of 180 s
    under its prices, or the shortest one with its limit), its lower bound, its lowest-price size and its estimate with distances"""
    s, err = row["setting"], []
    runs = [q for q in runs if q["seconds"] == "180"]
    own = min(float(q["value"]) for q in runs if q["setting"] == s)
    ref = own if s.startswith("length") else min(float(q["cost_eur_" + s]) for q in runs if q["cost_eur_" + s])
    if abs(own / float(row["best_run"]) - 1) > 1e-9:
        err.append("%s: the value of the best run differs from the stated one" % s)
    if abs(ref / float(row["reference"]) - 1) > 1e-9:
        err.append("%s: the reference is not the best network" % s)
    if float(row["lower_bound"] or 0) > ref:
        err.append("%s: the lower bound is above the reference" % s)
    if row["lowest_price_turbines_per_circuit"] and lowest_price_size(prices_of(row)) != int(row["lowest_price_turbines_per_circuit"]):
        err.append("%s: the lowest-price size differs from the stated one" % s)
    if row["estimated_turbines_per_circuit"] and estimated_size(*two, prices_of(row)) != int(row["estimated_turbines_per_circuit"]):
        err.append("%s: the estimated size differs from the stated one" % s)
    return err


def check_bound(job):
    """errors of the lower bound of one setting of the case study, from its dual prices, one per turbine. The bound is valid if
    every group of turbines costs at least the sum of its dual prices, minus a margin for each of its turbines. The margin is
    (sum of the dual prices - bound) / number of turbines. The condition is checked for the circuits of all networks and for all
    groups of one or two turbines; the other groups are not enumerated here"""
    row, dual, circuits, turbines, substations = job
    p, bound = prices_of(row), float(row["lower_bound"])
    margin = (math.fsum(dual) - bound) / len(dual)
    low = min((math.fsum(p[f - 1] * m for f, m in meters.items()) - math.fsum(dual[i] for i in group)) / len(group)
              for group, meters in circuits if len(group) <= len(p))
    feeder = [min(math.dist(t, s) for s in substations) for t in turbines]
    low = min(low, min(p[0] * a - d for a, d in zip(feeder, dual)))
    for i, (t, a, d) in enumerate(zip(turbines, feeder, dual)):
        low = min(low, min(((p[1] * min(a, feeder[j]) + p[0] * math.dist(t, turbines[j]) - d - dual[j]) / 2 for j in range(i)), default=low))
    bad = low < -margin - 1e-6 * p[0]
    return row["setting"], ["a group of turbines costs less than its dual prices allow"] if bad else [], low + margin


def check_farm(job):
    """errors and extra costs of one built farm: rows of data/built_farms.csv, its runs, their meters of cable by load, and the
    prices per meter of every list"""
    farm, rows, runs, meters, layout, lists = job
    err, extra = [], []
    mean, gap = distances(*layout)
    if sorted(r["price_list"] for r in rows) != sorted(lists):
        err.append("the lists of prices differ from the expected ones")
        return farm, err, extra
    for r in rows:
        name = r["price_list"]
        p = lists[name]
        most = len(p)  # turbines that the thickest cable carries; a network with a larger circuit has no cost with this list
        cost = [math.fsum(p[f - 1] * x for f, x in m.items()) if max(m, default=99) <= most else None for m in meters]
        stated = [float(q["cost_eur_" + name]) if q["cost_eur_" + name] else None for q in runs]
        if any((c is None) != (d is None) or (c is not None and abs(c / d - 1) > 1e-9) for c, d in zip(cost, stated)):
            err.append("%s: the cost of a run differs from the stated one" % name)
        ref = min(c for c in cost if c is not None)
        if abs(ref / float(r["reference_eur"]) - 1) > 1e-9 or float(r["lower_bound_eur"] or 0) > ref:
            err.append("%s: the reference is not the cheapest network, or it is below the lower bound" % name)
        if abs(mean / float(r["mean_distance_m"]) - 1) > 1e-9 or abs(gap / float(r["spacing_m"]) - 1) > 1e-9:
            err.append("%s: the two distances differ from the stated ones" % name)
        low, n, over = lowest_price_size(p), estimated_size(mean, gap, p), {}
        if low != int(r["lowest_price_turbines_per_circuit"]):
            err.append("%s: the lowest-price size differs from the stated one" % name)
        if n != int(r["estimated_turbines_per_circuit"]):
            err.append("%s: the estimated size differs from the stated one" % name)
        for k in [int(c[len("extra_cost_percent_max"):]) for c in r if c.startswith("extra_cost_percent_max")]:
            said = r["extra_cost_percent_max%d" % k]
            if k > most:
                if said:
                    err.append("%s: no cable carries %d turbines" % (name, k))
                continue
            s = "length" if k == 6 else "length_max%d" % k  # the shortest network of the runs with at most k turbines per circuit
            over[k] = 100 * (min((float(q["length_m"]), c) for q, c in zip(runs, cost) if q["setting"] == s)[1] / ref - 1)
            if not said or abs(over[k] - float(said)) > 6e-7:
                err.append("%s: the extra cost with at most %d turbines differs from the stated one" % (name, k))
        k = most  # the sequence of Castro Valerio et al. (2026) lowers the limit while the cost decreases
        while k > 2 and over[k - 1] < over[k]:
            k -= 1
        near = min(over[c] for c in (low - 1, low, low + 1) if c in over)
        kind = "further" if "_capacity" in name or "_trench_" in name else name.split("_")[0]
        extra.append((kind, (over[most], over[max(2, most - 1)], over[low], near, over[k], over[n], min(over[c] for c in (n, n - 1) if c in over))))
    return farm, err, extra


# ---------------------------------------------------------------------------------------------- main program
def table(name):
    with open(os.path.join(ROOT, "data", name), encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def networks(name):
    with open(os.path.join(ROOT, "solutions", name), encoding="utf-8") as f:
        return [json.loads(ln) for ln in f]


def result(change):
    return "shorter" if change < -SAME else "equal" if change <= SAME else "longer"


def same_instance(row, net):
    return (row["instance"], row["layout"], int(row["capacity"])) == (net["instance"], net["layout"], net["capacity"])


def locate(folder, tmp):
    """checks the SHA-256 of the source files found and returns {name: path}, with the archives extracted"""
    listed, found, bad = {r["file"]: r for r in table("sources.csv")}, {}, []
    for base, _, files in os.walk(folder):
        for f in files:
            if f in listed and f not in found:
                h = hashlib.sha256()
                with open(os.path.join(base, f), "rb") as g:
                    for block in iter(lambda: g.read(1 << 20), b""):
                        h.update(block)
                if h.hexdigest() != listed[f]["sha256"]:
                    bad.append(f)
                found[f] = os.path.join(base, f)
    print("source files found: %d of %d, with a wrong SHA-256: %s" % (len(found), len(listed), bad or "none"))
    for f in list(found):
        if f.endswith(".xz") and f[:-3] not in found and f not in bad:
            found[f[:-3]] = os.path.join(tmp, f[:-3])
            with lzma.open(found[f]) as a, open(found[f[:-3]], "wb") as b:
                for block in iter(lambda: a.read(1 << 20), b""):
                    b.write(block)
    return found, bad


def main():
    ap = argparse.ArgumentParser(description="Checks the networks of this repository.")
    ap.add_argument("folder", help="folder with the source files of data/sources.csv")
    ap.add_argument("--workers", type=int, default=os.cpu_count())
    a = ap.parse_args()
    fail, skipped = [], []

    def report(what, rows):
        bad = [(n, e) for n, err, _ in rows for e in err]
        fail.extend("%s, %s: %s" % (what, n, e) for n, e in bad)
        return "%d checked, %d with errors" % (len(rows), len({n for n, _ in bad}))

    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) if sys.version_info >= (3, 10) else tempfile.TemporaryDirectory() as tmp:
        found, bad = locate(a.folder, tmp)
        fail.extend("wrong SHA-256: " + f for f in bad)
        paths = {k: found[f] for k, f in (("RouteSets", ROUTESETS), ("paperdb", PAPERDB), ("MILP_model_comparison", COMPARISON)) if f in found}
        with ProcessPoolExecutor(min(a.workers, 61), initializer=start, initargs=(paths,)) as pool:
            # --- RouteSets
            rows = table("routesets.csv")
            nets, more = networks("routesets.jsonl"), networks("routesets_additional_runs.jsonl")
            by, extra = {r["instance"]: r for r in rows}, {n["instance"]: n for n in more}
            runs = {r["instance"]: [float(r["run_%d" % s]) for s in range(1, 25) if r["run_%d" % s]] for r in table("routesets_runs.csv")}
            if "RouteSets" in paths:
                got = list(pool.map(check_network, [("RouteSets", n, int(by[n["instance"]]["circuit_limit"])) for n in nets + more], chunksize=16))
                print("RouteSets, networks:", report("RouteSets", got))
                for n, _, g in got[:len(nets)]:
                    if g and g["circuits"] != int(by[n]["circuits_5_runs"]):
                        fail.append("RouteSets, %s: number of circuits" % n)
                far = {g["farm"]: g["outside"] for _, _, g in got if g and g["outside"]}
                print("   bends: %d; layouts with a substation outside the border: %d networks; links that leave the border, as in the "
                      "published ones: %d networks %s" % (sum(g["bends"] for _, _, g in got if g), sum(g["extended"] for _, _, g in got[:len(nets)] if g),
                                                          sum(bool(g["outside"]) for _, _, g in got[:len(nets)] if g), {k: round(v) for k, v in far.items()} or ""))
            else:
                skipped.append(ROUTESETS)
            jobs = [(r["published_in"], r["layout"], int(r["capacity"]), int(r["published_id"]), float(r["published_length"]), r["instance"]) for r in rows]
            ready = [j for j in jobs if j[0] in paths]
            if len(ready) < len(jobs) and "RouteSets" in paths:
                skipped.append(PAPERDB)
            ref = list(pool.map(check_reference, ready, chunksize=32))
            if ref:
                print("RouteSets, published references:", report("RouteSets", ref) + "; largest relative difference in length %.1e" % max(d for _, _, d in ref))
            for r, n in zip(rows, nets):
                i, pub = r["instance"], float(r["published_length"])
                best = min(n["length"], extra[i]["length"]) if i in extra else n["length"]
                ok = same_instance(r, n) and float(r["length_5_runs"]) == n["length"] and float(r["length_all_runs"]) == best
                ok = ok and (i not in extra or same_instance(r, extra[i]))
                ok = ok and len(runs[i]) == int(r["runs"]) and abs(min(runs[i][:5]) / n["length"] - 1) < 1e-9 and abs(min(runs[i]) / best - 1) < 1e-9
                for c, v in (("5_runs", n["length"]), ("all_runs", best)):
                    d = 100 * (v / pub - 1)
                    ok = ok and result(d) == r["result_" + c] and abs(d - float(r["change_%s_percent" % c])) < 6e-5
                if not ok:
                    fail.append("RouteSets, %s: the tables do not agree with the network" % i)
            for c in ("result_5_runs", "result_all_runs"):
                k = collections.Counter(r[c] for r in rows)
                print("   %s: %d shorter than the published network, %d equal, %d longer" % (c, k["shorter"], k["equal"], k["longer"]))
            # --- collection-system set
            rows, nets = table("collection_systems.csv"), networks("collection_systems.jsonl")
            runs = {r["instance"]: [float(r["run_%d" % s]) for s in range(1, 11)] for r in table("collection_systems_runs.csv")}
            if "MILP_model_comparison" in paths:
                got = list(pool.map(check_network, [("MILP_model_comparison", n, int(r["circuit_limit"])) for r, n in zip(rows, nets)]))
                ref = list(pool.map(check_reference, [(r["published_in"], r["layout"], int(r["capacity"]), int(r["published_id"]), float(r["published_length"]), r["instance"]) for r in rows]))
                print("Collection-system set, networks:", report("Collection systems", got))
                print("Collection-system set, published references:", report("Collection systems", ref))
            else:
                skipped.append(COMPARISON)
            for r, n in zip(rows, nets):
                d = 100 * (n["length"] / float(r["published_length"]) - 1)
                if not same_instance(r, n) or float(r["length_10_runs"]) != n["length"] or result(d) != r["result"] or abs(d - float(r["change_percent"])) > 6e-5 or abs(min(runs[r["instance"]]) / n["length"] - 1) > 1e-9:
                    fail.append("Collection systems, %s: the tables do not agree with the network" % r["instance"])
            k = collections.Counter(r["result"] for r in rows)
            print("   %d shorter than the published network, %d equal, %d longer" % (k["shorter"], k["equal"], k["longer"]))
            # --- three cable types
            rows, nets = table("three_cables.csv"), networks("three_cables.jsonl")
            runs = {r["instance"]: [float(r["run_%d" % s]) for s in range(1, 11) if r["run_%d" % s]] for r in table("three_cables_runs.csv")}
            jobs = []
            for r, n in zip(rows, nets):
                there = r["instance"] + ".turb" in found and r["instance"] + ".cable" in found if r["source"] == "tr-wfcrp" else "RouteSets" in paths
                if there:
                    jobs.append((n, r, os.path.dirname(found[r["instance"] + ".turb"]) if r["source"] == "tr-wfcrp" else ""))
                elif r["source"] == "tr-wfcrp":
                    skipped.append(r["instance"])
                low, pub = float(r["lower_bound"] or 0), float(r["published_cost"] or 0)
                if n["instance"] != r["instance"] or abs(float(r["cost"]) / n["cost"] - 1) > 1e-9 or n["cost"] < low * (1 - 1e-6) or min(runs[r["instance"]]) < n["cost"] * (1 - 1e-9) or (r["proven_optimal"] == "yes" and n["cost"] > low * (1 + 1e-6)) or (pub and abs(100 * (n["cost"] / pub - 1) - float(r["change_percent"])) > 6e-5):
                    fail.append("Three cables, %s: the tables do not agree with the network" % r["instance"])
            if any(r["source"] != "tr-wfcrp" for r in rows) and "RouteSets" not in paths and ROUTESETS not in skipped:
                skipped.append(ROUTESETS)
            got = list(pool.map(check_cables, jobs))
            print("Three cable types, networks:", report("Three cables", got))
            # --- H2 Magallanes case study: its positions are in this repository
            lay = CaseLayout(os.path.join(ROOT, "data", "h2_magallanes_layout.json"))
            settings = {r["setting"]: r for r in table("h2_magallanes_settings.csv")}
            rows, nets = table("h2_magallanes.csv"), networks("h2_magallanes.jsonl")
            every, drawn = table("h2_magallanes_runs.csv"), networks("h2_magallanes_runs.jsonl")
            runs = collections.defaultdict(list)
            for r, n in zip(every, drawn):
                if r["seconds"] == "180":
                    runs[r["setting"]].append(float(r["value"]))
                s = r["setting"]
                value = n["length"] if s.startswith("length") else float(r["cost_eur_" + s])
                if (s, int(r["seed"]), int(r["seconds"])) != (n["setting"], n["seed"], n["seconds"]) or abs(float(r["value"]) / value - 1) > 1e-9:
                    fail.append("H2 Magallanes, run %s: the table does not agree with the network" % n["instance"])
            if len(every) != len(drawn):
                fail.append("H2 Magallanes: the tables do not list the same runs")
            got = list(pool.map(check_case, [(n, r, settings, lay) for r, n in zip(every, drawn)]))
            print("H2 Magallanes case study, all runs:", report("H2 Magallanes, runs", got))
            circuits = [c for _, _, g in got for c in g.get("groups", [])]
            got = [check_case((n, r, settings, lay)) for r, n in zip(rows, nets)]
            print("H2 Magallanes case study, networks:", report("H2 Magallanes", got))
            print("   %d settings, %d runs; bends: %d; cable outside the property boundary: %.0f to %.0f m" % (
                len(rows), sum(len(v) for v in runs.values()), sum(g["bends"] for _, _, g in got if g),
                min(g["outside"] for _, _, g in got if g), max(g["outside"] for _, _, g in got if g)))
            for r, n in zip(rows, nets):
                s = r["setting"]
                value = n["length"] if s.startswith("length") else float(r["cost_eur_" + s])
                if (n["setting"], n["instance"]) != (s, "h2_magallanes_" + s) or s not in settings or not runs[s] or abs(min(runs[s]) / value - 1) > 1e-9:
                    fail.append("H2 Magallanes, %s: the tables do not agree with the network" % s)
            if len(rows) != len(nets) or set(settings) != {r["setting"] for r in rows}:
                fail.append("H2 Magallanes: the tables do not list the same settings")
            inside, near, best = CaseLayout(os.path.join(ROOT, "data", "h2_magallanes_layout.json"), border=True), [], {}
            for r, n in zip(rows, nets):
                best[r["setting"]] = (n["length"] if r["setting"].startswith("length") else float(r["cost_eur_" + r["setting"]]), connections(n, lay))
            drawn_in, nets_in = table("h2_magallanes_boundary.csv"), networks("h2_magallanes_boundary.jsonl")
            got = list(pool.map(check_case, [(n, dict(r, cable_outside_boundary_m="0"), settings, inside) for r, n in zip(drawn_in, nets_in)]))
            print("H2 Magallanes case study, networks inside the property boundary:", report("H2 Magallanes, inside the boundary", got))
            for r, n in zip(drawn_in, nets_in):
                s, (value, links) = r["setting"], best[r["setting"]]
                own = n["length"] if s.startswith("length") else float(r["cost_eur_" + s])
                if (r["network"], s, r["seed"]) != (n["network"], n["setting"], str(n["seed"])) or abs(float(r["value"]) / own - 1) > 1e-9 or abs(float(r["value_without_boundary"]) / value - 1) > 1e-9:
                    fail.append("H2 Magallanes, inside the boundary, %s: the table does not agree with the network" % n["instance"])
                if r["network"] == "design":
                    near.append(100 * (own / value - 1))
                    if connections(n, inside) != links:
                        fail.append("H2 Magallanes, inside the boundary, %s: the connections of the design have changed" % n["instance"])
            if len(drawn_in) != len(nets_in) or {r["setting"] for r in drawn_in if r["network"] == "design"} != set(settings) or len(near) != len(settings):
                fail.append("H2 Magallanes, inside the boundary: a design is missing")
            print("   designs drawn again with the same connections: %d, change of their value: %.4f to %.4f%%" % (len(near), min(near), max(near)))
            two = distances(lay.points[:lay.T], lay.points[lay.T:])
            for r in settings.values():
                fail.extend("H2 Magallanes, " + e for e in check_setting(r, every, two))
            dual, bounds = table("h2_magallanes_dual_prices.csv"), [r for r in settings.values() if r["lower_bound"]]
            if len(dual) != lay.T or set(dual[0]) != {"turbine"} | {r["setting"] for r in bounds}:
                fail.append("H2 Magallanes: the dual prices do not belong to the lower bounds")
            got = list(pool.map(check_bound, [(r, [float(d[r["setting"]]) for d in dual], circuits, lay.points[:lay.T], lay.points[lay.T:]) for r in bounds]))
            print("H2 Magallanes case study, lower bounds with their dual prices:", report("H2 Magallanes, lower bound", got))
            # --- size limit in built farms: the positions are those of RouteSets
            rows, every, drawn = table("built_farms.csv"), table("built_farms_runs.csv"), networks("built_farms_runs.jsonl")
            lists = {s: prices_of(r) for s, r in settings.items() if buried_list(s)}
            for r in table("submarine_cable_prices.csv"):
                lists[r["price_list"]] = p = prices_of(r)
                if lowest_price_size(p) != int(r["lowest_price_turbines_per_circuit"]) or min(p) <= float(r["trench_eur_per_m"]):
                    fail.append("Submarine cables, %s: the lowest-price size differs from the stated one, or a price is below that of the trench" % r["price_list"])
            if "RouteSets" in paths:
                got = list(pool.map(check_network, [("RouteSets", n, len(n["edges"])) for n in drawn], chunksize=16))
                print("Built farms, networks:", report("Built farms", got))
                farms, src = {r["instance"]: ([], [], []) for r in rows}, Source(paths["RouteSets"])
                for r in rows:
                    farms[r["instance"]][0].append(r)
                for r, n, (_, _, g) in zip(every, drawn, got):
                    s = r["setting"]
                    most = len(lists[s]) if s in lists else 6 if s == "length" else int(s[len("length_max"):])
                    if n["instance"] != "%s_%s_%s" % (r["instance"], s, r["seed"]) or n["capacity"] != most or \
                            float(r["length_m"]) != n["length"] or not g or g["circuits"] != int(r["circuits"]):
                        fail.append("Built farms, %s: the table does not agree with the network" % n["instance"])
                    farms[r["instance"]][1].append(r)
                    farms[r["instance"]][2].append(g.get("meters", {}))
                if len(every) != len(drawn):
                    fail.append("Built farms: the tables do not list the same runs")
                jobs = []
                for k, (a, b, c) in farms.items():
                    lay = src.layout(a[0]["layout"])
                    jobs.append((k, a, b, c, (lay.points[:lay.T], lay.points[-lay.R:]), lists))
                got = list(pool.map(check_farm, jobs))
                print("Built farms, tables:", report("Built farms", got))
                for kind, title in (("trench", "with buried cables"), ("submarine", "with submarine cables"), ("further", "with the 24 further price lists")):
                    x = [e for _, _, g in got for c, e in g if c == kind]
                    if x:
                        print("   %d cases %s; mean (and largest) extra cost of the minimum-length design: %s" % (len(x), title, "; ".join(
                            "%s %.2f%% (%.2f%%)" % (t, sum(e[i] for e in x) / len(x), max(e[i] for e in x)) for i, t in enumerate((
                                "thickest cable", "one turbine less", "price rule", "price rule and neighbors", "sequence", "estimate with distances", "estimate and one less")))))
            elif ROUTESETS not in skipped:
                skipped.append(ROUTESETS)
    for f in fail[:40]:
        print("ERROR", f)
    if skipped:
        print("SKIPPED, source file not found:", ", ".join(skipped))
    print("%d CHECKS FAILED" % len(fail) if fail else "ALL CHECKS PASSED" + (" (some were skipped)" if skipped else ""))
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
