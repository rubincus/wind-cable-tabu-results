"""Checks the lower bounds of the case study (Python 3.8 or later, standard library only).

usage: python scripts/check_lower_bounds.py [--workers N]

Each bound comes with one dual price per turbine, in data/h2_magallanes_dual_prices.csv. Its margin is

    margin = (sum of all dual prices - bound) / number of turbines.

The bound is valid if every group of turbines that fits in a circuit costs at least the sum of its dual prices, minus one margin for
each of its turbines. The circuits of a network contain each turbine once. Together they then cost at least the sum of all dual prices
minus one margin per turbine, and this is the bound.

The cost of a group is that of its cheapest tree, with one cable from any of its turbines to the nearest substation. All cables are
straight, and each one costs its length times the price per meter for the turbines that it carries. Crossings are ignored, and this
can only lower the cost.

The program looks for a group that breaks the condition. It builds the trees one turbine at a time. It abandons a partial tree only
when no way of completing it can break the condition, so every group is covered. If it finds no such group, the bound is proved. The
way in which the dual prices were found does not matter.

No source file is needed. The program exits with status 1 if a bound is not proved. The verification program, verify_solutions.py,
uses the same functions for these bounds and for those of the built farms.
"""
import argparse
import csv
import json
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")


def cheap_group(prices, dual, turbines, substations, margin):
    """a group of turbines that costs less than the sum of its dual prices minus one margin per turbine, or None if there is none,
    and the number of partial trees examined. prices[n - 1] is the price per meter of a cable that carries n turbines"""
    T, K, price = len(turbines), len(prices), [0.0] + list(prices)
    dist = [[math.dist(t, u) for u in turbines] for t in turbines]
    for i in range(T):
        dist[i][i] = math.inf
    # The value of a branch is the cost of its cables minus its dual prices. low[n][i] is the lowest value of a branch of n turbines
    # that starts at turbine i, and hung[n][i] is that of a branch of n turbines that hangs from turbine i, with the cable between
    # them. Both allow a turbine to appear more than once, so they are never above the value of a real branch
    low, hung = [None, [-d for d in dual]], [None]
    for n in range(1, K + 1):
        if n > 1:
            low.append([min(low[n - m][i] + hung[m][i] for m in range(1, n)) for i in range(T)])
        if n < K:
            hung.append([min(price[n] * d + v for d, v in zip(dist[i], low[n])) for i in range(T)])
    nearest, count = {}, 0

    def children(i, m):
        """the turbines that can start a branch of m turbines hanging from turbine i, with the lowest value of each, in order"""
        if (i, m) not in nearest:
            nearest[i, m] = sorted((price[m] * dist[i][j] + low[m][j], j) for j in range(T) if j != i)
        return nearest[i, m]

    def grow(todo, group, value, limit):
        """completes a partial tree in every way that can end below the limit, and returns the first group found. value: cost of the
        cables placed minus the dual prices of the group. todo: the branches that still need turbines, each one as its first
        turbine, its size, and the size and first turbine of the last branch hung from it"""
        nonlocal count
        count += 1
        if not todo:
            return group if value < limit else None
        i, n, size, last = todo[-1]
        rest = value + sum(low[s][k] + dual[k] for k, s, _, _ in todo[:-1])  # at least this, without the branch of turbine i
        for m in range(min(size, n - 1), 0, -1):  # the largest branches are hung first, so that no tree is built twice
            for v, j in children(i, m):
                if rest + low[n - m][i] + dual[i] + v >= limit:
                    break  # the next turbines of the list give an even higher value
                if j in group or (m == size and j < last):
                    continue
                more = ([(i, n - m, m, j)] if n - m > 1 else []) + ([(j, m, K, -1)] if m > 1 else [])
                found = grow(todo[:-1] + more, group + [j], value + price[m] * dist[i][j] - dual[j], limit)
                if found:
                    return found
        return None

    for r, t in enumerate(turbines):  # turbine r is the one connected to the substation
        near = min(math.dist(t, s) for s in substations)
        for n in range(1, K + 1):
            if price[n] * near + low[n][r] < -margin * n:
                found = grow([(r, n, K, -1)] if n > 1 else [], [r], price[n] * near - dual[r], -margin * n)
                if found:
                    return found, count
    return None, count


def check_bound(job):
    """name of a bound, its errors and the number of partial trees examined. job: name, bound, prices per meter, dual prices, and
    positions of the turbines and of the substations"""
    name, bound, prices, dual, turbines, substations = job
    if len(dual) != len(turbines):
        return name, ["there is not one dual price per turbine"], 0
    group, count = cheap_group(prices, dual, turbines, substations, (math.fsum(dual) - bound) / len(turbines))
    return name, ["the group of turbines %s costs less than its dual prices allow" % sorted(group)] if group else [], count


def table(name):
    with open(os.path.join(DATA, name), encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def case_bounds():
    """the bounds of the case study, as jobs for check_bound"""
    with open(os.path.join(DATA, "h2_magallanes_layout.json"), encoding="utf-8") as f:
        d = json.load(f)
    turbines, substations = ([(p["x"], p["y"]) for p in d[k]] for k in ("turbines", "substations"))
    row, jobs = {r["turbine"]: r for r in table("h2_magallanes_dual_prices.csv")}, []
    for r in table("h2_magallanes_settings.csv"):
        if r["lower_bound"]:
            prices = [float(r["price_eur_per_m_%d" % n]) for n in range(1, int(r["max_turbines"]) + 1)]
            dual = [float(row[p["id"]][r["setting"]]) for p in d["turbines"] if p["id"] in row]
            jobs.append((r["setting"], float(r["lower_bound"]), prices, dual, turbines, substations))
    return jobs


def main():
    ap = argparse.ArgumentParser(description="Checks the lower bounds of the case study.")
    ap.add_argument("--workers", type=int, default=os.cpu_count())
    jobs = case_bounds()
    with ProcessPoolExecutor(min(ap.parse_args().workers, 61)) as pool:
        got = list(pool.map(check_bound, jobs))
    for (name, bound, prices, *_), (_, err, count) in zip(jobs, got):
        print("%-28s %10.0f %-3s  circuits of up to %d turbines  %5d partial trees  %s" % (
            name, bound, "m" if name.startswith("length") else "EUR", len(prices), count, err[0] if err else "proved"))
    bad = sum(bool(err) for _, err, _ in got)
    print("%d lower bounds, %d proved" % (len(got), len(got) - bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
