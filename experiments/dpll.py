"""A small, readable DPLL SAT solver and a random 3-SAT phase-transition sweep.

This file is a STARTING POINT for your experiments. It works as given; your job is
to extend it, break it, measure it, or replace it with something better.

    python experiments/dpll.py --demo                  # solve a few small instances
    python experiments/dpll.py --sweep --n 30          # satisfiable fraction vs clause ratio
    python experiments/dpll.py --scale --ratio 4.26    # how does solving time grow with n?

Representation
    A variable is an integer 1..n.  A literal is +v (v true) or -v (v false).
    A clause is a tuple of literals.  A formula is a list of clauses.
    An assignment is a dict {variable: True/False}.

Everything is deterministic: the same seed gives the same instances on any machine.
No third-party packages are needed (matplotlib is optional, only for --plot).
"""
from __future__ import annotations

import argparse
import json
import random
import statistics
import sys
import time
from pathlib import Path

CONFLICT_BUDGET = 2_000_000       # give up rather than run forever


# ---------------------------------------------------------------------------
# instance generation
# ---------------------------------------------------------------------------
def random_3sat(n: int, m: int, seed: int) -> list:
    """m clauses over n variables, each clause 3 distinct variables with random signs."""
    rng = random.Random(seed)
    formula = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        formula.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return formula


def verify(formula, assignment) -> bool:
    """True if `assignment` satisfies every clause.  Always check your solver's answer."""
    for clause in formula:
        if not any(assignment.get(abs(lit), False) == (lit > 0) for lit in clause):
            return False
    return True


# ---------------------------------------------------------------------------
# DPLL: unit propagation + pure literals + branching
# ---------------------------------------------------------------------------
class Stats:
    __slots__ = ("decisions", "conflicts", "propagations", "budget_hit")

    def __init__(self):
        self.decisions = self.conflicts = self.propagations = 0
        self.budget_hit = False

    def as_dict(self):
        return dict(decisions=self.decisions, conflicts=self.conflicts,
                    propagations=self.propagations, budget_hit=self.budget_hit)


def _simplify(formula, lit):
    """Assign `lit` true: drop satisfied clauses, remove -lit from the others.
    Returns None if some clause became empty (a conflict)."""
    out = []
    for clause in formula:
        if lit in clause:
            continue                       # clause satisfied
        if -lit in clause:
            shorter = tuple(x for x in clause if x != -lit)
            if not shorter:
                return None                # empty clause: conflict
            out.append(shorter)
        else:
            out.append(clause)
    return out


def _pick_branch_literal(formula):
    """Most frequent literal (a simple, classic heuristic). Ties: smallest variable."""
    count = {}
    for clause in formula:
        for lit in clause:
            count[lit] = count.get(lit, 0) + 1
    return max(count, key=lambda l: (count[l], -abs(l)))


def dpll(formula, assignment=None, stats=None):
    """Return (sat, assignment, stats).  Recursive, but depth <= number of variables."""
    stats = stats or Stats()
    assignment = dict(assignment or {})
    while True:
        if not formula:
            return True, assignment, stats
        if any(len(c) == 0 for c in formula):
            stats.conflicts += 1
            return False, None, stats
        unit = next((c[0] for c in formula if len(c) == 1), None)
        if unit is None:
            break
        stats.propagations += 1
        assignment[abs(unit)] = unit > 0
        formula = _simplify(formula, unit)
        if formula is None:
            stats.conflicts += 1
            return False, None, stats
    # pure literals: a variable that appears with only one sign can be fixed.
    # Removing satisfied clauses can never introduce the opposite sign, so this is safe.
    seen = {lit for clause in formula for lit in clause}
    for lit in sorted(l for l in seen if -l not in seen):
        assignment[abs(lit)] = lit > 0
        formula = _simplify(formula, lit)
        stats.propagations += 1
    if not formula:
        return True, assignment, stats
    if stats.conflicts > CONFLICT_BUDGET:
        stats.budget_hit = True
        return False, None, stats
    lit = _pick_branch_literal(formula)
    stats.decisions += 1
    for branch in (lit, -lit):
        child = _simplify(formula, branch)
        if child is None:
            stats.conflicts += 1
            continue
        sub = dict(assignment)
        sub[abs(branch)] = branch > 0
        sat, model, stats = dpll(child, sub, stats)
        if sat:
            return True, model, stats
    return False, None, stats


def solve(formula, n):
    """Solve and time one instance.  Verifies its own answer when satisfiable."""
    t0 = time.perf_counter()
    sat, model, stats = dpll(formula)
    dt = time.perf_counter() - t0
    if sat:
        full = {v: model.get(v, False) for v in range(1, n + 1)}
        if not verify(formula, full):
            raise AssertionError("solver returned a non-satisfying assignment")
        model = full
    return sat, model, stats, dt


# ---------------------------------------------------------------------------
# experiments
# ---------------------------------------------------------------------------
def sweep(n, ratios, instances, seed0=1000):
    """Satisfiable fraction and solving cost against the clause/variable ratio."""
    rows = []
    for r in ratios:
        m = round(r * n)
        sats, times, decisions = 0, [], []
        for k in range(instances):
            f = random_3sat(n, m, seed0 + 7919 * k + int(r * 1000))
            sat, _, stats, dt = solve(f, n)
            sats += sat
            times.append(dt)
            decisions.append(stats.decisions)
        rows.append(dict(n=n, ratio=r, clauses=m, instances=instances,
                         sat_fraction=sats / instances, median_seconds=statistics.median(times),
                         median_decisions=statistics.median(decisions),
                         mean_decisions=statistics.fmean(decisions)))
        print(f"  n={n:3d} m/n={r:5.2f}  sat={rows[-1]['sat_fraction']:.2f}  "
              f"median {rows[-1]['median_seconds'] * 1000:8.2f} ms  "
              f"decisions {rows[-1]['median_decisions']:.0f}", flush=True)
    return rows


def scale(ns, ratio, instances, seed0=5000):
    """Cost against problem size at a fixed ratio (use 4.26 for the hard region)."""
    rows = []
    for n in ns:
        m = round(ratio * n)
        times, decisions = [], []
        for k in range(instances):
            f = random_3sat(n, m, seed0 + 104729 * k + n)
            _, _, stats, dt = solve(f, n)
            times.append(dt)
            decisions.append(stats.decisions)
        rows.append(dict(n=n, ratio=ratio, instances=instances,
                         median_seconds=statistics.median(times), mean_seconds=statistics.fmean(times),
                         median_decisions=statistics.median(decisions),
                         mean_decisions=statistics.fmean(decisions)))
        print(f"  n={n:3d}  median {rows[-1]['median_seconds'] * 1000:9.2f} ms  "
              f"mean decisions {rows[-1]['mean_decisions']:.0f}", flush=True)
    return rows


def main(argv=None):
    ap = argparse.ArgumentParser(description="DPLL SAT solver and random 3-SAT experiments")
    ap.add_argument("--demo", action="store_true")
    ap.add_argument("--sweep", action="store_true")
    ap.add_argument("--scale", action="store_true")
    ap.add_argument("--n", type=int, default=30)
    ap.add_argument("--ns", type=int, nargs="+", default=[10, 15, 20, 25, 30, 35, 40])
    ap.add_argument("--ratio", type=float, default=4.26)
    ap.add_argument("--instances", type=int, default=40)
    ap.add_argument("--out", default=None, help="write the measurements to this JSON file")
    a = ap.parse_args(argv)
    result = {}
    if a.demo or not (a.sweep or a.scale):
        print("demo: 5 random instances at the hard ratio 4.26")
        for k in range(5):
            f = random_3sat(a.n, round(4.26 * a.n), 42 + k)
            sat, model, stats, dt = solve(f, a.n)
            print(f"  instance {k}: {'SAT  ' if sat else 'UNSAT'}  {dt * 1000:7.2f} ms  {stats.as_dict()}")
    if a.sweep:
        ratios = [round(2.0 + 0.25 * i, 2) for i in range(21)]
        print(f"sweep: n={a.n}, {a.instances} instances per ratio")
        result["sweep"] = sweep(a.n, ratios, a.instances)
    if a.scale:
        print(f"scale: ratio={a.ratio}, {a.instances} instances per size")
        result["scale"] = scale(a.ns, a.ratio, a.instances)
    if a.out and result:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(result, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(main())
