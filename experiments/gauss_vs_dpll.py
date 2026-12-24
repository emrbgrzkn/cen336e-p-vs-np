"""Does my argument also apply to a problem in P?  Same formulas, two algorithms.

    python experiments/gauss_vs_dpll.py --out results/gauss_vs_dpll.json

The formulas that defeat bounded-width resolution (GAP 3) are Tseitin formulas.
A Tseitin formula is a system of linear equations over GF(2) written as clauses,
and linear systems are solved in polynomial time by Gaussian elimination.

This script takes the CNF itself as input (nothing is passed along from the
generator), and:
  1. recovers the parity constraints from the clauses: it groups clauses by
     their variable set and checks that each group of a d-variable set has
     2^(d-1) clauses forbidding exactly the assignments of one parity
     (otherwise it reports "not an XOR formula" and stops);
  2. solves the system by Gaussian elimination over GF(2) and checks any
     solution against the clauses;
  3. runs the starter DPLL (experiments/dpll.py) on the same CNF.
Instances: unsatisfiable Tseitin formulas (odd total charge) of random 3-regular
graphs of growing size and of the cages, plus satisfiable ones (even charge).

DPLL's run on an unsatisfiable formula is a tree-like resolution refutation, so
its work is bounded below by tree-like resolution size; for Tseitin formulas of
expanders that size is 2^Omega(n) (Urquhart 1987; Ben-Sasson & Wigderson 2001).
Gaussian elimination is not a resolution procedure, and those bounds do not
apply to it.  Standard library only.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import dpll
from cnf_families import NAMED, random_3_regular, tseitin, vertices


# ---------------------------------------------------------------------------
# 1. read the parity constraints back out of the clauses
# ---------------------------------------------------------------------------
def cnf_to_xor(formula):
    """Return a list of (variables, parity) meaning "the XOR of these variables is
    parity", or None if the formula is not exactly a set of such constraints."""
    groups = {}
    for c in formula:
        groups.setdefault(frozenset(abs(l) for l in c), set()).add(tuple(sorted(c, key=abs)))
    system = []
    for vs, clauses in groups.items():
        d = len(vs)
        if len(clauses) != 2 ** (d - 1):
            return None
        # a clause forbids the assignment that makes all its literals false;
        # in that assignment a variable is 1 exactly when its literal is negative
        parities = {sum(1 for l in c if l < 0) % 2 for c in clauses}
        if len(parities) != 1:
            return None
        forbidden = parities.pop()
        system.append((sorted(vs), 1 - forbidden))
    return system


# ---------------------------------------------------------------------------
# 2. Gaussian elimination over GF(2)
# ---------------------------------------------------------------------------
def gauss(system, n):
    """Rows are bitmasks (variable v -> bit v-1).  Keeps one pivot row per lowest
    set bit; reducing a row by the pivot of its lowest bit removes that bit and only
    touches higher bits, so each reduction terminates.  Returns
    (satisfiable, assignment or None, number of row operations)."""
    pivots = {}
    ops = 0
    for vs, parity in system:
        row = 0
        for v in vs:
            row |= 1 << (v - 1)
        b = parity
        while row:
            low = row & -row
            if low not in pivots:
                pivots[low] = (row, b)
                break
            prow, pb = pivots[low]
            row ^= prow
            b ^= pb
            ops += 1
        else:
            if b:                       # reduced to 0 = 1
                return False, None, ops
    value = {}
    for low in sorted(pivots, reverse=True):   # back substitution, free variables = 0
        row, b = pivots[low]
        v = low.bit_length()
        rest = row & ~low
        s = b
        while rest:
            bit = rest & -rest
            s ^= value.get(bit.bit_length(), 0)
            rest ^= bit
        value[v] = s
    return True, {v: bool(value.get(v, 0)) for v in range(1, n + 1)}, ops


def solve_by_gauss(formula, n):
    t0 = time.perf_counter()
    system = cnf_to_xor(formula)
    if system is None:
        return dict(xor_formula=False)
    sat, model, ops = gauss(system, n)
    dt = time.perf_counter() - t0
    if sat and not dpll.verify(formula, model):
        raise AssertionError("Gaussian elimination produced a non-satisfying assignment")
    return dict(xor_formula=True, sat=sat, row_operations=ops, seconds=round(dt, 5))


def solve_by_dpll(formula, n, budget):
    dpll.CONFLICT_BUDGET = budget
    sat, _, st, dt = dpll.solve(formula, n)
    d = st.as_dict()
    d.update(sat=None if st.budget_hit else sat, seconds=round(dt, 4))
    return d


def instance(edges, odd):
    vs = vertices(edges)
    charges = {v: int(odd and v == vs[0]) for v in vs}
    return tseitin(edges, charges=charges)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Gaussian elimination vs DPLL on Tseitin formulas")
    ap.add_argument("--random-v", type=int, nargs="+",
                    default=[4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40])
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--budget", type=int, default=400_000, help="DPLL conflict budget per instance")
    ap.add_argument("--gauss-only-v", type=int, nargs="+", default=[100, 200, 500, 1000, 2000])
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    sys.setrecursionlimit(100000)
    rows = []

    def run(name, V, seed, edges, odd, with_dpll=True):
        f, n, _ = instance(edges, odd)
        r = dict(graph=name, V=V, seed=seed, variables=n, clauses=len(f),
                 charge="odd (unsatisfiable)" if odd else "even (satisfiable)",
                 gauss=solve_by_gauss(f, n))
        if with_dpll:
            r["dpll"] = solve_by_dpll(f, n, a.budget)
            if r["dpll"]["sat"] is not None and r["dpll"]["sat"] != r["gauss"]["sat"]:
                raise AssertionError("DPLL and Gaussian elimination disagree")
        rows.append(r)
        g = r["gauss"]
        d = r.get("dpll")
        dtxt = ("-" if d is None else
                f"{d['decisions']:>9} dec {d['conflicts']:>9} confl {d['seconds']:>8.2f}s"
                + ("  BUDGET" if d["budget_hit"] else ""))
        print(f"{name:>10} V={V:<5} n={n:<5} {'odd ' if odd else 'even'}  gauss: "
              f"{'SAT' if g['sat'] else 'UNSAT':5} {g['row_operations']:>7} ops {g['seconds']:>8.4f}s | dpll: {dtxt}",
              flush=True)
        return r

    for name in ("K4", "K3,3", "Petersen", "Heawood"):
        E = NAMED[name]
        run(name, len(vertices(E)), None, E, odd=True)
    stop = False
    for V in a.random_v:
        for seed in range(a.seeds):
            r = run("random", V, seed, random_3_regular(V, seed), odd=True)
            stop = stop or r["dpll"]["budget_hit"]
        run("random", V, 0, random_3_regular(V, 0), odd=False)
        if stop:
            print(f"(conflict budget reached at V = {V}; larger graphs skipped for DPLL)")
            break
    for V in a.gauss_only_v:
        run("random", V, 0, random_3_regular(V, 0), odd=True, with_dpll=False)

    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(rows, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
