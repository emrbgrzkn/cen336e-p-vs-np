"""Exhaustive answer to: how few variables can a counterexample to Lemma 5 have?

    python experiments/min_counterexample.py --n 5 6 --out results/min_counterexample.json

Claim 4 proves that there is none with n <= 4 variables.  Random search finds
none with 5 or 6 (cex_lemma5.py, part B), but random search proves nothing.
This script decides the question for a given n completely, by reducing it to
one satisfiability question that the starter DPLL solver answers.

The reduction.  Call a set H of partial assignments, each on at most 3 of the
n variables, a *Duplicator family* if
  (a) the empty assignment is in H, and H is closed under restriction;
  (b) for every rho in H with |rho| <= 2 and every variable y outside rho,
      rho + {y -> 0} or rho + {y -> 1} is in H;
  (c) for every rho in H with |rho| = 3 and every y outside rho there is a value b
      such that every restriction of rho + {y -> b} to 3 variables is in H;
  (d) every total assignment has some restriction to 3 variables that is NOT in H.
Then:  a counterexample to Lemma 5 on n variables exists  <=>  a Duplicator family
exists.
  (=>) take H = partial assignments on <= 3 variables falsifying no clause of
       Cl3(F).  (b) and (c) are the argument of Claim 3 (the blocking resolvent has
       width <= |rho| <= 3, so it is in Cl3(F)); (d) holds because F is
       unsatisfiable and every clause of F has width <= 3.
  (<=) let F = every clause of width <= 3 whose falsifying assignment is not in H.
       (d) makes F unsatisfiable.  By induction over the closure, no member of H
       (nor any 4-variable extension allowed by (c)) falsifies a clause of Cl3(F);
       the empty assignment is in H, so the empty clause is not in Cl3(F).
This is the existential pebble game of Atserias & Dalmau (2008) specialised to
width 3; the two directions above are proved directly, so nothing is assumed.

Conditions (a)-(d) are written as a CNF with one variable h[rho] per partial
assignment (plus helper variables for (c)) and handed to experiments/dpll.py.
UNSAT means no counterexample with n variables exists.  SAT gives a family H, from
which a counterexample F is built and then checked independently (brute force and
the width-3 closure), so a bug in the encoding could not produce a false positive.
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from pathlib import Path

import dpll
from width_resolution import Closure, brute_force_sat

sys.setrecursionlimit(100000)


def partial_assignments(n, max_size):
    """All partial assignments on <= max_size of the variables 1..n, as frozensets of
    literals: +v means v -> 1, -v means v -> 0."""
    out = []
    for size in range(max_size + 1):
        for vs in itertools.combinations(range(1, n + 1), size):
            for signs in itertools.product((1, -1), repeat=size):
                out.append(frozenset(s * v for s, v in zip(signs, vs)))
    return out


def encode(n):
    pas = partial_assignments(n, 3)
    h = {rho: i + 1 for i, rho in enumerate(pas)}
    next_var = len(pas) + 1
    clauses = [(h[frozenset()],)]                                        # (a) empty in H
    for rho in pas:                                                      # (a) closed
        for lit in rho:
            clauses.append((-h[rho], h[rho - {lit}]))
    for rho in pas:
        used = {abs(l) for l in rho}
        free = [y for y in range(1, n + 1) if y not in used]
        if len(rho) <= 2:                                                # (b)
            for y in free:
                clauses.append((-h[rho], h[rho | {y}], h[rho | {-y}]))
        else:                                                            # (c)
            for y in free:
                g = []
                for b in (y, -y):
                    gv = next_var
                    next_var += 1
                    g.append(gv)
                    for lit in rho:                                      # g -> every 3-restriction containing y
                        clauses.append((-gv, h[(rho - {lit}) | {b}]))
                clauses.append((-h[rho], g[0], g[1]))
    for signs in itertools.product((1, -1), repeat=n):                   # (d)
        alpha = [s * v for s, v in zip(signs, range(1, n + 1))]
        clauses.append(tuple(-h[frozenset(sub)] for sub in itertools.combinations(alpha, 3)))
    return clauses, next_var - 1, h


def counterexample_from(model, h, n):
    H = {rho for rho, v in h.items() if model.get(v, False)}
    formula = []
    for rho in h:                       # the clause falsified exactly by rho
        if rho and rho not in H:
            formula.append(tuple(sorted((-l for l in rho), key=abs)))
    return formula


def minimise(formula, n):
    f = list(formula)
    i = 0
    while i < len(f):
        g = f[:i] + f[i + 1:]
        if brute_force_sat(g, n) is None:
            f = g
        else:
            i += 1
    return f


def run(n):
    t0 = time.perf_counter()
    clauses, nvars, h = encode(n)
    sat, model, stats, dt = dpll.solve(clauses, nvars)
    res = dict(n=n, encoding_variables=nvars, encoding_clauses=len(clauses),
               solver=stats.as_dict(), solver_seconds=round(dt, 2))
    if stats.budget_hit:
        res["verdict"] = "inconclusive (conflict budget hit)"
        return res
    if not sat:
        res["verdict"] = f"no counterexample to Lemma 5 has {n} variables"
        return res
    f = counterexample_from(model, h, n)
    f_min = minimise(f, n)
    checks = dict(unsatisfiable=brute_force_sat(f_min, n) is None,
                  empty_clause_in_Cl3=Closure(f_min, 3).has_empty)
    res.update(verdict=f"a counterexample with {n} variables exists",
               counterexample=f_min, counterexample_clauses=len(f_min),
               widths=sorted({len(c) for c in f_min}), independent_check=checks,
               seconds=round(time.perf_counter() - t0, 2))
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description="smallest number of variables of a counterexample")
    ap.add_argument("--n", type=int, nargs="+", default=[5, 6])
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    results = []
    for n in a.n:
        r = run(n)
        results.append(r)
        print(f"n = {n}: {r['verdict']}  (encoding {r['encoding_variables']} vars, "
              f"{r['encoding_clauses']} clauses; DPLL {r['solver']['decisions']} decisions, "
              f"{r['solver_seconds']} s)", flush=True)
        if "counterexample" in r:
            print(f"   minimised counterexample: {r['counterexample_clauses']} clauses, widths "
                  f"{r['widths']}, independent check {r['independent_check']}")
            print("  ", r["counterexample"])
    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(results, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
