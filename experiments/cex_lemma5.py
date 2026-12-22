"""Try to break Lemma 5 (A_3 is complete for 3-CNF) on small formulas.

    python experiments/cex_lemma5.py --out results/cex_lemma5.json

Part A  checks the proved claims on random small inputs (they could have failed
        if the code or the proofs were wrong):
          Claim 3: A_2 is correct on 2-CNF, and G's output satisfies the formula;
          Claim 4: A_3 is correct on width-3 CNF with at most 4 variables
                   (exhaustive for 3 variables, random for 4).
Part B  random search for a counterexample to Lemma 5 with 5 and 6 variables.
Part C  the two counterexamples: Tseitin(K4) (6 variables) and F5 (5 variables,
        found by min_counterexample.py).  For each: unsatisfiable, minimally
        unsatisfiable, the empty clause is not in the width-3 closure, G gets
        stuck for every variable order (so GAP 2 cannot be closed by choosing an
        order), and the width-4 obstruction that GAP 1 is about.

Deterministic: the same seed gives the same formulas.  Standard library only.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import time
from pathlib import Path

from cnf_families import F5, K4, tseitin
from width_resolution import A, Closure, brute_force_sat, decode, satisfies, show

ALL_SIGNS3 = list(itertools.product((1, -1), repeat=3))


def all_3clauses(n):
    """Every clause with exactly 3 literals on distinct variables among 1..n."""
    return [tuple(s * v for s, v in zip(signs, vs))
            for vs in itertools.combinations(range(1, n + 1), 3) for signs in ALL_SIGNS3]


def random_cnf(n, m, max_width, rng):
    """m random clauses, each of width 1..max_width on distinct variables."""
    f = []
    for _ in range(m):
        w = rng.randint(1, min(max_width, n))
        vs = rng.sample(range(1, n + 1), w)
        f.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return f


def check(formula, n, k, order=None):
    """Compare A_k with brute force.  Returns 'ok', or a description of the failure."""
    truth = brute_force_sat(formula, n)
    r = A(formula, n, k, order)
    if r["answer"] == "UNSAT":
        return "ok" if truth is None else "UNSOUND (claim 2 broken)"
    if truth is None:
        return "INCOMPLETE"                     # A_k says SAT on an unsatisfiable formula
    if r["model"] is None:
        return "G stuck on a satisfiable formula"
    return "ok" if satisfies(formula, r["model"]) else "G output does not satisfy F"


def part_a(rng, trials):
    out = {}
    # Claim 3: 2-CNF, n = 2..8
    bad = 0
    for t in range(trials):
        n = rng.randint(2, 8)
        f = random_cnf(n, rng.randint(1, 3 * n), 2, rng)
        bad += check(f, n, 2) != "ok"
    out["claim3_random_2cnf"] = dict(instances=trials, failures=bad)
    # Claim 4, exhaustive part: every set of exact-3 clauses on 3 variables (2^8 sets)
    cl3 = all_3clauses(3)
    bad = 0
    for mask in range(1 << len(cl3)):
        f = [c for i, c in enumerate(cl3) if mask >> i & 1]
        bad += check(f, 3, 3) != "ok"
    out["claim4_exhaustive_n3"] = dict(instances=1 << len(cl3), failures=bad)
    # Claim 4, random part: width <= 3 clauses on 4 variables
    bad = unsat = 0
    for t in range(trials):
        f = random_cnf(4, rng.randint(1, 30), 3, rng)
        res = check(f, 4, 3)
        bad += res != "ok"
        unsat += brute_force_sat(f, 4) is None
    out["claim4_random_n4"] = dict(instances=trials, unsatisfiable=unsat, failures=bad)
    return out


def minimise(formula, n):
    """Drop clauses one at a time while the formula stays unsatisfiable.  The width-3
    closure can only shrink when clauses are removed, so the result is still a
    counterexample, and it is minimally unsatisfiable."""
    f = list(formula)
    i = 0
    while i < len(f):
        g = f[:i] + f[i + 1:]
        if brute_force_sat(g, n) is None:
            f = g
        else:
            i += 1
    return f


def part_b(rng, trials_per_n):
    """Random exact-3 CNFs.  Each unsatisfiable one is tested, and so is its
    minimally unsatisfiable core: removing clauses can only shrink Cl3, so a core
    is the most likely place for a counterexample to hide."""
    out = {}
    for n in (5, 6):
        pool = all_3clauses(n)
        found, found_core, unsat, smallest = 0, 0, 0, None
        t0 = time.perf_counter()
        for t in range(trials_per_n):
            m = rng.randint(n + 3, min(len(pool), 10 * n))
            f = rng.sample(pool, m)
            if brute_force_sat(f, n) is not None:
                continue
            unsat += 1
            found += not Closure(f, 3).has_empty
            core = minimise(f, n)
            if not Closure(core, 3).has_empty:
                found_core += 1
                if smallest is None or len(core) < len(smallest):
                    smallest = core
        out[f"n{n}"] = dict(random_formulas=trials_per_n, unsatisfiable=unsat,
                            counterexamples=found, counterexample_cores=found_core,
                            smallest_counterexample=smallest,
                            seconds=round(time.perf_counter() - t0, 1))
    return out


def part_c(name, f, n):
    out = dict(name=name, variables=n, clauses=len(f), formula=[list(c) for c in f])
    out["unsatisfiable_by_brute_force"] = brute_force_sat(f, n) is None
    cl3 = Closure(f, 3, stop_at_empty=False)
    out["closure3"] = cl3.stats()
    out["closure3_equals_F"] = cl3.S == {sum(1 << (2 * (abs(l) - 1) + (l < 0)) for l in c) for c in f}
    out["minimally_unsatisfiable"] = all(brute_force_sat(f[:i] + f[i + 1:], n) is not None
                                         for i in range(len(f)))
    # G for every order of the variables
    stuck = {}
    example = None
    for order in itertools.permutations(range(1, n + 1)):
        ob = A(f, n, 3, order)["obstruction"]
        key = "not stuck" if ob is None else f"stuck, |R| = {ob['R_width']}, R in Cl3 = {ob['R_in_closure']}"
        stuck[key] = stuck.get(key, 0) + 1
        if example is None and ob is not None:
            example = ob
    out["greedy_over_all_orders"] = stuck
    out["example_obstruction"] = example
    out["A4_answer"] = A(f, n, 4)["answer"]
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description="search for counterexamples to Lemma 5")
    ap.add_argument("--trials", type=int, default=5000, help="random formulas per part")
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    rng = random.Random(a.seed)
    result = dict(seed=a.seed)

    print("Part A: proved claims on random small inputs")
    result["A"] = part_a(rng, a.trials)
    for key, val in result["A"].items():
        print(f"  {key}: {val}")

    print("Part B: random search for counterexamples with n = 5, 6")
    result["B"] = part_b(rng, a.trials)
    for key, val in result["B"].items():
        print(f"  {key}: {val['unsatisfiable']} unsatisfiable formulas tried, "
              f"{val['counterexamples']} counterexamples, {val['counterexample_cores']} among "
              f"their minimal cores ({val['seconds']} s)")
        if val["smallest_counterexample"]:
            print("     smallest:", val["smallest_counterexample"])

    fk, nk, _ = tseitin(K4, odd_vertex=0)
    result["C"] = {}
    for name, f, n in (("Tseitin(K4)", fk, nk), ("F5", F5, 5)):
        print("Part C:", name)
        c = result["C"][name] = part_c(name, f, n)
        print(f"  {c['variables']} variables, {c['clauses']} clauses, "
              f"unsatisfiable: {c['unsatisfiable_by_brute_force']}, "
              f"minimally unsatisfiable: {c['minimally_unsatisfiable']}")
        print(f"  width-3 closure: {c['closure3']['clauses']} clauses, empty clause derived: "
              f"{c['closure3']['has_empty']}, closure = F itself: {c['closure3_equals_F']}")
        print(f"  resolvents formed: {c['closure3']['resolutions']}, "
              f"discarded as too wide: {c['closure3']['discarded_too_wide']}")
        print(f"  G over all {sum(c['greedy_over_all_orders'].values())} variable orders:",
              c["greedy_over_all_orders"])
        ob = c["example_obstruction"]
        print(f"  example: stuck at x{ob['stuck_at']}, rho = {ob['rho']}")
        print(f"           E0 = {ob['E0']}, E1 = {ob['E1']}, resolvent R = {ob['R']} "
              f"(width {ob['R_width']})")
        print("  A_4 on the same formula:", c["A4_answer"])

    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(result, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
