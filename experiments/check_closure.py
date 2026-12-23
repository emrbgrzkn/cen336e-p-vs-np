"""Cross-check the width-k closure code against a slow, obviously-correct version
(sets of literals, re-resolve everything until nothing changes) on random small
formulas:
  1. Closure (used for A_k and procedure G) must give exactly the same set;
  2. refutable() (given-clause loop with subsumption, used for the width
     experiments) must give the same yes/no answer about the empty clause.

    python experiments/check_closure.py --trials 2000
"""
from __future__ import annotations

import argparse
import random

from width_resolution import Closure, decode, refutable


def slow_closure(formula, k):
    S = {frozenset(c) for c in formula if len(c) <= k}
    while True:
        new = set()
        for c in S:
            for d in S:
                for lit in c:
                    if -lit in d:
                        r = (c - {lit}) | (d - {-lit})
                        if len(r) <= k and not any(-x in r for x in r) and r not in S:
                            new.add(frozenset(r))
        if not new:
            return S
        S |= new


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=7)
    a = ap.parse_args(argv)
    rng = random.Random(a.seed)
    mismatches = answer_mismatches = refuted = 0
    for t in range(a.trials):
        n = rng.randint(2, 7)
        k = rng.randint(2, 4)
        f = []
        for _ in range(rng.randint(1, 4 * n)):
            vs = rng.sample(range(1, n + 1), rng.randint(1, min(3, n)))
            f.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
        fast = {frozenset(decode(c)) for c in Closure(f, k, stop_at_empty=False).S}
        slow = slow_closure(f, k)
        if fast != slow:
            mismatches += 1
            print("MISMATCH (closure)", k, f)
        answer, _ = refutable(f, k)
        refuted += answer
        if answer != (frozenset() in slow):
            answer_mismatches += 1
            print("MISMATCH (refutable)", k, f)
    print(f"{a.trials} random formulas ({refuted} refutable): {mismatches} closure mismatches, "
          f"{answer_mismatches} refutable() mismatches")
    return 1 if mismatches or answer_mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
