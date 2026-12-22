"""Cross-check the fast width-k closure (bitmasks, work queue) against a slow,
obviously-correct version (sets of literals, re-resolve everything until nothing
changes) on random small formulas.  If the fast code missed a resolvent, the
two closures would differ.

    python experiments/check_closure.py --trials 2000
"""
from __future__ import annotations

import argparse
import random

from width_resolution import Closure, decode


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
    mismatches = 0
    for t in range(a.trials):
        n = rng.randint(2, 7)
        k = rng.randint(2, 4)
        f = []
        for _ in range(rng.randint(1, 4 * n)):
            vs = rng.sample(range(1, n + 1), rng.randint(1, min(3, n)))
            f.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
        fast = {frozenset(decode(c)) for c in Closure(f, k, stop_at_empty=False).S}
        if fast != slow_closure(f, k):
            mismatches += 1
            print("MISMATCH", k, f)
    print(f"{a.trials} random formulas, {mismatches} mismatches between fast and slow closure")
    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
