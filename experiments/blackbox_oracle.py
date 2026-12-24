"""Why a P = NP algorithm must look inside the formula (the relativization barrier).

    python experiments/blackbox_oracle.py --out results/blackbox_oracle.json

Suppose an algorithm may learn about the formula only by asking "does assignment
x satisfy it?" (a black box, an oracle).  An adversary that answers "no" to every
question keeps two kinds of instance consistent with everything said so far:
  * "the only satisfying assignment is y", for every y not yet asked about;
  * "the formula is unsatisfiable".
So until all 2^n assignments have been asked about, the algorithm cannot know
the answer: if it says UNSAT, the adversary reveals an instance whose unique
solution was never asked; if it says SAT, the adversary reveals the unsatisfiable
one.  Every correct black-box algorithm needs 2^n questions in the worst case.

This adversary is the heart of the Baker-Gill-Solovay (1975) oracle B with
P^B != NP^B: B is built by playing it against every polynomial-time oracle
machine in turn.  That is why no relativizing argument can prove P = NP.

The script plays the adversary against three black-box strategies and then hands
the instances it revealed, as ordinary clauses, to the white-box algorithm A_3,
which reads the clauses and answers at once.  The point is not that A_3 is
clever (these instances are trivial), but that "looking inside" is exactly what
the barrier demands of a P = NP proof, and what A_k does.
Standard library only.
"""
from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path

from width_resolution import A


class Adversary:
    """Answers "does not satisfy" to every query and remembers what it was asked."""

    def __init__(self, n):
        self.n = n
        self.asked = set()

    def query(self, x: int) -> bool:
        self.asked.add(x)
        return False

    def unasked(self):
        return next((y for y in range(1 << self.n) if y not in self.asked), None)

    def reveal(self, answer):
        """An instance consistent with every answer given, on which `answer` is wrong
        (or None if the algorithm asked about everything)."""
        y = self.unasked()
        if answer == "UNSAT" and y is not None:
            # unique satisfying assignment y: unit clauses x_i or ~x_i
            return [((i + 1) if (y >> i) & 1 else -(i + 1),) for i in range(self.n)], "SAT"
        if answer == "SAT":
            return [(1,), (-1,)], "UNSAT"
        return None, answer


# black-box strategies: each gets n and an oracle, and returns "SAT" or "UNSAT"
def brute_force(n, oracle):
    for x in range(1 << n):
        if oracle.query(x):
            return "SAT"
    return "UNSAT"


def random_order(n, oracle, seed=0):
    xs = list(range(1 << n))
    random.Random(seed).shuffle(xs)
    for x in xs:
        if oracle.query(x):
            return "SAT"
    return "UNSAT"


def polynomial_budget(n, oracle, seed=0):
    """Local search with a budget of n^3 queries, then gives up and says UNSAT,
    the kind of shortcut a "fast" black-box algorithm would have to take."""
    rng = random.Random(seed)
    x = rng.randrange(1 << n)
    for _ in range(n ** 3):
        if oracle.query(x):
            return "SAT"
        x ^= 1 << rng.randrange(n)
    return "UNSAT"


STRATEGIES = {"brute force": brute_force, "random order": random_order,
              "local search, n^3 queries": polynomial_budget}


def main(argv=None):
    ap = argparse.ArgumentParser(description="black-box adversary vs white-box A_3")
    ap.add_argument("--n", type=int, nargs="+", default=[4, 6, 8, 10, 12, 14, 16])
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    rows = []
    print(f"{'n':>3} {'strategy':>27} {'queries':>8} {'2^n':>7}  answer  correct?  "
          f"A_3 on the revealed instance")
    for n in a.n:
        for name, strategy in STRATEGIES.items():
            adv = Adversary(n)
            answer = strategy(n, adv)
            instance, truth = adv.reveal(answer)
            row = dict(n=n, strategy=name, queries=len(adv.asked), all_assignments=1 << n,
                       answer=answer, fooled=instance is not None)
            if instance is not None:
                t0 = time.perf_counter()
                r = A(instance, n, 3)
                row.update(revealed_instance=instance, true_answer=truth,
                           A3_answer=r["answer"], A3_seconds=round(time.perf_counter() - t0, 6))
            rows.append(row)
            a3 = (f"{row['A3_answer']} (truth {truth}) in {row['A3_seconds'] * 1e3:.2f} ms"
                  if instance is not None else "-")
            print(f"{n:>3} {name:>27} {row['queries']:>8} {1 << n:>7}  {answer:6}  "
                  f"{'fooled' if row['fooled'] else 'yes':8}  {a3}")
    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(rows, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
