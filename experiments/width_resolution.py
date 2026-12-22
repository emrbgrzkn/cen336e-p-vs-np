"""Algorithm A_k: resolution in which every clause wider than k is thrown away.

This is the candidate polynomial-time 3-SAT algorithm of PROOF_ATTEMPT.md
(Section 1), together with the greedy procedure G that builds an assignment.

    python experiments/width_resolution.py --demo      # 2-SAT, a small 3-SAT case, Tseitin(K4)

Representation (same as dpll.py): variable = 1..n, literal = +v or -v,
clause = tuple of literals, formula = list of clauses.

Internally a clause is a bitmask: literal +v is bit 2(v-1), literal -v is
bit 2(v-1)+1.  Then "clause C is a subset of the literals that are false" is
one AND, and the complementary literal of bit b is bit b ^ 1.
Only the standard library is used.  Needs Python 3.10+ (int.bit_count).
"""
from __future__ import annotations

import argparse
import time
from collections import deque


# ---------------------------------------------------------------------------
# bitmask encoding
# ---------------------------------------------------------------------------
def lit_bit(lit: int) -> int:
    return 2 * (abs(lit) - 1) + (0 if lit > 0 else 1)


def bit_lit(b: int) -> int:
    v = b // 2 + 1
    return v if b % 2 == 0 else -v


def encode(clause) -> int:
    m = 0
    for lit in clause:
        m |= 1 << lit_bit(lit)
    return m


def decode(mask: int) -> tuple:
    out, b = [], 0
    while mask:
        if mask & 1:
            out.append(bit_lit(b))
        mask >>= 1
        b += 1
    return tuple(sorted(out, key=abs))


def bits(mask: int):
    """Indices of the set bits of mask."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def is_tautology(mask: int) -> bool:
    # a clause is a tautology if it contains bit 2j and bit 2j+1 for some j
    return (mask & (mask >> 1) & EVEN_BITS) != 0


EVEN_BITS = int("01" * 4096, 2)   # bits 0, 2, 4, ...  (enough for 4096 variables)


def show(mask: int) -> str:
    c = decode(mask)
    if not c:
        return "[]"
    return "(" + " v ".join(("x%d" % l) if l > 0 else ("~x%d" % -l) for l in c) + ")"


# ---------------------------------------------------------------------------
# the width-k closure  Cl_k(F)
# ---------------------------------------------------------------------------
class Closure:
    """Cl_k(F) computed with a work queue.  Each clause is resolved against every
    clause already in S when it leaves the queue, so every pair is tried."""

    def __init__(self, formula, k: int, stop_at_empty: bool = True, limit: int | None = None):
        t0 = time.perf_counter()
        self.k = k
        self.S: set[int] = set()
        self.occ: dict[int, list[int]] = {}        # literal bit -> clauses containing it
        self.resolutions = 0                         # resolvents formed (all widths)
        self.too_wide = 0                            # resolvents discarded because width > k
        self.has_empty = False
        self.limit_hit = False
        queue: deque[int] = deque()

        def add(c: int) -> None:
            self.S.add(c)
            for b in bits(c):
                self.occ.setdefault(b, []).append(c)
            queue.append(c)

        for clause in formula:
            c = encode(clause)
            if is_tautology(c) or c.bit_count() > k or c in self.S:
                continue
            add(c)
            if c == 0:
                self.has_empty = True
        while queue and not (self.has_empty and stop_at_empty):
            c = queue.popleft()
            for b in bits(c):
                for d in list(self.occ.get(b ^ 1, ())):
                    self.resolutions += 1
                    r = (c & ~(1 << b)) | (d & ~(1 << (b ^ 1)))
                    if is_tautology(r):
                        continue
                    if r.bit_count() > k:
                        self.too_wide += 1
                        continue
                    if r not in self.S:
                        add(r)
                        if r == 0:
                            self.has_empty = True
                            if stop_at_empty:
                                break
                if self.has_empty and stop_at_empty:
                    break
            if limit is not None and len(self.S) > limit:
                self.limit_hit = True
                break
        self.seconds = time.perf_counter() - t0

    def stats(self) -> dict:
        return dict(k=self.k, clauses=len(self.S), has_empty=self.has_empty,
                    resolutions=self.resolutions, discarded_too_wide=self.too_wide,
                    limit_hit=self.limit_hit, seconds=round(self.seconds, 4))


# ---------------------------------------------------------------------------
# procedure G: greedy extension against S
# ---------------------------------------------------------------------------
def greedy(closure: Closure, n: int, order=None):
    """Procedure G of PROOF_ATTEMPT.md.  Returns (assignment, None) on success, or
    (None, obstruction) if G gets stuck.  The obstruction records the partial
    assignment, the two blocking clauses E0 = C + x_i, E1 = D + ~x_i and their
    resolvent R = C + D, which rho falsifies (the situation of step (*) in the proof).
    """
    order = list(order or range(1, n + 1))
    false_bits = 0          # literal bits that are false under rho
    rho = {}
    for v in order:
        pos, neg = lit_bit(v), lit_bit(-v)
        blocked = {}
        for value, newly_false in ((0, pos), (1, neg)):
            fb = false_bits | (1 << newly_false)
            hit = next((e for e in closure.occ.get(newly_false, ()) if e & ~fb == 0), None)
            if hit is None:
                rho[v] = bool(value)
                false_bits = fb
                break
            blocked[value] = hit
        else:
            e0, e1 = blocked[0], blocked[1]
            r = (e0 & ~(1 << pos)) | (e1 & ~(1 << neg))
            return None, dict(stuck_at=v, rho=dict(rho), E0=decode(e0), E1=decode(e1),
                              R=decode(r), R_width=r.bit_count(), R_in_closure=r in closure.S)
    return rho, None


# ---------------------------------------------------------------------------
# A_k, and the smallest width that refutes a formula
# ---------------------------------------------------------------------------
def A(formula, n: int, k: int, order=None) -> dict:
    """Run A_k.  answer is 'UNSAT' if the empty clause is derived, else 'SAT'
    together with G's attempt to build an assignment."""
    cl = Closure(formula, k)
    out = dict(cl.stats())
    if cl.has_empty:
        out["answer"] = "UNSAT"
        return out
    out["answer"] = "SAT"
    model, obstruction = greedy(cl, n, order)
    out["model"] = model
    out["obstruction"] = obstruction
    return out


def refutation_width(formula, kmax: int, limit: int | None = None):
    """Smallest k <= kmax with the empty clause in Cl_k(F), or None.
    Starts at the widest input clause, because narrower closures drop input clauses."""
    w0 = max((len(c) for c in formula), default=0)
    runs = []
    for k in range(w0, kmax + 1):
        cl = Closure(formula, k, limit=limit)
        runs.append(cl.stats())
        if cl.has_empty:
            return k, runs
        if cl.limit_hit:
            break
    return None, runs


# ---------------------------------------------------------------------------
# brute force, for checking answers on small formulas
# ---------------------------------------------------------------------------
def brute_force_sat(formula, n: int):
    """Satisfying assignment by trying all 2^n assignments (n <= ~20), or None."""
    masks = [encode(c) for c in formula]
    for a in range(1 << n):
        true_bits = 0
        for v in range(n):
            true_bits |= 1 << (2 * v + (0 if (a >> v) & 1 else 1))
        if all(m & true_bits for m in masks):
            return {v + 1: bool((a >> v) & 1) for v in range(n)}
    return None


def satisfies(formula, assignment) -> bool:
    return all(any(assignment.get(abs(l), False) == (l > 0) for l in c) for c in formula)


# ---------------------------------------------------------------------------
def _demo():
    print("1) 2-CNFs: A_2 decides them and G builds a model (Claim 3)")
    for f2 in ([(1, 2), (-1, 2), (-2, 3), (-3, -1)],            # satisfiable
               [(1, 2), (-1, 2), (1, -2), (-2, 3), (-3, -1)]):  # unsatisfiable
        r = A(f2, 3, 2)
        print("   ", r["answer"], r.get("model"), "| brute force:", brute_force_sat(f2, 3))

    print("2) all 8 clauses on 3 variables (unsatisfiable): A_3 refutes it")
    f3 = [tuple(s * v for s, v in zip(signs, (1, 2, 3)))
          for signs in [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]]
    print("   ", A(f3, 3, 3)["answer"])

    print("3) Tseitin(K4), 6 variables, 16 clauses (unsatisfiable): what does A_3 say?")
    from cnf_families import tseitin, K4
    f, n, _ = tseitin(K4, odd_vertex=0)
    r = A(f, n, 3)
    print("    A_3 answer:", r["answer"], "| closure size", r["clauses"], "| brute force model:",
          brute_force_sat(f, n))
    print("    G stuck:", r["obstruction"])
    print("    A_4 answer:", A(f, n, 4)["answer"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--demo", action="store_true")
    ap.parse_args()
    _demo()
