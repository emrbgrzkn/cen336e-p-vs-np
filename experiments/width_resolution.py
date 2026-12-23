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
import heapq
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
# faster decision version: is the empty clause in Cl_k(F)?
# ---------------------------------------------------------------------------
def refutable(formula, k: int, limit: int | None = None, seconds: float | None = None):
    """Decide whether the empty clause is in Cl_k(F).  Same answer as
    Closure(formula, k).has_empty, but much faster on larger inputs because
      1. each pair of clauses is resolved once (given-clause loop: a clause is
         resolved only against clauses that were processed before it);
      2. the narrowest clause is processed first;
      3. a clause that contains an already kept clause is dropped (forward
         subsumption).
    Why 3 does not change the answer: if s is a subset of c, then every
    resolvent of c either contains s, or contains the resolvent of s on the same
    variable, which is no wider.  By induction every clause of Cl_k(F) contains
    some processed clause, so if the empty clause is in Cl_k(F) it is processed.
    check_closure.py compares the two versions on random formulas.

    Returns (True / False / None, stats); None = clause limit or time limit hit.
    """
    t0 = time.perf_counter()
    kept: set[int] = set()
    processed: dict[int, list[int]] = {}       # literal bit -> processed clauses containing it
    heap: list[tuple[int, int, int]] = []
    counter = 0
    resolutions = 0
    n_processed = 0

    def subsumed(c: int, proper: bool) -> bool:
        sub = c if not proper else (c - 1) & c
        while True:
            if sub in kept and (sub != c or not proper):
                return True
            if sub == 0:
                return False
            sub = (sub - 1) & c

    def stats(answer):
        return dict(k=k, answer=answer, kept=len(kept), processed=n_processed,
                    resolutions=resolutions, seconds=round(time.perf_counter() - t0, 3))

    for clause in formula:
        c = encode(clause)
        if is_tautology(c) or c.bit_count() > k or subsumed(c, proper=False):
            continue
        if c == 0:
            return True, stats(True)
        kept.add(c)
        heapq.heappush(heap, (c.bit_count(), counter, c))
        counter += 1
    while heap:
        _, _, c = heapq.heappop(heap)
        if subsumed(c, proper=True):
            continue
        for b in bits(c):
            for d in processed.get(b ^ 1, ()):
                resolutions += 1
                r = (c & ~(1 << b)) | (d & ~(1 << (b ^ 1)))
                if r.bit_count() > k or is_tautology(r) or subsumed(r, proper=False):
                    continue
                if r == 0:
                    return True, stats(True)
                kept.add(r)
                heapq.heappush(heap, (r.bit_count(), counter, r))
                counter += 1
        for b in bits(c):
            processed.setdefault(b, []).append(c)
        n_processed += 1
        if (limit is not None and len(kept) > limit) or \
           (seconds is not None and time.perf_counter() - t0 > seconds):
            return None, stats(None)
    return False, stats(False)


# ---------------------------------------------------------------------------
# an upper bound on the width: Davis-Putnam elimination (Claim 7)
# ---------------------------------------------------------------------------
def primal_graph(formula) -> dict[int, set[int]]:
    """Variables are vertices; two variables are adjacent if they occur together
    in some clause."""
    adj: dict[int, set[int]] = {}
    for c in formula:
        vs = {abs(l) for l in c}
        for v in vs:
            adj.setdefault(v, set()).update(vs - {v})
    return adj


def min_fill_order(adj: dict[int, set[int]]):
    """Elimination order chosen greedily: next eliminate the variable whose
    neighbours need the fewest new edges to become a clique (ties: fewest
    neighbours).  Returns (order, induced width), where the induced width is the
    largest number of neighbours a variable has when it is eliminated.  The
    induced width of any order is an upper bound on the treewidth."""
    g = {v: set(ns) for v, ns in adj.items()}
    order, width = [], 0
    while g:
        def fill(v):
            ns = list(g[v])
            return sum(1 for i in range(len(ns)) for j in range(i + 1, len(ns)) if ns[j] not in g[ns[i]])
        v = min(g, key=lambda u: (fill(u), len(g[u]), u))
        ns = g.pop(v)
        width = max(width, len(ns))
        for a in ns:
            g[a].discard(v)
            g[a].update(ns - {a})
        order.append(v)
    return order, width


def dp_eliminate(formula, order):
    """Davis-Putnam: eliminate the variables in the given order, replacing all
    clauses on x by all their non-tautological resolvents on x.  Returns
    (empty clause derived?, widest clause ever present).  Every step is a
    resolution step, so this is a resolution refutation when the formula is
    unsatisfiable, of width <= max(initial width, induced width of the order)."""
    clauses = {encode(c) for c in formula if not is_tautology(encode(c))}
    widest = max((c.bit_count() for c in clauses), default=0)
    for v in order:
        pb, nb = 1 << lit_bit(v), 1 << lit_bit(-v)
        pos = [c for c in clauses if c & pb]
        neg = [c for c in clauses if c & nb]
        clauses -= set(pos) | set(neg)
        for c in pos:
            for d in neg:
                r = (c & ~pb) | (d & ~nb)
                if not is_tautology(r):
                    if r == 0:
                        return True, widest
                    clauses.add(r)
                    widest = max(widest, r.bit_count())
    return 0 in clauses, widest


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
