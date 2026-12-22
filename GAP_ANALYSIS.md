# Gap analysis — where my attempt breaks

> For every **[GAP n]** in PROOF_ATTEMPT.md: what is assumed, why it does not
> follow, and the evidence. Status on 2026-12-22: GAP 1 and GAP 2 are refuted;
> the repairs (larger width) are the next thing to test.

## GAP 1 — the width-4 resolvent

**The step.** From the proof of Lemma 5:

> (★₃) |*R*| ≤ |*C*| + |*D*| ≤ 2 + 2 = 4. […] To finish I need **(5a)**: if ρ
> falsifies no clause of Cl₃(F), then ρ falsifies no width-4 resolvent of two
> clauses of Cl₃(F).

**What it silently assumes.** That whatever makes a partial assignment
inconsistent is already visible in clauses of width ≤ 3. In other words, that
*local* consistency of width 3 implies *global* consistency for 3-CNF, as it
does for 2-CNF. For 2-CNF this really holds, and only because resolution never
widens a 2-clause, so Cl₂(F) is the **whole** resolution closure. For 3-CNF the
closure is truncated at width 3, and the clauses that get thrown away are
exactly the ones the proof needs at step (★₃).

**Why that does not follow.** The hoped-for argument treated "*R* follows from
*F*" as if it meant "*R*, or a narrower part of it, is derivable without ever
writing a clause wider than 3". These are different properties. When *F* is
unsatisfiable, *F* implies every clause, so the first property is trivially
true and says nothing about the second.

**Evidence.**
- [x] **counterexample, smallest possible:** *F*₅, on **5 variables** with 20
  clauses (`experiments/cnf_families.py`, constant `F5`). Nothing smaller
  exists: Claim 4 proves there is none with ≤ 4 variables, and the exhaustive
  search confirms it.
  - *Unsatisfiable, by hand.* Read the clauses as constraints: "x₁ = x₂ forces
    x₃ = x₄ = x₅ = x₁"; "x₃ = x₄ (or x₃ = x₅, or x₄ = x₅) forces x₁ = x₂ = that
    value"; "x₃, x₄, x₅ are not all equal". Two of x₃, x₄, x₅ must be equal, so
    x₁ = x₂ equals them, so all five are equal, which contradicts the last
    constraint.
  - *A₃ derives nothing.* Any two clauses of *F*₅ that share two variables
    either agree on both or clash on both. Clashing on both makes the resolvent
    a tautology. Two clauses that share one variable and clash on it give a
    resolvent of width 4. So Cl₃(F₅) = F₅, and A₃ answers **SAT**.
  - *(5a) fails concretely.* ρ = {x₁, x₂, x₃, x₄ ↦ 0} falsifies no clause of
    Cl₃(F₅). But it falsifies *R* = (x₁ ∨ x₂ ∨ x₃ ∨ x₄), the resolvent of
    *E*₀ = (x₃ ∨ x₄ ∨ x₅) and *E*₁ = (x₁ ∨ x₂ ∨ ¬x₅). This is exactly the case
    the proof could not handle, and G gets stuck at x₅.
- [x] **counterexample with a human proof and a known family behind it:**
  Tseitin(K₄), on 6 variables with 16 clauses. Each variable is an edge of K₄.
  Each vertex requires the parity of its three edges to equal its charge, with
  charge 1 at one vertex and 0 at the others.
  - *Unsatisfiable:* summing the four parity constraints mod 2 counts every
    edge twice, giving 0 = 1 (the handshake lemma).
  - *A₃ derives nothing:* two clauses of the same vertex differ in exactly two
    signs, so their resolvent is a tautology. Two clauses of different
    vertices share exactly one variable (the edge between the vertices), so
    their resolvent has width 4. Hence Cl₃ = F.
  - *(5a) fails:* G is stuck at x₆ with ρ = (0, 0, 1, 0, 0) on x₁…x₅.
    *E*₀ = (¬x₃ ∨ x₅ ∨ x₆) and *E*₁ = (x₂ ∨ x₄ ∨ ¬x₆), and ρ falsifies their
    resolvent (x₂ ∨ ¬x₃ ∨ x₄ ∨ x₅), which has width 4.
- [x] **exhaustive search over small cases:** `experiments/min_counterexample.py`
  turns "is there a counterexample on *n* variables?" into a single CNF (a
  Duplicator family for width 3; both directions are proved in the script's
  docstring) and solves it with the starter DPLL. *n* = 4 gives UNSAT, which
  agrees with Claim 4 and is a check on the encoding. *n* = 5 gives SAT. The
  decoded formula is re-checked independently: brute force says it is
  unsatisfiable, and the closure code finds no empty clause.
- [x] **the evidence random testing would have given:** 3025 random
  unsatisfiable 5-variable formulas and 2847 6-variable ones, **and** the
  minimally unsatisfiable core of each, are **all** refuted by A₃
  (`cex_lemma5.py`, part B). Tested this way, Lemma 5 would have looked
  "confirmed" on ~5900 instances. Counterexamples exist but are rare and
  structured. This is failure pattern 10 of the handout in its purest form:
  many small cases are not all cases.
- [ ] measurement: next step, does any fixed width *k* work? (Tseitin formulas on
  larger graphs; Ben-Sasson–Wigderson's *e*(G).)
- [ ] barrier argument: see the section below (to be written).

**Scripts that demonstrate it:** `experiments/cex_lemma5.py` (part C, both
counterexamples), `experiments/min_counterexample.py`, `experiments/check_closure.py`
(the fast closure agrees with a naive reference implementation, including on
*F*₅ and Tseitin(K₄)).

---

## GAP 2 — choosing the variable order

**The step.**

> **(5b)** there is an order *x*₁, …, *x*ₙ such that whenever G reaches *x*ᵢ,
> no two clauses *C* ∪ {*x*ᵢ}, *D* ∪ {¬*x*ᵢ} of Cl₃(F) with
> |var(*C*) ∪ var(*D*)| = 4 are both falsified except for *x*ᵢ.

**What it silently assumes.** That the width-4 obstruction is an accident of a
bad order rather than a property of the formula.

**Why that does not follow.** It is refuted by any counterexample to Lemma 5,
and for every order at once. If *F* is unsatisfiable and □ ∉ Cl₃(F), then G
cannot finish under **any** order, because a finished run outputs an
assignment satisfying *F*. And G only ever gets stuck through a resolvent that
is not in Cl₃(F) (the proof of Claim 3 shows any other case is impossible).
Choosing the order cannot help on such formulas.

**Evidence.**
- [x] G was run under all 720 orders on Tseitin(K₄) and all 120 orders on
  *F*₅. It got stuck every time, always on a width-4 resolvent that is not in
  Cl₃ (`cex_lemma5.py`, part C).

---

## The two questions every attempt must answer

**1. Does my argument also apply to a problem known to be in P?**

> *In progress.* The proof of Lemma 5 is, word for word, the proof that works
> for 2-SAT (Claim 3). It breaks at the single line where width 2 becomes width
> 3. Tseitin(K₄), one of the two counterexamples, encodes a system of linear
> equations over GF(2). XOR-SAT is in P by Gaussian elimination, so failing on
> it says nothing about NP-hardness. The measurement that makes this concrete
> (Gaussian elimination against DPLL on the same Tseitin formulas) is the next
> experiment.

**2. Which barrier does my approach run into?**

> *To be written* after the width experiments.

## Ideas I ruled out

| Idea | Why it is dead | Where the evidence is |
|---|---|---|
| Width 3 is enough (Lemma 5) | *F*₅ (5 variables) and Tseitin(K₄) (6 variables) are unsatisfiable with □ ∉ Cl₃ | `cex_lemma5.py` part C, `min_counterexample.py` |
| A clever variable order rescues G | on an unsatisfiable formula with □ ∉ Cl₃, every order fails; checked on all 720 / 120 orders | `cex_lemma5.py` part C |
| "Tested on thousands of small random cases, so it holds" | ~5900 random unsatisfiable formulas and their cores (n = 5, 6) found no counterexample, yet one exists at n = 5 | `cex_lemma5.py` part B vs `min_counterexample.py` |
