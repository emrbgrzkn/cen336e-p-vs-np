# Gap analysis — where my attempt breaks

> For every **[GAP n]** in PROOF_ATTEMPT.md: what is assumed, why it does not
> follow, and the evidence. Status on 2026-12-23: GAP 1, GAP 2 and GAP 3 are
> refuted. The repaired algorithm A\* is correct but needs width Ω(n), and
> hence time 2^Ω(n), on Tseitin formulas of expanders.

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
- [x] measurement: no fixed width works either. See GAP 3.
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

## GAP 3 — "every contradiction has a local reason" (Lemma 8 and (8a))

**The step.**

> **Lemma 8.** There is a constant *k*₀ such that w(F) ≤ *k*₀ for every
> unsatisfiable 3-CNF *F*. […] **(8a)** every unsatisfiable 3-CNF *F*
> contains an unsatisfiable subformula *F*′ ⊆ *F* whose primal graph has
> treewidth < *k*₀.

**What it silently assumes.** That unsatisfiability can always be certified by
reasoning that never keeps more than a constant number of variables in view
at once. Behind that is the intuition that clauses of three literals can only
produce *local* contradictions.

**Why it does not follow; in fact it is false.** Lemma 8 itself is false, not
just unproved. Two published theorems refute it:

1. **Ben-Sasson & Wigderson (2001).** If *G* is connected and its total charge
   is odd, every resolution refutation of Tseitin(*G*) contains a clause of
   width ≥ *e*(G). Here *e*(G) is the fewest edges leaving a vertex set *S* with
   |V|/3 ≤ |S| ≤ 2|V|/3.
2. **Bollobás (1988).** With probability → 1, a random 3-regular graph has
   edge-isoperimetric number at least a constant *c* > 0 (his bound gives
   *c* ≈ 0.18). Every set of *u* ≤ |V|/2 vertices sends out ≥ *c·u* edges, so
   *e*(G) ≥ *c*·|V|/3.

For a 3-regular *G*, Tseitin(*G*) is a 3-CNF with *n* = 3|V|/2 variables and
4|V| clauses. On this infinite family w(F) ≥ (2c/9)·n, which grows linearly,
so no constant *k*₀ exists. (8a) fails on the same family: if *F*′ ⊆ *F* is
unsatisfiable, then w(F′) ≥ w(F) ≥ e(G), because a refutation of *F*′ is a
refutation of *F*. And w(F′) ≤ max(3, tw(F′)) by Claim 7. So every
unsatisfiable part of *F* has treewidth ≥ *e*(G) once *e*(G) > 3.

**What this does to A\*.** On these formulas A\* is still correct (Claim 6),
but it must climb to width w(F) = Ω(n). Ben-Sasson and Wigderson's size–width
relation, S ≥ exp(Ω((w(F) − 3)²/n)) for *any* resolution refutation, then
forces exp(Ω(n)) clauses. A\* derives at least as many clauses as the
refutation it finds, so its running time is 2^Ω(n). The algorithm is not
merely slow on badly chosen orders; it is exponential on an explicit family.

**Evidence.**
- [x] **measurement against both theorems:** for Tseitin formulas of the 6 named
  3-regular graphs and 35 random ones (|V| ≤ 16), the measured width of A_k
  always satisfies **e(G) ≤ w ≤ max(3, iw)**, where iw is the induced width of
  a min-fill order. Davis–Putnam along that order refutes every formula
  without exceeding iw. No graph violated either inequality; a violation
  would have meant a bug in my code or a misreading of a theorem.
- [x] **growth along the cages** K₄, K₃,₃, Petersen, Heawood (girth 3, 4, 5, 6):

  | graph | *n* | *e*(G) | measured w | iw | clauses kept by A\* at width w | seconds |
  |---|---|---|---|---|---|---|
  | K₄ | 6 | 4 | 4 | 4 | 291 | 0.003 |
  | K₃,₃ | 9 | 4 | 5 | 5 | 2 937 | 0.04 |
  | Petersen | 15 | 5 | 6 | 7 | 54 573 | 2.8 |
  | Heawood | 21 | 6 | 7 | 8 | 656 004 | 154 |

  Below the needed width the work stays small (e.g. 4 032 clauses for Heawood
  at k = 6, a polynomial-size closure as Claim 1 promises). The jump comes from
  having to raise *k*.
- [x] **what the measurements do *not* show:** random 3-regular graphs with
  |V| ≤ 24 still have *e*(G) between 1 and 6, and measured w ≤ 6. At these
  sizes they are not yet visibly good expanders. The claim "w grows linearly"
  rests on the two theorems, not on my numbers. The numbers only check the
  theorems and my code against each other (handout §8, growth-rate honesty).
- [ ] counterexample: there is no single counterexample to "w(F) ≤ k₀" valid
  for all *k*₀ (every finite formula has some finite width). The refutation is
  the infinite family above.

**Scripts that demonstrate it:** `experiments/width_growth.py` →
`results/width_growth.json`. `width_resolution.refutable` is checked against the
naive closure by `experiments/check_closure.py`.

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
| A fixed larger width (A₄, A₅, …) | Heawood needs 7; for any *k* a Tseitin formula of an expander needs more (Ben-Sasson–Wigderson + Bollobás) | GAP 3, `width_growth.py` |
| Adaptive width A\* | correct, but needs width Ω(n), so time 2^Ω(n), on Tseitin formulas of expanders | GAP 3 |
| "Contradictions have a bounded-treewidth core" (8a) | every unsatisfiable part of those formulas has treewidth ≥ *e*(G) (Claim 7 + BSW) | GAP 3 |
