# The attempt

## 0. Setup

**Model of computation:** deterministic multitape Turing machine. (The code in
`experiments/` is Python, i.e. a RAM; RAM and TM simulate each other with
polynomial overhead, so polynomial bounds transfer in both directions.)

**Problem:** 3-SAT. Input: a CNF formula *F* in which every clause has at most
three literals. Question: is *F* satisfiable? 3-SAT is NP-complete
(Cook 1971, Levin 1973; Karp 1972).

**What I must show:** ∃ a deterministic TM *M* ∃ *c* ∈ ℕ ∀ *x* ∈ {0,1}\*:
*M* halts on *x* within *c·|x|^c + c* steps, and *M* accepts *x* ⟺ *x* encodes a
satisfiable 3-CNF formula. My *M* is the algorithm A₃ below. Claims 1 and 2
give the time bound and one direction of correctness; Lemma 5 is the other
direction, and it is where the attempt lives or dies.

**Notation.**

- A *literal* is a variable *x* or its negation ¬*x*. A *clause* is a finite set
  of literals that contains no complementary pair; its *width* |*C*| is its
  number of literals. □ is the empty clause, which no assignment satisfies.
  A formula is a finite set of clauses; *n* is the number of variables that
  occur in it.
- A *partial assignment* ρ maps some of the variables to {0, 1}. ρ *falsifies*
  a clause *C* if every literal of *C* is assigned and false under ρ. Every ρ,
  including the empty one, falsifies □.
- *Resolution.* From *C* ∪ {*x*} and *D* ∪ {¬*x*} derive *C* ∪ *D*, provided
  *C* ∪ *D* contains no complementary pair. *C* ∪ *D* is the *resolvent on x*.
- **Cl_k(F)**, the *width-k closure*: the smallest set of clauses that contains
  every clause of *F* of width ≤ *k*, and that contains every resolvent of
  width ≤ *k* of any two of its members.

## 1. Construction

**Algorithm A_k** (code: `experiments/width_resolution.py`).

1. *S* ← the clauses of *F* of width ≤ *k*; put all of them on a work queue.
2. While the queue is not empty: take a clause *C* from it; for every *D* ∈ *S*
   that clashes with *C* on a variable, form the resolvent *R*. If *R* has no
   complementary pair, |*R*| ≤ *k* and *R* ∉ *S*, add *R* to *S* and to the queue.
3. If □ ∈ *S*, answer **UNSAT**. Otherwise answer **SAT** and construct an
   assignment with procedure G.

**Procedure G** (greedy extension against *S*). Fix the order *x*₁, …, *x*ₙ.
Start with ρ = ∅. For *i* = 1, …, *n*: if ρ ∪ {*x*ᵢ ↦ 0} falsifies no clause of
*S*, extend ρ by it; otherwise, if ρ ∪ {*x*ᵢ ↦ 1} falsifies no clause of *S*,
extend ρ by that; otherwise **stop: G is stuck at *x*ᵢ**.

The candidate *M* is A₃ (with G for the search version). For *k* = 2 this is
the classical resolution algorithm for 2-SAT (Krom 1967); the whole attempt is
the question of whether the same idea survives one more literal per clause.

## 2. Claims

### Claim 1 (polynomial time for fixed k).
|Cl_k(F)| ≤ N_k(n) := Σ_{i=0..k} C(n, i)·2^i ≤ (2n+1)^k, and A_k runs in
O(k · N_k(n)²) elementary steps. For *k* = 3 that is O(n⁶).

*Proof.* A clause of width *i* ≤ *k* is fixed by choosing *i* of the *n*
variables and a sign for each, so there are at most C(n,i)·2^i of them; and
C(n,i)·2^i ≤ (2n)^i / i! ≤ C(k,i)·(2n)^i, whose sum over *i* ≤ *k* is at most
(2n+1)^k by the binomial theorem. Every clause enters the queue at most once.
When it is taken out it is compared with at most N_k(n) clauses of *S*, and each
comparison (find the clashing variable, form the resolvent, check width and
membership with hashing) costs O(*k*). G performs *n* steps, each checking
two extensions against at most N_k(n) clauses. Since every variable counted in
*n* occurs in the input, *n* ≤ |*x*|, so the bound is polynomial in the input
length. ∎

### Claim 2 (soundness).
If □ ∈ Cl_k(F), then *F* is unsatisfiable. Hence an UNSAT answer of A_k is
always correct.

*Proof.* Let α be a total assignment satisfying *C* ∪ {*x*} and *D* ∪ {¬*x*}.
If α(*x*) = 1, then ¬*x* is false, so α satisfies a literal of *D*; if
α(*x*) = 0, it satisfies a literal of *C*. Either way it satisfies *C* ∪ *D*. By
induction on the order in which clauses enter *S*, any α that satisfies *F*
satisfies every clause of Cl_k(F). No α satisfies □. ∎

### Claim 3 (k = 2: G never gets stuck).
If *F* is a 2-CNF and □ ∉ Cl₂(F), then G, run against *S* = Cl₂(F), never gets
stuck, and its output satisfies *F*. Hence A₂ decides 2-SAT and finds a
satisfying assignment in polynomial time.

*Proof.* Invariant (I): ρ falsifies no clause of *S*. It holds for ρ = ∅,
because ∅ falsifies only □ and □ ∉ *S*. Assume (I) before step *i*, and assume
both extensions fail: ρ ∪ {*x*ᵢ ↦ 0} falsifies some *E*₀ ∈ *S* and
ρ ∪ {*x*ᵢ ↦ 1} falsifies some *E*₁ ∈ *S*. By (I), ρ alone falsifies neither, so
*E*₀ contains a literal that only becomes false when *x*ᵢ ↦ 0, namely *x*ᵢ;
likewise *E*₁ contains ¬*x*ᵢ. Write *E*₀ = *C* ∪ {*x*ᵢ}, *E*₁ = *D* ∪ {¬*x*ᵢ}.
Every literal of *C* and of *D* is false under ρ. Then *C* ∪ *D* has no
complementary pair (ρ cannot make both *y* and ¬*y* false), so
*R* = *C* ∪ *D* is the resolvent of *E*₀ and *E*₁ on *x*ᵢ, and ρ falsifies *R*.

(★) |*R*| ≤ |*C*| + |*D*| ≤ 1 + 1 = 2.

So *R* ∈ Cl₂(F) = *S* by closure, and ρ falsifies it, contradicting (I). Hence
one of the two extensions preserves (I). After step *n*, ρ is total and
falsifies no clause of *S* ⊇ *F*, so it satisfies *F*. Together with Claim 2,
A₂ answers correctly on every 2-CNF. ∎

Step (★) is the **only** place where *k* = 2 was used.

### Claim 4 (small formulas).
If every clause of *F* has width ≤ 3 and *F* has at most 4 variables, then
□ ∉ Cl₃(F) implies that *F* is satisfiable. So A₃ is correct on every such *F*.

*Proof.* Repeat the proof of Claim 3 with *S* = Cl₃(F). At step *i*, ρ assigns
only *x*₁, …, *x*ᵢ₋₁, and every literal of *R* is assigned by ρ, so
|*R*| ≤ *i* − 1 ≤ *n* − 1 ≤ 3. Hence *R* ∈ Cl₃(F) and the same contradiction
follows. Every clause of *F* has width ≤ 3, so *F* ⊆ *S*. ∎

*Remark.* Claim 4 means that no experiment on formulas with at most four
variables can ever find a counterexample to Lemma 5. Testing it on small
inputs only says something once *n* ≥ 5.

### Lemma 5 (the crux).
If *F* is a 3-CNF and □ ∉ Cl₃(F), then *F* is satisfiable.
Equivalently: for every unsatisfiable 3-CNF *F*, □ ∈ Cl₃(F).

*Proof attempt.* Run G against *S* = Cl₃(F) and follow the proof of Claim 3.
The invariant, the two blocking clauses *E*₀ = *C* ∪ {*x*ᵢ} and
*E*₁ = *D* ∪ {¬*x*ᵢ}, and the resolvent *R* = *C* ∪ *D* that ρ falsifies all
carry over word for word. Step (★) becomes

(★₃) |*R*| ≤ |*C*| + |*D*| ≤ 2 + 2 = 4.

If |*R*| ≤ 3, then *R* ∈ Cl₃(F) and we have the contradiction. The case that
remains is |*R*| = 4: *C* and *D* have two literals each, on four different
variables, all of them already assigned by ρ. By Claim 4 this case needs
*n* ≥ 5.

> **[GAP 1]** When |*R*| = 4, *R* is not in Cl₃(F) by definition, so "ρ
> falsifies *R*" contradicts nothing. To finish I need
>
> **(5a)** if ρ falsifies no clause of Cl₃(F), then ρ falsifies no width-4
> resolvent of two clauses of Cl₃(F).
>
> The argument I hoped for: *R* is a consequence of *F*, and both of its halves
> come from clauses of width 3, so some three-literal part of *R* should already
> be derivable inside width 3 and be falsified by ρ. This argument is not valid
> as written. It confuses "*R* follows from *F*" with "*R* is derivable from *F*
> without ever writing a clause wider than 3". When *F* is unsatisfiable,
> every clause follows from *F*, so the first property says nothing.
> Carried into GAP_ANALYSIS.md.

> **[GAP 2]** A second way out: avoid the bad case by choosing the variable
> order. I would need
>
> **(5b)** there is an order *x*₁, …, *x*ₙ such that whenever G reaches *x*ᵢ,
> no two clauses *C* ∪ {*x*ᵢ}, *D* ∪ {¬*x*ᵢ} of Cl₃(F) with
> |var(*C*) ∪ var(*D*)| = 4 are both falsified except for *x*ᵢ.
>
> I have no argument that such an order exists. Carried into GAP_ANALYSIS.md.

If either (5a) or (5b) held, the proof would be complete: the invariant would
survive every step, G would output a total assignment falsifying no clause of
Cl₃(F) ⊇ *F*, and *F* would be satisfiable.

## 3. What would follow if every gap closed

If Lemma 5 held for **all** 3-CNF formulas, then A₃ with procedure G would decide
3-SAT, and output a satisfying assignment when one exists, in O(n⁶) time
(Claims 1 and 2). That would put 3-SAT in P, and by the Cook–Levin theorem and
Karp's reductions, P = NP.

This is a conditional. Lemma 5 is **not** proved: it depends on (5a) or (5b),
and I could prove neither. What happens to them is recorded in
`GAP_ANALYSIS.md`.
