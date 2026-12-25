# P vs NP — CEN336E Project 3

**Name:** Emir Buğra Özkan
**Student ID:** 820210319
**Side I am attempting:**  ☒ P = NP   ☐ P ≠ NP
**Attack route (handout §7):** Route 4, build a fast solver. My solver is
*bounded-width resolution*, the method that makes 2-SAT polynomial, pushed to 3-SAT.

## The statement I am trying to prove

> **P = NP**, in the form: there exist a deterministic multitape Turing machine
> *M* and a constant *c* ∈ ℕ such that for **every** input *x* ∈ {0,1}\*, *M* halts
> on *x* within *c·|x|^c + c* steps, and *M* accepts *x* **if and only if** *x*
> encodes a satisfiable 3-CNF formula.
>
> Quantifier order: ∃*M* ∃*c* ∀*x*. Because 3-SAT is NP-complete (Cook 1971,
> Levin 1973; Karp 1972), this statement implies NP ⊆ P, i.e. P = NP.

**Model of computation.** Deterministic multitape Turing machine. My code is
Python, which models a random-access machine; a RAM with logarithmic-size words
and a multitape TM simulate each other with polynomial overhead, so a
polynomial bound proved for one holds for the other.

**My candidate for *M*.** Algorithm A₃: take the clauses of *F*, add every
resolvent that has **at most 3 literals**, repeat until nothing new appears,
and answer UNSAT exactly when the empty clause □ has been derived. For a fixed
width bound this closure has polynomially many clauses, so A₃ runs in
polynomial time. What has to be proved is that it is **correct**.

**The lemma that carries the whole attempt (Lemma 5 in `PROOF_ATTEMPT.md`):**
for every 3-CNF formula *F*, if *F* is unsatisfiable then □ ∈ Cl₃(*F*), where
Cl₃(*F*) is the width-3 resolution closure.

**What would refute it.** A single unsatisfiable 3-CNF formula *F* with
□ ∉ Cl₃(*F*). On that formula A₃ answers SAT, which is wrong. (A refutation of
the attempt is not a refutation of P = NP itself; that would be a proof of
P ≠ NP.)

## Why I chose this side

Like most people who work on this, I expect P ≠ NP. I still chose P = NP,
because that side is *existential*: I have to exhibit one algorithm, and an
algorithm can be run, measured and broken on concrete inputs, whereas a lower
bound against *all* algorithms cannot be tested by any experiment. My starting
point is 2-SAT. 2-SAT is in P for a very specific reason: resolving two clauses
of width ≤ 2 never produces a clause wider than 2, so the full resolution
closure stays polynomially small. I want to find out precisely where this
argument stops working when clauses have three literals, and whether any repair
of it can keep the running time polynomial.

## Where things stand

| | |
|---|---|
| Current status | Lemma 5 refuted (GAP 1, GAP 2); the repair with growing width (Lemma 8) refuted (GAP 3); both questions and the barrier section answered. Next: the AI proof exercise, then the report |
| Main gap | Bounded-width resolution cannot decide 3-SAT. The smallest counterexample has 5 variables (*F*₅). Tseitin formulas of expanders need width Ω(n) (Ben-Sasson–Wigderson), so the adaptive repair takes 2^Ω(n) time. |
| Last updated | 2026-12-24 |

## How to reproduce my results

Starter solver from the handout:

```
python experiments/dpll.py --demo
python experiments/dpll.py --sweep --n 30 --out results/sweep_30.json
```

My experiments (Python 3.10+, standard library only):

```
python experiments/width_resolution.py --demo                     # A_k on 2-SAT, 3-SAT and Tseitin(K4)
python experiments/check_closure.py --trials 1500                 # both closure versions = slow reference
python experiments/cex_lemma5.py --out results/cex_lemma5.json    # claims 3-4 checked; both counterexamples
python experiments/min_counterexample.py --n 4 5 --out results/min_counterexample.json   # smallest n = 5
python experiments/width_growth.py --out results/width_growth.json # e(G) <= w <= iw; ~3 min (Heawood)
python experiments/gauss_vs_dpll.py --out results/gauss_vs_dpll.json   # same CNFs: Gauss O(n) vs DPLL 2^(n/3); ~8 min
python experiments/dpll.py --scale --ratio 4.26 --ns 10 20 30 40 50 60 70 80 90 100 110 120 --instances 30 --out results/scale.json
python experiments/growth_fit.py --out results/growth_fit.json    # exp vs poly fits + hold-out test
python experiments/blackbox_oracle.py --out results/blackbox_oracle.json   # adversary: 2^n queries
```

Figures in the report (need matplotlib; they only read the JSON files written above):

```
python experiments/plot_figures.py   # figures/fig1_width.png = Figure 1, figures/fig2_growth.png = Figure 2
```

Figure 1 is drawn from `results/width_growth.json`; Figure 2 from
`results/gauss_vs_dpll.json` and `results/scale.json`.

## Files

| File | What is in it |
|---|---|
| `PROOF_ATTEMPT.md` | the attempt: numbered claims and lemmas |
| `GAP_ANALYSIS.md` | where it breaks and why — the file that matters most |
| `AI_LOG.md` | what I asked an AI, what it answered, what was wrong with it |
| `experiments/` | code, data and plots |
| `attempts/` | ideas I abandoned, with one line each on why |
