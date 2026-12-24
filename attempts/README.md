# Abandoned ideas

One short entry per idea I tried and dropped, newest last. This folder is the
record of the search.

## 2026-12-22 — width 3 is enough
**What I hoped:** the greedy argument that proves 2-SAT ∈ P (Claim 3) goes through
for 3-SAT if the resolution closure is cut at width 3 (Lemma 5).
**What killed it:** the blocking resolvent at step (★₃) can have width 4. Two
unsatisfiable formulas have nothing at all in their width-3 closure beyond
themselves: *F*₅ (5 variables, the smallest possible) and Tseitin(K₄)
(6 variables).
**Evidence:** `experiments/cex_lemma5.py` part C, `experiments/min_counterexample.py`.

## 2026-12-22 — pick a better variable order for G
**What I hoped:** the width-4 obstruction is caused by an unlucky order.
**What killed it:** on an unsatisfiable formula with □ ∉ Cl₃, a finished run of
G would be a satisfying assignment, so every order must fail. Checked on all
720 orders for Tseitin(K₄) and all 120 for *F*₅.
**Evidence:** `experiments/cex_lemma5.py` part C.

## 2026-12-23 — a larger fixed width (A₄, A₅, …)
**What I hoped:** both counterexamples fall to A₄, so maybe some constant width
is enough for every 3-CNF.
**What killed it:** Tseitin formulas need more and more width: K₄ 4, K₃,₃ 5,
Petersen 6, Heawood 7. Ben-Sasson–Wigderson's theorem (w ≥ e(G)) together
with Bollobás' expansion of random 3-regular graphs makes the needed width
grow linearly in *n*.
**Evidence:** GAP 3, `experiments/width_growth.py`.

## 2026-12-23 — adaptive width A\* (k = 3, 4, … until something works)
**What I hoped:** correctness by construction, and the needed width would stay
small in practice.
**What killed it:** it is correct (Claim 6), but its time is governed by the
resolution width, which is Ω(n) on Tseitin formulas of expanders; by the
size–width relation that means 2^Ω(n) clauses. Heawood already takes
656 004 clauses and 154 s for 21 variables.
**Evidence:** GAP 3, `results/width_growth.json`.

## 2026-12-23 — "every contradiction has a bounded-treewidth core" (8a)
**What I hoped:** Davis–Putnam along a good order (Claim 7) refutes with width
≤ treewidth, so bounded-treewidth cores would give Lemma 8.
**What killed it:** in Tseitin(G), every unsatisfiable subformula has
treewidth ≥ e(G) (Claim 7 + Ben-Sasson–Wigderson).
**Evidence:** GAP 3.

## 2026-12-24 — black-box search with a polynomial budget
**What I hoped:** a local search that evaluates n³ assignments and then gives up
would be right "almost always".
**What killed it:** an adversary that answers "does not satisfy" to every query
keeps both answers possible until all 2^n assignments have been asked. The n³
search is fooled for every n ≥ 6, on a concrete formula the adversary prints.
This is the adversary behind the Baker–Gill–Solovay oracle, which is why a
P = NP algorithm has to read the clauses (A_k does).
**Evidence:** `experiments/blackbox_oracle.py`, GAP_ANALYSIS question 2.

## 2026-12-24 — add Gaussian elimination as an extra rule (considered, not built)
**What I hoped:** Tseitin formulas are the family that kills A\*, and they are
linear systems, so detect parity constraints and eliminate them (as
`gauss_vs_dpll.py` already does).
**Why I stopped:** it removes this family and moves the wall rather than
removing it. The pigeonhole formulas are exponentially hard for resolution
(Haken 1985) and are not parity systems. Every proof system with a known lower
bound has some hard family, and for the strongest systems no lower bound is
known at all (Cook–Reckhow 1979; see GAP_ANALYSIS question 2). Building it
would only have shown the next family.
**Evidence:** reasoning only, no experiment.
