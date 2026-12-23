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
