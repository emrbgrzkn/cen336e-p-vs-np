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
