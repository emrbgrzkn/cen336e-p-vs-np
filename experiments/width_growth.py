"""Repairing Lemma 5 with a larger width: how wide must A_k be on Tseitin formulas?

    python experiments/width_growth.py --out results/width_growth.json

For each graph G we measure
  w(G)  = the smallest k for which A_k refutes Tseitin(G)  (by running k = 3, 4, ...)
  e(G)  = the expansion of Ben-Sasson & Wigderson (2001), computed exactly;
  iw(G) = the induced width of a min-fill elimination order of the formula's
          primal graph (an upper bound on its treewidth), and the widest clause
          that Davis-Putnam elimination in that order actually produces.
Two theorems sandwich the measurement:  e(G) <= w(G)  (Ben-Sasson & Wigderson)
and  w(G) <= max(3, iw(G))  (Claim 7 in PROOF_ATTEMPT.md).  A graph violating
either inequality would mean a bug in our code or in our reading of a theorem.
We also record the work A_k did at every k (clauses kept, clauses processed,
seconds): below w(G) this is the cost of computing the whole closure (no empty
clause appears), at w(G) it is the cost of finding the refutation.

Graphs: the named 3-regular graphs (K4, prism, K3,3, cube, Petersen, Heawood)
and random 3-regular graphs.  For larger random graphs only e(G) is computed;
measuring w(G) there is too slow in Python.

Standard library only.  The Heawood graph takes ~2-3 minutes at k = 7.
"""
from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from cnf_families import NAMED, edge_expansion, random_3_regular, tseitin
from width_resolution import dp_eliminate, min_fill_order, primal_graph, refutable


def measure(edges, kmax, seconds_per_k):
    f, n, _ = tseitin(edges)
    e = edge_expansion(edges)
    runs, w = [], None
    for k in range(3, kmax + 1):
        answer, st = refutable(f, k, seconds=seconds_per_k)
        runs.append(st)
        if answer is True:
            w = k
            break
        if answer is None:              # time limit: we only know w > k - 1
            break
    lower = w if w is not None else runs[-1]["k"] + (0 if runs[-1]["answer"] is None else 1)
    order, iw = min_fill_order(primal_graph(f))
    dp_refutes, dp_widest = dp_eliminate(f, order)
    upper = max(3, iw)
    return dict(vertices=len({v for ed in edges for v in ed}), variables=n, clauses=len(f),
                e=e, w=w, w_at_least=lower, induced_width=iw,
                dp_refutes=dp_refutes, dp_widest_clause=dp_widest,
                consistent_with_BSW=(w is None or w >= e),
                consistent_with_claim7=(dp_refutes and dp_widest <= upper and (w is None or w <= upper)),
                runs=runs)


def main(argv=None):
    ap = argparse.ArgumentParser(description="refutation width of A_k on Tseitin formulas")
    ap.add_argument("--kmax", type=int, default=8)
    ap.add_argument("--seconds-per-k", type=float, default=400)
    ap.add_argument("--random-v", type=int, nargs="+", default=[4, 6, 8, 10, 12, 14, 16])
    ap.add_argument("--expansion-only-v", type=int, nargs="+", default=[18, 20, 22, 24])
    ap.add_argument("--seeds", type=int, default=5)
    ap.add_argument("--skip-heawood", action="store_true", help="skip the slowest graph")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.perf_counter()
    out = dict(named={}, random=[], expansion_only=[])

    print(f"{'graph':>14} {'V':>3} {'n':>3} {'e(G)':>5} {'w(G)':>5} {'iw':>3}   kept clauses / seconds at each k")
    for name, edges in NAMED.items():
        if name == "Heawood" and a.skip_heawood:
            continue
        r = measure(edges, a.kmax, a.seconds_per_k)
        out["named"][name] = r
        cost = "  ".join(f"k={x['k']}:{x['kept']}/{x['seconds']}s" for x in r["runs"])
        print(f"{name:>14} {r['vertices']:>3} {r['variables']:>3} {r['e']:>5} "
              f"{str(r['w']) if r['w'] else '>' + str(r['w_at_least'] - 1):>5} {r['induced_width']:>3}   {cost}",
              flush=True)

    for V in a.random_v:
        for seed in range(a.seeds):
            r = measure(random_3_regular(V, seed), a.kmax, a.seconds_per_k)
            r.update(V=V, seed=seed)
            out["random"].append(r)
            cost = "  ".join(f"k={x['k']}:{x['kept']}/{x['seconds']}s" for x in r["runs"])
            print(f"{'random s' + str(seed):>14} {V:>3} {r['variables']:>3} {r['e']:>5} "
                  f"{str(r['w']) if r['w'] else '>' + str(r['w_at_least'] - 1):>5} {r['induced_width']:>3}   {cost}",
                  flush=True)

    for V in a.expansion_only_v:
        for seed in range(min(a.seeds, 3)):
            e = edge_expansion(random_3_regular(V, seed))
            out["expansion_only"].append(dict(V=V, seed=seed, e=e))
            print(f"{'random s' + str(seed):>14} {V:>3} {3 * V // 2:>3} {e:>5}     -   -   (e(G) only)", flush=True)

    allr = list(out["named"].values()) + out["random"]
    bad = [r for r in allr if not r["consistent_with_BSW"]]
    bad7 = [r for r in allr if not r["consistent_with_claim7"]]
    print(f"graphs with w(G) < e(G): {len(bad)};  graphs violating w(G) <= max(3, iw(G)) or where "
          f"DP failed: {len(bad7)}   ({time.perf_counter() - t0:.0f} s)")
    out["violations_of_BSW"] = len(bad)
    out["violations_of_claim7"] = len(bad7)
    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(out, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
