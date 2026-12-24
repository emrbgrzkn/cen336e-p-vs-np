"""Exponential or polynomial?  Fit both and see what the data can and cannot say.

    python experiments/growth_fit.py --out results/growth_fit.json

Reads the measurements of gauss_vs_dpll.py and of the starter's scale run
(python experiments/dpll.py --scale --ratio 4.26 --out results/scale.json) and,
for each data series, fits by least squares
    exponential   ln y = a + b*n        (y = e^a * e^(b n))
    polynomial    ln y = a + b*ln n     (y = e^a * n^b)
It reports R^2 of each fit (computed on ln y) and a hold-out test: fit on the
smaller half of the sizes, predict the larger half, and report the typical
factor by which each prediction is off.

What this can NOT do (handout section 8):
  * a good fit over a short range of n proves nothing about n -> infinity; a
    polynomial of high degree and an exponential can track each other for a while;
  * these are measurements of ONE algorithm (the starter DPLL), not of the
    problem; a slow algorithm says nothing about whether a fast one exists;
  * random 3-SAT at ratio 4.26 is an average-case distribution, not the worst case;
  * for Tseitin formulas the exponential is a theorem (tree-like resolution size
    >= 2^(width - 3), Ben-Sasson & Wigderson 2001); the fit only checks that the
    measurements are consistent with it.
Standard library only.
"""
from __future__ import annotations

import argparse
import json
import math
import statistics
from pathlib import Path


def linfit(xs, ys):
    """Least-squares line y = a + b x; returns (a, b, R^2)."""
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    b = sxy / sxx
    a = my - b * mx
    ss_res = sum((y - (a + b * x)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    return a, b, (1 - ss_res / ss_tot) if ss_tot > 0 else 1.0


def fit_both(ns, ys):
    ly = [math.log(y) for y in ys]
    ea, eb, er2 = linfit(ns, ly)
    pa, pb, pr2 = linfit([math.log(n) for n in ns], ly)
    # hold-out: fit on the smaller half, predict the rest
    h = max(2, len(ns) // 2)
    ea2, eb2, _ = linfit(ns[:h], ly[:h])
    pa2, pb2, _ = linfit([math.log(n) for n in ns[:h]], ly[:h])
    exp_err = [abs((ea2 + eb2 * n) - l) for n, l in zip(ns[h:], ly[h:])]
    poly_err = [abs((pa2 + pb2 * math.log(n)) - l) for n, l in zip(ns[h:], ly[h:])]
    return dict(
        n=list(ns), y=list(ys),
        exponential=dict(formula=f"y = {math.exp(ea):.3g} * {math.exp(eb):.4f}^n",
                         base_per_variable=round(math.exp(eb), 4),
                         doubling_every_n=round(math.log(2) / eb, 2) if eb > 0 else None,
                         r2_log=round(er2, 4)),
        polynomial=dict(formula=f"y = {math.exp(pa):.3g} * n^{pb:.2f}", degree=round(pb, 2),
                        r2_log=round(pr2, 4)),
        holdout=dict(fit_on_n=list(ns[:h]), predict_n=list(ns[h:]),
                     exponential_typical_factor_off=round(math.exp(statistics.fmean(exp_err)), 2),
                     polynomial_typical_factor_off=round(math.exp(statistics.fmean(poly_err)), 2)))


def series_from_gauss_vs_dpll(rows):
    out = {}
    unsat = [r for r in rows if r["graph"] == "random" and r["charge"].startswith("odd")]
    by_n = {}
    for r in unsat:
        if "dpll" in r and not r["dpll"]["budget_hit"]:
            by_n.setdefault(r["variables"], []).append(r["dpll"]["decisions"] + 1)
    ns = sorted(by_n)
    out["DPLL decisions (+1), unsatisfiable Tseitin, random 3-regular, median of seeds"] = (
        ns, [statistics.median(by_n[n]) for n in ns])
    g = {}
    for r in unsat:
        g.setdefault(r["variables"], []).append(r["gauss"]["row_operations"] + 1)
    ns = sorted(g)
    out["Gaussian elimination row operations (+1), same formulas"] = (ns, [statistics.median(g[n]) for n in ns])
    return out


def series_from_scale(scale_rows):
    ns = [r["n"] for r in scale_rows]
    return {"DPLL mean decisions (+1), random 3-SAT at m/n = 4.26 (starter scale run)":
            (ns, [r["mean_decisions"] + 1 for r in scale_rows])}


def main(argv=None):
    ap = argparse.ArgumentParser(description="exponential vs polynomial fits")
    ap.add_argument("--gauss-vs-dpll", default="results/gauss_vs_dpll.json")
    ap.add_argument("--scale", default="results/scale.json")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    series = {}
    series.update(series_from_gauss_vs_dpll(json.loads(Path(a.gauss_vs_dpll).read_text())))
    if Path(a.scale).exists():
        series.update(series_from_scale(json.loads(Path(a.scale).read_text())["scale"]))
    result = {}
    for name, (ns, ys) in series.items():
        r = result[name] = fit_both(ns, ys)
        print(name)
        print(f"   n from {ns[0]} to {ns[-1]} ({len(ns)} sizes)")
        print(f"   exponential: {r['exponential']['formula']:<28} R^2 (log) = {r['exponential']['r2_log']}")
        print(f"   polynomial : {r['polynomial']['formula']:<28} R^2 (log) = {r['polynomial']['r2_log']}")
        print(f"   fit on n <= {ns[len(ns) // 2 - 1] if len(ns) > 3 else ns[1]}, predict the rest: "
              f"exponential off by x{r['holdout']['exponential_typical_factor_off']}, "
              f"polynomial off by x{r['holdout']['polynomial_typical_factor_off']}")
    if a.out:
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(result, indent=1), encoding="utf-8")
        print("wrote", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
