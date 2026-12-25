"""Draw the report's figures from the saved results (needs matplotlib).

    python experiments/plot_figures.py            # writes figures/fig1_width.png, figures/fig2_growth.png

Inputs (produced by the other scripts, see README):
  results/width_growth.json     width_growth.py
  results/gauss_vs_dpll.json    gauss_vs_dpll.py
  results/scale.json            dpll.py --scale --ratio 4.26 --ns 10 20 ... 120 --instances 30

Figure 1  (a) for the named 3-regular graphs: the Ben-Sasson-Wigderson lower bound
          e(G), the width w at which A* first refutes Tseitin(G), and the upper bound
          max(3, iw) of Claim 7; (b) the work A* does at width w-1 (whole closure, no
          refutation) and at width w, along the cages K4, K3,3, Petersen, Heawood.
Figure 2  (a) unsatisfiable Tseitin formulas of random 3-regular graphs: DPLL decisions
          and Gaussian elimination row operations on the same CNFs; (b) DPLL on random
          3-SAT at m/n = 4.26.  In both panels the exponential and the polynomial model
          are fitted on the smaller half of the sizes only (shaded) and extended to the
          rest, so the reader can see which one predicts the larger sizes.
"""
from __future__ import annotations

import json
import math
import statistics
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

from growth_fit import linfit, series_from_gauss_vs_dpll, series_from_scale  # noqa: E402

# colours: categorical slots 1-3 of the dataviz reference palette (validated in this order),
# text and grid inks for a light surface
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
INK, INK2, GRID, RANGE = "#191919", "#666666", "#e6e6e6", "#b3b3b3"

ROOT = Path(__file__).resolve().parent.parent
RES, FIG = ROOT / "results", ROOT / "figures"


def style(ax):
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(INK2)
    ax.tick_params(colors=INK2, labelcolor=INK, labelsize=7.5)
    ax.grid(True, color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)


def fig1():
    w = json.loads((RES / "width_growth.json").read_text())
    order = ["K4", "prism", "K3,3", "cube", "Petersen", "Heawood"]
    label = {"K4": "K$_4$", "K3,3": "K$_{3,3}$"}
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.6, 2.7), gridspec_kw=dict(width_ratios=[1.15, 1]))

    # (a) the sandwich e(G) <= w <= max(3, iw)
    for i, name in enumerate(order):
        r = w["named"][name]
        lo, mid, hi = r["e"], r["w"], max(3, r["induced_width"])
        a.plot([i, i], [lo, hi], color=RANGE, linewidth=1.5, zorder=1)
        a.scatter(i - 0.16, lo, marker="v", s=34, color=BLUE, edgecolor="white", linewidth=0.8, zorder=3,
                  label="lower bound e(G) (Ben-Sasson–Wigderson)" if i == 0 else None)
        a.scatter(i, mid, marker="o", s=34, color=ORANGE, edgecolor="white", linewidth=0.8, zorder=4,
                  label="measured width w of A*" if i == 0 else None)
        a.scatter(i + 0.16, hi, marker="^", s=34, color=AQUA, edgecolor="white", linewidth=0.8, zorder=3,
                  label="upper bound max(3, iw) (Claim 7)" if i == 0 else None)
    a.set_xticks(range(len(order)))
    a.set_xticklabels([f"{label.get(n, n)}\nn={w['named'][n]['variables']}" for n in order], fontsize=7.5)
    a.set_ylim(2.5, 9.6)
    a.set_yticks(range(3, 10))
    a.set_ylabel("clause width", color=INK, fontsize=8)
    a.set_title("(a) e(G) ≤ w ≤ max(3, iw) on Tseitin(G)", fontsize=8.5, color=INK, loc="left")
    n_rand = len(w["random"])
    viol = w["violations_of_BSW"] + w["violations_of_claim7"]
    a.text(0.99, 0.03, f"+ {n_rand} random 3-regular graphs: {viol} violations",
           transform=a.transAxes, ha="right", va="bottom", fontsize=7, color=INK2)
    a.legend(loc="upper left", fontsize=6.6, frameon=False, handletextpad=0.3, borderaxespad=0.2)
    style(a)

    # (b) work of A* just below and at the needed width, along the cages
    cages = ["K4", "K3,3", "Petersen", "Heawood"]
    xs, below, at = [], [], []
    for name in cages:
        r = w["named"][name]
        xs.append(r["variables"])
        below.append(r["runs"][-2]["kept"])
        at.append(r["runs"][-1]["kept"])
    b.plot(xs, below, color=BLUE, linewidth=1.5, marker="o", markersize=5.5, markeredgecolor="white",
           label="at width w − 1 (no refutation)")
    b.plot(xs, at, color=ORANGE, linewidth=1.5, marker="o", markersize=5.5, markeredgecolor="white",
           label="at width w (refuted)")
    for i, (name, x, y) in enumerate(zip(cages, xs, at)):
        r = w["named"][name]
        txt = f"{label.get(name, name)}, w={r['w']}"
        if name == "Heawood":
            txt += f", {r['runs'][-1]['seconds']:.0f} s"
        if i == 0:
            b.annotate(txt, (x, y), textcoords="offset points", xytext=(7, 0), ha="left", va="center",
                       fontsize=6.8, color=INK)
        else:
            b.annotate(txt, (x, y), textcoords="offset points", xytext=(-3, 6), ha="right", va="bottom",
                       fontsize=6.8, color=INK)
    b.set_yscale("log")
    b.set_ylim(8, 3e7)
    b.set_xticks(xs)
    b.set_xlabel("number of variables n", color=INK, fontsize=8)
    b.set_ylabel("clauses kept by A*", color=INK, fontsize=8)
    b.set_title("(b) cost of A* along the cages", fontsize=8.5, color=INK, loc="left")
    b.legend(loc="upper left", fontsize=6.6, frameon=False, handletextpad=0.3, borderaxespad=0.2)
    style(b)
    fig.tight_layout(w_pad=1.5)
    out = FIG / "fig1_width.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    return out


def holdout_fits(ns, ys):
    """Exponential and polynomial fits on the smaller half (same split as growth_fit.py)."""
    h = max(2, len(ns) // 2)
    ly = [math.log(y) for y in ys[:h]]
    ea, eb, _ = linfit(ns[:h], ly)
    pa, pb, _ = linfit([math.log(n) for n in ns[:h]], ly)
    return h, (lambda n: math.exp(ea + eb * n)), (lambda n: math.exp(pa + pb * math.log(n))), math.exp(eb), pb


def fit_panel(ax, ns, ys, colour, name, xlabel=True):
    h, fexp, fpoly, base, deg = holdout_fits(ns, ys)
    grid = [ns[0] + (ns[-1] - ns[0]) * i / 200 for i in range(201)]
    ax.axvspan(ns[0], ns[h - 1], color="#f2f2f2", zorder=0)
    ax.text(ns[0] + 0.4 * (ns[h - 1] - ns[0]), 0.97, "fitted here", transform=ax.get_xaxis_transform(),
            ha="center", va="top", fontsize=6.6, color=INK2)
    ax.plot(grid, [fexp(n) for n in grid], color=colour, linewidth=1.2, linestyle="-", zorder=2,
            label=f"exponential fit: {base:.3f}$^n$")
    ax.plot(grid, [fpoly(n) for n in grid], color=INK2, linewidth=1.2, linestyle="--", zorder=2,
            label=f"polynomial fit: n$^{{{deg:.1f}}}$")
    ax.scatter(ns, ys, s=22, color=colour, edgecolor="white", linewidth=0.7, zorder=3, label=name)
    ax.set_yscale("log")
    if xlabel:
        ax.set_xlabel("number of variables n", color=INK, fontsize=8)


def fig2():
    rows = json.loads((RES / "gauss_vs_dpll.json").read_text())
    series = series_from_gauss_vs_dpll(rows)
    keys = list(series)
    dpll_ns, dpll_ys = series[keys[0]]
    g_ns, g_ys = series[keys[1]]
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.6, 2.75))

    fit_panel(a, dpll_ns, dpll_ys, BLUE, "DPLL decisions")
    keep = [(n, y) for n, y in zip(g_ns, g_ys) if n <= dpll_ns[-1] + 3]
    a.scatter([n for n, _ in keep], [y for _, y in keep], s=22, marker="s", color=ORANGE, edgecolor="white",
              linewidth=0.7, zorder=3, label="Gauss row operations")
    hit = sorted({r["variables"] for r in rows if r.get("dpll", {}).get("budget_hit")})
    if hit:
        a.axvline(hit[0], color=INK2, linewidth=0.8, linestyle=":")
        a.text(hit[0] - 0.8, 3, f"DPLL stopped:\n400k conflicts\n(n = {hit[0]})", ha="right", va="bottom",
               fontsize=6.4, color=INK2)
    big = max(g_ns)
    big_ops = int(round(g_ys[g_ns.index(big)] - 1))
    a.text(39, 60, f"Gauss at n = {big}: {big_ops} row ops", ha="center", va="bottom", fontsize=6.6, color=INK2)
    a.set_ylabel("operations (log scale)", color=INK, fontsize=8)
    a.set_title("(a) unsatisfiable Tseitin, same CNFs", fontsize=8.5, color=INK, loc="left")
    a.legend(loc="upper left", bbox_to_anchor=(0.0, 0.93), fontsize=6.3, frameon=False, handletextpad=0.3)
    style(a)

    s = json.loads((RES / "scale.json").read_text())["scale"]
    ns, ys = next(iter(series_from_scale(s).values()))
    fit_panel(b, ns, ys, BLUE, "DPLL mean decisions")
    b.set_ylabel("decisions (log scale)", color=INK, fontsize=8)
    b.set_title("(b) random 3-SAT at m/n = 4.26", fontsize=8.5, color=INK, loc="left")
    b.legend(loc="upper left", bbox_to_anchor=(0.0, 0.93), fontsize=6.3, frameon=False, handletextpad=0.3)
    style(b)
    fig.tight_layout(w_pad=1.5)
    out = FIG / "fig2_growth.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    return out


def main():
    FIG.mkdir(exist_ok=True)
    for f in (fig1, fig2):
        print("wrote", f().relative_to(ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
