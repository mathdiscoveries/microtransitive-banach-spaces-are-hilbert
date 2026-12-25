#!/usr/bin/env python3
"""Generate 300-DPI 3-panel hero figure (figures/hero.png) + generation log."""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np

NAVY = "#162A4A"
TEAL = "#137A7F"
AMBER = "#C97A16"
CRIMSON = "#B4373F"
SLATE = "#4C5C70"
LIGHT_BG = "#F6F8FB"
GRID = "#DCE3EC"
TEAL_BG = "#EBF7F7"
AMBER_BG = "#FDF5E8"
ROSE_BG = "#FDECEC"


def plateau_f(w: np.ndarray) -> np.ndarray:
    a = np.abs(w)
    out = np.zeros_like(a)
    m1 = a <= 0.5
    m2 = (a > 0.5) & (a <= 0.625)
    m3 = (a > 0.625) & (a <= 0.75)
    out[m1] = 1.0
    out[m2] = 1.0 - 32.0 * (a[m2] - 0.5) ** 2
    out[m3] = 32.0 * (0.75 - a[m3]) ** 2
    return out


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / "hero.png"
    out_txt = out_dir / "make_hero.out"

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.4,
        "axes.titlesize": 10.4,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.4,
        "ytick.labelsize": 8.4,
        "axes.edgecolor": SLATE,
        "axes.linewidth": 0.9,
    })

    fig, axes = plt.subplots(1, 3, figsize=(15.2, 4.0), dpi=300)
    fig.patch.set_facecolor("white")

    # ------------------------------------------------------------------
    # Panel (a): Dyadic Arveson plateau F(omega) and nested cutoffs
    # ------------------------------------------------------------------
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    w = np.linspace(-1.05, 1.05, 800)
    f0 = plateau_f(w)
    f1 = plateau_f(w / 0.5)
    f2 = plateau_f(w / 0.25)

    ax.axvspan(-0.5, 0.5, color="#E4F1F2", alpha=0.75, zorder=0)
    ax.plot(w, f0, color=NAVY, lw=2.2, label=r"$F(\omega/a_n)$", zorder=4)
    ax.plot(w, f1, color=TEAL, lw=1.9, ls="--", label=r"$F(\omega/a_{n+1})$", zorder=3)
    ax.plot(w, f2, color=AMBER, lw=1.6, ls=":", label=r"$F(\omega/a_{n+2})$", zorder=2)

    ax.axvline(0.5, color=SLATE, lw=0.9, ls=":")
    ax.axvline(-0.5, color=SLATE, lw=0.9, ls=":")
    ax.axvline(0.75, color=CRIMSON, lw=0.9, ls=":")
    ax.axvline(-0.75, color=CRIMSON, lw=0.9, ls=":")

    ax.annotate(
        "",
        xy=(-0.375, 1.065),
        xytext=(0.375, 1.065),
        arrowprops=dict(arrowstyle="<->", color=TEAL, lw=1.1),
    )
    ax.text(
        0.0, 1.18,
        r"$\mathrm{supp}\,F(\cdot/a_{n+1}) \subset [-\frac{1}{2}a_n,\frac{1}{2}a_n]$",
        ha="center", va="center", fontsize=6.9, fontweight="bold", color=TEAL,
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=TEAL, lw=0.7, alpha=0.96),
    )
    ax.text(
        1.03, 0.72,
        r"$2^n \cdot 4^{-n} = 2^{-n}$" + "\n" + r"$\|S_n\| \leq C_{\mathrm{step}} 2^{-n}$",
        ha="center", va="center", fontsize=6.7, fontweight="bold", color=NAVY,
        bbox=dict(boxstyle="round,pad=0.16", fc="white", ec=NAVY, lw=0.7, alpha=0.96),
    )

    ax.set_xlim(-1.02, 1.32)
    ax.set_ylim(-0.06, 1.50)
    ax.set_xticks([-0.75, -0.5, 0.0, 0.5, 0.75])
    ax.set_xticklabels([r"$-\frac{3}{4}a_n$", r"$-\frac{1}{2}a_n$", "$0$", r"$\frac{1}{2}a_n$", r"$\frac{3}{4}a_n$"])
    ax.set_ylabel(r"Fourier multiplier $\widehat{\varphi_{a}}(\omega)$", color=NAVY)
    ax.set_xlabel(r"Arveson frequency $\omega$", color=NAVY)
    ax.set_title("(a) Dyadic Arveson contraction (Theorem 3)", pad=8, color=NAVY)
    ax.grid(True, color=GRID, lw=0.6)
    ax.legend(loc="upper center", ncol=3, fontsize=7.0, columnspacing=0.9, handlelength=1.7,
              frameon=True, facecolor="white", edgecolor=GRID)

    # ------------------------------------------------------------------
    # Panel (b): Half-integer spin-j spectral gap killing j >= 3/2
    # ------------------------------------------------------------------
    ax = axes[1]
    ax.set_facecolor("white")
    two_js = np.arange(1, 16, 2)
    js = two_js / 2.0
    # Exact equatorial max: (j(j+1) - 1/4)/(2j^2) = 1 - (2j - 1)^2 / (8 j^2)
    bound_ratio = 1.0 - ((2.0 * js - 1.0) ** 2) / (8.0 * js ** 2)
    # Exact polar value at n = (0,0,1): (1/4)/j^2
    polar_ratio = 0.25 / (js ** 2)

    ax.fill_between(js, polar_ratio, bound_ratio, color="#DFF2F3", alpha=0.65, zorder=1)
    ax.axhline(1.0, color=CRIMSON, lw=1.3, ls="--", zorder=2, label=r"Spin-$1/2$ ($Q_j/j^2 = 1$)")
    ax.plot(js, bound_ratio, color=NAVY, lw=2.1, marker="o", ms=4.8, zorder=4,
            label=r"Eq. max $1 - \frac{(2j-1)^2}{8j^2}$")
    ax.plot(js, polar_ratio, color=TEAL, lw=1.7, ls=":", marker="s", ms=4.0, zorder=3,
            label=r"Polar min $1/(4j^2)$")

    ax.scatter([0.5], [1.0], s=85, color=CRIMSON, edgecolor="white", linewidth=1.2, zorder=6)
    ax.annotate(
        r"$j = \frac{1}{2}$: unique surviving" + "\n" + r"quaternionic mode ($W_1$)",
        xy=(0.55, 1.0),
        xytext=(0.75, 1.13),
        fontsize=7.3,
        fontweight="bold",
        color=CRIMSON,
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.1),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=CRIMSON, lw=0.7),
    )
    ax.annotate(
        r"Strict gap $\geq \frac{(2j-1)^2}{8j^2} > 0$" + "\n" + r"kills all $j \geq \frac{3}{2}$ ($Q_j < j^2$)",
        xy=(3.5, bound_ratio[3]),
        xytext=(3.2, 0.22),
        fontsize=7.4,
        fontweight="bold",
        color=NAVY,
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.1),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=NAVY, lw=0.7),
    )

    ax.set_xlim(0.2, 7.9)
    ax.set_ylim(-0.04, 1.38)
    ax.set_xticks(js)
    ax.set_xticklabels([f"{k}/2" for k in two_js])
    ax.set_xlabel(r"Half-integer $\mathfrak{su}(2)$ spin $j$", color=NAVY)
    ax.set_ylabel(r"Normalized $Q_j(n) / j^2$ on $S^2$", color=NAVY)
    ax.set_title(r"(b) Half-integer spin-$j$ gap (Theorem 5)", pad=8, color=NAVY)
    ax.grid(True, color=GRID, lw=0.6)
    ax.legend(loc="upper right", bbox_to_anchor=(0.99, 0.99), fontsize=6.5,
              borderpad=0.35, labelspacing=0.25, handlelength=1.6,
              frameon=True, facecolor="white", edgecolor=GRID)

    # ------------------------------------------------------------------
    # Panel (c): 4-Case Quaternionic Branch-B Closure (d = dim l(y))
    # ------------------------------------------------------------------
    ax = axes[2]
    ax.set_facecolor("white")
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")
    ax.set_title(r"(c) Quaternionic ideal closure ($d = \dim l(y)$)", pad=8, color=NAVY)

    cards = [
        ("d = 3  (c = 0)", r"$\mathfrak{h}_-$ is UIT and commutes with $j_3$",
         "Killed by Complex Theorem T1", TEAL, TEAL_BG),
        ("d = 2  (c = 1)", r"$l(y) \subset \mathbb{R}^3$ closed under cross product $\times$",
         r"Impossible: $\det[u, v, u \times v] = \|u \times v\|^2 > 0$", AMBER, AMBER_BG),
        ("d = 1  (c = 2)", r"Continuous line map $\Psi: S_{Y_-} \to \mathbb{R}P^2$",
         r"Lifts homotopy $\Rightarrow$ Hopf $S^3 \to S^2$ null", CRIMSON, ROSE_BG),
        ("d = 0  (c = 3)", r"Local $\mathrm{Sp}(1)$-cocycle (cutoff $1/12$, rad. $\delta_1$)",
         r"Grid lift $\Rightarrow$ Brouwer $\mathrm{id}_{S^3}$ null", NAVY, LIGHT_BG),
    ]
    y_top = 0.96
    card_h = 0.205
    gap = 0.036
    for idx, (hdr, line1, line2, edge, bg) in enumerate(cards):
        y0 = y_top - (idx + 1) * card_h - idx * gap
        patch = FancyBboxPatch(
            (0.02, y0), 0.96, card_h,
            boxstyle="round,pad=0.008,rounding_size=0.025",
            lw=1.3, ec=edge, fc=bg, zorder=2,
        )
        ax.add_patch(patch)
        ax.text(0.055, y0 + card_h - 0.032, hdr, fontsize=8.8, fontweight="bold",
                color=edge, va="top", ha="left", zorder=3)
        ax.text(0.36, y0 + card_h - 0.032, line1, fontsize=7.9,
                color="#1E293B", va="top", ha="left", zorder=3)
        ax.text(0.055, y0 + 0.035, line2, fontsize=8.0, fontweight="bold",
                color="#1E293B", va="bottom", ha="left", zorder=3)

    fig.tight_layout(w_pad=1.8)
    fig.savefig(out_png, dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    out_txt.write_text(
        f"Generated {out_png.name} (300 DPI)\n"
        f"Panel (a): C^1 piecewise-quadratic plateau F(omega) on [-3/4, 3/4] with nested dyadic scales a_n, a_(n+1), a_(n+2).\n"
        f"Panel (b): Half-integer spin-j gap 1 - (2j-1)^2/(8j^2) for j in {{1/2, ..., 15/2}}; exact equatorial maxima j=3/2: 7/9 (<= 0.7778), j=15/2: 127/225 (<= 0.5645).\n"
        f"Panel (c): Exhaustive 4-case quaternionic closure for d = dim l(y) in {{3, 2, 1, 0}}.\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png} and {out_txt}")


if __name__ == "__main__":
    main()
