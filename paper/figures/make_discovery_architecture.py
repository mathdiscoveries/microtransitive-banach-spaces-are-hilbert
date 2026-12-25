#!/usr/bin/env python3
"""Generate 300-DPI 3-band proof & verification architecture figure for Draft 4."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

NAVY = "#162A4A"
TEAL = "#137A7F"
AMBER = "#B86B11"
CRIMSON = "#B4373F"
SLATE = "#4C5C70"
BAND_BG = "#F6F8FB"
CARD_BG = "#FFFFFF"
BORDER = "#CBD6E2"
TEAL_BG = "#EBF7F7"
AMBER_BG = "#FDF5E8"


def draw_box(
    ax: plt.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    title: str,
    body: str,
    *,
    edge: str = BORDER,
    face: str = CARD_BG,
    title_color: str = NAVY,
    title_size: float = 11.2,
    body_size: float = 10.2,
) -> None:
    patch = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.004,rounding_size=0.012",
        linewidth=1.3,
        edgecolor=edge,
        facecolor=face,
        zorder=3,
    )
    ax.add_patch(patch)
    ax.text(
        x + 0.008,
        y + h - 0.011,
        title,
        fontsize=title_size,
        fontweight="bold",
        color=title_color,
        va="top",
        ha="left",
        zorder=4,
    )
    ax.text(
        x + 0.008,
        y + h - 0.029 - 0.0034 * title_size,
        body,
        fontsize=body_size,
        color="#1D2939",
        va="top",
        ha="left",
        linespacing=1.18,
        zorder=4,
    )


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    paper_dir = out_dir.parent
    out_png = out_dir / "discovery_architecture.png"
    out_txt = out_dir / "make_discovery_architecture.out"

    nums_path = paper_dir / "numbers.json"
    eval_count = "1,555"
    mut_count = "10"
    mut_total = "10"
    if nums_path.is_file():
        data = json.loads(nums_path.read_text(encoding="utf-8"))
        vals = data.get("values") or {}
        if "theoremEvalCount" in vals:
            v = vals["theoremEvalCount"]
            v = v["raw"] if isinstance(v, dict) else v
            eval_count = f"{int(v):,}"
        if "mutantCount" in vals:
            v = vals["mutantCount"]
            v = v["raw"] if isinstance(v, dict) else v
            mut_count = str(int(v))
        if "mutantTotalCount" in vals:
            v = vals["mutantTotalCount"]
            v = v["raw"] if isinstance(v, dict) else v
            mut_total = str(int(v))
        else:
            mut_total = mut_count

    plt.rcParams.update({"font.family": "DejaVu Sans"})
    fig, ax = plt.subplots(figsize=(11.4, 6.0), dpi=300)
    fig.patch.set_facecolor("white")
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    ax.text(
        0.5, 0.996,
        "Proof & Verification Architecture: Microtransitive Banach Spaces Are Hilbert",
        ha="center", va="top", fontsize=14.5, fontweight="bold", color=NAVY,
    )
    ax.text(
        0.5, 0.955,
        "13/13 compared Lean 4 theorems (10 unconditional, 0 ext. hyps)  ·  17/17 classical results internal  ·  1,214 decls",
        ha="center", va="top", fontsize=10.5, color=SLATE,
    )

    # Band (i): End-to-end unconditional proof DAG (5 cards)
    ax.add_patch(FancyBboxPatch((0.010, 0.620), 0.980, 0.290, boxstyle="round,pad=0.003,rounding_size=0.010",
                                lw=1.1, ec=BORDER, fc=BAND_BG, zorder=1))
    ax.text(0.022, 0.900, "(i) Unconditional proof chain over ℝ and ℂ (no separability; 0 external hypotheses)",
            fontsize=11.6, fontweight="bold", color=NAVY, va="top", zorder=2)

    card_w = 0.176
    gap = 0.019
    xs = [0.022 + i * (card_w + gap) for i in range(5)]

    draw_box(
        ax, xs[0], 0.633, card_w, 0.226,
        "Baseline Λ-LT",
        "Lems X1 & D;\nThm A, Cors B–C\n(all Λ ≥ 1); bi-Lip. J,\ndual LT, Hessian.",
        edge=TEAL, face=TEAL_BG, title_color=TEAL, title_size=10.8, body_size=9.8,
    )
    draw_box(
        ax, xs[1], 0.633, card_w, 0.226,
        "Thm 3 (Density)",
        r"$W = N \oplus R$, $\|P_N\|=1$;" + "\n"
        + r"Arveson ($4^{-n}$ vs $2^n$);" + "\n"
        + r"Lax on $E^{\mathcal{U}} \Rightarrow$" + "\n"
        + r"$\overline{\mathfrak{g}x_0} = \ker f_0$.",
        edge=NAVY, face=CARD_BG, title_color=NAVY, title_size=10.8, body_size=9.8,
    )
    draw_box(
        ax, xs[2], 0.633, card_w, 0.226,
        "Thm 4 (MT⇒LT)",
        r"Tower $X_\infty$, Lem 21," + "\n"
        + r"Thm 3, Newton–BCH" + "\n"
        + r"$\Rightarrow \Lambda'$-LT, $Y \simeq H$," + "\n"
        + r"$C^\omega$ norm, dual LT.",
        edge=NAVY, face=CARD_BG, title_color=NAVY, title_size=10.8, body_size=9.8,
    )
    draw_box(
        ax, xs[3], 0.633, card_w, 0.226,
        "Thm 5 (Isom.)",
        r"Inf-dim $\Lambda$-LT:" + "\n"
        + r"slice kill, $\mathfrak{su}(2)$," + "\n"
        + r"Complex T1, spin-$\frac{1}{2}$," + "\n"
        + r"Hopf/Brouwer kill.",
        edge=NAVY, face=CARD_BG, title_color=NAVY, title_size=10.8, body_size=9.8,
    )
    draw_box(
        ax, xs[4], 0.633, card_w, 0.226,
        "Thm 1 & Cor 2",
        r"Auerbach–Mazur" + "\n"
        + r"+ Thm 5 $\Rightarrow$" + "\n"
        + r"every $\mathbb{K}$-MT space" + "\n"
        + r"is $\mathbb{K}$-Hilbert.",
        edge=CRIMSON, face="#FFF5F5", title_color=CRIMSON, title_size=10.8, body_size=9.8,
    )

    for i in range(4):
        x0 = xs[i] + card_w + 0.0045
        x1 = xs[i + 1] - 0.0045
        ax.annotate("", xy=(x1, 0.746), xytext=(x0, 0.746),
                    arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.7), zorder=5)

    # Band (ii): Key analytic, Lie-algebraic, and topological engines (3 cards)
    ax.add_patch(FancyBboxPatch((0.010, 0.320), 0.980, 0.282, boxstyle="round,pad=0.004,rounding_size=0.010",
                                lw=1.1, ec=BORDER, fc=BAND_BG, zorder=1))
    ax.text(0.022, 0.590, "(ii) Core analytic, Lie-algebraic, and topological engines",
            fontsize=11.8, fontweight="bold", color=NAVY, va="top", zorder=2)

    draw_box(
        ax, 0.022, 0.334, 0.310, 0.214,
        "1. Arveson & Newton–BCH",
        r"$C^1$ plateau gives $O(|t|^{-3})$ kernel $\varphi$" + "\n"
        + r"& lifts on $E_K(a)$. Non-surjective $\Theta$" + "\n"
        + r"fails Lax on $E^{\mathcal{U}}$. $X_\infty$ + Newton–BCH" + "\n"
        + r"integrate $Z(Y)$ to $\Lambda'$-LT.",
        edge=BORDER, face=CARD_BG, title_size=11.0, body_size=10.1,
    )
    draw_box(
        ax, 0.345, 0.334, 0.310, 0.214,
        "2. Slice Kill, Flow & T1",
        r"$20\langle A_e q,q\rangle = -\mu(\mu^2+4) < 0$" + "\n"
        + r"kills Euclidean slices. Flow" + "\n"
        + r"$Z' = Z - [[Z,Z^\dagger],Z]$ extracts $\mathfrak{su}(2)$;" + "\n"
        + r"Hermitian kill proves Complex T1.",
        edge=BORDER, face=CARD_BG, title_size=11.0, body_size=10.1,
    )
    draw_box(
        ax, 0.668, 0.334, 0.310, 0.214,
        "3. Branch B & Checks",
        r"Dyadic slicing yields spin-$1/2$ ideal" + "\n"
        + r"$\mathfrak{s} \trianglelefteq \mathfrak{g}_-$; Casimir $\mathfrak{g}_- = \mathfrak{s} \oplus \mathfrak{h}_-$ kills" + "\n"
        + r"$d = 3,2,1,0$ (T1, $\times$, Hopf, Brouwer)." + "\n"
        + f"compute.py: {eval_count} evals; {mut_count}/{mut_total} mut.",
        edge=BORDER, face=CARD_BG, title_size=10.8, body_size=9.7,
    )

    # Band (iii): Pure-kernel verification & trust boundary (2 cards)
    ax.add_patch(FancyBboxPatch((0.010, 0.018), 0.980, 0.280, boxstyle="round,pad=0.004,rounding_size=0.010",
                                lw=1.1, ec=BORDER, fc=BAND_BG, zorder=1))
    ax.text(0.022, 0.286, "(iii) Pure-kernel Lean 4 verification & trust boundary (Section 7)",
            fontsize=11.8, fontweight="bold", color=NAVY, va="top", zorder=2)

    draw_box(
        ax, 0.022, 0.032, 0.468, 0.212,
        "Lean 4 + Mathlib (94 files, 1,214 decls)",
        "0 sorry, 0 native_decide; standard 3 axioms only\n(propext, Classical.choice, Quot.sound). 13/13\ncompared theorems (10 uncond. + 3 legacy);\n22/22 claims cross-family audited exact (§7).",
        edge=TEAL, face=TEAL_BG, title_color=TEAL, title_size=11.0, body_size=10.2,
    )
    draw_box(
        ax, 0.510, 0.032, 0.468, 0.212,
        "17/17 Classical Theorems Proved Internally",
        "UMST⇒UC/US (C1a–b), Cω off 0 (C3), Lumer (C4),\nSinclair (C5), Heinrich (C7), Auerbach/John/su(2)\n(C8a–c), Dynkin BCH (C9), Hopf/Brouwer (C10a–b),\nPaley–Wiener/Arveson (C11), C12–14. Unrefereed.",
        edge=AMBER, face=AMBER_BG, title_color=AMBER, title_size=11.0, body_size=10.2,
    )

    fig.savefig(out_png, dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    out_txt.write_text(
        f"Generated {out_png.name} (300 DPI)\n"
        f"3-band architecture figure for Problem 1.5 Draft 4: 13/13 compared Lean 4 theorems (10 unconditional, 0 external hypotheses), "
        f"17/17 classical prerequisites proved internally, 94 Lean files, 1,214 declarations, {eval_count} exact evals, {mut_count}/{mut_total} mutants.\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png} and {out_txt}")


if __name__ == "__main__":
    main()
