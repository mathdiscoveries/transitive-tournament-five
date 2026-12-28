#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero figure for `transitive-tournament-five` Draft 3.

Designed at 1:1 print scale (6.45in x 1.56in, aspect ratio 4.13:1, 300 DPI)
so every label, tick, and annotation is >= 8.0pt at true print size when
placed at width=0.95\\linewidth inside hughes-article.cls.
"""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A12"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
TINT = "#EDF3F7"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"

LETTER_COLORS = ["#D6E6F2", "#9CC2DE", "#5D96C1", "#2B6A94", "#163A54"]
LETTER_TEXT = [INK, INK, "white", "white", "white"]


def draw_panel_a(ax: plt.Axes) -> None:
    """Panel A: Transitive tournament TT_5 (5 vertices, 10 arcs) and witness U = tau(b5)."""
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    ax.text(0.02, 0.98, r"A.  Tournament $TT_5$ (10 arcs)",
            fontsize=8.2, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    pts = [
        (0.11, 0.42),
        (0.28, 0.70),
        (0.50, 0.76),
        (0.72, 0.70),
        (0.89, 0.42),
    ]
    labels = ["A", "B", "C", "D", "E"]

    for i in range(5):
        for j in range(i + 1, 5):
            x1, y1 = pts[i]
            x2, y2 = pts[j]
            span = j - i
            rad = {1: 0.14, 2: 0.10, 3: -0.18, 4: -0.26}[span]
            lw = 1.2 if span == 1 else 0.85
            col = NAVY if span == 1 else "#5D8AA8"
            arrow = patches.FancyArrowPatch(
                (x1, y1), (x2, y2),
                connectionstyle=f"arc3,rad={rad}",
                arrowstyle="-|>,head_length=3.3,head_width=1.8",
                color=col, lw=lw, shrinkA=8.5, shrinkB=8.5, zorder=2,
            )
            ax.add_patch(arrow)

    for idx, ((x, y), lab) in enumerate(zip(pts, labels)):
        circ = patches.Circle((x, y), 0.075, facecolor=LETTER_COLORS[idx],
                              edgecolor=DARK_NAVY, lw=1.0, zorder=4)
        ax.add_patch(circ)
        ax.text(x, y - 0.004, lab, fontsize=8.1, fontweight="bold",
                color=LETTER_TEXT[idx], ha="center", va="center", zorder=5)

    ax.text(0.50, 0.16, r"Avoided by $U = \tau(b_5) = 011001\ldots$",
            fontsize=8.0, color=INK, ha="center", va="center")
    ax.text(0.50, 0.02, r"$F_{TT_5}$: $V_i V_j V_i$ ($0 \leq i < j \leq 4$)",
            fontsize=8.0, color=MUTED, ha="center", va="center")


def draw_panel_b(ax: plt.Axes) -> None:
    """Panel B: Exact threshold at k = 5 (longest avoiding binary word)."""
    items = [
        (r"$TT_3$", 16, "#7BA6C7", "16"),
        (r"$TT_4$", 46, "#4A80A8", "46"),
        (r"$TT_5{-}e$", 74, "#2B6A94", "46–74"),
        (r"$TT_5$", 98, NAVY, r"$\infty$"),
    ]
    y_pos = np.arange(len(items))

    for idx, (lab, val, col, txt) in enumerate(items):
        if idx < 3:
            ax.barh(idx, val, height=0.60, color=col, edgecolor="none", zorder=3)
            ax.text(val + 3.0, idx, txt, va="center", ha="left",
                    fontsize=8.0, fontweight="bold" if idx == 2 else "normal", color=INK)
        else:
            ax.barh(idx, 88, height=0.60, color=GREEN, edgecolor="none", zorder=3)
            ax.annotate("", xy=(106, idx), xytext=(86, idx),
                        arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.36",
                                        color=GREEN, lw=1.9), zorder=4)
            ax.text(44, idx, r"$\infty$ ($U$ avoids)", va="center", ha="center",
                    fontsize=8.0, fontweight="bold", color="white", zorder=5)

    ax.set_yticks(y_pos)
    ax.set_yticklabels([it[0] for it in items], fontsize=8.0, color=INK)
    ax.invert_yaxis()
    ax.set_xlim(0, 118)
    ax.set_xticks([0, 25, 50, 75, 100])
    ax.set_xticklabels(["0", "25", "50", "75", "100"], fontsize=8.0, color=MUTED)
    ax.set_xlabel("Longest avoiding word", fontsize=8.0, color=INK, labelpad=1.5)
    ax.grid(axis="x", linestyle=":", color="#D5DDE5", lw=0.7, zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(RULE)
    ax.spines["bottom"].set_color(RULE)
    ax.set_title("B.  Exact threshold at $k = 5$", loc="left",
                 fontsize=8.2, fontweight="bold", color=DARK_NAVY, pad=4)


def draw_panel_c(ax: plt.Axes) -> None:
    """Panel C: Two-level morphism descent & dual-prover closure."""
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    ax.text(0.02, 0.98, "C.  Two-level descent",
            fontsize=8.2, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    b1 = patches.FancyBboxPatch((0.03, 0.56), 0.94, 0.28,
                                boxstyle="round,pad=0.014,rounding_size=0.04",
                                facecolor=TINT, edgecolor=NAVY, lw=1.0)
    ax.add_patch(b1)
    ax.text(0.50, 0.75, r"$U = \tau(b_5)$  (sync $9$, $L_0{=}13$)",
            fontsize=8.0, fontweight="bold", color=DARK_NAVY, ha="center", va="center")
    ax.text(0.50, 0.62, r"Freeze (264 vals) / $\tau^{-1}$ desub",
            fontsize=8.0, color=INK, ha="center", va="center")

    ax.annotate("", xy=(0.50, 0.45), xytext=(0.50, 0.55),
                arrowprops=dict(arrowstyle="-|>,head_width=0.20,head_length=0.30",
                                color=NAVY, lw=1.2))

    b2 = patches.FancyBboxPatch((0.03, 0.16), 0.94, 0.28,
                                boxstyle="round,pad=0.014,rounding_size=0.04",
                                facecolor=AMBER_BG, edgecolor=GOLD, lw=1.0)
    ax.add_patch(b2)
    ax.text(0.50, 0.35, r"$b_5 = f(b_5)$  (sync $3$, $L_1{=}5$)",
            fontsize=8.0, fontweight="bold", color="#7A5208", ha="center", va="center")
    ax.text(0.50, 0.22, r"Freeze (44 vals) / $f^{-1}$ desub",
            fontsize=8.0, color=INK, ha="center", va="center")

    ax.text(0.50, 0.03, "Closed: 124,174 & 50,110 states",
            fontsize=8.0, fontweight="bold", color=GREEN, ha="center", va="center")


def main() -> int:
    outdir = Path(__file__).resolve().parent
    fig = plt.figure(figsize=(6.45, 1.56), dpi=300, facecolor="white")

    ax_a = fig.add_axes([0.01, 0.04, 0.30, 0.92])
    ax_b = fig.add_axes([0.39, 0.25, 0.27, 0.62])
    ax_c = fig.add_axes([0.69, 0.04, 0.30, 0.92])

    draw_panel_a(ax_a)
    draw_panel_b(ax_b)
    draw_panel_c(ax_c)

    out_png = outdir / "hero_transitive_tournament_five.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_txt = outdir / "hero_transitive_tournament_five.out"
    out_txt.write_text(
        "Generated hero_transitive_tournament_five.png (6.45in x 1.56in, AR=4.13, 300 DPI)\n"
        "Panel A: TT5 (5 vertices, 10 arcs), U = tau(b5)\n"
        "Panel B: Longest avoiding binary words TT3=16, TT4=46, TT5-e=46..74, TT5=inf\n"
        "Panel C: Two-level morphism descent (L0=13, 264 vals; L1=5, 44 vals; 124,174 & 50,110 states)\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
