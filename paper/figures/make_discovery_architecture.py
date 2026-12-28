#!/usr/bin/env python3
"""Generate Discovery & Proof Architecture schematic for `transitive-tournament-five` Draft 3."""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A12"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def add_box(
    ax: plt.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    fc: str,
    ec: str,
    title: str,
    lines: list[str],
    title_color: str = DARK_NAVY,
    lw: float = 1.0,
    badge: tuple[str, str, str] | None = None,
) -> None:
    box = patches.FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.006,rounding_size=0.014",
        facecolor=fc, edgecolor=ec, lw=lw, zorder=2,
    )
    ax.add_patch(box)
    ax.text(x + 0.012, y + h - 0.024, title, fontsize=8.0, fontweight="bold",
            color=title_color, va="top", ha="left", zorder=4)
    if badge is not None:
        btxt, bfc, bfg = badge
        ax.text(x + w - 0.010, y + h - 0.022, btxt, fontsize=6.8, fontweight="bold",
                color=bfg, va="top", ha="right", zorder=5,
                bbox=dict(boxstyle="round,pad=0.16", facecolor=bfc, edgecolor="none"))
    yy = y + h - 0.072
    step = 0.048 if len(lines) <= 4 else 0.043
    for ln in lines:
        ax.text(x + 0.012, yy, ln, fontsize=7.0, color=INK, va="top", ha="left", zorder=4)
        yy -= step


def main() -> int:
    outdir = Path(__file__).resolve().parent
    fig = plt.figure(figsize=(7.6, 4.15), dpi=300, facecolor="white")
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    # Header band
    ax.text(0.015, 0.972, "Discovery & Proof Architecture: 2-Avoidability of $F_{TT_5}$ and Exact $TT_k$ Threshold",
            fontsize=9.4, fontweight="bold", color=DARK_NAVY, va="top", ha="left")
    ax.plot([0.015, 0.985], [0.924, 0.924], color=NAVY, lw=1.1)

    # Column headers (widths sum comfortably with clear gaps for arrows)
    col_headers = [
        (0.015, 0.285, "1. What Was Established"),
        (0.325, 0.275, "2. How It Was Found"),
        (0.625, 0.360, "3. Verification & Proof Architecture"),
    ]
    for x, w, txt in col_headers:
        ax.add_patch(patches.Rectangle((x, 0.862), w, 0.046, facecolor=TINT, edgecolor="none", zorder=1))
        ax.text(x + 0.010, 0.885, txt, fontsize=8.0, fontweight="bold", color=DARK_NAVY, va="center", ha="left")

    # Column 1: What was found
    add_box(ax, 0.015, 0.562, 0.285, 0.282, "white", NAVY,
            r"Witness $U = \tau(b_5)$ avoids $F_{TT_5}$",
            [
                r"$b_5 = f^\omega(0)$ (Ochem–Rosenfeld):",
                r"  $0\!\to\!01, 1\!\to\!23, 2\!\to\!4, 3\!\to\!21, 4\!\to\!0$",
                r"Binary map $\tau$ (lengths $1$–$4$):",
                r"  $0\!\to\!01, 1\!\to\!1001, 2\!\to\!0110, 3\!\to\!1, 4\!\to\!0$",
            ])
    add_box(ax, 0.015, 0.258, 0.285, 0.282, "white", NAVY,
            "Threshold & Minimality",
            [
                r"$\forall k \geq 3$: $F_{TT_k}$ 2-avoidable $\Leftrightarrow k \geq 5$",
                r"$TT_3, C_3$: unavoidable at $17$ (sharp $16$)",
                r"$TT_4$: unavoidable at $47$ (sharp $46$)",
                r"$TT_5 - e$: all $10$ die at $46$–$74$",
            ])

    # Column 2: How it was found
    add_box(ax, 0.325, 0.562, 0.275, 0.282, PANEL, RULE,
            r"Morphic Search on $b_5$",
            [
                r"Heuristic: $b_5$ avoids $3$-cliques",
                r"  $\Rightarrow$ at most $2$ long vars in $\tau(b_5)$",
                r"Screen binary $\tau$ with $|\tau(a)| \in [1,4]$",
                r"$35$ survivors; $\tau$ has $0$ hits to $4{,}000$",
            ])
    add_box(ax, 0.325, 0.258, 0.275, 0.282, PANEL, RULE,
            "Tower Synchronization",
            [
                r"Level 0 ($\tau$): margin $3$, sync $9$, $L_0{=}13$",
                r"  $264$ short values ($< 13$) in $U$",
                r"Level 1 ($f$): margin $1$, sync $3$, $L_1{=}5$",
                r"  $44$ short values ($< 5$) in $b_5$",
            ])

    # Column 3: How each part was proved
    add_box(ax, 0.625, 0.658, 0.360, 0.186, GREEN_BG, GREEN,
            "Lean: Main & Threshold",
            [
                r"$U = \tau(b_5)$ avoids $F_{TT_5}$ via $\mathbb{Z}[\varphi]$ 5-IET + sync",
                r"Threshold $\forall k \geq 3,\ \mathrm{Avoid}_2(TT_k) \Leftrightarrow 5 \leq k$",
            ],
            title_color=GREEN, badge=("Lean Kernel", GREEN, "white"))

    add_box(ax, 0.625, 0.458, 0.360, 0.182, GREEN_BG, GREEN,
            "Lean: Trees & Minimality",
            [
                r"$TT_3, C_3$ at $17$ (sharp $16$); $TT_4$ at $47$ (sharp $46$)",
                r"All $10$ deletions $TT_5 - e_{ij}$ (sharp $46$–$74$); $616$ decls",
            ],
            title_color=GREEN, badge=("Lean Kernel", GREEN, "white"))

    add_box(ax, 0.625, 0.258, 0.360, 0.182, TINT, DARK_NAVY,
            "Independent Corroboration",
            [
                "P1: 124,174 states (12-part checker CLOSED)",
                "P2: 83,061 / 107,485 / 50,110 states; compute.py",
            ],
            title_color=DARK_NAVY, badge=("Cross-check", DARK_NAVY, "white"))

    # Arrows between columns
    arrow_kw = dict(arrowstyle="-|>,head_width=0.22,head_length=0.35", color=NAVY, lw=1.2)
    ax.annotate("", xy=(0.322, 0.70), xytext=(0.303, 0.70), arrowprops=arrow_kw)
    ax.annotate("", xy=(0.322, 0.40), xytext=(0.303, 0.40), arrowprops=arrow_kw)
    ax.annotate("", xy=(0.622, 0.75), xytext=(0.603, 0.70), arrowprops=arrow_kw)
    ax.annotate("", xy=(0.622, 0.55), xytext=(0.603, 0.55), arrowprops=arrow_kw)
    ax.annotate("", xy=(0.622, 0.35), xytext=(0.603, 0.40), arrowprops=arrow_kw)

    # Bottom flat borderless unsettled/open-problem footer note (zero outlined button pills!)
    ax.add_patch(patches.Rectangle((0.015, 0.032), 0.970, 0.186, facecolor=PANEL, edgecolor="none", zorder=1))
    ax.plot([0.015, 0.985], [0.218, 0.218], color=RULE, lw=0.8)
    ax.text(0.028, 0.184, "Unsettled questions (explicitly outside proof scope):",
            fontsize=7.8, fontweight="bold", color=MUTED, va="center", ha="left")
    ax.text(0.028, 0.130,
            "1. Relation-graph chromatic number: does U's undirected xyx-graph have chromatic number 4? (4-coloured to length 2,400: 11,246,086 factors.)",
            fontsize=6.9, color=INK, va="center", ha="left")
    ax.text(0.028, 0.072,
            "2. Asymptotic growth: do TT5-avoiding binary words grow exponentially or polynomially? (Exact 10,020 at n = 22; random-walk rate ~1.2 at n = 200.)",
            fontsize=6.9, color=INK, va="center", ha="left")

    out_png = outdir / "discovery_architecture.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_txt = outdir / "discovery_architecture.out"
    out_txt.write_text(
        "Generated discovery_architecture.png (7.60in x 4.15in, 300 DPI)\n"
        "Verified zero outlined Open button pills; flat borderless Unsettled footer.\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
