#!/usr/bin/env python3
"""Generate Figure 3: Exact avoidability threshold, fragment-minimality of TT5,
and avoiding-word growth curves (exact + clearly labeled random-walk estimates).
"""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A12"
GREEN = "#1E6B45"
MUTED = "#4A5568"
RULE = "#A6BCCB"
INK = "#1A1A1A"

# Exact longest avoiding binary word lengths from threshold.out / deaths.log
BAR_DATA = [
    (r"$TT_3$", 16, "#9CC2DE"),
    (r"$C_3$ (cyclic)", 16, "#9CC2DE"),
    (r"$TT_4$", 46, "#5D96C1"),
    (r"$T_{4,1}$", 46, "#5D96C1"),
    (r"$T_{4,2}$", 50, "#5D96C1"),
    (r"$T_{4,3}$", 50, "#5D96C1"),
    (r"$TT_5 - e_{01}$", 46, "#2B6A94"),
    (r"$TT_5 - e_{02}$", 50, "#2B6A94"),
    (r"$TT_5 - e_{03}$", 50, "#2B6A94"),
    (r"$TT_5 - e_{04}$", 74, "#1B4F72"),
    (r"$TT_5 - e_{12}$", 46, "#2B6A94"),
    (r"$TT_5 - e_{13}$", 49, "#2B6A94"),
    (r"$TT_5 - e_{14}$", 50, "#2B6A94"),
    (r"$TT_5 - e_{23}$", 46, "#2B6A94"),
    (r"$TT_5 - e_{24}$", 48, "#2B6A94"),
    (r"$TT_5 - e_{34}$", 46, "#2B6A94"),
]

# Exact avoiding-word counts by length (from deaths.log / compute.py)
TT4_COUNTS = [
    2, 4, 6, 10, 16, 24, 36, 56, 80, 116, 170, 226, 302, 364, 414, 448,
    488, 490, 514, 536, 526, 534, 520, 508, 496, 496, 450, 434, 398, 370,
    352, 344, 284, 260, 242, 224, 206, 200, 158, 136, 126, 108, 98, 84, 24, 4,
]

TT5_MINUS_04_COUNTS = [
    2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 170, 240, 332, 426, 532, 616,
    706, 778, 874, 946, 1014, 1074, 1116, 1172, 1218, 1262, 1262, 1266,
    1256, 1252, 1270, 1256, 1200, 1148, 1134, 1124, 1144, 1116, 1086, 1064,
    1052, 968, 870, 796, 704, 652, 564, 456, 362, 300, 264, 228, 216, 220,
    228, 224, 208, 204, 216, 220, 208, 204, 204, 220, 220, 200, 196, 208,
    136, 84, 52, 20, 8, 4,
]

TT5_EXACT_22 = [
    2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 174, 254, 378, 554, 802, 1168,
    1700, 2450, 3502, 4992, 7094, 10020,
]

# Knuth random-walk estimates from threshold.out (clearly plotted as hollow markers, NOT joined to exact counts)
KNUTH_EST = [
    (10, 1.2e2),
    (20, 5.0e3),
    (30, 1.3e5),
    (40, 2.3e6),
    (60, 3.2e8),
    (80, 2.5e10),
    (100, 1.4e12),
    (120, 9.1e12),
    (140, 1.4e15),
    (160, 2.6e15),
    (180, 4.6e16),
    (200, 3.0e17),
]


def main() -> int:
    outdir = Path(__file__).resolve().parent
    fig = plt.figure(figsize=(6.85, 3.55), dpi=300, facecolor="white")

    ax_a = fig.add_axes([0.14, 0.13, 0.34, 0.77])
    ax_b = fig.add_axes([0.58, 0.13, 0.40, 0.77])

    # Panel A: Longest avoiding binary word length
    for idx, (lab, val, col) in enumerate(BAR_DATA):
        ax_a.barh(idx, val, height=0.68, color=col, edgecolor="none", zorder=3)
        ax_a.text(val + 1.8, idx, str(val), va="center", ha="left",
                  fontsize=6.8, color=INK)

    y_inf = len(BAR_DATA)
    ax_a.barh(y_inf, 88, height=0.72, color=GREEN, edgecolor="none", zorder=3)
    ax_a.annotate("", xy=(104, y_inf), xytext=(86, y_inf),
                  arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.38",
                                  color=GREEN, lw=1.8), zorder=4)
    ax_a.text(44, y_inf, r"$\infty$ ($U$ avoids $TT_5$)", va="center", ha="center",
              fontsize=7.2, fontweight="bold", color="white", zorder=5)

    ylabels = [r[0] for r in BAR_DATA] + [r"$TT_5$ (all 10)"]
    ax_a.set_yticks(range(len(ylabels)))
    ax_a.set_yticklabels(ylabels, fontsize=6.9, color=INK)
    ax_a.invert_yaxis()
    ax_a.set_xlim(0, 108)
    ax_a.set_xticks([0, 25, 50, 75, 100])
    ax_a.tick_params(axis="x", labelsize=7.4, colors=MUTED)
    ax_a.set_xlabel("Longest avoiding binary word", fontsize=8.0, color=INK)
    ax_a.grid(axis="x", linestyle=":", color="#D5DDE5", lw=0.6, zorder=0)
    ax_a.spines["top"].set_visible(False)
    ax_a.spines["right"].set_visible(False)
    ax_a.spines["left"].set_color(RULE)
    ax_a.spines["bottom"].set_color(RULE)
    ax_a.set_title("A.  Threshold & fragment-minimality", loc="left",
                   fontsize=8.6, fontweight="bold", color=DARK_NAVY, pad=6)

    # Panel B: Log-scale avoiding word counts vs length n
    ax_b.plot(range(1, len(TT4_COUNTS) + 1), TT4_COUNTS,
              color=MUTED, lw=1.5, ls="--", label=r"$TT_4$ (exact; dies at $47$)")
    ax_b.plot(range(1, len(TT5_MINUS_04_COUNTS) + 1), TT5_MINUS_04_COUNTS,
              color="#5D96C1", lw=1.5, label=r"$TT_5 - e_{04}$ (exact; dies at $75$)")
    ax_b.plot(range(1, len(TT5_EXACT_22) + 1), TT5_EXACT_22,
              color=GREEN, lw=2.0, label=r"$TT_5$ (exact, $n \leq 22$)")
    ax_b.plot([x for x, _ in KNUTH_EST], [y for _, y in KNUTH_EST],
              "o", mfc="white", mec=NAVY, mew=1.2, ms=4.2,
              label=r"$TT_5$ (random-walk est.)")

    ax_b.set_yscale("log")
    ax_b.set_xlim(0, 210)
    ax_b.set_ylim(1, 5e18)
    ax_b.set_xlabel("Binary word length $n$", fontsize=8.0, color=INK)
    ax_b.set_ylabel("Avoiding binary words of length $n$", fontsize=8.0, color=INK)
    ax_b.tick_params(labelsize=7.4, colors=MUTED)
    ax_b.grid(True, which="major", linestyle=":", color="#D5DDE5", lw=0.6, zorder=0)
    ax_b.legend(fontsize=6.6, frameon=True, facecolor="white", edgecolor="#D5DDE5",
                loc="upper left")
    ax_b.spines["top"].set_visible(False)
    ax_b.spines["right"].set_visible(False)
    ax_b.spines["left"].set_color(RULE)
    ax_b.spines["bottom"].set_color(RULE)
    ax_b.set_title("B.  Avoiding-word counts by length", loc="left",
                   fontsize=8.6, fontweight="bold", color=DARK_NAVY, pad=6)

    out_png = outdir / "threshold_and_growth.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_txt = outdir / "threshold_and_growth.out"
    out_txt.write_text(
        "Generated threshold_and_growth.png (6.85in x 3.55in, 300 DPI)\n"
        "Panel A: 16 finite bars (16..74) + TT5 infinite bar\n"
        "Panel B: Exact counts TT4 (n=1..46), TT5-04 (n=1..74), TT5 (n=1..22), Knuth estimates (n=10..200)\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
