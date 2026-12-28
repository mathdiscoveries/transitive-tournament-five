#!/usr/bin/env python3
"""Generate Figure 2: Construction of b5 and U = tau(b5), plus shortest-prefix
occurrences of C3 (len 7), TT3 (len 9), and TT4 (len 13) in U.
"""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A12"
GREEN = "#1E6B45"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"

LETTER_BG = ["#D9EAF7", "#A3CBE6", "#649EC7", "#2B6A94", "#163A54"]
LETTER_FG = [INK, INK, "white", "white", "white"]

F_B5 = ("01", "23", "4", "21", "0")
TAU = ("01", "1001", "0110", "1", "0")


def apply_morph(w: str, m: tuple[str, ...]) -> str:
    return "".join(m[int(c)] for c in w)


def draw_panel_a(ax: plt.Axes) -> None:
    """Left panel: iterates of f^k(0) -> b5 and tau-expansion to U[0..36]."""
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    ax.text(0.0, 0.98, r"A.  Fixed point $b_5 = f^\omega(0)$ and $U = \tau(b_5)$",
            fontsize=8.6, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    rows = ["0"]
    for _ in range(5):
        rows.append(apply_morph(rows[-1], F_B5))

    cell_w = 0.043
    cell_h = 0.064
    x0 = 0.13
    y_top = 0.855

    for k, row in enumerate(rows):
        y = y_top - k * 0.084
        ax.text(0.005, y + cell_h / 2, f"$f^{k}(0)$", fontsize=7.8, color=MUTED,
                va="center", ha="left")
        for i, ch in enumerate(row):
            c = int(ch)
            rect = patches.Rectangle((x0 + i * cell_w, y), cell_w - 0.004, cell_h,
                                     facecolor=LETTER_BG[c], edgecolor="white", lw=0.6)
            ax.add_patch(rect)
            ax.text(x0 + i * cell_w + (cell_w - 0.004) / 2, y + cell_h / 2, ch,
                    fontsize=7.2, fontweight="bold", color=LETTER_FG[c],
                    ha="center", va="center")
        ax.text(x0 + len(row) * cell_w + 0.012, y + cell_h / 2, f"len {len(row)}",
                fontsize=7.2, color=MUTED, va="center", ha="left")

    # Divider and tau mapping on first 14 letters of b5 -> 36 bits of U
    ax.plot([0.005, 0.98], [0.382, 0.382], color=RULE, lw=0.8)
    ax.text(0.005, 0.342, r"Apply $\tau$: $0\!\to\!01,\ 1\!\to\!1001,\ 2\!\to\!0110,\ 3\!\to\!1,\ 4\!\to\!0$",
            fontsize=7.7, color=DARK_NAVY, fontweight="bold", va="center", ha="left")

    b14 = rows[5][:14]
    u_blocks = [TAU[int(ch)] for ch in b14]
    total_bits = sum(len(b) for b in u_blocks)  # 36
    bw = 0.96 / total_bits
    bx = 0.010

    y_b = 0.222
    y_u = 0.118
    bh = 0.072
    cur = bx
    for ch, blk in zip(b14, u_blocks):
        c = int(ch)
        w = len(blk) * bw
        rect_b = patches.Rectangle((cur, y_b), w - 0.004, bh,
                                   facecolor=LETTER_BG[c], edgecolor=DARK_NAVY, lw=0.5)
        ax.add_patch(rect_b)
        ax.text(cur + (w - 0.004) / 2, y_b + bh / 2, ch,
                fontsize=7.3, fontweight="bold", color=LETTER_FG[c],
                ha="center", va="center")

        rect_u = patches.Rectangle((cur, y_u), w - 0.004, bh,
                                   facecolor=TINT, edgecolor=LETTER_BG[max(c, 2)], lw=0.7)
        ax.add_patch(rect_u)
        ax.text(cur + (w - 0.004) / 2, y_u + bh / 2, blk,
                fontsize=6.5, family="monospace", fontweight="bold", color=INK,
                ha="center", va="center")
        cur += w

    ax.text(0.010, 0.068, r"$U[0..36] = \mathtt{011001011010011010010100110101100101}$",
            fontsize=6.9, color=INK, va="center", ha="left")
    ax.text(0.010, 0.022, "First 200 bits of $U$: 99 zeros and 101 ones.",
            fontsize=7.1, color=MUTED, va="center", ha="left")


def draw_panel_b(ax: plt.Axes) -> None:
    """Right panel: shortest-prefix occurrences of C3 (7), TT3 (9), TT4 (13) in U."""
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    ax.text(0.0, 0.98, r"B.  Shortest occurrences in $U$ ($C_3$, $TT_3$, $TT_4$)",
            fontsize=8.6, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    u13 = "0110010110100"

    def draw_rows(y_start: float, header: str, n: int, frags: list[tuple[str, int, int, int]]) -> float:
        ax.text(0.01, y_start, header, fontsize=7.8, fontweight="bold", color=NAVY, va="top", ha="left")
        cw = 0.052
        ch = 0.048
        x_bits = 0.29
        # Place index ticks cleanly below header with zero overlap
        y_ticks = y_start - 0.062
        for i in range(n):
            ax.text(x_bits + i * cw + (cw - 0.004) / 2, y_ticks, str(i + 1),
                    fontsize=6.0, color=MUTED, ha="center", va="bottom")
        y = y_ticks - ch - 0.010
        for label, pos, lx, ly in frags:
            ax.text(0.01, y + ch / 2, label, fontsize=7.0, family="monospace",
                    color=INK, va="center", ha="left")
            for i in range(n):
                if pos <= i < pos + lx or pos + lx + ly <= i < pos + 2 * lx + ly:
                    fc, fg, ec = NAVY, "white", DARK_NAVY
                elif pos + lx <= i < pos + lx + ly:
                    fc, fg, ec = "#F6D58E", INK, GOLD
                else:
                    fc, fg, ec = PANEL, MUTED, "#D5DDE5"
                r = patches.Rectangle((x_bits + i * cw, y), cw - 0.004, ch,
                                      facecolor=fc, edgecolor=ec, lw=0.6)
                ax.add_patch(r)
                ax.text(x_bits + i * cw + (cw - 0.004) / 2, y + ch / 2, u13[i],
                        fontsize=7.0, family="monospace", fontweight="bold",
                        color=fg, ha="center", va="center")
            y -= 0.058
        return y - 0.012

    y_cur = 0.905
    y_cur = draw_rows(
        y_cur,
        r"$TT_3$ in $U[0..9]$ ($A{=}0,\ B{=}1,\ C{=}01$):",
        9,
        [
            ("ABA=0|1|0", 4, 1, 1),
            ("ACA=0|01|0", 3, 1, 2),
            ("BCB=1|01|1", 5, 1, 2),
        ],
    )
    y_cur = draw_rows(
        y_cur,
        r"$TT_4$ in $U[0..13]$ (add $D{=}10$):",
        13,
        [
            ("ADA=0|10|0", 9, 1, 2),
            ("BDB=1|10|1", 7, 1, 2),
            ("CDC=01|10|01", 0, 2, 2),
        ],
    )

    # Legend & contrast note
    leg_y = 0.168
    ax.add_patch(patches.Rectangle((0.01, leg_y), 0.032, 0.034, facecolor=NAVY, edgecolor=DARK_NAVY, lw=0.6))
    ax.text(0.052, leg_y + 0.017, "outer $X$ blocks", fontsize=7.2, color=INK, va="center")
    ax.add_patch(patches.Rectangle((0.36, leg_y), 0.032, 0.034, facecolor="#F6D58E", edgecolor=GOLD, lw=0.6))
    ax.text(0.402, leg_y + 0.017, "inner $Y$ block", fontsize=7.2, color=INK, va="center")

    box = patches.FancyBboxPatch((0.01, 0.022), 0.97, 0.112,
                                 boxstyle="round,pad=0.008,rounding_size=0.015",
                                 facecolor="#EAF5EF", edgecolor=GREEN, lw=0.9)
    ax.add_patch(box)
    ax.text(0.028, 0.098, r"$C_3$ in $U[0..7]$ ($A{=}0, B{=}01, C{=}10$); $TT_4$ in $U[0..13]$.",
            fontsize=7.1, color=INK, va="center", ha="left")
    ax.text(0.028, 0.052, r"Yet NO fifth block $E$ extends $TT_4$ to $TT_5$ in $U$.",
            fontsize=7.2, fontweight="bold", color=GREEN, va="center", ha="left")


def main() -> int:
    outdir = Path(__file__).resolve().parent
    fig = plt.figure(figsize=(7.2, 3.8), dpi=300, facecolor="white")

    ax_a = fig.add_axes([0.01, 0.02, 0.46, 0.95])
    ax_b = fig.add_axes([0.51, 0.02, 0.48, 0.95])

    draw_panel_a(ax_a)
    draw_panel_b(ax_b)

    out_png = outdir / "morphism_and_prefixes.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_txt = outdir / "morphism_and_prefixes.out"
    out_txt.write_text(
        "Generated morphism_and_prefixes.png (7.20in x 3.80in, 300 DPI)\n"
        "Panel A: f^0(0)..f^5(0) and tau(b5[0..14]) -> U[0..36]\n"
        "Panel B: Exact shortest-prefix occurrences of TT3 (len 9) and TT4 (len 13) in U\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
