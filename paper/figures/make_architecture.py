"""Generate the Section 1 Discovery & Proof Architecture diagram (fig_architecture.png).

Print size: 8.80 in x 2.55 in at 300 DPI (scaled to 0.96 textwidth in 2-col layout).
Separates Track 1 unconditional k = 2 (Theorems 1-2) and Track 2 r in {3, 4} (Theorems 3-7)
with compact vertical height and exact Phi(E) vs M_4 attribution.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


OUT = Path(__file__).resolve().parent / 'fig_architecture.png'


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_color='#0f172a'):
    patch = FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.06,rounding_size=0.14',
        facecolor=fc, edgecolor=ec, lw=1.15,
    )
    ax.add_patch(patch)
    ax.text(x + w / 2, y + h - 0.12, title, ha='center', va='top',
            fontsize=8.0, fontweight='bold', color=title_color)
    ax.text(x + w / 2, y + h - 0.46, body, ha='center', va='top',
            fontsize=7.4, color='#1e293b', linespacing=1.26)


def arrow(ax, x0, y0, x1, y1, color='#475569'):
    ax.annotate(
        '', xy=(x1, y1), xytext=(x0, y0),
        arrowprops=dict(arrowstyle='->', color=color, lw=1.35, shrinkA=1, shrinkB=1),
    )


def main():
    plt.rcParams.update({'font.family': 'serif', 'figure.facecolor': 'white'})
    fig, ax = plt.subplots(figsize=(8.80, 2.55))
    ax.set_xlim(0, 16.2)
    ax.set_ylim(0, 4.95)
    ax.axis('off')

    # Top row: Track 1 (k = 2, Unconditional)
    draw_box(
        ax, 0.18, 3.05, 4.86, 1.72,
        r'Track 1: Dimension $k = 2$',
        'Normal form $y^2 = F(x)$ (odd char.)\n'
        r'$s \geq 2$ paired fibers; slope pigeonhole' + '\n'
        r'$\Rightarrow\;\rho(C_2) = n - 3$',
        '#eff6ff', '#3b82f6', '#1e3a8a',
    )
    draw_box(
        ax, 5.65, 3.05, 4.90, 1.72,
        'Theorem 1 (unconditional)',
        r'Fiber swaps preserve $C_2$ and $d_H$' + '\n'
        r'$\Rightarrow\; 2^{s-1}(q-1)q^2$ deep holes' + '\n'
        r'missed $\geq (2^{s-1}-1)(q-1)q^2 > 0$',
        '#eff6ff', '#1d4ed8', '#1e3a8a',
    )
    draw_box(
        ax, 11.15, 3.05, 4.86, 1.72,
        'Theorem 2 (unconditional)',
        r'$E/\mathbb{F}_3:\, y^2 = x^3 - x + 1$ ($n = 6$)' + '\n'
        r'Witness $w^* = (2,1,1,2,1,2) \notin C_3$' + '\n'
        '216 deep holes; 18 prop.; 198 missed',
        '#ecfdf5', '#059669', '#065f46',
    )
    arrow(ax, 5.14, 3.91, 5.55, 3.91, '#1d4ed8')
    arrow(ax, 10.65, 3.91, 11.05, 3.91, '#059669')

    # Bottom row: Track 2 (r = 3, 4)
    draw_box(
        ax, 0.18, 0.90, 4.86, 1.85,
        'Theorems 3–4 (general $H$)',
        r'Syndromes in $\mathbb{P}^{r-1}(\mathbb{F}_q)$, $r \in \{3, 4\}$' + '\n'
        r'Quotient pigeonhole $\Rightarrow \rho = r - 1$' + '\n'
        r'$M_3 = q^2 + q + 1 - n > 1$; $M_4$ secants',
        '#f5f3ff', '#7c3aed', '#4c1d95',
    )
    draw_box(
        ax, 5.65, 0.90, 4.90, 1.85,
        r'Theorem 5 ($H$ with the criterion)',
        r'Four columns dependent iff $\sum P = T$' + '\n'
        r'$2A \neq T$: mult. 2; $2A = T$: $h_A$ bundle' + '\n'
        r'$M_4 = \Phi(E) = B_q(n) + \lfloor \Delta_1/2 \rfloor + \Delta_2$',
        '#f5f3ff', '#7c3aed', '#4c1d95',
    )
    draw_box(
        ax, 11.15, 0.90, 4.86, 1.85,
        'Theorems 6–7 (given Hasse)',
        r'HasseBound: $(n - q)^2 \leq 4q$' + '\n'
        r'Involution rescue at $(7,12)$, $(9,15)$' + '\n'
        r'$\Phi(E) > 1$ ($M_4 = \Phi$ via Thm. 5); $|\Phi - \frac{5}{8}q^3| \leq 16q^{5/2}$',
        '#fffbeb', '#b45309', '#78350f',
    )
    arrow(ax, 5.14, 1.82, 5.55, 1.82, '#7c3aed')
    arrow(ax, 10.65, 1.82, 11.05, 1.82, '#b45309')

    # Flat borderless footer for unsettled scope
    ax.text(
        0.18, 0.34, 'Unsettled', ha='left', va='center',
        fontsize=8.0, fontweight='bold', color='#475569',
        bbox=dict(boxstyle='square,pad=0.22', facecolor='#f1f5f9', edgecolor='none'),
    )
    ax.text(
        2.00, 0.34,
        r'Intermediate dimensions $3 \leq k \leq n - 5$ ($q \geq 5$) and characteristic $2$ remain outside the proved scope.',
        ha='left', va='center', fontsize=7.9, color='#334155',
    )

    fig.tight_layout(pad=0.15)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    main()
