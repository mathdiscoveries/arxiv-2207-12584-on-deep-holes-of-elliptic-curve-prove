"""Generate the dedicated page-1 wide hero banner (hero_ec_deep_holes.png).

Print size: 6.51 in x 1.82 in at 300 DPI (1:1 scale, >= 8 pt true print text).
Three horizontal panels:
  (A) k = 2 fiber swap on y^2 = x^3 - x + 1 over F_3: 18 proposed vs 216 deep holes
  (B) r = 4 projective secant avoidance in P^3(F_q): 2A != T crossings, 2A = T bundle, avoiding dir.
  (C) M_4 / q^3 converging toward 5/8 = 0.625 across odd primes p = 3..23 vs Zhang-Wan 1/q^3 -> 0
"""

# Standard Library
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np


OUT = Path(__file__).resolve().parent / 'hero_ec_deep_holes.png'


def add_points(p, a, left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x != u:
        slope = (v - y) * pow(u - x, -1, p) % p
    elif (y + v) % p:
        slope = (3 * x * x + a) * pow(2 * y, -1, p) % p
    else:
        return None
    z = (slope * slope - x - u) % p
    return z, (slope * (x - z) - y) % p


def m4_exact(p, a, pts):
    def add(u, v):
        return add_points(p, a, u, v)

    total = None
    for pt in pts:
        total = add(total, pt)
    pairs = Counter(add(u, v) for u, v in combinations(pts, 2))
    n = len(pts)
    base = p**3 + p**2 + p + 1 - n - (p - 1) * comb(n, 2)
    incident = {v: {add(v, w) for w in pts if w != v} for v in pts}
    twice = 0
    bundle = 0
    for pt in [None] + pts:
        if add(pt, pt) == total:
            bundle += max(0, pairs[pt] - 1)
        else:
            neg = None if pt is None else (pt[0], (-pt[1]) % p)
            other = add(total, neg)
            common = sum(
                pt in sums and other in sums for sums in incident.values()
            )
            twice += pairs[pt] * pairs[other] - common
    return base + twice // 2 + bundle


def prime_ratios():
    ps = [3, 5, 7, 11, 13, 17, 19, 23]
    min_r = []
    max_r = []
    for p in ps:
        min_best = None
        max_best = None
        for a, b in product(range(p), repeat=2):
            if (4 * a**3 + 27 * b**2) % p == 0:
                continue
            pts = [
                (x, y)
                for x, y in product(range(p), repeat=2)
                if (y * y - x**3 - a * x - b) % p == 0
            ]
            if len(pts) < p + 3:
                continue
            if min_best is None or len(pts) < len(min_best[2]):
                min_best = (a, b, pts)
            if max_best is None or len(pts) > len(max_best[2]):
                max_best = (a, b, pts)
        min_r.append(m4_exact(p, min_best[0], min_best[2]) / (p**3))
        max_r.append(m4_exact(p, max_best[0], max_best[2]) / (p**3))
    return np.array(ps), np.array(min_r), np.array(max_r)


def main():
    plt.rcParams.update({
        'font.family': 'serif',
        'font.size': 8.0,
        'axes.titlesize': 8.4,
        'axes.labelsize': 7.8,
        'xtick.labelsize': 7.4,
        'ytick.labelsize': 7.4,
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(6.51, 1.66), gridspec_kw={'width_ratios': [1.0, 1.18, 1.18]}
    )

    # Panel A: F_3 k=2 fiber swap
    for x in (0, 1, 2):
        col = '#dc2626' if x == 0 else '#64748b'
        lw = 1.6 if x == 0 else 1.0
        ax1.plot([x, x], [1, 2], color=col, lw=lw, alpha=0.55, zorder=1)
    ax1.annotate(
        '', xy=(0, 1.86), xytext=(0, 1.14),
        arrowprops=dict(arrowstyle='<->', color='#dc2626', lw=1.4),
    )
    xs = [0, 0, 1, 1, 2, 2]
    ys = [1, 2, 1, 2, 1, 2]
    cols = ['#dc2626', '#dc2626', '#1d4ed8', '#1d4ed8', '#1d4ed8', '#1d4ed8']
    ax1.scatter(xs, ys, s=36, c=cols, edgecolors='white', lw=0.8, zorder=3)
    ax1.text(0.14, 1.50, 'swap\n$x=0$', color='#b91c1c', fontsize=7.4, va='center')
    ax1.text(
        1.0, 0.44, '216 deep holes\n(18 prop.; 198 missed)',
        ha='center', va='center', fontsize=7.1, color='#0f172a',
        bbox=dict(boxstyle='round,pad=0.20', facecolor='#f8fafc', edgecolor='#cbd5e1', lw=0.7),
    )
    ax1.set_xlim(-0.42, 2.45)
    ax1.set_ylim(0.10, 2.38)
    ax1.set_xticks([0, 1, 2])
    ax1.set_yticks([1, 2])
    ax1.set_xlabel(r'$x \in \mathbb{F}_3$', labelpad=1)
    ax1.set_ylabel(r'$y$', labelpad=1)
    ax1.set_title(r'(A) $k=2$ fiber swaps ($E/\mathbb{F}_3$)', pad=3)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel B: P^3 secant avoidance schematic (clean non-overlapping 2-line captions)
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 10)
    ax2.axis('off')
    ax2.set_title(r'(B) $r=4$ secants in $\mathbb{P}^3(\mathbb{F}_q)$', pad=3)
    box = FancyBboxPatch(
        (0.2, 0.25), 9.6, 9.35, boxstyle='round,pad=0.15',
        facecolor='#f8fafc', edgecolor='#cbd5e1', lw=0.8,
    )
    ax2.add_patch(box)
    # Multiplicity-2 crossing (left)
    ax2.plot([1.0, 4.1], [3.2, 7.6], color='#64748b', lw=1.1)
    ax2.plot([1.1, 4.2], [7.5, 3.3], color='#64748b', lw=1.1)
    ax2.scatter([1.0, 4.1, 1.1, 4.2], [3.2, 7.6, 7.5, 3.3], s=18, color='#1d4ed8', zorder=4)
    ax2.scatter([2.6], [5.4], s=26, color='#d97706', zorder=5)
    ax2.text(2.55, 1.55, '$2A \\neq T$\n(mult. 2)', ha='center', va='center',
             fontsize=7.2, color='#92400e', linespacing=1.15)
    # Concurrent bundle (right)
    cx, cy = 7.45, 5.5
    for dx, dy in [(-1.35, 1.9), (-0.35, 2.2), (1.15, 1.85)]:
        ax2.plot([cx - dx, cx + dx], [cy - dy, cy + dy], color='#7c3aed', lw=1.05, alpha=0.82)
    ax2.scatter([cx], [cy], s=28, color='#7c3aed', zorder=5)
    ax2.text(7.45, 1.55, '$2A = T$\n($h_A$-bundle)', ha='center', va='center',
             fontsize=7.2, color='#5b21b6', linespacing=1.15)
    # Avoiding deep-hole direction
    ax2.scatter([4.6], [8.65], s=50, marker='*', color='#0f766e', zorder=6)
    ax2.text(5.1, 8.65, r'avoiding $M_4$', va='center', fontsize=7.4, fontweight='bold', color='#0f766e')

    # Panel C: M_4 / q^3 convergence to 5/8
    ps, min_r, max_r = prime_ratios()
    ax3.axhline(0.625, color='#0f766e', ls='--', lw=1.2, label=r'limit $5/8$')
    ax3.plot(ps, min_r, 'o-', color='#1d4ed8', lw=1.5, ms=3.5, label=r'min $n = p+3$')
    ax3.plot(ps, max_r, 's-', color='#7c3aed', lw=1.4, ms=3.3, label=r'Hasse max')
    ax3.plot(ps, 1.0 / (ps**3), ':', color='#dc2626', lw=1.4, label=r'Conj. 1.4 ($1/q^3$)')
    ax3.set_xlim(2.2, 24.0)
    ax3.set_ylim(-0.03, 0.72)
    ax3.set_yticks([0.0, 0.25, 0.50, 0.625])
    ax3.set_yticklabels(['0', '0.25', '0.5', '5/8'])
    ax3.set_xlabel(r'Odd prime $q = p$', labelpad=1)
    ax3.set_ylabel(r'$M_4 / q^3$', labelpad=1)
    ax3.set_title(r'(C) Asymptotic density $M_4/q^3$', pad=3)
    ax3.legend(
        loc='lower center', bbox_to_anchor=(0.55, 0.07), ncol=2,
        fontsize=5.8, frameon=True, framealpha=0.95,
        handlelength=1.1, handletextpad=0.35, columnspacing=0.65,
        borderpad=0.22, labelspacing=0.16,
    )
    ax3.grid(True, alpha=0.22, lw=0.5)
    ax3.spines['top'].set_visible(False)
    ax3.spines['right'].set_visible(False)

    fig.tight_layout(pad=0.5, w_pad=0.8)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    main()
