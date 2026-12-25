"""Generate Section 5 empirical multiplicity growth plot (fig_multiplicity.png).

Print size: 6.50 in x 2.15 in at 300 DPI.
(a) Exact M_3 and M_4 on maximal odd-prime elliptic curves (p = 3..23) vs Conjecture 1.4 (= 1).
(b) Exponential k = 2 fiber-sign multiplicity 2^(s-1) vs Conjecture 1.4 (= 1).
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
import numpy as np


OUT = Path(__file__).resolve().parent / 'fig_multiplicity.png'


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


def find_max_curves():
    rows = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        best = None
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
            if best is None or len(pts) > len(best[2]):
                best = (a, b, pts)
        a, b, pts = best
        n = len(pts)
        x_counts = Counter(x for x, _ in pts)
        s = sum(1 for c in x_counts.values() if c == 2)
        m3 = p * p + p + 1 - n
        m4 = m4_exact(p, a, pts)
        rows.append((p, n, s, m3, m4))
    return rows


def main():
    plt.rcParams.update({
        'font.family': 'serif',
        'font.size': 8.5,
        'axes.titlesize': 9.0,
        'axes.labelsize': 8.5,
        'legend.fontsize': 7.4,
        'xtick.labelsize': 8.0,
        'ytick.labelsize': 8.0,
        'axes.spines.top': False,
        'axes.spines.right': False,
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })

    rows = find_max_curves()
    ps = np.array([r[0] for r in rows])
    m3s = np.array([r[3] for r in rows])
    m4s = np.array([r[4] for r in rows])
    fib_mult = np.array([2 ** (r[2] - 1) for r in rows])
    p_cont = np.linspace(5.0, 23.5, 200)
    asymp = 0.625 * p_cont**3 - 1.25 * p_cont**2.5

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.50, 2.15))

    ax1.semilogy(ps, m4s, 'D-', color='#1d4ed8', lw=1.8, ms=4.5, label=r'Exact $M_4$ ($r=4$)')
    ax1.semilogy(p_cont, asymp, '--', color='#60a5fa', lw=1.2, label=r'$\frac{5}{8}q^3 - \frac{5}{4}q^{5/2}$')
    ax1.semilogy(ps, m3s, 's-', color='#0f766e', lw=1.7, ms=4.2, label=r'Exact $M_3$ ($r=3$)')
    ax1.axhline(1.0, color='#dc2626', lw=1.6, ls=':', label=r'Conj. 1.4 ($1$ dir.)')
    ax1.annotate(
        r'$p=3$: $M_4=12$', xy=(3, 12), xytext=(2.7, 520), fontsize=7.5, color='#1e3a8a',
        arrowprops=dict(arrowstyle='->', color='#1e3a8a', lw=0.9),
    )
    m4_str = f'{m4s[-1]:,}'.replace(',', '{,}')
    ax1.annotate(
        f'$p=23$: $M_4={m4_str}$', xy=(23, m4s[-1]), xytext=(14.0, 14000), fontsize=7.5, color='#1e3a8a',
        arrowprops=dict(arrowstyle='->', color='#1e3a8a', lw=0.9),
    )
    ax1.set_xlim(2.0, 24.5)
    ax1.set_ylim(0.55, 40000)
    ax1.set_xlabel(r'Field size $q=p$ (maximal curve)')
    ax1.set_ylabel(r'Projective directions (log)')
    ax1.set_title(r'(a) High-dimension failure ($r=3, 4$)')
    ax1.legend(loc='lower right', bbox_to_anchor=(0.99, 0.05), fontsize=6.4, labelspacing=0.22, borderpad=0.28, frameon=True, framealpha=0.95, edgecolor='#e2e8f0')
    ax1.grid(True, which='both', alpha=0.2, lw=0.5)

    ax2.semilogy(ps, fib_mult, 'o-', color='#7c3aed', lw=1.8, ms=4.5, label=r'Fiber-sign ratio $2^{s-1}$')
    ax2.axhline(1.0, color='#dc2626', lw=1.6, ls=':', label=r'Conj. 1.4 ratio ($1$)')
    for p_val, mult_val, s_val, xy_txt in [
        (3, fib_mult[0], rows[0][2], (3.0, 120.0)),
        (13, fib_mult[4], rows[4][2], (6.4, 3400.0)),
        (23, fib_mult[-1], rows[-1][2], (14.2, 13000.0)),
    ]:
        m_str = f'{mult_val:,}'.replace(',', '{,}')
        ax2.annotate(
            f'$p={p_val}$ ($s={s_val}$)\n$2^{{{s_val-1}}}={m_str}$',
            xy=(p_val, mult_val), xytext=xy_txt, fontsize=7.4, color='#5b21b6',
            arrowprops=dict(arrowstyle='->', color='#5b21b6', lw=0.9),
        )
    ax2.set_xlim(2.0, 24.5)
    ax2.set_ylim(0.55, max(fib_mult) * 7.5)
    ax2.set_xlabel(r'Field size $q=p$ (maximal curve)')
    ax2.set_ylabel(r'Multiplicity above $|C_3 \setminus C_2|$')
    ax2.set_title(r'(b) Low-dimension exponential failure ($k=2$)')
    ax2.legend(loc='lower right', bbox_to_anchor=(0.99, 0.05), fontsize=6.8, labelspacing=0.24, borderpad=0.28, frameon=True, framealpha=0.95, edgecolor='#e2e8f0')
    ax2.grid(True, which='both', alpha=0.2, lw=0.5)

    fig.tight_layout(pad=0.6)
    fig.savefig(OUT, dpi=300, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    main()
