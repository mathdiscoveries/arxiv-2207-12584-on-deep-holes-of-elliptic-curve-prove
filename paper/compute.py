"""Hermetic exact-arithmetic computations for
arxiv-2207-12584-on-deep-holes-of-elliptic-curve-prove."""

# Standard Library
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt

# First Party
from ouropen_emit import Emitter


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


def quartic_formula_components(p, a, pts):
    def add(left, right):
        return add_points(p, a, left, right)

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
    assert twice % 2 == 0
    corr1 = twice // 2
    m4 = base + corr1 + bundle
    return base, corr1, bundle, m4


def direct_p3_avoiding_count(p, pts):
    """Count projective points in P^3(F_p) avoiding all secant lines through
    columns of a 4 x n parity-check matrix of C_L(D, (n-4)O)."""
    n = len(pts)
    # Build basis of L((n-4)O) = {1, x, y, x^2, x y, x^3, ...} of size n - 4.
    # For odd p and short Weierstrass curve y^2 = x^3 + a x + b, pole orders
    # at O are 0, 2, 3, 4, 5, ..., i.e. 1, x, y, x^2, xy, x^3, x^2 y, ...
    k = n - 4
    basis_fns = []
    if k >= 1:
        basis_fns.append(lambda x, y: 1)
    pole = 2
    while len(basis_fns) < k:
        if pole % 2 == 0:
            deg = pole // 2
            basis_fns.append(lambda x, y, d=deg: pow(x, d, p))
        else:
            deg = (pole - 3) // 2
            basis_fns.append(lambda x, y, d=deg: (pow(x, d, p) * y) % p)
        pole += 1
    # Row-reduce generator matrix G (k x n) over F_p and extract nullspace H (4 x n).
    mat = [[fn(x, y) % p for x, y in pts] for fn in basis_fns]
    pivots = []
    row = 0
    for col in range(n):
        piv = None
        for r in range(row, k):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        inv = pow(mat[row][col], -1, p)
        mat[row] = [(v * inv) % p for v in mat[row]]
        for r in range(k):
            if r != row and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [(mat[r][c] - fac * mat[row][c]) % p for c in range(n)]
        pivots.append(col)
        row += 1
    assert len(pivots) == k
    free_cols = [c for c in range(n) if c not in pivots]
    assert len(free_cols) == 4
    # Construct 4 x n parity-check matrix H with rows indexed by free_cols.
    h_rows = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for r_idx, pc in enumerate(pivots):
            vec[pc] = (-mat[r_idx][fc]) % p
        h_rows.append(vec)
    cols = [tuple(h_rows[r][c] for r in range(4)) for c in range(n)]

    def norm_p3(v):
        for z in v:
            if z % p != 0:
                inv = pow(z % p, -1, p)
                return tuple((u * inv) % p for u in v)
        raise ValueError('zero vector')

    covered = set()
    for u in cols:
        covered.add(norm_p3(u))
    for i in range(n):
        u = cols[i]
        for j in range(i + 1, n):
            v = cols[j]
            for lam in range(1, p):
                w = tuple((u[t] + lam * v[t]) % p for t in range(4))
                covered.add(norm_p3(w))
    return p**3 + p**2 + p + 1 - len(covered)


def main():
    e = Emitter()

    # 1. Exact exhaustive verification on E / F_3: y^2 = x^3 - x + 1.
    p3 = 3
    pts3 = [
        (x, y)
        for x, y in product(range(p3), repeat=2)
        if (y * y - (x**3 - x + 1)) % p3 == 0
    ]
    n3 = len(pts3)
    c2 = {
        tuple((a + b * x) % p3 for x, _ in pts3)
        for a, b in product(range(p3), repeat=2)
    }
    c3 = {
        tuple((a + b * x + c * y) % p3 for x, y in pts3)
        for a, b, c in product(range(p3), repeat=3)
    }
    all_words = list(product(range(p3), repeat=n3))
    dists = {
        w: min(sum(u != v for u, v in zip(w, cw)) for cw in c2)
        for w in all_words
    }
    rho3 = max(dists.values())
    deep_holes_3 = {w for w, d in dists.items() if d == rho3}
    proposed_3 = c3 - c2
    missed_3 = deep_holes_3 - proposed_3
    witness_3 = tuple(
        ((-y) % p3 if x == 0 else y) for x, y in pts3
    )
    sign_fam_3 = {
        tuple(
            (a + b * x + c * (1 if eps[x] else -1) * y) % p3
            for x, y in pts3
        )
        for a, b, c in product(range(p3), repeat=3)
        if c != 0
        for eps in product((False, True), repeat=p3)
    }
    b3, c1_3, c2_3, m4_3 = quartic_formula_components(p3, (-1) % p3, pts3)
    m4_3_direct = direct_p3_avoiding_count(p3, pts3)
    m3_3 = p3 * p3 + p3 + 1 - n3

    e.check('f3_exhaustive_counts', len(all_words) == 729 and rho3 == 3)
    e.check(
        'f3_witness_is_missed_deep_hole',
        witness_3 == (2, 1, 1, 2, 1, 2)
        and witness_3 in deep_holes_3
        and witness_3 not in c3,
    )
    e.check(
        'f3_sign_family_subset',
        sign_fam_3 <= deep_holes_3 and proposed_3 <= sign_fam_3,
    )
    e.check(
        'f3_k2_r4_coincidence',
        m4_3 == m4_3_direct
        and len(deep_holes_3) == m4_3 * (p3 - 1) * (p3**2),
    )

    e.emit('f3_total_words', len(all_words), fmt=',')
    e.emit('f3_deep_holes', len(deep_holes_3), fmt=',')
    e.emit('f3_proposed', len(proposed_3), fmt=',')
    e.emit('f3_missed', len(missed_3), fmt=',')
    e.emit('f3_sign_family', len(sign_fam_3), fmt=',')
    e.emit('f3_sign_missed', len(sign_fam_3 - proposed_3), fmt=',')
    e.emit('f3_non_sign_missed', len(deep_holes_3 - sign_fam_3), fmt=',')
    e.emit('f3_m3', m3_3, fmt=',', auxiliary=True)
    e.emit('f3_base', b3, fmt=',', auxiliary=True)
    e.emit('f3_corr1', c1_3, fmt=',', auxiliary=True)
    e.emit('f3_corr2', c2_3, fmt=',', auxiliary=True)
    e.emit('f3_m4', m4_3, fmt=',')
    e.emit('f3_missed_ratio', len(missed_3) // len(proposed_3), fmt=',', auxiliary=True)

    # 2. Small-q B_q(n_*) table (q <= 25) and involution rescue bounds.
    small_qs = (3, 5, 7, 9, 11, 13, 17, 19, 23, 25)
    bq_map = {}
    nstar_map = {}
    for q in small_qs:
        n_star = q + isqrt(4 * q)
        bq = q**3 + q**2 + q + 1 - n_star - (q - 1) * comb(n_star, 2)
        bq_map[q] = bq
        nstar_map[q] = n_star
        e.emit(f'nstar_q{q}', n_star, fmt=',', auxiliary=(q == 25))
        e.emit(f'bq_q{q}', bq, fmt=',', auxiliary=(q == 25))
    b7_11 = 7**3 + 7**2 + 7 + 1 - (nstar_map[7] - 1) - (7 - 1) * comb(nstar_map[7] - 1, 2)
    b9_14 = 9**3 + 9**2 + 9 + 1 - (nstar_map[9] - 1) - (9 - 1) * comb(nstar_map[9] - 1, 2)
    e.emit('bq_q7_n11', b7_11, fmt=',')
    e.emit('bq_q9_n14', b9_14, fmt=',')

    def involution_corr1_lb(n_val):
        h_min = (n_val - 4) // 2
        nb_min = n_val + 1 - 4
        return (nb_min * (h_min * h_min - n_val)) // 2

    inv_lb_7 = involution_corr1_lb(nstar_map[7])
    inv_lb_9 = involution_corr1_lb(nstar_map[9])
    e.emit('inv_corr1_lb_q7', inv_lb_7, fmt=',')
    e.emit('inv_corr1_lb_q9', inv_lb_9, fmt=',')
    e.emit('m4_lb_q7', bq_map[7] + inv_lb_7, fmt=',')
    e.emit('m4_lb_q9', bq_map[9] + inv_lb_9, fmt=',')
    e.check(
        'small_q_rescue_positive',
        b7_11 > 1 and b9_14 > 1 and (bq_map[7] + inv_lb_7) > 1 and (bq_map[9] + inv_lb_9) > 1,
    )

    # 3. Exhaustive census over all admissible short Weierstrass models for p in {3,5,7,11,13}.
    census_counts = {}
    direct_checked = 0
    all_formula_gt_one = True
    all_within_16 = True
    for p in (3, 5, 7, 11, 13):
        cnt = 0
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
            cnt += 1
            _, _, _, m4 = quartic_formula_components(p, a, pts)
            if m4 <= 1:
                all_formula_gt_one = False
            if (8 * m4 - 5 * (p**3)) ** 2 > (128**2) * (p**5):
                all_within_16 = False
            if p <= 11:
                m4_dir = direct_p3_avoiding_count(p, pts)
                assert m4 == m4_dir, (p, a, b, m4, m4_dir)
                direct_checked += 1
        census_counts[p] = cnt
        e.emit(f'census_models_p{p}', cnt, fmt=',')

    total_census = sum(census_counts.values())
    e.emit('census_models_total', total_census, fmt=',')
    e.emit('census_direct_p3_checked', direct_checked, fmt=',')
    e.check('census_all_m4_gt_one', all_formula_gt_one)
    e.check('census_all_within_16_bound', all_within_16)
    e.check('census_direct_p3_matches_group_formula', direct_checked == sum(census_counts[p] for p in (3, 5, 7, 11)))

    # 4. Maximal-point odd-prime benchmark table (p = 3, 5, 7, 11, 13, 17, 19, 23).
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
        missed_lb = (2 ** (s - 1) - 1) * (p - 1) * p * p
        m3 = p * p + p + 1 - n
        base, c1, c2, m4 = quartic_formula_components(p, a, pts)
        ratio = m4 / (p**3)
        err_coeff = abs(m4 - 0.625 * (p**3)) / (p**2.5)
        e.emit(f'max_a_p{p}', a, fmt=',')
        e.emit(f'max_b_p{p}', b, fmt=',')
        e.emit(f'max_n_p{p}', n, fmt=',')
        e.emit(f'max_s_p{p}', s, fmt=',')
        e.emit(f'max_k2_lb_p{p}', missed_lb, fmt=',')
        e.emit(f'max_m3_p{p}', m3, fmt=',')
        e.emit(f'max_base_p{p}', base, fmt=',')
        e.emit(f'max_c1_p{p}', c1, fmt=',')
        e.emit(f'max_c2_p{p}', c2, fmt=',')
        e.emit(f'max_m4_p{p}', m4, fmt=',')
        e.emit(f'max_ratio_p{p}', ratio, fmt='.4f')
        e.emit(f'max_err_p{p}', err_coeff, fmt='.4f')
        if p == 23:
            e.emit('max_k2_mult_p23', 2 ** (s - 1), fmt=',')

    e.save()


if __name__ == '__main__':
    main()
