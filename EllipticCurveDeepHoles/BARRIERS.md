# External Lean Barriers (`EllipticCurveDeepHoles`)

**Count:** `2` atomic cited classical theorem hypotheses (plus standard linear-algebra parity-check parameters for `C3`–`C4`); `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` custom axioms.

All 7 compared theorems (`C1`–`C7`) are formalized in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) with axioms restricted to `{propext, Classical.choice, Quot.sound}` only. Every self-contained original lemma (finite-field parity, Weierstrass fiber bounds, 2-torsion bound `|E(K)[2]| ≤ 4`, dimension-2 covering radius and fiber-sign classification, ternary counterexample `216 / 18 / 198 / 72`, 3D quotient-pigeonhole covering, syndrome-fiber counting, secant-line double counting and `2A = T` bundle concurrency, involution lower bounds for `(7, 12)` and `(9, 15)`, and the uniform `(5/8) q^3 + O(q^(5/2))` error bound) is proved completely inside Lean.

## Unconditional Compared Theorems (`C1`–`C2`)

- **`C1` (`dim2_deep_holes_and_sign_family`)** and **`C2` (`ternary_dim2_counterexample`)** carry **zero** external hypotheses.

## Atomic Cited Classical Hypotheses

1. **`CoplanarQuadrupleCriterion W H` (used in `C5`: `redundancy_four_M4_exact_group_formula`, alongside `n ≥ 3` and 3-column linear independence of `H`):**
   States that four distinct columns of the redundancy-4 parity-check matrix `H` are linearly dependent if and only if their four points in `D` sum to `T = ∑_{P ∈ D} P` in the elliptic curve group `E(K)`.
   - **Mathematical source:** Identification `E ≃ Pic⁰(E)` (`P ↦ [(P) - (O)]`) and Galois descent for rational principal divisors on an elliptic curve over `F_q` (standard textbook theorem, e.g., J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, Ch. III Prop. 3.4 / Cor. 3.5; applied to `L(kO)` with `k = n - 4` in the companion manuscript).
   - **Barrier reason:** Algebraic-geometry Riemann–Roch and `E ≃ Pic⁰(E)` with rational principal-divisor descent for Weierstrass curves over finite fields are not yet in Mathlib `v4.35.0`.
   - **Concrete verification:** Proved directly inside `EllipticCurveDeepHoles/Sanity.lean` for the explicit `4 × 6` parity-check matrix `H4` on `ternaryCurve` (`y² = x³ - x + 1` over `ZMod 3`), where `instantiation_C4_and_C5` uses `C2`'s `216` deep holes with `C4` (`216 = M₄ · 2 · 9`) to derive `M₄ = 12` and applies `C5` to identify `quarticFormula ternaryCurve = 12`.

2. **`HasseBound W` (used in `C6`: `redundancy_four_M4_gt_one`, and `C7`: `redundancy_four_M4_uniform_asymptotic`, alongside odd-characteristic smooth `char ≠ 2` normal form and `n ≥ q + 3` / `N ≥ q + 4`):**
   States the integral form `(n - q)² ≤ 4 q` of Hasse's 1936 bound `|#E(F_q) - (q + 1)| ≤ 2 √q` (`n = |D| = #E(F_q) - 1`).
   - **Mathematical source:** H. Hasse (1936), *Zur Theorie der abstrakten elliptischen Funktionenkörper*, J. Reine Angew. Math. 175; also A. V. Sutherland, MIT 18.783 Lecture Notes 8.
   - **Barrier reason:** Frobenius endomorphism degree / quadratic form positivity on `End(E)` proving Hasse's theorem over arbitrary finite fields is not yet in Mathlib `v4.35.0`.
   - **Concrete verification:** Proved directly inside `EllipticCurveDeepHoles/Sanity.lean` for `ternaryCurve` (`(6 - 3)² = 9 ≤ 12`).

## Primary Target and Inherited Literature

- **Target conjecture and inherited coding constructions:** Jun Zhang and Daqing Wan, *On Deep Holes of Elliptic Curve Codes*, `arXiv:2207.12584v1` (2022), pp. 3–5 (Conjecture 1.4, standing odd-characteristic convention, and Theorem 1.2 distance construction) and Section 4.2, Proposition 4.9 (pp. 15–16, projective $(n+1)$-track syndrome characterization for residue codes); published in *IEEE Trans. Inf. Theory* **69**(7):4498–4506 (2023), `doi:10.1109/TIT.2023.3257320`.
- **Riemann–Roch algebraic geometry code foundation:** Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer (2009), `doi:10.1007/978-3-540-76878-4` (dimension $\dim L(jO) = j$, zero bound for $C_L(D, kO)$, and parity-check matrix specialization).
- **Distinction from new arguments in this package:** The fiber-signed word family and exact $2$-to-$1$ counting at $k = 2$ (`C1`, where the written proof uses fiber-swap Hamming isometries fixing $C_2$ whereas `DimTwo.lean` proves the decisive distance lower bound directly by squaring agreement and injecting matching abscissas into the roots of a cubic polynomial), the explicit ternary witness and algebraic $6^3 = 216$ census (`C2`), the quotient-pigeonhole covering radius and exact $M_3$ strictness (`C3`–`C4`), the projective secant double-counting and concurrent $2A = T$ bundle classification (`C5`, requiring `n ≥ 3`, 3-column independence, and `CoplanarQuadrupleCriterion W H`), and the involution lower bounds at $(7, 12)$ and $(9, 15)$ plus uniform $|\Phi(E) - \frac{5}{8}q^3| \le 16 q^{5/2}$ bound for $\Phi(E) = \texttt{quarticFormula}\ W$ on odd-characteristic smooth `char ≠ 2` normal-form curves with $n \ge q + 3$ ($N \ge q + 4$) satisfying `HasseBound W` (`C6`–`C7`, transferring to $M_4$ under `C5`'s hypotheses) are original proofs formalized in this package. Both the passage from an arbitrary chosen origin and divisor-space codes $C_L(D, 2O), C_L(D, 3O)$ to the normal-form coordinate spans $\langle 1, x \rangle, \langle 1, x, y \rangle$ at $k = 2$ and the universal specialization to Zhang–Wan's evaluation codes $C_L(D, kO)$ at redundancies $r \in \{3, 4\}$ are written classical bridges using odd-characteristic normal-form reduction, Riemann–Roch, and divisor arguments.

## Linear-Code Parity-Check Parameters (`C3`, `C4`)

- `C3` (`redundancy_three_deep_holes_and_strictness`) and `C4` (`redundancy_four_deep_holes_characterization`) take an explicit full-rank parity-check matrix `H` (`3 × n` or `4 × n`), `(r - 1)`-column linear independence (`hcol2` / `hcol3`), and a codimension-1 extension `Cext ≥ ker H` of distance `≥ r - 1` (`hdist`), capturing the elementary linear-code consequences of Riemann–Roch (Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, `doi:10.1007/978-3-540-76878-4`: `dim L(jO) = j` and the degree-zero zero bound for `L(kO)`). All hypotheses are discharged concretely on `ternaryCurve` in `EllipticCurveDeepHoles/Sanity.lean`.
