# How the Lean proofs follow `proof.md`

Section numbers are those of `proof.md`. File names are in the folder `EllipticCurveDeepHoles/`.
Each row of a table names one step of `proof.md` and the Lean theorem that proves it. The word
`replaced` means that Lean proves the same result, or what the later steps need from it, in another
way. Theorems marked (private) are used inside their file and cannot be cited from outside it.

Notation: `W` is a Weierstrass curve over a finite field `K` with `q` elements, `D` is its set of `n`
affine points, and `O` is its point at infinity. `evalCode W j` is `C_j = C_L(D, jO)`. "Admissible"
means that `K` has odd characteristic, `W` is smooth and `n ≥ q + 3`.

## Cited inputs and limits

- `HasseBound W`, that is `(n - q)² ≤ 4q`, is a cited hypothesis. It is used for `M₄ > 1`, for the
  leading term of `M₄`, and for the failure of the conjecture at `k = n - 4`. The library proves it
  for `y² = x³ - x` over fields with `3^(4d+2)` elements (`hasseBound_cubeCurve`).
- `CoplanarQuadrupleCriterion W H` is a hypothesis of `C5`, which is stated for a general matrix `H`.
  For matrices with kernel `C_{n-4}` the library proves it, so the results for the evaluation codes
  do not assume it.
- `proof.md` starts from a smooth projective curve with a chosen rational point `O`. Lean starts from
  a Weierstrass equation with `O` at infinity. That every elliptic curve with a chosen rational point
  has such an equation is classical and is not formalized.
- Section 5 reports the ternary census, which is proved algebraically in `TernaryWitness.lean`, and the
  instantiations on that curve in `Sanity.lean`. The universal results do not depend on these checks.

## Section 1: distance bound and dimension two

| Step of `proof.md` | Lean |
|---|---|
| `L(jO)` as a space of rational functions | `HasPoleBound` defines it in the function field. `hasPoleBound_iff` identifies it with the subspace `poleSpace W j` of `K[x, y]`, where the pole order at `O` is the degree of the norm to `K[x]`. |
| `dim L(jO) = j` for `j ≥ 1` | `finrank_poleSpace`. Riemann–Roch is replaced by counting the pairs `(p, q)` of polynomials with `p(x) + q(x) y ∈ L(jO)` (`mem_poleSpace_basis_iff`). |
| A nonzero function of `L(jO)` has at most `j` zeros in `D` | `card_zeros_le`. The degree of a principal divisor is replaced by the dimension of `K[x, y] / (f)`. |
| Evaluation is injective on `L(jO)` for `j < n` | `evalMap_injOn_poleSpace`, and `finrank_evalCode` for `dim C_j = j`, `1 ≤ j < n`. |
| `C_{k+1} \ C_k` has `(q - 1) q^k` words | `card_proposedWords_evalCode`, for `k ≥ 1` and `k + 1 < n`. |
| These words have distance at least `n - k - 1` from `C_k` | `codeDist_evalCode_ge`. |
| Completing the square | `squareForm_isElliptic`, `squareEquiv` and `evalCode_squareForm`: the codes of `W` and of `squareForm W` agree after a relabelling of the coordinates. |
| Pole orders of `x` and `y` | `natDegree_norm_coordinate_x`, `natDegree_norm_coordinate_y`. |
| `1, x` and `1, x, y` are bases of `L(2O)` and `L(3O)` | `poleSpace_two` and `poleSpace_three` prove that they span. With `finrank_poleSpace` they are bases. `evalCode_two` and `evalCode_three` give the coordinate spans `C₂` and `C₃` of `C1`. |
| At most three one-point fibers, and `s ≥ 2` | `card_zeroY_le_three`, `two_le_card_pairedAbscissas`. |
| The radius of `C₂` is at most `n - 3`, by two equal slopes | `codeDist_codeC2_le`. |
| The radius is `n - 3` | `dim2_deep_holes_and_sign_family` (`C1`). |
| Interchanging coordinates in a two-point fiber carries proposed deep holes to signed words | `replaced`. `signWord_agree_card_le_three` shows directly that a signed word with `c ≠ 0` agrees with a word of `C₂` in at most three coordinates, and `signWord_dist_ge` gives the distance. |
| A signed word determines `a`, `b`, `c` and the signs up to a common change of sign | `signWord_eq_iff`. |
| The number of signed words | `card_signFamily`. |
| The proposed words are the signed words with constant sign | `proposedWords_eq_const_sign`, `card_proposedWords_C2_C3`. |
| Failure at `k = 2`, with a positive lower bound on the number of missed words | `C1` for the coordinate spans, `evalCode_dim_two` for `C_L(D, 2O)` and `C_L(D, 3O)`. |
| The ternary example | `ternaryCurve_isElliptic`, `ternary_card_affinePt` and `ternary_dim2_counterexample` (`C2`). |

## Section 2: syndromes for `r = 3` and `r = 4`

| Step of `proof.md` | Lean |
|---|---|
| A parity-check matrix of `C_{n-r}` | `exists_parityCheck` for existence. The theorems hold for every `r × n` matrix with kernel `C_{n-r}`, and `mulVec_surjective_of_ker_eq` proves its full rank. |
| The distance of `w` is the least number of columns that combine to `H w` | `replaced` by the cases that are used: `codeDist_ker_le_one_iff`, `codeDist_ker_le_two_iff` and `codeDist_ker_le_three_of_span`. |
| Any `r - 1` columns are independent | `linearIndependent_cols_of_ker_eq`. |
| In the plane, any vector is a combination of two columns | `exists_span_two_in_dim_three`. |
| For `r = 4`, the quotient by one column and the upper bound three | `redundancy_four_deep_holes_characterization` (`C4`), which applies `exists_span_two_in_dim_three` to the quotient. |
| Radius, avoidance criteria, and the proposed words are deep | `C3` and `C4`. |
| Every direction gives `(q - 1) q^k` words | `card_words_mapping_to_projSet`. |
| The proposed words occupy one direction | `replaced` by the count in `card_proposedWords_codim_one`. |
| `n ≤ 2q` and `M₃ = q² + q + 1 - n > 1` | `card_affinePt_le_two_mul_q` and `redundancy_three_deep_holes_and_strictness` (`C3`). |
| The results for the evaluation codes | `evalCode_redundancy_three` and `evalCode_redundancy_four`, where all hypotheses of `C3` and `C4` on the matrix and on `C_{k+1}` are proved. |

## Section 3: counting the secants

| Step of `proof.md` | Lean |
|---|---|
| Four columns are dependent exactly when a nonzero codeword is supported on `B` | `not_linearIndependent_colVec_iff`. |
| The zeros force the whole divisor of the function | `replaced` by the second part of `card_zeros_le`: a function with as many zeros in `D` as its pole order generates the ideal of these points. |
| `E ≃ Pic⁰(E)`, and a function defined over the base field | `replaced`. `sum_toPoint_eq_zero_iff` uses the injective map from `E(K)` to the class group of `K[x, y]` in Mathlib. `sum_eq_zero_of_vanishing` and `exists_vanishing_of_sum_eq_zero` state the result for functions over `K`. |
| Four columns are coplanar exactly when their points sum to `T` | `coplanarQuadrupleCriterion_of_ker_eq`, for every matrix with kernel `C_{n-4}`. |
| A secant has `q - 1` points other than its two columns | `card_openSecant` (private). |
| Two secants with a common endpoint meet only there | `disjoint_openSecant_of_not_disjoint` (private). |
| Two secants with disjoint endpoints meet exactly when their sums add to `T` | `inter_openSecant_nonempty_iff` and `inter_openSecant_subsingleton` (private). |
| Pairs of a fixed sum form a matching | `disjoint_of_same_pairSum` (private). |
| For `2A ≠ T`, the number of ordered disjoint choices of a pair of sum `A` and a pair of sum `T - A` is `h_A h_{T-A} - j_{A,T-A}` | `card_disjoint_pairs_of_sums` (private). |
| For `2A = T` the secants of sum `A` pass through one point | `bundle_concurrent` (private). The argument about six columns in a plane is replaced by a linear relation among four columns whose points do not sum to `T`. |
| The formula for `M₄` | `redundancy_four_M4_exact_group_formula` (`C5`), and `evalCode_redundancy_four` for the evaluation codes. |

## Section 4: strictness and leading term

| Step of `proof.md` | Lean |
|---|---|
| Both corrections are nonnegative | `quarticTwiceCorrection_nonneg`, `quarticBundleCorrection_nonneg`. |
| `B_q(n) > 1` for `q ≥ 25` | `quarticBase_gt_one_of_ge_25` (private), from `HasseBound`. |
| `B_q(n)` decreases with `n` | `replaced` by `quarticBase_gt_one_of_bound` (private): if `B_q(U) > 1` and `n ≤ U`, then `B_q(n) > 1`. |
| The table of values, and 59 and 78 | `quarticBase_table`. |
| The involution `P ↦ A - P` has at most four fixed points | `card_double_eq_le_four`. |
| The bounds for `h_A` | `two_mul_pairSumCount_eq_card_good`, `n_sub_five_le_two_mul_pairSumCount` and `two_mul_pairSumCount_le_n`. |
| At least `N - 4` indices with `2A ≠ T`, and `j_{A,T-A} ≤ n` | `card_nonInv_bounds`, `commonEndpointCount_le_n`. |
| The cases `(7, 12)` and `(9, 15)`, and `M₄ > 1` | `redundancy_four_M4_gt_one` (`C6`) for the group formula, `evalCode_redundancy_four_strict` for `M₄` and for a positive number of missed words. |
| `M₄ = (5/8) q³ + O(q^(5/2))` | `redundancy_four_M4_uniform_asymptotic` (`C7`) for the group formula, with the constant 16, and `evalCode_redundancy_four_strict` for `M₄`. |
| `y² = x³ - x` has four points over `𝔽₃` | `card_affinePt_cubeCurve_three`. |
| It has `(1 + √q)²` points for `q = 3^(4d+2)` | `card_affinePt_cubeCurve_eq`. The Frobenius endomorphism is replaced by a quadratic Gauss sum, which gives `(n - q)² = 4q` (`sq_card_affinePt_cubeCurve_sub`). The number of points is divisible by eight (`eight_dvd_natCard_point_cubeCurve`), which decides the sign. |
| These curves satisfy the point bound, so the parameter range is unbounded | `card_add_three_le_cubeCurve`, `admissible_curves_unbounded`. |

## The conjecture

`conjecture_fails` combines the sections. For every admissible Weierstrass curve it proves
`DH(C_k) ≠ C_{k+1} \ C_k` at `k = 2`, at `k = n - 3` and, if `HasseBound W` holds, at `k = n - 4`.
