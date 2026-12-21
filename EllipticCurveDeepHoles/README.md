# `EllipticCurveDeepHoles` Module Guide

This library contains the Lean 4 (`v4.35.0`) formalization of all 7 compared theorems (`C1`–`C7`) addressing Zhang–Wan Conjecture 1.4 (`arXiv:2207.12584v1`, *IEEE Trans. Inf. Theory* **69**(7):4498–4506, 2023, `doi:10.1109/TIT.2023.3257320`): unconditional `k = 2` refutation for coordinate spans `C₂ = span{1, x}` and `C₃ = span{1, x, y}` on smooth `char ≠ 2` normal-form curves with `n ≥ q + 3` (`N ≥ q + 4`, `C1`–`C2`), conditional general parity-check matrix / projective-syndrome classifications at redundancies `r ∈ {3, 4}` (`C3`–`C4`), the exact group formula `M₄ = Φ(E)` under `n ≥ 3`, 3-column independence, and atomic `CoplanarQuadrupleCriterion` (`C5`), and the group-formula bounds `1 < Φ(E)` and `|Φ(E) - (5/8)q³| ≤ 16 q^(5/2)` on odd-characteristic smooth `char ≠ 2` normal-form curves with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound` (`C6`–`C7`, transferring to `M₄` under `C5`'s hypotheses). Identifying `C₂, C₃` with divisor-space codes `C_L(D, 2O), C_L(D, 3O)` for an arbitrary chosen origin at `k = 2`, and the universal specialization to Zhang–Wan's evaluation codes `C_L(D, k O)` at redundancies `r ∈ {3, 4}`, are written classical bridges using odd-characteristic normal-form reduction, Riemann–Roch, and divisor arguments.

- `Defs.lean` — 32 public definitions mirroring `Challenge.lean`.
- `DimTwo.lean` — Field/curve lemmas (`three_le_card_field`, `odd_card_field`, `card_affinePt_le_two_mul_q`, `card_twoTorsion_le_four`), Hamming-distance API, and `C1` (`dim2_deep_holes_and_sign_family`).
- `TernaryWitness.lean` — Unconditional `C2` (`ternary_dim2_counterexample`) via algebraic fiber-distinctness characterization of the 216 deep holes of `C₂` on `y² = x³ - x + 1` over `ZMod 3`.
- `Syndrome.lean` — Unified 3D quotient-pigeonhole covering (`exists_span_two_in_dim_three`), syndrome-fiber counting, `C3` (`redundancy_three_deep_holes_and_strictness`), and `C4` (`redundancy_four_deep_holes_characterization`).
- `QuarticFormula.lean` — Open-secant double counting, `2A = T` bundle concurrency, and `C5` (`redundancy_four_M4_exact_group_formula`).
- `StrictAndAsymp.lean` — Involution bounds on `pairSumCount` and `C6`–`C7` (`redundancy_four_M4_gt_one`, `redundancy_four_M4_uniform_asymptotic`).
- `Sanity.lean` — Domain calibration tests and hypothesis-satisfiability witnesses plus concrete instantiations of all 6 conditional theorems on `ternaryCurve`.
- `Verify.lean` — `#check` and `#print axioms` audit across the 75 explicitly listed theorem and lemma declarations in `EllipticCurveDeepHoles`.
- `BARRIERS.md` — Summary of the two atomic classical hypotheses (`CoplanarQuadrupleCriterion`, `HasseBound`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
