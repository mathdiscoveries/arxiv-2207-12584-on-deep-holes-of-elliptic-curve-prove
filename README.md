# Counterexamples and Deep-Hole Classifications for Elliptic Curve Codes (`EllipticCurveDeepHoles`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization addressing Conjecture 1.4 of Jun Zhang and Daqing Wan (*On Deep Holes of Elliptic Curve Codes*, `arXiv:2207.12584v1`, *IEEE Trans. Inf. Theory* **69**(7):4498–4506, 2023, `doi:10.1109/TIT.2023.3257320`): the 7 compared theorems prove unconditionally the coordinate-span dimension `k = 2` refutation for `C₂ = span{1, x}` vs. `C₃ = span{1, x, y}` across every smooth `char ≠ 2` normal-form elliptic curve with `n ≥ q + 3` (`N = |E(F_q)| ≥ q + 4`, `C1`–`C2`), conditional general parity-check matrix / projective-syndrome classifications at redundancies `r ∈ {3, 4}` (`C3`–`C4`), the exact group formula `M₄ = quarticFormula W` (`C5`, under `n ≥ 3`, 3-column independence, and atomic `CoplanarQuadrupleCriterion`), and the group-formula bounds `1 < Φ(E)` and `|Φ(E) - (5/8)q³| ≤ 16 q^(5/2)` for `Φ(E) = quarticFormula W` on every odd-characteristic smooth `char ≠ 2` normal-form elliptic curve with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound` (`C6`–`C7`, transferring to `M₄` under `C5`'s hypotheses). Passing from an arbitrary chosen origin and divisor-space evaluation codes `C_L(D, 2O), C_L(D, 3O)` to the normal-form coordinate spans `span{1, x}, span{1, x, y}` at `k = 2`, and the universal specialization to Zhang–Wan's evaluation codes `C_L(D, k O)` at redundancies `r ∈ {3, 4}`, are written classical bridges using odd-characteristic normal-form reduction, Riemann–Roch, and divisor arguments (companion manuscript Section 2 and Corollary 8 for `r = 4`).

Companion page: https://mathdiscoveries.org/results/arxiv-2207-12584-on-deep-holes-of-elliptic-curve-prove

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Theorems (`7/7` Lean Core; `7/8` Manuscript Main Claims)

All seven Lean-compared theorems are proved in `Solution.lean` and the audited `EllipticCurveDeepHoles` library modules with zero `sorry`, zero `native_decide`, and only the standard axioms `{propext, Classical.choice, Quot.sound}` across the 75 explicitly listed declarations in [EllipticCurveDeepHoles/Verify.lean](EllipticCurveDeepHoles/Verify.lean). (The companion manuscript tracks 8 main claims: these 7 Lean-verified theorems plus written Corollary 8 combining Theorems 4–6 with classical Riemann–Roch for functional codes.) By design of the Palomar Comparator interface, [Challenge.lean](Challenge.lean) holds 7 intentional `sorry` theorem stubs checked against `Solution.lean` via [comparator.json](comparator.json):

| ID | Declaration | Scope & Hypotheses | Module |
|---|---|---|---|
| `C1` | `dim2_deep_holes_and_sign_family` | Unconditional (`k = 2` coordinate spans `C₂ = span{1, x}`, `C₃ = span{1, x, y}` on smooth `char ≠ 2` normal-form curves with `n ≥ q + 3`; arbitrary-origin / `C_L(D, 2O), C_L(D, 3O)` bridge is written): `s ≥ 2`, `ρ(C₂) = n - 3`, `2^(s-1)(q-1)q²` fiber-signed deep holes, `C₃ \ C₂` as constant-sign subset, `≥ (2^(s-1)-1)(q-1)q² > 0` missed deep holes | [DimTwo.lean](EllipticCurveDeepHoles/DimTwo.lean) |
| `C2` | `ternary_dim2_counterexample` | Unconditional explicit ternary counterexample `y² = x³ - x + 1` over `ZMod 3` (`N = 7`, `n = 6`): witness `(2, 1, 1, 2, 1, 2)`, exact counts `216` deep holes, `18` proposed, `198` missed, `72` fiber-signed | [TernaryWitness.lean](EllipticCurveDeepHoles/TernaryWitness.lean) |
| `C3` | `redundancy_three_deep_holes_and_strictness` | Redundancy `r = 3` (general matrix theorem under explicit surjective parity-check matrix `H`, pairwise column independence, and codimension-1 extension of coset distance `>= 2`): `ρ = 2`, projective syndrome avoidance of columns, `M₃ = q² + q + 1 - n > 1`, exact total `M₃(q-1)q^(n-3)` and missed `(M₃-1)(q-1)q^(n-3) > 0` deep holes | [Syndrome.lean](EllipticCurveDeepHoles/Syndrome.lean) |
| `C4` | `redundancy_four_deep_holes_characterization` | Redundancy `r = 4` (general matrix theorem under explicit surjective parity-check matrix `H`, 3-wise column independence, and codimension-1 extension of coset distance `>= 3`): `ρ = 3`, projective syndrome avoidance of all secant lines `X_P X_Q`, exact total `M₄(q-1)q^(n-4)` and missed `(M₄-1)(q-1)q^(n-4)` deep holes | [Syndrome.lean](EllipticCurveDeepHoles/Syndrome.lean) |
| `C5` | `redundancy_four_M4_exact_group_formula` | Conditional on `n ≥ 3` (`3 ≤ Fintype.card (AffinePt W)`), 3-column independence of `H`, and atomic `CoplanarQuadrupleCriterion W H` (`E ≃ Pic⁰(E)` + Galois descent): `2 ∣ quarticTwiceCorrection W` and `M₄ = quarticFormula W` | [QuarticFormula.lean](EllipticCurveDeepHoles/QuarticFormula.lean) |
| `C6` | `redundancy_four_M4_gt_one` | For every odd-characteristic smooth `char ≠ 2` normal-form elliptic curve `W` with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`: `1 < quarticFormula W` (`Φ(E) > 1`, integer-floored formula without a matrix `H`); transferring to `M₄` uses `C5`'s hypotheses (`n ≥ 3`, 3-column independence, and `CoplanarQuadrupleCriterion W H`) | [StrictAndAsymp.lean](EllipticCurveDeepHoles/StrictAndAsymp.lean) |
| `C7` | `redundancy_four_M4_uniform_asymptotic` | For every odd-characteristic smooth `char ≠ 2` normal-form elliptic curve `W` with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`: `|quarticFormula W - (5/8) q³| ≤ 16 q^(5/2)` (`|Φ(E) - (5/8)q³| ≤ 16 q^(5/2)`, integer-floored formula without a matrix `H`) uniformly; transferring to `M₄` uses `C5`'s hypotheses (`n ≥ 3`, 3-column independence, and `CoplanarQuadrupleCriterion W H`) | [StrictAndAsymp.lean](EllipticCurveDeepHoles/StrictAndAsymp.lean) |

## Repository Structure

- [Challenge.lean](Challenge.lean) — Frozen Palomar specification defining the 32 public domain objects and all 7 compared theorem statements (`C1`–`C7`).
- [Solution.lean](Solution.lean) — Re-exports `EllipticCurveDeepHoles` for Palomar Comparator checking against `Challenge.lean`.
- [EllipticCurveDeepHoles.lean](EllipticCurveDeepHoles.lean) — Root library import hub.
- [EllipticCurveDeepHoles/Defs.lean](EllipticCurveDeepHoles/Defs.lean) — Exact mirror of the 32 domain definitions.
- [EllipticCurveDeepHoles/DimTwo.lean](EllipticCurveDeepHoles/DimTwo.lean) — Finite-field, fiber, 2-torsion, Hamming-distance API, and proof of `C1`.
- [EllipticCurveDeepHoles/TernaryWitness.lean](EllipticCurveDeepHoles/TernaryWitness.lean) — Algebraic fiber-distinctness characterization of the 216 ternary deep holes and proof of `C2`.
- [EllipticCurveDeepHoles/Syndrome.lean](EllipticCurveDeepHoles/Syndrome.lean) — Unified 3D quotient-pigeonhole covering lemma, syndrome-fiber counting, and proofs of `C3`–`C4`.
- [EllipticCurveDeepHoles/QuarticFormula.lean](EllipticCurveDeepHoles/QuarticFormula.lean) — Open-secant double counting, `2A = T` bundle concurrency, and proof of `C5`.
- [EllipticCurveDeepHoles/StrictAndAsymp.lean](EllipticCurveDeepHoles/StrictAndAsymp.lean) — Involution pair-sum bounds and proofs of `C6`–`C7`.
- [EllipticCurveDeepHoles/Sanity.lean](EllipticCurveDeepHoles/Sanity.lean) — Affirmative/negative calibration tests on domain definitions, hypothesis-satisfiability witnesses for all 6 conditional theorems, and concrete instantiations on `ternaryCurve` (combining `C2`'s `216` deep holes with `C4` to derive `M₄ = 12` and applying `C5` to identify `quarticFormula ternaryCurve = 12`).
- [EllipticCurveDeepHoles/Verify.lean](EllipticCurveDeepHoles/Verify.lean) — `#check` and `#print axioms` audit across the 75 explicitly listed theorem and lemma declarations in `EllipticCurveDeepHoles`.
- [EllipticCurveDeepHoles/BARRIERS.md](EllipticCurveDeepHoles/BARRIERS.md) — Documentation of the two atomic cited classical inputs (`CoplanarQuadrupleCriterion`, `HasseBound`) and linear-code parity-check parameters.

## Prior Work and Antecedents

- Jun Zhang and Daqing Wan, *On Deep Holes of Elliptic Curve Codes*, `arXiv:2207.12584v1` (pp. 3–5, Conjecture 1.4), published in *IEEE Trans. Inf. Theory* **69**(7):4498–4506 (2023), `doi:10.1109/TIT.2023.3257320` (Zbl 1542.94258).
- Andrew V. Sutherland, *MIT 18.783 Elliptic Curves, Lecture 8: Hasse's Theorem* (`https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf`, p. 1).
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed., GTM 106, Springer, 2009, `doi:10.1007/978-0-387-09494-6`, Ch. III Prop. 3.4 / Cor. 3.5).
- Henning Stichtenoth, *Algebraic Function Fields and Codes* (2nd ed., GTM 254, Springer, 2009, `doi:10.1007/978-3-540-76878-4`).
- Angela Aguglia, Luca Giuzzi, and Angelo Sonnino, *Near-MDS codes from elliptic curves*, *Des. Codes Cryptogr.* **89**(5):965–972 (2021), `doi:10.1007/s10623-021-00852-0`.
- Massimo Giulietti, *On near-MDS elliptic codes*, `arXiv:math/0211107v1` (2002); published as *On the extendibility of near-MDS elliptic codes*, *Appl. Algebra Engrg. Comm. Comput.* **15**(1):1–11 (2004).
- Qi Cheng and Elizabeth Murray, *On deciding deep holes of Reed-Solomon codes*, TAMC 2007, LNCS **4484**, Springer (2007), pp. 296–305, `doi:10.1007/978-3-540-72504-6_27`.
- Jun Zhang, Daqing Wan, and Krishna Kaipa, *Deep holes of projective Reed-Solomon codes*, *IEEE Trans. Inf. Theory* **66**(4):2392–2401 (2020), `doi:10.1109/TIT.2019.2940962`.
- Yang Li, Shixin Zhu, and Zhonghua Sun, *Covering Radii and Deep Holes of Two Classes of Extended Twisted GRS Codes and Their Applications*, *IEEE Trans. Inf. Theory* **71**(5):3516–3530 (2025), `doi:10.1109/TIT.2025.3541799` (related GRS deep-hole literature; metadata/abstract checked, full text not read).
- Yang Li, Zhenliang Lu, San Ling, and Kwok-Yan Lam, *A framework for constructing non-GRS MDS-NMDS codes from deep holes and its application*, `arXiv:2605.12133` (2026) (related non-GRS deep-hole construction; metadata/abstract checked, full text not read).
- Weijun Fang, Jingke Xu, and Ruiqi Zhu, *Deep holes of twisted Reed-Solomon codes*, *Finite Fields Appl.* **108** (2025), 102680, `doi:10.1016/j.ffa.2025.102680` (related twisted Reed-Solomon deep-hole study; metadata/abstract checked, full text not read).
- Zhang Jun and Zhou Haiyan, *The Deep Hole Problem of Generalized Reed-Solomon Codes*, *Sci. Sin. Math.* **53**(11):1409 (2023), `doi:10.1360/ssm-2023-0118` (related GRS deep-hole survey; metadata/abstract checked, full text not read).

## Build and Verification

```bash
lake build EllipticCurveDeepHoles EllipticCurveDeepHoles.Sanity EllipticCurveDeepHoles.Verify Solution
```

This repository is prepared for Palomar Comparator preflight checking against `Challenge.lean` and `comparator.json`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
