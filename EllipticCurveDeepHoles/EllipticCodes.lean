/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DivisorSum
public import EllipticCurveDeepHoles.StrictAndAsymp
import EllipticCurveDeepHoles.QuarticFormula
import EllipticCurveDeepHoles.Syndrome
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The compared theorems for the evaluation codes `C_L(D, kO)`

Let `W` be a smooth curve in `char ≠ 2` normal form over a field of odd characteristic with `q`
elements, with point `O` at infinity and `n ≥ q + 3` affine points. This file proves the hypotheses
of `C3`, `C4` and `C5` for the code `C_L(D, kO)` and an arbitrary matrix with that kernel, and states
the results for these codes.

* `evalCode_dim_two`: `k = 2`.
* `evalCode_redundancy_three`: `k = n - 3`, with `M₃ = q² + q + 1 - n > 1`.
* `evalCode_redundancy_four`: `k = n - 4`, with `M₄ = quarticFormula W`.
* `evalCode_redundancy_four_strict`: `M₄ > 1`, `|M₄ - (5/8) q³| ≤ 16 q^(5/2)` and a positive number of
  missed deep holes at `k = n - 4`, if `W` also satisfies the cited `HasseBound`.
* `evalCode_redundancy_four_refutation`: the exact number of missed deep holes at
  `k = n - 4` and the failure of the conjecture there, under `HasseBound`.
* `quarticBase_table`: the numerical values of Section 4 of the written proof.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped LinearAlgebra.Projectivization

namespace EllipticCurveDeepHoles

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Fewer than `r` columns at distinct points are independent, for an `r × n` matrix with kernel
`C_L(D, (n - r) O)`. -/
theorem linearIndependent_cols_of_ker_eq (W : WeierstrassCurve K) {r m : ℕ}
    (hr : r ≤ Fintype.card (AffinePt W)) (hm : m < r) (H : Matrix (Fin r) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - r))
    (e : Fin m → AffinePt W) (he : Function.Injective e) :
    LinearIndependent K (fun i => colVec H (e i)) := by
  by_contra hcon
  obtain ⟨w, hw, hw0, hout⟩ := (not_linearIndependent_colVec_iff H e he).mp hcon
  rw [hH] at hw
  have h1 := hammingDist_evalCode_ge W hw (Submodule.zero_mem _) hw0
  have h2 : hammingDist w 0 ≤ m := by
    unfold hammingDist
    calc _ ≤ (Finset.univ.image e).card := by
          refine Finset.card_le_card fun P hP => ?_
          rw [Finset.mem_image]
          by_contra hne
          refine (Finset.mem_filter.mp hP).2 (hout P ?_)
          rintro ⟨i, hi⟩
          exact hne ⟨i, Finset.mem_univ _, hi⟩
      _ ≤ m := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := e)
  omega

omit [DecidableEq K] in
lemma mulVec_surjective_of_ker_eq (W : WeierstrassCurve K) {r : ℕ}
    (hr : r < Fintype.card (AffinePt W)) (hr0 : 0 < r) (H : Matrix (Fin r) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - r)) :
    Function.Surjective H.mulVec := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [hH, finrank_evalCode W (by omega) (by omega), Module.finrank_fintype_fun_eq_card] at h
  have h2 : LinearMap.range H.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; omega
  exact LinearMap.range_eq_top.mp h2

/-- A parity-check matrix of `C_L(D, (n - r) O)` with `r` rows exists for `0 < r < n`. -/
theorem exists_parityCheck (W : WeierstrassCurve K) {r : ℕ}
    (hr : r < Fintype.card (AffinePt W)) (hr0 : 0 < r) :
    ∃ H : Matrix (Fin r) (AffinePt W) K,
      LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - r) := by
  let C := evalCode W (Fintype.card (AffinePt W) - r)
  have h := Submodule.finrank_quotient_add_finrank C
  rw [finrank_evalCode W (by omega) (by omega), Module.finrank_fintype_fun_eq_card] at h
  let φ : ((AffinePt W → K) ⧸ C) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let L : (AffinePt W → K) →ₗ[K] (Fin r → K) := φ.toLinearMap.comp C.mkQ
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  have hL : (LinearMap.toMatrix' L).mulVecLin = L := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  rw [hL, LinearMap.ker_comp, LinearEquiv.ker, ← LinearMap.ker, Submodule.ker_mkQ]

/-- `C_{k+1} \ C_k` has `(q - 1) q^k` words for `1 ≤ k` and `k + 1 < n`. -/
theorem card_proposedWords_evalCode (W : WeierstrassCurve K) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 < Fintype.card (AffinePt W)) :
    (proposedWords (evalCode W k) (evalCode W (k + 1))).card =
      (Fintype.card K - 1) * Fintype.card K ^ k := by
  obtain ⟨H, hH⟩ := exists_parityCheck W (r := Fintype.card (AffinePt W) - k)
    (by omega) (by omega)
  have hs := mulVec_surjective_of_ker_eq W (by omega) (by omega) H hH
  have e : Fintype.card (AffinePt W) - (Fintype.card (AffinePt W) - k) = k := by omega
  rw [e] at hH
  have h := card_proposedWords_codim_one (by omega) H hs (evalCode W (k + 1))
    (by rw [hH]; exact evalCode_mono W (by omega))
    (by rw [hH, finrank_evalCode W hk (by omega), finrank_evalCode W (by omega) hkn])
  rwa [hH, e] at h

/-- The radius, the signed family of deep holes and its size, and the lower bound on missed words
from `C1`, for the codes `C_L(D, 2O)` and `C_L(D, 3O)` of a smooth curve in `char ≠ 2` normal form
over a field of odd characteristic with `n ≥ q + 3`. The constant-sign description of the proposed
words and their number follow from `C1` with `evalCode_two` and `evalCode_three`. -/
theorem evalCode_dim_two (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    2 ≤ (pairedAbscissas W).card ∧
    coveringRadius (evalCode W 2) = Fintype.card (AffinePt W) - 3 ∧
    signFamily W ⊆ deepHoles (evalCode W 2) ∧
    (signFamily W).card =
      2 ^ ((pairedAbscissas W).card - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 ∧
    (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 ≤
      (deepHoles (evalCode W 2) \ proposedWords (evalCode W 2) (evalCode W 3)).card ∧
    0 < (deepHoles (evalCode W 2) \ proposedWords (evalCode W 2) (evalCode W 3)).card := by
  rw [evalCode_two, evalCode_three]
  have h := dim2_deep_holes_and_sign_family hodd W hN
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `C3` for the codes `C_k = C_L(D, kO)` and `C_{k+1}` with `k = n - 3`, for a smooth curve in
`char ≠ 2` normal form over a field of odd characteristic with `n ≥ q + 3` and any `3 × n` matrix
with kernel `C_k`. The rank, column and extension hypotheses of `C3` are proved. -/
theorem evalCode_redundancy_three (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 3) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 3)) :
    let n := Fintype.card (AffinePt W)
    let q := Fintype.card K
    coveringRadius (evalCode W (n - 3)) = 2 ∧
    (∀ w : AffinePt W → K, IsDeepHole (evalCode W (n - 3)) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR3 H) ∧
    (avoidingPointsR3 H).card = q ^ 2 + q + 1 - n ∧
    1 < (avoidingPointsR3 H).card ∧
    proposedWords (evalCode W (n - 3)) (evalCode W (n - 2)) ⊆ deepHoles (evalCode W (n - 3)) ∧
    (deepHoles (evalCode W (n - 3))).card =
      (avoidingPointsR3 H).card * (q - 1) * q ^ (n - 3) ∧
    (deepHoles (evalCode W (n - 3)) \
        proposedWords (evalCode W (n - 3)) (evalCode W (n - 2))).card =
      ((avoidingPointsR3 H).card - 1) * (q - 1) * q ^ (n - 3) ∧
    0 < (deepHoles (evalCode W (n - 3)) \
      proposedWords (evalCode W (n - 3)) (evalCode W (n - 2))).card := by
  have hq := three_le_card_field hodd
  have hn3 : Fintype.card (AffinePt W) - 3 + 1 = Fintype.card (AffinePt W) - 2 := by omega
  have h := redundancy_three_deep_holes_and_strictness hodd W hN H
    (mulVec_surjective_of_ker_eq W (by omega) (by omega) H hH)
    (fun P Q hPQ => by
      have h := linearIndependent_cols_of_ker_eq W (m := 2) (by omega) (by omega) H hH ![P, Q]
        (by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
      convert h using 1
      funext i; fin_cases i <;> rfl)
    (evalCode W (Fintype.card (AffinePt W) - 2))
    (by rw [hH]; exact evalCode_mono W (by omega))
    (by rw [hH, finrank_evalCode W (by omega) (by omega), finrank_evalCode W (by omega) (by omega),
      hn3])
    (fun w hw hw' => by
      rw [hH] at hw' ⊢
      have := codeDist_evalCode_ge W (by rwa [hn3]) hw'
      omega)
  rw [hH] at h
  exact h

/-- `C4` and `C5` for the codes `C_k = C_L(D, kO)` and `C_{k+1}` with `k = n - 4`, for a smooth
curve in `char ≠ 2` normal form over a field of odd characteristic with `n ≥ q + 3` and any `4 × n`
matrix with kernel `C_k`. The rank, column and extension hypotheses and
`CoplanarQuadrupleCriterion` are proved. -/
theorem evalCode_redundancy_four (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 4)) :
    let n := Fintype.card (AffinePt W)
    let q := Fintype.card K
    coveringRadius (evalCode W (n - 4)) = 3 ∧
    (∀ w : AffinePt W → K, IsDeepHole (evalCode W (n - 4)) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR4 H) ∧
    proposedWords (evalCode W (n - 4)) (evalCode W (n - 3)) ⊆ deepHoles (evalCode W (n - 4)) ∧
    (deepHoles (evalCode W (n - 4))).card =
      (avoidingPointsR4 H).card * (q - 1) * q ^ (n - 4) ∧
    (deepHoles (evalCode W (n - 4)) \
        proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card =
      ((avoidingPointsR4 H).card - 1) * (q - 1) * q ^ (n - 4) ∧
    (2 : ℤ) ∣ quarticTwiceCorrection W ∧
    ((avoidingPointsR4 H).card : ℤ) = quarticFormula W := by
  have hq := three_le_card_field hodd
  have hn3 : Fintype.card (AffinePt W) - 4 + 1 = Fintype.card (AffinePt W) - 3 := by omega
  have hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R] := fun P Q R hPQR => by
    have h := linearIndependent_cols_of_ker_eq W (m := 3) (by omega) (by omega) H hH ![P, Q, R]
      (injective_of_card_three hPQR)
    convert h using 1
    funext i; fin_cases i <;> rfl
  have h := redundancy_four_deep_holes_characterization hodd W hN H
    (mulVec_surjective_of_ker_eq W (by omega) (by omega) H hH) hcol3
    (evalCode W (Fintype.card (AffinePt W) - 3))
    (by rw [hH]; exact evalCode_mono W (by omega))
    (by rw [hH, finrank_evalCode W (by omega) (by omega), finrank_evalCode W (by omega) (by omega),
      hn3])
    (fun w hw hw' => by
      rw [hH] at hw' ⊢
      have := codeDist_evalCode_ge W (by rwa [hn3]) hw'
      omega)
  have h5 := redundancy_four_M4_exact_group_formula W (by omega) H hcol3
    (coplanarQuadrupleCriterion_of_ker_eq W H hH)
  rw [hH] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h5.1, h5.2⟩

/-- `C6` and `C7` for the avoiding count `M₄` of any `4 × n` matrix with kernel `C_L(D, (n - 4) O)`,
and the resulting missed deep holes, for a smooth curve in `char ≠ 2` normal form over a field of
odd characteristic with `n ≥ q + 3` that satisfies `HasseBound`. -/
theorem evalCode_redundancy_four_strict (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) (H : Matrix (Fin 4) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 4)) :
    let n := Fintype.card (AffinePt W)
    1 < (avoidingPointsR4 H).card ∧
    |((avoidingPointsR4 H).card : ℝ) - (5 / 8 : ℝ) * (Fintype.card K : ℝ) ^ 3| ≤
      16 * (Fintype.card K : ℝ) ^ ((5 : ℝ) / 2) ∧
    0 < (deepHoles (evalCode W (n - 4)) \
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card := by
  have hq := three_le_card_field hodd
  have h := evalCode_redundancy_four hodd W hN H hH
  have hM := h.2.2.2.2.2.2
  have h1 : 1 < (avoidingPointsR4 H).card := by
    have := redundancy_four_M4_gt_one hodd W hN hhasse
    rw [← hM] at this
    exact_mod_cast this
  refine ⟨h1, ?_, ?_⟩
  · have := redundancy_four_M4_uniform_asymptotic hodd W hN hhasse
    rw [← hM] at this
    exact_mod_cast this
  · refine lt_of_lt_of_eq ?_ h.2.2.2.2.1.symm
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)

/-- The number of deep holes of `C_L(D, (n - 4) O)` missed by `C_L(D, (n - 3) O)`, and the failure
of Conjecture 1.4 at `k = n - 4`, for a smooth curve in `char ≠ 2` normal form over a field of odd
characteristic with `n ≥ q + 3` that satisfies `HasseBound`. The conclusion about the code names no
parity-check matrix. -/
theorem evalCode_redundancy_four_refutation (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    let n := Fintype.card (AffinePt W)
    let q := Fintype.card K
    1 < quarticFormula W ∧
    (∀ H : Matrix (Fin 4) (AffinePt W) K,
      LinearMap.ker H.mulVecLin = evalCode W (n - 4) →
        ((avoidingPointsR4 H).card : ℤ) = quarticFormula W) ∧
    ((deepHoles (evalCode W (n - 4)) \
        proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card : ℤ) =
      (quarticFormula W - 1) * ((q : ℤ) - 1) * (q : ℤ) ^ (n - 4) ∧
    0 < (deepHoles (evalCode W (n - 4)) \
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card ∧
    deepHoles (evalCode W (n - 4)) ≠
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3)) := by
  have hq := three_le_card_field hodd
  obtain ⟨H, hH⟩ := exists_parityCheck W (r := 4) (by omega) (by omega)
  have h := evalCode_redundancy_four hodd W hN H hH
  have hs := evalCode_redundancy_four_strict hodd W hN hhasse H hH
  refine ⟨redundancy_four_M4_gt_one hodd W hN hhasse,
    fun H' hH' => (evalCode_redundancy_four hodd W hN H' hH').2.2.2.2.2.2, ?_, hs.2.2,
    fun he => ?_⟩
  · have hc : 1 ≤ (avoidingPointsR4 H).card := hs.1.le
    have hq1 : 1 ≤ Fintype.card K := by omega
    rw [h.2.2.2.2.1, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hc,
      Nat.cast_sub hq1, Nat.cast_one, h.2.2.2.2.2.2]
  · have h0 := hs.2.2
    rw [he, Finset.sdiff_self] at h0
    simp at h0

/-- The values of `B_q(n)` in the table of Section 4 of the written proof, and the two values below
it for `q = 7` and `q = 9`. -/
theorem quarticBase_table :
    quarticBase 3 6 = 4 ∧ quarticBase 5 9 = 3 ∧ quarticBase 7 12 = -8 ∧ quarticBase 9 15 = -35 ∧
    quarticBase 11 17 = 87 ∧ quarticBase 13 20 = 80 ∧ quarticBase 17 25 = 395 ∧
    quarticBase 19 27 = 895 ∧ quarticBase 23 32 = 1776 ∧
    quarticBase 7 11 = 59 ∧ quarticBase 9 14 = 78 := by
  decide

end EllipticCurveDeepHoles
