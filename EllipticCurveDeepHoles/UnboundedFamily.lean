/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DimTwo
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Trace.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Curves with many points over unboundedly large fields

The last paragraph of Section 4 of the written proof: `y² = x³ - x` has `(1 + √q)²` points over
every field with `q = 3^(4d+2)` elements, where `d ≥ 0` is an integer, so the condition `n ≥ q + 3`
holds over arbitrarily large fields. The written proof uses the Frobenius endomorphism. Here the
number `n` of affine points is `q` plus twice a quadratic Gauss sum, which gives `(n - q)² = 4q`,
and a subgroup of points decides the sign. The same identity proves `HasseBound` for these curves
(`hasseBound_cubeCurve`), so every hypothesis of `C6` and `C7`, and of `conjecture_fails` at
`k = n - 4`, is proved for them.
-/

@[expose] public section

namespace EllipticCurveDeepHoles

open Finset

/-- The curve `y² = x³ - x` over `K`. -/
def cubeCurve (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩

section CharThree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [Fintype K] [DecidableEq K] in
lemma three_eq_zero_of_charThree : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3

omit [Fintype K] [DecidableEq K] in
lemma cube_sub_eq_iff (x z : K) : x ^ 3 - x = z ^ 3 - z ↔ x = z ∨ x = z + 1 ∨ x = z - 1 := by
  have h3 := three_eq_zero_of_charThree (K := K)
  have e : x ^ 3 - x - (z ^ 3 - z) = (x - z) * ((x - (z + 1)) * (x - (z - 1))) := by
    linear_combination (z * x ^ 2 - z ^ 2 * x) * h3
  rw [← sub_eq_zero, e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

lemma card_cube_fiber_of_mem (z : K) :
    (univ.filter fun x : K => x ^ 3 - x = z ^ 3 - z).card = 3 := by
  have h3 := three_eq_zero_of_charThree (K := K)
  have e : (univ.filter fun x : K => x ^ 3 - x = z ^ 3 - z) = {z, z + 1, z - 1} := by
    ext x; simp [cube_sub_eq_iff]
  have h1 : z ≠ z + 1 := by simp
  have h2 : z ≠ z - 1 := by
    intro h; exact one_ne_zero (α := K) (by linear_combination h)
  have h4 : z + 1 ≠ z - 1 := by
    intro h; exact one_ne_zero (α := K) (by linear_combination h3 - h)
  rw [e, card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h4]),
    card_singleton]

variable [Algebra (ZMod 3) K]

omit [Fintype K] [DecidableEq K] in
/-- The `𝔽₃`-linear map `x ↦ x³ - x`. -/
def cubeSub : K →ₗ[ZMod 3] K where
  toFun x := x ^ 3 - x
  map_add' x y := by
    have h3 := three_eq_zero_of_charThree (K := K)
    linear_combination (x ^ 2 * y + x * y ^ 2) * h3
  map_smul' a x := by
    have ha : (algebraMap (ZMod 3) K a) ^ 3 = algebraMap (ZMod 3) K a := by
      rw [← map_pow, ZMod.pow_card]
    rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
    linear_combination x ^ 3 * ha

omit [DecidableEq K] [CharP K 3] in
lemma trace_cubeSub (x : K) : Algebra.trace (ZMod 3) K (x ^ 3 - x) = 0 := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  rw [map_sub, sub_eq_zero]
  exact h

omit [DecidableEq K] [CharP K 3] in
lemma trace_ne_zero_map : ∃ b : K, Algebra.trace (ZMod 3) K b ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod 3) K).1 1
  simp_rw [Algebra.traceForm_apply, one_mul] at htr
  by_contra! hf
  exact one_ne_zero (htr hf)

omit [DecidableEq K] in
lemma exists_cubeSub_of_trace_eq_zero {t : K} (ht : Algebra.trace (ZMod 3) K t = 0) :
    ∃ x : K, x ^ 3 - x = t := by
  have hle : LinearMap.range (cubeSub (K := K)) ≤ LinearMap.ker (Algebra.trace (ZMod 3) K) := by
    rintro _ ⟨x, rfl⟩
    exact trace_cubeSub x
  have hker : LinearMap.ker (cubeSub (K := K)) = Submodule.span (ZMod 3) {1} := by
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h : x ^ 3 - x = 0 ^ 3 - 0 := by
        rw [show x ^ 3 - x = 0 from hx]; ring
      rcases (cube_sub_eq_iff x 0).mp h with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker, map_smul]
      have : cubeSub (1 : K) = 0 := by change (1 : K) ^ 3 - 1 = 0; ring
      rw [this, smul_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (cubeSub (K := K))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod 3) K)
  rw [hker, finrank_span_singleton one_ne_zero] at h1
  have hsurj : LinearMap.range (Algebra.trace (ZMod 3) K) = ⊤ := by
    obtain ⟨b, hb⟩ := trace_ne_zero_map (K := K)
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨(a / Algebra.trace (ZMod 3) K b) • b, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hb]⟩
  rw [hsurj, finrank_top, Module.finrank_self] at h2
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have : t ∈ LinearMap.range (cubeSub (K := K)) := by rw [heq]; exact ht
  exact this

/-- The additive character `x ↦ exp(2πi Tr(x) / 3)` of a finite field of characteristic three. -/
noncomputable def traceChar (K : Type*) [Field K] [Algebra (ZMod 3) K] : AddChar K ℂ :=
  (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Algebra.trace (ZMod 3) K).toAddMonoidHom

lemma stdAddChar_three_sum (a : ZMod 3) :
    1 + ZMod.stdAddChar a + ZMod.stdAddChar (-a) = if a = 0 then (3 : ℂ) else 0 := by
  have hne : ZMod.stdAddChar (N := 3) ≠ 1 := by
    have h := ZMod.isPrimitive_stdAddChar 3 (one_ne_zero (α := ZMod 3))
    rwa [AddChar.mulShift_one] at h
  have hs := AddChar.sum_eq_zero_of_ne_one hne
  have hs' : ZMod.stdAddChar (0 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) +
      ZMod.stdAddChar (2 : ZMod 3) = (0 : ℂ) := by
    rw [← hs]; exact (Fin.sum_univ_three _).symm
  rw [AddChar.map_zero_eq_one] at hs'
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    revert a; decide
  rcases ha with rfl | rfl | rfl
  · rw [neg_zero, AddChar.map_zero_eq_one, ite_eq_left rfl]; norm_num
  · rw [ite_eq_right (by decide)]
    exact hs'
  · rw [ite_eq_right (by decide)]
    have h : (1 : ℂ) + ZMod.stdAddChar (2 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) = 0 := by
      rw [← hs']; ring
    exact h

lemma card_cube_fiber (t : K) :
    ((univ.filter fun x : K => x ^ 3 - x = t).card : ℂ) =
      1 + traceChar K t + traceChar K (-t) := by
  have h := stdAddChar_three_sum (Algebra.trace (ZMod 3) K t)
  have e : 1 + traceChar K t + traceChar K (-t) =
      1 + ZMod.stdAddChar (Algebra.trace (ZMod 3) K t) +
        ZMod.stdAddChar (-(Algebra.trace (ZMod 3) K t)) := by
    rw [← map_neg]; rfl
  rw [e, h]
  split_ifs with ht
  · obtain ⟨z, rfl⟩ := exists_cubeSub_of_trace_eq_zero ht
    rw [card_cube_fiber_of_mem]; norm_num
  · rw [card_eq_zero.mpr, Nat.cast_zero]
    rw [filter_eq_empty_iff]
    rintro x _ rfl
    exact ht (trace_cubeSub x)

/-- The square of the quadratic Gauss sum. -/
lemma sum_traceChar_sq (h4 : Fintype.card K % 4 = 1) :
    (∑ y : K, traceChar K (y ^ 2)) ^ 2 = Fintype.card K := by
  have hchar : ringChar K ≠ 2 := by
    rw [ringChar.eq K 3]; norm_num
  have hne : traceChar K ≠ 1 := by
    obtain ⟨b, hb⟩ := trace_ne_zero_map (K := K)
    rw [AddChar.ne_one_iff]
    refine ⟨b, fun h => hb ?_⟩
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    exact h
  let χ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr
    (quadraticChar_ne_one hchar)
  have hsq := gaussSum_sq hχ ((quadraticChar_isQuadratic K).comp _)
    (AddChar.IsPrimitive.of_ne_one hne)
  have hneg : χ (-1) = 1 := by
    have : quadraticChar K (-1) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
        (FiniteField.isSquare_neg_one_iff.mpr (by omega))
    change ((quadraticChar K (-1) : ℤ) : ℂ) = 1
    rw [this]; simp
  rw [hneg, one_mul] at hsq
  rw [← hsq]
  congr 1
  have h1 : ∑ y : K, traceChar K (y ^ 2) =
      ∑ a : K, ((univ.filter fun y : K => y ^ 2 = a).card : ℂ) * traceChar K a := by
    rw [← sum_fiberwise univ (fun y : K => y ^ 2)]
    refine sum_congr rfl fun a _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [h1]
  have h2 : ∀ a : K, ((univ.filter fun y : K => y ^ 2 = a).card : ℂ) = χ a + 1 := by
    intro a
    have h := quadraticChar_card_sqrts hchar a
    have h' : (univ.filter fun y : K => y ^ 2 = a).card = {x : K | x ^ 2 = a}.toFinset.card := by
      congr 1; ext x; simp
    rw [h']
    change _ = ((quadraticChar K a : ℤ) : ℂ) + 1
    exact_mod_cast h
  simp_rw [h2, add_mul, one_mul]
  rw [sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hne, add_zero]
  rfl

end CharThree

section Points

open WeierstrassCurve WeierstrassCurve.Affine

variable (K : Type*) [Field K]

instance instIsCharNeTwoNF_cubeCurve : (cubeCurve K).IsCharNeTwoNF := ⟨rfl, rfl⟩

lemma cubeCurve_isElliptic [CharP K 3] : (cubeCurve K).IsElliptic := by
  have h3 := three_eq_zero_of_charThree (K := K)
  rw [WeierstrassCurve.isElliptic_iff]
  have h : (cubeCurve K).Δ = 1 := by
    rw [Δ_of_isCharNeTwoNF]
    simp only [cubeCurve]
    linear_combination 21 * h3
  rw [h]
  exact isUnit_one

lemma cubeCurve_equation_iff (x y : K) :
    (cubeCurve K).toAffine.Equation x y ↔ x ^ 3 - x = y ^ 2 := by
  rw [equation_charNeTwo_iff]
  simp only [cubeCurve]
  constructor <;> intro h <;> linear_combination -h

variable [Fintype K] [DecidableEq K]

lemma card_affinePt_cubeCurve : Fintype.card (AffinePt (cubeCurve K)) =
    ∑ y : K, (univ.filter fun x : K => x ^ 3 - x = y ^ 2).card := by
  have h : affinePoints (cubeCurve K) =
      univ.filter fun p : K × K => p.1 ^ 3 - p.1 = p.2 ^ 2 := by
    ext p
    rw [mem_affinePoints_iff, cubeCurve_equation_iff]
    simp
  rw [show Fintype.card (AffinePt (cubeCurve K)) = (affinePoints (cubeCurve K)).card from
    Fintype.card_coe _, h, card_filter, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun y _ => (card_filter _ _).symm

lemma sq_card_affinePt_cubeCurve_sub [CharP K 3] (h4 : Fintype.card K % 4 = 1) :
    ((Fintype.card (AffinePt (cubeCurve K)) : ℤ) - Fintype.card K) ^ 2 =
      4 * Fintype.card K := by
  let _ : Algebra (ZMod 3) K := ZMod.algebra K 3
  obtain ⟨i, hi⟩ : IsSquare (-1 : K) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have hG := sum_traceChar_sq (K := K) h4
  have hneg : ∑ y : K, traceChar K (-(y ^ 2)) = ∑ y : K, traceChar K (y ^ 2) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ i hi0) _ _ fun y => ?_
    congr 1
    change -(y ^ 2) = (i * y) ^ 2
    linear_combination y ^ 2 * hi
  have hn : (Fintype.card (AffinePt (cubeCurve K)) : ℂ) =
      Fintype.card K + 2 * ∑ y : K, traceChar K (y ^ 2) := by
    rw [card_affinePt_cubeCurve, Nat.cast_sum]
    simp_rw [card_cube_fiber]
    rw [sum_add_distrib, sum_add_distrib, hneg, sum_const, card_univ, nsmul_one]
    ring
  have h : ((Fintype.card (AffinePt (cubeCurve K)) : ℂ) - Fintype.card K) ^ 2 =
      4 * Fintype.card K := by
    rw [hn, ← hG]; ring
  exact_mod_cast h

omit [DecidableEq K] in
lemma natCard_point_cubeCurve [CharP K 3] [(cubeCurve K).IsElliptic] :
    Nat.card (cubeCurve K).toAffine.Point = Fintype.card (AffinePt (cubeCurve K)) + 1 := by
  let _ : Fintype (cubeCurve K).toAffine.Point :=
    ⟨allPoints (cubeCurve K), mem_allPoints (cubeCurve K)⟩
  rw [Nat.card_eq_fintype_card, ← card_allPoints (cubeCurve K)]
  rfl

omit [Fintype K] in
/-- A point of order four and a further point of order two give a factor `8`, which fixes the sign of
the Gauss sum in `card_affinePt_cubeCurve_eq`. -/
lemma eight_dvd_natCard_point_cubeCurve [CharP K 3] {z : K} (hz : z ^ 4 = -1) :
    8 ∣ Nat.card (cubeCurve K).toAffine.Point := by
  have h3 := three_eq_zero_of_charThree (K := K)
  have := cubeCurve_isElliptic K
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h2 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h3 - h)
  have eP : (cubeCurve K).toAffine.Equation (z ^ 2) z :=
    (cubeCurve_equation_iff K _ _).mpr (by linear_combination z ^ 2 * hz - z ^ 2 * h3)
  have eR : (cubeCurve K).toAffine.Equation 0 0 := (cubeCurve_equation_iff K _ _).mpr (by ring)
  have eQ : (cubeCurve K).toAffine.Equation 1 0 := (cubeCurve_equation_iff K _ _).mpr (by ring)
  let P : (cubeCurve K).toAffine.Point := .some _ _ (equation_iff_nonsingular.mp eP)
  let R : (cubeCurve K).toAffine.Point := .some _ _ (equation_iff_nonsingular.mp eR)
  let Q : (cubeCurve K).toAffine.Point := .some _ _ (equation_iff_nonsingular.mp eQ)
  have hnegY : ∀ x y : K, (cubeCurve K).toAffine.negY x y = -y := fun x y => by
    simp [negY, cubeCurve]
  have hPP : P + P = R := by
    have hy : z ≠ (cubeCurve K).toAffine.negY (z ^ 2) z := by
      rw [hnegY]
      intro h
      exact (mul_ne_zero h2 hz0) (by linear_combination h)
    have hs : (cubeCurve K).toAffine.slope (z ^ 2) (z ^ 2) z z = -z ^ 3 := by
      rw [slope_of_Y_ne rfl hy, hnegY]
      have hd : z - -z ≠ 0 := by
        intro h; exact (mul_ne_zero h2 hz0) (by linear_combination h)
      rw [div_eq_iff hd]
      simp only [cubeCurve]
      linear_combination 2 * hz + (z ^ 4 - 1) * h3
    have hX : (cubeCurve K).toAffine.addX (z ^ 2) (z ^ 2) (-z ^ 3) = 0 := by
      simp only [addX, cubeCurve]
      linear_combination z ^ 2 * hz - z ^ 2 * h3
    have hY : (cubeCurve K).toAffine.addY (z ^ 2) (z ^ 2) z (-z ^ 3) = 0 := by
      rw [addY, hnegY, negAddY, hX]
      linear_combination -z * hz
    change Point.some _ _ _ + Point.some _ _ _ = Point.some _ _ _
    rw [Point.add_self_of_Y_ne hy, Point.some.injEq, hs]
    exact ⟨hX, hY⟩
  have hRR : R + R = 0 := Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])
  have hQQ : Q + Q = 0 := Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])
  have hR0 : R ≠ 0 := Point.some_ne_zero _
  have hQ0 : Q ≠ 0 := Point.some_ne_zero _
  have hRQ : Q ≠ R := by
    intro h
    exact one_ne_zero (Point.some.inj h).1
  have hord : addOrderOf P = 2 ^ (1 + 1) := by
    refine addOrderOf_eq_prime_pow ?_ ?_
    · rw [pow_one, two_nsmul, hPP]; exact hR0
    · rw [pow_succ, pow_one, mul_nsmul, two_nsmul P, hPP, two_nsmul, hRR]
  have hmR : ∀ m : ℤ, m • R = 0 ∨ m • R = R := by
    intro m
    rcases Int.even_or_odd' m with ⟨t, rfl | rfl⟩
    · left; rw [mul_comm, mul_zsmul, two_zsmul, hRR, zsmul_zero]
    · right; rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul, hRR, zsmul_zero, zero_add]
  have hQZ : Q ∉ AddSubgroup.zmultiples P := by
    rw [AddSubgroup.mem_zmultiples_iff]
    rintro ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [mul_comm, mul_zsmul, two_zsmul, hPP] at hk
      rcases hmR t with h | h
      · exact hQ0 (hk.symm.trans h)
      · exact hRQ (hk.symm.trans h)
    · have h := hQQ
      rw [← hk, ← two_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, two_zsmul, hPP, add_zsmul,
        one_zsmul, mul_comm, mul_zsmul, two_zsmul, hRR, zsmul_zero, zero_add] at h
      exact hR0 h
  have h1 : Nat.card (AddSubgroup.zmultiples P) = 4 := by
    rw [Nat.card_zmultiples, hord]; rfl
  have h2' : addOrderOf (QuotientAddGroup.mk Q :
      (cubeCurve K).toAffine.Point ⧸ AddSubgroup.zmultiples P) = 2 := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [two_nsmul, ← QuotientAddGroup.mk_add, hQQ]; rfl
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have h4 := addOrderOf_dvd_natCard (QuotientAddGroup.mk Q :
      (cubeCurve K).toAffine.Point ⧸ AddSubgroup.zmultiples P)
  rw [h2'] at h4
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples P), h1]
  exact Nat.mul_dvd_mul_right h4 4

omit [DecidableEq K] in
lemma exists_pow_four_eq_neg_one (h8 : Fintype.card K % 8 = 1) : ∃ z : K, z ^ 4 = -1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : 8 ∣ Fintype.card K - 1 := by omega
  have hsq : ((g ^ m) ^ 4) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul, show m * (4 * 2) = 8 * m by ring, ← hm, ← hg, pow_orderOf_eq_one]
  have hne : (g ^ m) ^ 4 ≠ 1 := by
    intro h
    rw [← pow_mul] at h
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
    omega
  refine ⟨((g ^ m : Kˣ) : K), ?_⟩
  have h2 : (((g ^ m : Kˣ) : K) ^ 4) ^ 2 = 1 := by
    have h := congrArg Units.val hsq
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  have h3 : (((g ^ m : Kˣ) : K) ^ 4 - 1) * (((g ^ m : Kˣ) : K) ^ 4 + 1) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · refine absurd (Units.ext ?_) hne
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.mp h
  · exact eq_neg_of_add_eq_zero_left h

/-- The point at infinity and three affine points, the count over `𝔽₃` in the written proof. -/
lemma card_affinePt_cubeCurve_three : Fintype.card (AffinePt (cubeCurve (ZMod 3))) + 1 = 4 := by
  rw [card_affinePt_cubeCurve]
  decide

/-- `y² = x³ - x` has `(1 + √q)²` points, the one at infinity included, over every field with
`q = 3^(4d+2)` elements. -/
theorem card_affinePt_cubeCurve_eq (d : ℕ) (hq : Fintype.card K = 3 ^ (4 * d + 2)) :
    Fintype.card (AffinePt (cubeCurve K)) + 1 = (1 + 3 ^ (2 * d + 1)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP K 3 := charP_of_card_eq_prime_pow hq
  have := cubeCurve_isElliptic K
  have hs : Fintype.card K = (3 ^ (2 * d + 1)) ^ 2 := by rw [hq, ← pow_mul]; ring_nf
  have hmod : 3 ^ (2 * d + 1) % 8 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
  generalize 3 ^ (2 * d + 1) = s at hs hmod ⊢
  obtain ⟨t, rfl⟩ : ∃ t, s = 8 * t + 3 := ⟨s / 8, by omega⟩
  have h8 : Fintype.card K % 8 = 1 := by
    rw [hs, show (8 * t + 3) ^ 2 = 8 * (8 * t ^ 2 + 6 * t + 1) + 1 by ring]; omega
  obtain ⟨z, hz⟩ := exists_pow_four_eq_neg_one K h8
  have hdvd := eight_dvd_natCard_point_cubeCurve K hz
  rw [natCard_point_cubeCurve] at hdvd
  have hsq := sq_card_affinePt_cubeCurve_sub K (by omega)
  have hsq' : ((Fintype.card (AffinePt (cubeCurve K)) : ℤ) - Fintype.card K) ^ 2 =
      (2 * (8 * t + 3)) ^ 2 := by
    rw [hsq, hs]; push_cast; ring
  generalize Fintype.card (AffinePt (cubeCurve K)) = n at *
  rw [hs] at hsq'
  push_cast at hsq'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
  · have : (n : ℤ) + 1 = (1 + (8 * t + 3)) ^ 2 := by linear_combination h
    exact_mod_cast this
  · exfalso
    have h1 : (n : ℤ) + 1 = 8 * (8 * t ^ 2 + 4 * t) + 4 := by linear_combination h
    omega

/-- The curves of `card_affinePt_cubeCurve_eq` satisfy the point bound `n ≥ q + 3`. -/
theorem card_add_three_le_cubeCurve (d : ℕ) (hq : Fintype.card K = 3 ^ (4 * d + 2)) :
    Fintype.card K + 3 ≤ Fintype.card (AffinePt (cubeCurve K)) := by
  have h := card_affinePt_cubeCurve_eq K d hq
  have hs : Fintype.card K = (3 ^ (2 * d + 1)) ^ 2 := by rw [hq, ← pow_mul]; ring_nf
  have h3 : 3 ≤ 3 ^ (2 * d + 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (2 * d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hs]
  nlinarith

/-- The cited `HasseBound` is proved here for the curves of `card_affinePt_cubeCurve_eq`. -/
theorem hasseBound_cubeCurve (d : ℕ) (hq : Fintype.card K = 3 ^ (4 * d + 2)) :
    HasseBound (cubeCurve K) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP K 3 := charP_of_card_eq_prime_pow hq
  refine (sq_card_affinePt_cubeCurve_sub K ?_).le
  rw [hq, show 4 * d + 2 = 2 * (2 * d + 1) by ring, pow_mul, Nat.pow_mod]
  simp

/-- Smooth curves in `char ≠ 2` normal form with `n ≥ q + 3` affine points that satisfy `HasseBound`
exist over fields of odd characteristic with arbitrarily many elements. -/
theorem admissible_curves_unbounded (B : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (W : WeierstrassCurve K),
      (2 : K) ≠ 0 ∧ W.IsElliptic ∧ W.IsCharNeTwoNF ∧ B ≤ Fintype.card K ∧
        Fintype.card K + 3 ≤ Fintype.card (AffinePt W) ∧ HasseBound W := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 (4 * B + 2)
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 3 ^ (4 * B + 2) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (4 * B + 2) (by omega)
  have h3 := three_eq_zero_of_charThree (K := F)
  refine ⟨F, inferInstance, inferInstance, inferInstance, cubeCurve F, ?_,
    cubeCurve_isElliptic F, inferInstance, ?_, card_add_three_le_cubeCurve F B hq,
    hasseBound_cubeCurve F B hq⟩
  · exact fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  · rw [hq]
    exact ((Nat.lt_pow_self (by norm_num : 1 < 3)).le).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))

end Points

end EllipticCurveDeepHoles
