/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.EvaluationCode
import EllipticCurveDeepHoles.Syndrome
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The sum criterion for four columns of a parity-check matrix

The first step of Section 3 of the written proof, for an elliptic Weierstrass curve `W` over a
finite field `K` with set `D` of `n` affine points. `sum_eq_zero_of_vanishing` and
`exists_vanishing_of_sum_eq_zero` say that a set `S ⊆ D` sums to zero in `E(K)` exactly when some
nonzero function of `L(|S| O)` vanishes on `S`. `coplanarQuadrupleCriterion_of_ker_eq` deduces, for
a `4 × n` matrix `H` with kernel `C_L(D, (n - 4) O)`, that four distinct columns are linearly
dependent exactly when their points sum to `T = ∑_{P ∈ D} P`.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate nonZeroDivisors

namespace EllipticCurveDeepHoles

variable {K : Type*} [Field K] [Fintype K]

/-- The product of the maximal ideals of `K[x, y]` at the points of `S`. -/
noncomputable def pointsIdeal (W : WeierstrassCurve K) (S : Finset (AffinePt W)) :
    Ideal W.toAffine.CoordinateRing :=
  ∏ P ∈ S, CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2)

lemma mem_pointsIdeal_iff (W : WeierstrassCurve K) (S : Finset (AffinePt W))
    (f : W.toAffine.CoordinateRing) :
    f ∈ pointsIdeal W S ↔ ∀ P ∈ S, evalAt W P f = 0 := by
  unfold pointsIdeal
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (fun P _ Q _ hPQ => XYIdeal_pairwise_isCoprime W hPQ)]
  simp only [Submodule.mem_iInf, evalAt_eq_zero_iff]

/-- Replaces `E ≃ Pic⁰(E)` and Galois descent of the written proof by the injective map from `E(K)`
to the class group of `K[x, y]` in Mathlib. -/
lemma sum_toPoint_eq_zero_iff (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (S : Finset (AffinePt W)) :
    ∑ P ∈ S, toPoint W P = 0 ↔ ∃ f, f ≠ 0 ∧ pointsIdeal W S = Ideal.span {f} := by
  let I : AffinePt W → (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ :=
    fun P => CoordinateRing.XYIdeal' (W := W.toAffine)
      (equation_iff_nonsingular.mp (equation_affinePt W P))
  have hI : ((∏ P ∈ S, I P : (FractionalIdeal W.toAffine.CoordinateRing⁰
      W.toAffine.FunctionField)ˣ) : FractionalIdeal W.toAffine.CoordinateRing⁰
      W.toAffine.FunctionField) = (pointsIdeal W S : Ideal W.toAffine.CoordinateRing) := by
    rw [Units.coe_prod]
    unfold pointsIdeal
    exact (map_prod (FractionalIdeal.coeIdealHom W.toAffine.CoordinateRing⁰
      W.toAffine.FunctionField) _ S).symm
  rw [← ClassGroup.mk_eq_one_of_coe_ideal hI, map_prod, ← Point.toClass_eq_zero, map_sum]
  exact Iff.rfl

/-- If a nonzero function of `L(|S| O)` vanishes at every point of `S ⊆ D`, the points of `S` sum
to zero in `E(K)`. -/
theorem sum_eq_zero_of_vanishing (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    {S : Finset (AffinePt W)} {f : W.toAffine.CoordinateRing} (hf : f ≠ 0)
    (hd : f ∈ poleSpace W S.card) (hS : ∀ P ∈ S, evalAt W P f = 0) :
    ∑ P ∈ S, toPoint W P = 0 := by
  rw [sum_toPoint_eq_zero_iff]
  have h := card_zeros_le W hf hS
  refine ⟨f, hf, le_antisymm (fun g hg => ?_) ?_⟩
  · exact h.2 (le_antisymm hd h.1) g ((mem_pointsIdeal_iff W S g).mp hg)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (mem_pointsIdeal_iff W S f).mpr hS

/-- If the points of `S ⊆ D` sum to zero in `E(K)`, some nonzero function of `L(|S| O)` vanishes
at every point of `S`. -/
theorem exists_vanishing_of_sum_eq_zero (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    {S : Finset (AffinePt W)} (hS : ∑ P ∈ S, toPoint W P = 0) :
    ∃ f ∈ poleSpace W S.card, f ≠ 0 ∧ ∀ P ∈ S, evalAt W P f = 0 := by
  obtain ⟨f, hf, hI⟩ := (sum_toPoint_eq_zero_iff W S).mp hS
  have hker : ∀ g, g ∈ Ideal.span {f} ↔ ∀ P ∈ S, evalAt W P g = 0 := fun g => by
    rw [← hI, mem_pointsIdeal_iff]
  refine ⟨f, ?_, hf, (hker f).mp (Ideal.mem_span_singleton_self f)⟩
  have heq : (Ideal.span {f}).restrictScalars K = LinearMap.ker (evalOn W S) := by
    ext g
    exact (hker g).trans (mem_ker_evalOn W S g).symm
  let φ : (W.toAffine.CoordinateRing ⧸ Ideal.span {f}) →ₗ[K] (S → K) :=
    ((Ideal.span {f}).restrictScalars K).liftQ (evalOn W S) heq.le
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ heq.ge
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact (finrank_quotient_span_eq_natDegree_norm (F := K)
    (CoordinateRing.basis W.toAffine) hf).symm.le.trans h

omit [Fintype K] in
lemma mulVec_eq_sum_colVec {r : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin r) ι K)
    (w : ι → K) : H.mulVec w = ∑ P, w P • colVec H P := by
  ext i
  simp [Matrix.mulVec, dotProduct, colVec, mul_comm]

omit [Fintype K] in
/-- A dependence among distinct columns is a nonzero kernel word supported on their labels. -/
lemma not_linearIndependent_colVec_iff {r m : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin r) ι K) (e : Fin m → ι) (he : Function.Injective e) :
    ¬ LinearIndependent K (fun i => colVec H (e i)) ↔
      ∃ w ∈ LinearMap.ker H.mulVecLin, w ≠ 0 ∧ ∀ P, P ∉ Set.range e → w P = 0 := by
  have hsum : ∀ w : ι → K, (∀ P, P ∉ Set.range e → w P = 0) →
      H.mulVec w = ∑ i, w (e i) • colVec H (e i) := by
    intro w hw
    rw [mulVec_eq_sum_colVec]
    exact (Fintype.sum_of_injective e he _ _ (fun P hP => by rw [hw P hP, zero_smul])
      fun i => rfl).symm
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨g, hg, i, hi⟩
    have hout : ∀ P, P ∉ Set.range e → Function.extend e g 0 P = 0 := fun P hP => by
      rw [Function.extend_apply' _ _ _ hP]; rfl
    refine ⟨Function.extend e g 0, ?_, ?_, hout⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsum _ hout]
      simpa only [he.extend_apply] using hg
    · intro h
      apply hi
      rw [← he.extend_apply g 0 i, h]; rfl
  · rintro ⟨w, hw, hw0, hout⟩
    refine ⟨fun i => w (e i), ?_, ?_⟩
    · rw [← hsum w hout]; exact hw
    · by_contra hcon
      push Not at hcon
      apply hw0
      ext P
      by_cases hP : P ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hP
        exact hcon i
      · exact hout P hP

lemma injective_of_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) : Function.Injective ![a, b, c, d] := by
  have h1 : Finset.univ.image ![a, b, c, d] = {a, b, c, d} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  have h2 : (Finset.univ.image ![a, b, c, d]).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [h1, h]; rfl
  have h3 := Finset.card_image_iff.mp h2
  intro i j hij
  exact h3 (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

lemma injective_of_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : Function.Injective ![a, b, c] := by
  have h1 : Finset.univ.image ![a, b, c] = {a, b, c} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  have h2 : (Finset.univ.image ![a, b, c]).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [h1, h]; rfl
  have h3 := Finset.card_image_iff.mp h2
  intro i j hij
  exact h3 (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

/-- `CoplanarQuadrupleCriterion W H` for every elliptic Weierstrass curve `W` over a finite field and
every `4 × n` matrix `H` whose kernel is the evaluation code `C_L(D, (n - 4) O)`. For these matrices
the hypothesis of `C5` therefore needs no citation. -/
theorem coplanarQuadrupleCriterion_of_ker_eq (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq K] (H : Matrix (Fin 4) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 4)) :
    CoplanarQuadrupleCriterion W H := by
  intro P₁ P₂ P₃ P₄ hcard
  let e : Fin 4 → AffinePt W := ![P₁, P₂, P₃, P₄]
  have he : Function.Injective e := injective_of_card_four hcard
  have hcols : ![colVec H P₁, colVec H P₂, colVec H P₃, colVec H P₄] =
      fun i => colVec H (e i) := by
    funext i; fin_cases i <;> rfl
  let S : Finset (AffinePt W) := (Finset.univ.image e)ᶜ
  have hScard : S.card = Fintype.card (AffinePt W) - 4 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ P, P ∈ S ↔ P ∉ Set.range e := fun P => by simp [S]
  have hsum : toPoint W P₁ + toPoint W P₂ + toPoint W P₃ + toPoint W P₄ +
      ∑ P ∈ S, toPoint W P = totalSum W := by
    unfold totalSum
    rw [← Finset.sum_add_sum_compl (Finset.univ.image e),
      Finset.sum_image (fun a _ b _ h => he h), Fin.sum_univ_four]
    rfl
  have hiff : toPoint W P₁ + toPoint W P₂ + toPoint W P₃ + toPoint W P₄ = totalSum W ↔
      ∑ P ∈ S, toPoint W P = 0 := by
    rw [← hsum]; exact left_eq_add
  rw [hiff, hcols, not_linearIndependent_colVec_iff H e he, hH, ← hScard]
  constructor
  · rintro ⟨w, ⟨f, hf, rfl⟩, hw0, hout⟩
    refine sum_eq_zero_of_vanishing W (f := f) (fun h => hw0 (by rw [h, map_zero])) hf ?_
    exact fun P hP => hout P ((hmem P).mp hP)
  · intro h
    obtain ⟨f, hf, hf0, hfS⟩ := exists_vanishing_of_sum_eq_zero W h
    refine ⟨evalMap W f, ⟨f, hf, rfl⟩, fun h0 => hf0 ?_, fun P hP => hfS P ((hmem P).mpr hP)⟩
    refine evalMap_injOn_poleSpace W ?_ hf (Submodule.zero_mem _) (by rw [h0, map_zero])
    have h4 : 4 ≤ Fintype.card (AffinePt W) := by
      rw [← hcard]; exact Finset.card_le_univ _
    omega

end EllipticCurveDeepHoles
