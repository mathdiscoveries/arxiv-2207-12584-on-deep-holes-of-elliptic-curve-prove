/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DimTwo
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Ternary Dimension-Two Counterexample (`C2`)

Proves `ternary_dim2_counterexample` (`C2`) for `y² = x³ - x + 1` over `ZMod 3`
(`N = 7 = q + 4`, `n = 6`), using a direct algebraic characterization of the `216`
deep holes of `C₂` (words taking distinct values on every two-point fiber), without
enumerating all `729` received words.
-/

@[expose] public section

namespace EllipticCurveDeepHoles

open Finset

instance instIsCharNeTwoNF_ternaryCurve : ternaryCurve.IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

lemma ternaryCurve_isElliptic : ternaryCurve.IsElliptic := by
  refine ⟨?_⟩
  have hΔ : ternaryCurve.Δ = (1 : ZMod 3) := by
    decide
  rw [hΔ]
  exact isUnit_one

instance instIsElliptic_ternaryCurve : ternaryCurve.IsElliptic :=
  ternaryCurve_isElliptic

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z
  · left; rfl
  · right; left; rfl
  · right; right; rfl

lemma ternaryCurve_eq_iff (x y : ZMod 3) :
    ternaryCurve.toAffine.Equation x y ↔ y ≠ 0 := by
  rw [equation_charNeTwo_iff]
  have hcub : x ^ 3 + ternaryCurve.a₂ * x ^ 2 + ternaryCurve.a₄ * x + ternaryCurve.a₆ = 1 := by
    rcases zmod3_cases x with rfl | rfl | rfl <;> decide
  rw [hcub]
  rcases zmod3_cases y with rfl | rfl | rfl <;> decide

lemma ternaryCoords_mem (i : Fin 6) : ternaryCoords i ∈ affinePoints ternaryCurve := by
  rw [mem_affinePoints_iff, ternaryCurve_eq_iff]
  fin_cases i <;> decide

lemma ternary_card_affinePt : Fintype.card (AffinePt ternaryCurve) = 6 := by
  have heq : affinePoints ternaryCurve =
      {(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)} := by
    ext ⟨x, y⟩
    rw [mem_affinePoints_iff, ternaryCurve_eq_iff]
    fin_cases x <;> fin_cases y <;> decide
  have hcard : (affinePoints ternaryCurve).card = 6 := by
    rw [heq]; decide
  simpa [AffinePt, Fintype.card_coe] using hcard

lemma ternary_card_pairedAbscissas : (pairedAbscissas ternaryCurve).card = 3 := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have heq : pairedAbscissas ternaryCurve = Finset.univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [mem_pairedAbscissas_iff hodd ternaryCurve]
    have hmem : (x, (1 : ZMod 3)) ∈ affinePoints ternaryCurve := by
      rw [mem_affinePoints_iff, ternaryCurve_eq_iff]
      exact one_ne_zero
    exact ⟨⟨(x, 1), hmem⟩, rfl, one_ne_zero⟩
  rw [heq, card_univ, ZMod.card]

private def mkTernPt (x : ZMod 3) (y : ZMod 3) (hy : y ≠ 0) : AffinePt ternaryCurve :=
  ⟨(x, y), (mem_affinePoints_iff ternaryCurve (x, y)).mpr ((ternaryCurve_eq_iff x y).mpr hy)⟩

private lemma zmod3_indicator_sum (u c : ZMod 3) :
    (if c = u + 0 then 1 else 0) + (if c = u + 1 then 1 else 0) +
      (if c = u + 2 then 1 else 0) = 1 := by
  fin_cases u <;> fin_cases c <;> decide

private lemma zmod3_indicator_sum_two (u c : ZMod 3) :
    (if c = u + 2 * 0 then 1 else 0) + (if c = u + 2 * 1 then 1 else 0) +
      (if c = u + 2 * 2 then 1 else 0) = 1 := by
  fin_cases u <;> fin_cases c <;> decide

private lemma tern_affine_codeword_exists (u0 a1 b1 a2 b2 : ZMod 3) :
    ∃ a b : ZMod 3,
      a = u0 ∧
      ((if a1 = a + b then 1 else 0) + (if b1 = a + b then 1 else 0) +
       (if a2 = a + 2 * b then 1 else 0) + (if b2 = a + 2 * b then 1 else 0) ≥ 2) := by
  let f : ZMod 3 → ℕ := fun b =>
    (if a1 = u0 + b then 1 else 0) + (if b1 = u0 + b then 1 else 0) +
    (if a2 = u0 + 2 * b then 1 else 0) + (if b2 = u0 + 2 * b then 1 else 0)
  have hsum : f 0 + f 1 + f 2 = 4 := by
    have h1 := zmod3_indicator_sum u0 a1
    have h2 := zmod3_indicator_sum u0 b1
    have h3 := zmod3_indicator_sum_two u0 a2
    have h4 := zmod3_indicator_sum_two u0 b2
    dsimp only [f]
    omega
  have hge : 2 ≤ f 0 ∨ 2 ≤ f 1 ∨ 2 ≤ f 2 := by omega
  rcases hge with h0 | h1 | h2
  · exact ⟨u0, 0, rfl, h0⟩
  · exact ⟨u0, 1, rfl, h1⟩
  · exact ⟨u0, 2, rfl, h2⟩

private lemma zmod3_affine_agree_ge_two (x u0 a1 b1 a2 b2 : ZMod 3) :
    ∃ a b : ZMod 3,
      a + b * x = u0 ∧
      ((if a1 = a + b * (x + 1) then 1 else 0) +
       (if b1 = a + b * (x + 1) then 1 else 0) +
       (if a2 = a + b * (x + 2) then 1 else 0) +
       (if b2 = a + b * (x + 2) then 1 else 0) ≥ 2) := by
  rcases tern_affine_codeword_exists u0 a1 b1 a2 b2 with ⟨a0, b0, ha0, hcnt⟩
  refine ⟨a0 - b0 * x, b0, by rw [← ha0]; ring, ?_⟩
  have h1 : a0 - b0 * x + b0 * (x + 1) = a0 + b0 := by ring
  have h2 : a0 - b0 * x + b0 * (x + 2) = a0 + 2 * b0 := by ring
  simpa [h1, h2] using hcnt

private lemma ternary_deepHole_iff (w : AffinePt ternaryCurve → ZMod 3) :
    IsDeepHole (codeC2 ternaryCurve) w ↔
      ∀ x : ZMod 3, w (mkTernPt x 1 (by decide)) ≠ w (mkTernPt x 2 (by decide)) := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have hC1 := dim2_deep_holes_and_sign_family hodd ternaryCurve hN
  have hρ : coveringRadius (codeC2 ternaryCurve) = 3 := by
    rw [hC1.2.1, ternary_card_affinePt]
  unfold IsDeepHole
  rw [hρ]
  constructor
  · intro hdist x heq
    have hlt : codeDist (codeC2 ternaryCurve) w ≤ 2 := by
      let u0 := w (mkTernPt x 1 (by decide))
      let a1 := w (mkTernPt (x + 1) 1 (by decide))
      let b1 := w (mkTernPt (x + 1) 2 (by decide))
      let a2 := w (mkTernPt (x + 2) 1 (by decide))
      let b2 := w (mkTernPt (x + 2) 2 (by decide))
      rcases zmod3_affine_agree_ge_two x u0 a1 b1 a2 b2 with ⟨a, b, ha0, hcnt⟩
      let c : AffinePt ternaryCurve → ZMod 3 := fun P => a + b * P.1.1
      have hc : c ∈ codeC2 ternaryCurve := (mem_codeC2_iff ternaryCurve c).mpr ⟨a, b, rfl⟩
      let p01 := mkTernPt x 1 (by decide)
      let p02 := mkTernPt x 2 (by decide)
      let p11 := mkTernPt (x + 1) 1 (by decide)
      let p12 := mkTernPt (x + 1) 2 (by decide)
      let p21 := mkTernPt (x + 2) 1 (by decide)
      let p22 := mkTernPt (x + 2) 2 (by decide)
      have huniv : (Finset.univ : Finset (AffinePt ternaryCurve)) =
          {p01, p02, p11, p12, p21, p22} := by
        ext P
        simp only [mem_univ, true_iff, mem_insert, mem_singleton]
        rcases P with ⟨⟨px, py⟩, hP⟩
        have hpy : py ≠ 0 := (ternaryCurve_eq_iff px py).mp ((mem_affinePoints_iff _ _).mp hP)
        have hpx : px = x ∨ px = x + 1 ∨ px = x + 2 := by
          rcases zmod3_cases (px - x) with h | h | h
          · left; linear_combination h
          · right; left; linear_combination h
          · right; right; linear_combination h
        have hpy' : py = 1 ∨ py = 2 := by
          rcases zmod3_cases py with rfl | rfl | rfl
          · exact (hpy rfl).elim
          · left; rfl
          · right; rfl
        rcases hpx with rfl | rfl | rfl <;> rcases hpy' with rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
      have hne_pt : ∀ {x₁ y₁ x₂ y₂ : ZMod 3} {h₁ h₂},
          (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → mkTernPt x₁ y₁ h₁ ≠ mkTernPt x₂ y₂ h₂ := by
        intro x₁ y₁ x₂ y₂ h₁ h₂ hne heq'
        have hx := congrArg (fun Z : AffinePt ternaryCurve => Z.1.1) heq'
        have hy := congrArg (fun Z : AffinePt ternaryCurve => Z.1.2) heq'
        exact hne.elim (fun h => h hx) (fun h => h hy)
      have hx01 : x ≠ x + 1 := by intro h; exact absurd (by linear_combination -h : (1 : ZMod 3) = 0) (by decide)
      have hx02 : x ≠ x + 2 := by intro h; exact absurd (by linear_combination -h : (2 : ZMod 3) = 0) (by decide)
      have hx12 : x + 1 ≠ x + 2 := by intro h; exact absurd (by linear_combination -h : (1 : ZMod 3) = 0) (by decide)
      have hy12 : (1 : ZMod 3) ≠ 2 := by decide
      have h01nm : p01 ∉ ({p02, p11, p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_pt (Or.inr hy12), hne_pt (Or.inl hx01), hne_pt (Or.inl hx01),
          hne_pt (Or.inl hx02), hne_pt (Or.inl hx02)⟩
      have h02nm : p02 ∉ ({p11, p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_pt (Or.inl hx01), hne_pt (Or.inl hx01), hne_pt (Or.inl hx02), hne_pt (Or.inl hx02)⟩
      have h11nm : p11 ∉ ({p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_pt (Or.inr hy12), hne_pt (Or.inl hx12), hne_pt (Or.inl hx12)⟩
      have h12nm : p12 ∉ ({p21, p22} : Finset (AffinePt ternaryCurve)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_pt (Or.inl hx12), hne_pt (Or.inl hx12)⟩
      have h21nm : p21 ∉ ({p22} : Finset (AffinePt ternaryCurve)) := by
        simp only [mem_singleton]
        exact hne_pt (Or.inr hy12)
      have hag_sum : (Finset.univ.filter (fun P : AffinePt ternaryCurve => w P = c P)).card =
          (if w p01 = c p01 then 1 else 0) + (if w p02 = c p02 then 1 else 0) +
          (if w p11 = c p11 then 1 else 0) + (if w p12 = c p12 then 1 else 0) +
          (if w p21 = c p21 then 1 else 0) + (if w p22 = c p22 then 1 else 0) := by
        rw [Finset.card_filter, huniv, Finset.sum_insert h01nm, Finset.sum_insert h02nm,
          Finset.sum_insert h11nm, Finset.sum_insert h12nm, Finset.sum_insert h21nm,
          Finset.sum_singleton]
        omega
      have h01 : w p01 = c p01 := ha0.symm
      have h02 : w p02 = c p02 := by
        change w (mkTernPt x 2 (by decide)) = a + b * x
        rw [← heq]
        exact ha0.symm
      have hag4 : 4 ≤ (Finset.univ.filter (fun P : AffinePt ternaryCurve => w P = c P)).card := by
        rw [hag_sum, ite_eq_left h01, ite_eq_left h02]
        have hc1 : (if w p11 = c p11 then 1 else 0) + (if w p12 = c p12 then 1 else 0) +
            (if w p21 = c p21 then 1 else 0) + (if w p22 = c p22 then 1 else 0) ≥ 2 := by
          exact hcnt
        omega
      have hhd := hammingDist_eq_card_sub_agree w c
      rw [ternary_card_affinePt] at hhd
      exact (codeDist_le_of_mem hc).trans (by omega)
    omega
  · intro hne
    have hle : codeDist (codeC2 ternaryCurve) w ≤ 3 := by
      have h := codeDist_codeC2_le hodd ternaryCurve hN w
      rw [ternary_card_affinePt] at h
      exact h
    apply le_antisymm hle
    rw [le_codeDist_iff]
    intro c hc
    rcases (mem_codeC2_iff ternaryCurve c).mp hc with ⟨a, b, rfl⟩
    have hdis : ∀ x : ZMod 3,
        w (mkTernPt x 1 (by decide)) ≠ a + b * x ∨
        w (mkTernPt x 2 (by decide)) ≠ a + b * x := by
      intro x
      by_contra h
      push Not at h
      exact hne x (h.1.trans h.2.symm)
    let pick : ZMod 3 → AffinePt ternaryCurve := fun x =>
      if w (mkTernPt x 1 (by decide)) ≠ a + b * x then mkTernPt x 1 (by decide)
      else mkTernPt x 2 (by decide)
    have hinj : Function.Injective pick := by
      intro x y hxy
      have hx := congrArg (fun P : AffinePt ternaryCurve => P.1.1) hxy
      simp only [pick] at hx
      split_ifs at hx <;> simpa [mkTernPt] using hx
    have hsub : (Finset.univ : Finset (ZMod 3)).image pick ⊆
        Finset.univ.filter (fun P : AffinePt ternaryCurve => w P ≠ a + b * P.1.1) := by
      intro P hP
      rcases mem_image.mp hP with ⟨x, _, rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [pick]
      split_ifs with h1
      · simpa [mkTernPt] using h1
      · rcases hdis x with h1' | h2'
        · exact (h1 h1').elim
        · simpa [mkTernPt] using h2'
    calc 3 = (Finset.univ : Finset (ZMod 3)).card := by rw [card_univ, ZMod.card]
      _ = ((Finset.univ : Finset (ZMod 3)).image pick).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ hammingDist w (fun P : AffinePt ternaryCurve => a + b * P.1.1) := card_le_card hsub

lemma ternary_card_deepHoles : (deepHoles (codeC2 ternaryCurve)).card = 216 := by
  let DistPair := { p : ZMod 3 × ZMod 3 // p.1 ≠ p.2 }
  let toFun : (ZMod 3 → DistPair) → (AffinePt ternaryCurve → ZMod 3) := fun f P =>
    if P.1.2 = 1 then (f P.1.1).1.1 else (f P.1.1).1.2
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hinj : Function.Injective toFun := by
    intro f g hfg
    ext x
    · have h1 := congrFun hfg (mkTernPt x 1 (by decide))
      simpa [toFun, mkTernPt] using h1
    · have h2 := congrFun hfg (mkTernPt x 2 (by decide))
      simpa [toFun, mkTernPt, h21] using h2
  have himg : (Finset.univ : Finset (ZMod 3 → DistPair)).image toFun =
      deepHoles (codeC2 ternaryCurve) := by
    ext w
    rw [mem_image]
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [mem_univ, true_and, ternary_deepHole_iff]
    constructor
    · rintro ⟨f, rfl⟩ x
      simpa [toFun, mkTernPt, h21] using (f x).2
    · intro hw
      refine ⟨fun x => ⟨(w (mkTernPt x 1 (by decide)), w (mkTernPt x 2 (by decide))), hw x⟩, ?_⟩
      ext P
      rcases P with ⟨⟨px, py⟩, hP⟩
      have hpy : py ≠ 0 := (ternaryCurve_eq_iff px py).mp ((mem_affinePoints_iff _ _).mp hP)
      have hpy' : py = 1 ∨ py = 2 := by
        rcases zmod3_cases py with rfl | rfl | rfl
        · exact (hpy rfl).elim
        · left; rfl
        · right; rfl
      rcases hpy' with rfl | rfl
      · rfl
      · simp [toFun, mkTernPt, h21]
  rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, ZMod.card]
  have hdp : Fintype.card DistPair = 6 := by decide
  rw [hdp]
  norm_num

/-- **C2 (Explicit ternary `k = 2` counterexample, unconditional).** -/
theorem ternary_dim2_counterexample :
    ternaryCurve.IsElliptic ∧
    ternaryCurve.IsCharNeTwoNF ∧
    Fintype.card (AffinePt ternaryCurve) = 6 ∧
    (∀ i : Fin 6, ∃ h : ternaryCoords i ∈ affinePoints ternaryCurve,
      ternaryWitness ⟨ternaryCoords i, h⟩ = (![2, 1, 1, 2, 1, 2] : Fin 6 → ZMod 3) i) ∧
    coveringRadius (codeC2 ternaryCurve) = 3 ∧
    codeDist (codeC2 ternaryCurve) ternaryWitness = 3 ∧
    ternaryWitness ∉ codeC3 ternaryCurve ∧
    (deepHoles (codeC2 ternaryCurve)).card = 216 ∧
    (proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve)).card = 18 ∧
    (deepHoles (codeC2 ternaryCurve) \
      proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve)).card = 198 ∧
    (signFamily ternaryCurve).card = 72 := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have hC1 := dim2_deep_holes_and_sign_family hodd ternaryCurve hN
  have hρ : coveringRadius (codeC2 ternaryCurve) = 3 := by
    rw [hC1.2.1, ternary_card_affinePt]
  have hcoords : ∀ i : Fin 6, ∃ h : ternaryCoords i ∈ affinePoints ternaryCurve,
      ternaryWitness ⟨ternaryCoords i, h⟩ = (![2, 1, 1, 2, 1, 2] : Fin 6 → ZMod 3) i := by
    intro i
    refine ⟨ternaryCoords_mem i, ?_⟩
    fin_cases i <;> decide
  have hw_dh : codeDist (codeC2 ternaryCurve) ternaryWitness = 3 := by
    have hdh : IsDeepHole (codeC2 ternaryCurve) ternaryWitness := by
      rw [ternary_deepHole_iff]
      intro x
      fin_cases x <;> decide
    unfold IsDeepHole at hdh
    rw [hρ] at hdh
    exact hdh
  have hw_not_c3 : ternaryWitness ∉ codeC3 ternaryCurve := by
    intro h3
    rcases (mem_codeC3_iff ternaryCurve ternaryWitness).mp h3 with ⟨a, b, c, habc⟩
    have h01 := congrFun habc (mkTernPt 0 1 (by decide))
    have h02 := congrFun habc (mkTernPt 0 2 (by decide))
    have h11 := congrFun habc (mkTernPt 1 1 (by decide))
    have h12 := congrFun habc (mkTernPt 1 2 (by decide))
    have hv01 : ternaryWitness (mkTernPt 0 1 (by decide)) = 2 := by decide
    have hv02 : ternaryWitness (mkTernPt 0 2 (by decide)) = 1 := by decide
    have hv11 : ternaryWitness (mkTernPt 1 1 (by decide)) = 1 := by decide
    have hv12 : ternaryWitness (mkTernPt 1 2 (by decide)) = 2 := by decide
    rw [hv01] at h01; rw [hv02] at h02; rw [hv11] at h11; rw [hv12] at h12
    simp only [mkTernPt] at h01 h02 h11 h12
    have h3z : (3 : ZMod 3) = 0 := rfl
    have hc1 : c = 2 := by linear_combination h01 - h02 - h3z
    have hc2 : c = 1 := by linear_combination h11 - h12
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  have hsf : (signFamily ternaryCurve).card = 72 := by
    rw [hC1.2.2.2.1, ternary_card_pairedAbscissas, ZMod.card]; norm_num
  have hprop : (proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve)).card = 18 := by
    rw [hC1.2.2.2.2.2.1, ZMod.card]; norm_num
  have hprop_sub : proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) ⊆
      deepHoles (codeC2 ternaryCurve) := by
    have hsub1 : proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) ⊆
        signFamily ternaryCurve := by
      rw [hC1.2.2.2.2.1]
      exact @Finset.filter_subset _ _ (Classical.decPred _) _
    exact hsub1.trans hC1.2.2.1
  have hmissed : (deepHoles (codeC2 ternaryCurve) \
      proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve)).card = 198 := by
    rw [Finset.card_sdiff_of_subset hprop_sub, ternary_card_deepHoles, hprop]
  exact ⟨ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve, ternary_card_affinePt,
    hcoords, hρ, hw_dh, hw_not_c3, ternary_card_deepHoles, hprop, hmissed, hsf⟩

end EllipticCurveDeepHoles
