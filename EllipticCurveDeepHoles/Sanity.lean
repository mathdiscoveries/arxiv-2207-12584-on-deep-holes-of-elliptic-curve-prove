/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Domain-Model Calibration and Hypothesis-Satisfiability Witnesses (`Sanity`)

Exercises exported definitions on affirmative and negative concrete examples over
`ZMod 3`, provides hypothesis-satisfiability witnesses for every conditional compared
theorem (`C1`, `C3`–`C9`), and instantiates `C1` and `C3`–`C7` on `ternaryCurve` (`y² = x³ - x + 1` over `ZMod 3`): `instantiation_C1` checks
`ρ(C₂) = 3` and `|signFamily| = 72`, `instantiation_C3` checks `M₃ = 7` (`378` deep holes,
`324` missed), `instantiation_C4_and_C5` combines `C2`'s already-proved total of `216` deep
holes with `C4` (`216 = M₄ · 2 · 9`) to derive `M₄ = 12` and applies `C5` to identify
`quarticFormula ternaryCurve = 12`, and `instantiation_C6_and_C7` instantiates `C6`–`C7`.
-/

@[expose] public section

namespace EllipticCurveDeepHoles.Sanity

open Finset EllipticCurveDeepHoles

section TernaryHelpers

def tPt (x y : ZMod 3) (hy : y ≠ 0) : AffinePt ternaryCurve :=
  ⟨(x, y), (mem_affinePoints_iff ternaryCurve (x, y)).mpr ((ternaryCurve_eq_iff x y).mpr hy)⟩

def p01 : AffinePt ternaryCurve := tPt 0 1 (by decide)
def p02 : AffinePt ternaryCurve := tPt 0 2 (by decide)
def p11 : AffinePt ternaryCurve := tPt 1 1 (by decide)
def p12 : AffinePt ternaryCurve := tPt 1 2 (by decide)
def p21 : AffinePt ternaryCurve := tPt 2 1 (by decide)
def p22 : AffinePt ternaryCurve := tPt 2 2 (by decide)

private lemma univ_ternary :
    (Finset.univ : Finset (AffinePt ternaryCurve)) = {p01, p02, p11, p12, p21, p22} := by
  ext ⟨⟨x, y⟩, hP⟩
  simp only [mem_univ, true_iff, mem_insert, mem_singleton]
  have hy : y ≠ 0 := (ternaryCurve_eq_iff x y).mp ((mem_affinePoints_iff _ _).mp hP)
  fin_cases x <;> fin_cases y
  · exact (hy rfl).elim
  · left; rfl
  · right; left; rfl
  · exact (hy rfl).elim
  · right; right; left; rfl
  · right; right; right; left; rfl
  · exact (hy rfl).elim
  · right; right; right; right; left; rfl
  · right; right; right; right; right; rfl

private lemma sum_ternary_pts {M : Type*} [AddCommMonoid M] (f : AffinePt ternaryCurve → M) :
    ∑ P : AffinePt ternaryCurve, f P = f p01 + f p02 + f p11 + f p12 + f p21 + f p22 := by
  rw [univ_ternary]
  have h01 : p01 ∉ ({p02, p11, p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
  have h02 : p02 ∉ ({p11, p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
  have h11 : p11 ∉ ({p12, p21, p22} : Finset (AffinePt ternaryCurve)) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;>
      intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
  have h12 : p12 ∉ ({p21, p22} : Finset (AffinePt ternaryCurve)) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;>
      intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
  have h21 : p21 ∉ ({p22} : Finset (AffinePt ternaryCurve)) := by
    simp only [mem_singleton]; intro h
    exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_insert h11,
    Finset.sum_insert h12, Finset.sum_insert h21, Finset.sum_singleton]
  abel

private lemma ternary_totalSum_eq_zero : totalSum ternaryCurve = 0 := by
  unfold totalSum
  rw [sum_ternary_pts]
  have h0 : toPoint ternaryCurve p02 = -(toPoint ternaryCurve p01) := by
    rw [neg_toPoint_eq]; rfl
  have h1 : toPoint ternaryCurve p12 = -(toPoint ternaryCurve p11) := by
    rw [neg_toPoint_eq]; rfl
  have h2 : toPoint ternaryCurve p22 = -(toPoint ternaryCurve p21) := by
    rw [neg_toPoint_eq]; rfl
  rw [h0, h1, h2]
  abel

end TernaryHelpers

section DomainCalibrations

/-- Affirmative and negative membership checks on `affinePoints ternaryCurve`. -/
lemma sanity_affinePoints :
    ((0 : ZMod 3), (1 : ZMod 3)) ∈ affinePoints ternaryCurve ∧
    ((0 : ZMod 3), (0 : ZMod 3)) ∉ affinePoints ternaryCurve := by
  rw [mem_affinePoints_iff, mem_affinePoints_iff, ternaryCurve_eq_iff, ternaryCurve_eq_iff]
  decide

/-- Cardinality and zero/non-zero checks on `allPoints ternaryCurve`. -/
lemma sanity_allPoints :
    (0 : ternaryCurve.toAffine.Point) ∈ allPoints ternaryCurve ∧
    toPoint ternaryCurve p01 ≠ 0 ∧
    (allPoints ternaryCurve).card = 7 := by
  refine ⟨mem_allPoints ternaryCurve 0, toPoint_ne_zero ternaryCurve p01, ?_⟩
  rw [card_allPoints, ternary_card_affinePt]

/-- Affirmative and negative `pairedAbscissas` calibration:
`0 ∈ pairedAbscissas ternaryCurve`, whereas on `y² = x³ - x` over `ZMod 3`, `0` has a single
point `(0, 0)` and is excluded. -/
lemma sanity_pairedAbscissas :
    (0 : ZMod 3) ∈ pairedAbscissas ternaryCurve ∧
    (0 : ZMod 3) ∉ pairedAbscissas (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve (ZMod 3)) := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  constructor
  · exact (mem_pairedAbscissas_iff hodd ternaryCurve 0).mpr ⟨p01, rfl, by decide⟩
  · let W2 : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
    have : W2.IsCharNeTwoNF := ⟨rfl, rfl⟩
    rw [mem_pairedAbscissas_iff hodd W2 0]
    rintro ⟨P, hPx, hPy⟩
    have hcub := affinePt_eq_cubic W2 P
    rw [hPx] at hcub
    have h0 : P.1.2 * P.1.2 = 0 := by simpa [W2, sq] using hcub
    exact hPy ((mul_eq_zero.mp h0).elim id id)

/-- Affirmative and negative `codeDist`, `IsDeepHole`, `signFamily`, and `proposedWords` checks. -/
lemma sanity_codeDist_and_deepHole :
    codeDist (codeC2 ternaryCurve) 0 = 0 ∧
    ¬ IsDeepHole (codeC2 ternaryCurve) 0 ∧
    IsDeepHole (codeC2 ternaryCurve) ternaryWitness ∧
    ternaryWitness ∈ signFamily ternaryCurve ∧
    ternaryWitness ∉ proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) ∧
    signWord ternaryCurve 0 0 1 (fun _ => true) ∈
      proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) := by
  have hC2 := ternary_dim2_counterexample
  have h0 : codeDist (codeC2 ternaryCurve) 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (codeDist_le_of_mem (codeC2 ternaryCurve).zero_mem).trans (by simp)
  have hnotdh : ¬ IsDeepHole (codeC2 ternaryCurve) 0 := by
    unfold IsDeepHole
    rw [h0, hC2.2.2.2.2.1]
    decide
  have hdh : IsDeepHole (codeC2 ternaryCurve) ternaryWitness := by
    unfold IsDeepHole
    rw [hC2.2.2.2.2.1, hC2.2.2.2.2.2.1]
  have hsf : ternaryWitness ∈ signFamily ternaryCurve := by
    unfold signFamily
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_univ _, 0, 0, 1, (fun x => decide (x ≠ 0)), one_ne_zero, ?_, rfl⟩
    intro x hx
    exfalso
    have hodd : (2 : ZMod 3) ≠ 0 := by decide
    exact hx ((mem_pairedAbscissas_iff hodd ternaryCurve x).mpr
      ⟨tPt x 1 one_ne_zero, rfl, one_ne_zero⟩)
  have hnotprop : ternaryWitness ∉ proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) := by
    unfold proposedWords
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    intro h
    exact hC2.2.2.2.2.2.2.1 h.2.1
  have hprop : signWord ternaryCurve 0 0 1 (fun _ => true) ∈
      proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) := by
    unfold proposedWords
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [mem_codeC3_iff]
      exact ⟨0, 0, 1, by ext P; simp [signWord]⟩
    · intro h2
      rcases (mem_codeC2_iff ternaryCurve _).mp h2 with ⟨a, b, hab⟩
      have h1 := congrFun hab p01
      have h2' := congrFun hab p02
      simp only [signWord, p01, p02, tPt] at h1 h2'
      exact absurd (h1.trans h2'.symm) (by decide)
  exact ⟨h0, hnotdh, hdh, hsf, hnotprop, hprop⟩

/-- Affirmative and negative values of `quarticBase` (including `(7, 12) ↦ -8`, showing the
secant-intersection correction is necessary for `M₄ > 1`). -/
lemma sanity_quarticBase :
    quarticBase 3 6 = 4 ∧ quarticBase 7 12 = -8 ∧ quarticBase 9 15 = -35 := by
  decide

/-- `HasseBound` holds on `ternaryCurve` (`(6 - 3)² = 9 ≤ 12`). -/
lemma sanity_hasse_ternary : HasseBound ternaryCurve := by
  unfold HasseBound
  rw [ternary_card_affinePt, ZMod.card]
  norm_num

end DomainCalibrations

section ExplicitParityCheckMatrices

private lemma zmod3_01 : (0 : ZMod 3) ≠ 1 := by decide
private lemma zmod3_02 : (0 : ZMod 3) ≠ 2 := by decide
private lemma zmod3_10 : (1 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_12 : (1 : ZMod 3) ≠ 2 := by decide
private lemma zmod3_20 : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_21 : (2 : ZMod 3) ≠ 1 := by decide

attribute [local simp] zmod3_01 zmod3_02 zmod3_10 zmod3_12 zmod3_20 zmod3_21

/-- Explicit `4 × 6` parity-check matrix of `codeC2 ternaryCurve`. -/
def H4 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3) :=
  fun i P =>
    match i with
    | ⟨0, _⟩ => if P.1.1 = 0 then (if P.1.2 = 1 then 1 else 2) else 0
    | ⟨1, _⟩ => if P.1.1 = 1 then (if P.1.2 = 1 then 1 else 2) else 0
    | ⟨2, _⟩ => if P.1.1 = 2 then (if P.1.2 = 1 then 1 else 2) else 0
    | ⟨3, _⟩ => if P.1.2 = 1 then 1 else 0

/-- Explicit `3 × 6` parity-check matrix of `codeC3 ternaryCurve`. -/
def H3 : Matrix (Fin 3) (AffinePt ternaryCurve) (ZMod 3) :=
  fun i P =>
    match i with
    | ⟨0, _⟩ =>
      if P.1.1 = 0 then (if P.1.2 = 1 then 1 else 2)
      else if P.1.1 = 1 then (if P.1.2 = 1 then 2 else 1)
      else 0
    | ⟨1, _⟩ =>
      if P.1.1 = 0 then (if P.1.2 = 1 then 1 else 2)
      else if P.1.1 = 2 then (if P.1.2 = 1 then 2 else 1)
      else 0
    | ⟨2, _⟩ => 1

/-- Explicit `2 × 6` parity-check matrix of the codimension-1 extension `C₄ = span{1, x, y, x²}`. -/
def H2 : Matrix (Fin 2) (AffinePt ternaryCurve) (ZMod 3) :=
  fun i P => H3 ⟨i.1, by omega⟩ P

private lemma H4_mulVec_eval (w : AffinePt ternaryCurve → ZMod 3) :
    H4.mulVec w 0 = w p01 + 2 * w p02 ∧
    H4.mulVec w 1 = w p11 + 2 * w p12 ∧
    H4.mulVec w 2 = w p21 + 2 * w p22 ∧
    H4.mulVec w 3 = w p01 + w p11 + w p21 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct]
    rw [sum_ternary_pts]
    simp [H4, p01, p02, p11, p12, p21, p22, tPt]

private lemma H3_mulVec_eval (w : AffinePt ternaryCurve → ZMod 3) :
    H3.mulVec w 0 = w p01 + 2 * w p02 + 2 * w p11 + w p12 ∧
    H3.mulVec w 1 = w p01 + 2 * w p02 + 2 * w p21 + w p22 ∧
    H3.mulVec w 2 = w p01 + w p02 + w p11 + w p12 + w p21 + w p22 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct]
    rw [sum_ternary_pts]
    simp [H3, p01, p02, p11, p12, p21, p22, tPt]

private lemma H4_ker_eq_codeC2 : LinearMap.ker H4.mulVecLin = codeC2 ternaryCurve := by
  ext w
  rw [LinearMap.mem_ker, mem_codeC2_iff]
  show H4.mulVec w = 0 ↔ _
  have ev := H4_mulVec_eval w
  constructor
  · intro h0
    have e0 : w p01 + 2 * w p02 = 0 := by rw [← ev.1, h0]; rfl
    have e1 : w p11 + 2 * w p12 = 0 := by rw [← ev.2.1, h0]; rfl
    have e2 : w p21 + 2 * w p22 = 0 := by rw [← ev.2.2.1, h0]; rfl
    have e3 : w p01 + w p11 + w p21 = 0 := by rw [← ev.2.2.2, h0]; rfl
    refine ⟨w p01, w p11 - w p01, ?_⟩
    ext ⟨⟨x, y⟩, hP⟩
    have hy : y ≠ 0 := (ternaryCurve_eq_iff x y).mp ((mem_affinePoints_iff _ _).mp hP)
    fin_cases x <;> fin_cases y
    · exact (hy rfl).elim
    · change w p01 = w p01 + (w p11 - w p01) * 0; ring
    · change w p02 = w p01 + (w p11 - w p01) * 0
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -e0 + h3 * w p02
    · exact (hy rfl).elim
    · change w p11 = w p01 + (w p11 - w p01) * 1; ring
    · change w p12 = w p01 + (w p11 - w p01) * 1
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -e1 + h3 * w p12
    · exact (hy rfl).elim
    · change w p21 = w p01 + (w p11 - w p01) * 2
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination e3 - h3 * w p11
    · change w p22 = w p01 + (w p11 - w p01) * 2
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -e2 + e3 + h3 * (w p22 - w p11)
  · rintro ⟨a, b, rfl⟩
    ext i
    have h3 : (3 : ZMod 3) = 0 := rfl
    fin_cases i
    · change H4.mulVec _ 0 = 0; rw [ev.1]; simp [p01, p02, tPt]; linear_combination h3 * a
    · change H4.mulVec _ 1 = 0; rw [ev.2.1]; simp [p11, p12, tPt]; linear_combination h3 * (a + b)
    · change H4.mulVec _ 2 = 0; rw [ev.2.2.1]; simp [p21, p22, tPt]; linear_combination h3 * (a + 2 * b)
    · change H4.mulVec _ 3 = 0; rw [ev.2.2.2]; simp [p01, p11, p21, tPt]; linear_combination h3 * (a + b)

private lemma H4_surj : Function.Surjective H4.mulVec := by
  intro v
  let w : AffinePt ternaryCurve → ZMod 3 := fun P =>
    if P.1.1 = 0 then (if P.1.2 = 1 then v 3 else v 3 - v 0)
    else if P.1.1 = 1 then (if P.1.2 = 1 then 0 else -v 1)
    else (if P.1.2 = 1 then 0 else -v 2)
  refine ⟨w, ?_⟩
  have ev := H4_mulVec_eval w
  have h3 : (3 : ZMod 3) = 0 := rfl
  ext i
  fin_cases i
  · change H4.mulVec w 0 = v 0; rw [ev.1]
    simp [w, p01, p02, tPt]
    linear_combination h3 * (v 3 - v 0)
  · change H4.mulVec w 1 = v 1; rw [ev.2.1]
    simp [w, p11, p12, tPt]
    linear_combination -h3 * v 1
  · change H4.mulVec w 2 = v 2; rw [ev.2.2.1]
    simp [w, p21, p22, tPt]
    linear_combination -h3 * v 2
  · change H4.mulVec w 3 = v 3; rw [ev.2.2.2]
    simp [w, p01, p11, p21, tPt]

private lemma H3_ker_eq_codeC3 : LinearMap.ker H3.mulVecLin = codeC3 ternaryCurve := by
  ext w
  rw [LinearMap.mem_ker, mem_codeC3_iff]
  show H3.mulVec w = 0 ↔ _
  have ev := H3_mulVec_eval w
  have h3 : (3 : ZMod 3) = 0 := rfl
  constructor
  · intro h0
    have e0 : w p01 + 2 * w p02 + 2 * w p11 + w p12 = 0 := by rw [← ev.1, h0]; rfl
    have e1 : w p01 + 2 * w p02 + 2 * w p21 + w p22 = 0 := by rw [← ev.2.1, h0]; rfl
    have e2 : w p01 + w p02 + w p11 + w p12 + w p21 + w p22 = 0 := by rw [← ev.2.2, h0]; rfl
    let a : ZMod 3 := 2 * (w p01 + w p02)
    let c : ZMod 3 := 2 * (w p01 - w p02)
    let b : ZMod 3 := 2 * (w p11 + w p12) - a
    refine ⟨a, b, c, ?_⟩
    ext ⟨⟨x, y⟩, hP⟩
    have hy : y ≠ 0 := (ternaryCurve_eq_iff x y).mp ((mem_affinePoints_iff _ _).mp hP)
    fin_cases x <;> fin_cases y
    · exact (hy rfl).elim
    · change w p01 = a + b * 0 + c * 1; simp only [a, b, c]; linear_combination -h3 * w p01
    · change w p02 = a + b * 0 + c * 2; simp only [a, b, c]; linear_combination h3 * (w p02 - 2 * w p01)
    · exact (hy rfl).elim
    · change w p11 = a + b * 1 + c * 1
      simp only [a, b, c]; linear_combination e0 - h3 * (w p01 + w p11 + w p12)
    · change w p12 = a + b * 1 + c * 2
      simp only [a, b, c]; linear_combination -e0 + h3 * (2 * w p02 - w p01)
    · exact (hy rfl).elim
    · change w p21 = a + b * 2 + c * 1
      simp only [a, b, c]; linear_combination e1 - e2 + h3 * (w p02 - w p11 - w p12)
    · change w p22 = a + b * 2 + c * 2
      simp only [a, b, c]; linear_combination -e1 - e2 + h3 * (3 * w p02 - w p11 - w p12 + w p21 + w p22)
  · rintro ⟨a, b, c, rfl⟩
    ext i
    fin_cases i
    · change H3.mulVec _ 0 = 0; rw [ev.1]; simp [p01, p02, p11, p12, tPt]
      linear_combination h3 * (2 * a + b + 3 * c)
    · change H3.mulVec _ 1 = 0; rw [ev.2.1]; simp [p01, p02, p21, p22, tPt]
      linear_combination h3 * (2 * a + 2 * b + 3 * c)
    · change H3.mulVec _ 2 = 0; rw [ev.2.2]; simp [p01, p02, p11, p12, p21, p22, tPt]
      linear_combination h3 * (2 * a + 2 * b + 3 * c)

private lemma H3_surj : Function.Surjective H3.mulVec := by
  intro v
  let w : AffinePt ternaryCurve → ZMod 3 := fun P =>
    if P.1.1 = 0 then -v 2 + v 0 + v 1
    else if P.1.1 = 1 then (if P.1.2 = 1 then 0 else v 0)
    else (if P.1.2 = 1 then 0 else v 1)
  refine ⟨w, ?_⟩
  have ev := H3_mulVec_eval w
  have h3 : (3 : ZMod 3) = 0 := rfl
  ext i
  fin_cases i
  · change H3.mulVec w 0 = v 0; rw [ev.1]
    simp [w, p01, p02, p11, p12, tPt]
    linear_combination h3 * (v 0 + v 1 - v 2)
  · change H3.mulVec w 1 = v 1; rw [ev.2.1]
    simp [w, p01, p02, p21, p22, tPt]
    linear_combination h3 * (v 0 + v 1 - v 2)
  · change H3.mulVec w 2 = v 2; rw [ev.2.2]
    simp [w, p01, p02, p11, p12, p21, p22, tPt]
    linear_combination h3 * (v 0 + v 1 - v 2)

private lemma H3_col01_ne_zero (P : AffinePt ternaryCurve) :
    colVec H3 P 0 ≠ 0 ∨ colVec H3 P 1 ≠ 0 := by
  rcases P with ⟨⟨px, py⟩, hP⟩
  have hpy : py ≠ 0 := (ternaryCurve_eq_iff px py).mp ((mem_affinePoints_iff _ _).mp hP)
  have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hcases px with rfl | rfl | rfl <;> rcases hcases py with rfl | rfl | rfl
  · exact (hpy rfl).elim
  · left; simp [colVec, H3]
  · left; simp [colVec, H3]
  · exact (hpy rfl).elim
  · left; simp [colVec, H3]
  · left; simp [colVec, H3]
  · exact (hpy rfl).elim
  · right; simp [colVec, H3]
  · right; simp [colVec, H3]

private lemma H2_surj : Function.Surjective H2.mulVec := by
  intro v
  rcases H3_surj ![v 0, v 1, 0] with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  ext i
  fin_cases i
  · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 0
  · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 1

private lemma H4_hcol3 :
    ∀ P Q R : AffinePt ternaryCurve, ({P, Q, R} : Finset (AffinePt ternaryCurve)).card = 3 →
      LinearIndependent (ZMod 3) ![colVec H4 P, colVec H4 Q, colVec H4 R] := by
  intro P Q R hc3
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let e : AffinePt ternaryCurve → ZMod 3 :=
    Pi.single P (g 0) + Pi.single Q (g 1) + Pi.single R (g 2)
  have heH : H4.mulVec e = 0 := by
    show H4.mulVecLin (Pi.single P (g 0) + Pi.single Q (g 1) + Pi.single R (g 2)) = 0
    rw [map_add, map_add]
    show H4.mulVec (Pi.single P (g 0)) + H4.mulVec (Pi.single Q (g 1)) +
      H4.mulVec (Pi.single R (g 2)) = 0
    rw [mulVec_single, mulVec_single, mulVec_single]
    rw [Fin.sum_univ_three] at hg
    simpa [add_assoc] using hg
  have heC2 : e ∈ codeC2 ternaryCurve := by
    rw [← H4_ker_eq_codeC2]; exact heH
  rcases (mem_codeC2_iff ternaryCurve e).mp heC2 with ⟨a, b, hab⟩
  have hzero_outside : ∀ Z : AffinePt ternaryCurve, Z ∉ ({P, Q, R} : Finset _) → a + b * Z.1.1 = 0 := by
    intro Z hZ
    simp only [mem_insert, mem_singleton, not_or] at hZ
    have := congrFun hab Z
    simpa [e, Pi.single_eq_of_ne hZ.1, Pi.single_eq_of_ne hZ.2.1,
      Pi.single_eq_of_ne hZ.2.2] using this.symm
  have hcomp_card : ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, ternary_card_affinePt, hc3]
  -- At least two points in the 3-element complement have distinct x-coordinates
  have hroots : 2 ≤ (((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R}).image
      (fun Z => Z.1.1)).card := by
    by_contra hlt
    have hle1 : (((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R}).image
        (fun Z => Z.1.1)).card ≤ 1 := by omega
    have h3 : ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R}).card ≤ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R})
        (t := ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q, R}).image (fun Z => Z.1.1))
        (f := fun Z => Z.1.1) (fun Z hZ => mem_image_of_mem _ hZ)
      rw [hfib]
      calc ∑ x ∈ _, _ ≤ ∑ _x ∈ ((Finset.univ \ {P, Q, R}).image (fun Z : AffinePt ternaryCurve => Z.1.1)), 2 :=
            Finset.sum_le_sum (fun x _ =>
              (card_le_card (filter_subset_filter _ (subset_univ _))).trans
                (card_fiber_le_two ternaryCurve x))
        _ = _ * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hle1
        _ = 2 := by norm_num
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (((Finset.univ : Finset (AffinePt ternaryCurve)) \
      {P, Q, R}).image (fun Z => Z.1.1)).card) with ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩
  rcases mem_image.mp hx₁ with ⟨Z₁, hZ₁, rfl⟩
  rcases mem_image.mp hx₂ with ⟨Z₂, hZ₂, rfl⟩
  have hz1 := hzero_outside Z₁ (mem_sdiff.mp hZ₁).2
  have hz2 := hzero_outside Z₂ (mem_sdiff.mp hZ₂).2
  have hb : b = 0 := by
    have : b * (Z₁.1.1 - Z₂.1.1) = 0 := by linear_combination hz1 - hz2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx₁₂)
  have ha : a = 0 := by rw [hb, zero_mul, add_zero] at hz1; exact hz1
  have he0 : e = 0 := by rw [hab, ha, hb]; ext Z; simp
  have hPQ : P ≠ Q := by
    intro h; subst h; rw [insert_eq_of_mem (by simp : P ∈ ({P, R} : Finset _))] at hc3
    exact absurd hc3 (Nat.ne_of_lt (card_le_two.trans_lt (by norm_num)))
  have hPR : P ≠ R := by
    intro h; subst h; rw [insert_eq_of_mem (by simp : P ∈ ({Q, P} : Finset _))] at hc3
    exact absurd hc3 (Nat.ne_of_lt (card_le_two.trans_lt (by norm_num)))
  have hQR : Q ≠ R := by
    intro h; subst h; rw [pair_eq_singleton] at hc3
    exact absurd hc3 (Nat.ne_of_lt (card_le_two.trans_lt (by norm_num)))
  intro i
  fin_cases i
  · have := congrFun he0 P
    simpa [e, Pi.single_eq_of_ne hPQ, Pi.single_eq_of_ne hPR] using this
  · have := congrFun he0 Q
    simpa [e, Pi.single_eq_of_ne hPQ.symm, Pi.single_eq_of_ne hQR] using this
  · have := congrFun he0 R
    simpa [e, Pi.single_eq_of_ne hPR.symm, Pi.single_eq_of_ne hQR.symm] using this

private lemma H4_coplanar : CoplanarQuadrupleCriterion ternaryCurve H4 := by
  intro P₁ P₂ P₃ P₄ hc4
  let Qset : Finset (AffinePt ternaryCurve) := Finset.univ \ {P₁, P₂, P₃, P₄}
  have hQcard : Qset.card = 2 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, ternary_card_affinePt, hc4]
  rcases Finset.card_eq_two.mp hQcard with ⟨Q₁, Q₂, hQ12, hQeq⟩
  have hsum_all : toPoint ternaryCurve P₁ + toPoint ternaryCurve P₂ +
      toPoint ternaryCurve P₃ + toPoint ternaryCurve P₄ +
      (toPoint ternaryCurve Q₁ + toPoint ternaryCurve Q₂) = totalSum ternaryCurve := by
    have hunion : ({P₁, P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)) ∪ Qset = Finset.univ :=
      Finset.union_sdiff_of_subset (subset_univ _)
    have hdisj : Disjoint ({P₁, P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)) Qset :=
      Finset.disjoint_sdiff
    have htot : (({P₁, P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).sum (toPoint ternaryCurve)) +
        (Qset.sum (toPoint ternaryCurve)) = totalSum ternaryCurve := by
      unfold totalSum
      rw [← Finset.sum_union hdisj, hunion]
    have hPsum : ({P₁, P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).sum (toPoint ternaryCurve) =
        toPoint ternaryCurve P₁ + toPoint ternaryCurve P₂ +
          toPoint ternaryCurve P₃ + toPoint ternaryCurve P₄ := by
      have h1not : P₁ ∉ ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)) := by
        intro h; rw [insert_eq_of_mem h] at hc4
        have : ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
        omega
      have hc3' : ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).card = 3 := by
        rw [card_insert_of_notMem h1not] at hc4; omega
      have h2not : P₂ ∉ ({P₃, P₄} : Finset (AffinePt ternaryCurve)) := by
        intro h; rw [insert_eq_of_mem h] at hc3'
        have := card_le_two (a := P₃) (b := P₄); omega
      have hc2' : ({P₃, P₄} : Finset (AffinePt ternaryCurve)).card = 2 := by
        rw [card_insert_of_notMem h2not] at hc3'; omega
      have h34 : P₃ ≠ P₄ := by
        intro h; subst h; rw [pair_eq_singleton, card_singleton] at hc2'; omega
      rw [Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_pair h34]
      abel
    rw [hPsum, hQeq, Finset.sum_pair hQ12] at htot
    exact htot
  have hsum_iff : (toPoint ternaryCurve P₁ + toPoint ternaryCurve P₂ +
      toPoint ternaryCurve P₃ + toPoint ternaryCurve P₄ = totalSum ternaryCurve) ↔
      Q₁.1.1 = Q₂.1.1 := by
    constructor
    · intro hT
      have hQ0 : toPoint ternaryCurve Q₁ + toPoint ternaryCurve Q₂ = 0 := by
        have := hsum_all
        rw [hT] at this
        exact add_left_cancel (this.trans (add_zero _).symm)
      have hneg : toPoint ternaryCurve Q₂ = -(toPoint ternaryCurve Q₁) :=
        eq_neg_of_add_eq_zero_right hQ0
      rw [neg_toPoint_eq] at hneg
      have hQeq' : Q₂ = negAffinePt ternaryCurve Q₁ := toPoint_injective ternaryCurve hneg
      exact (congrArg (fun Z : AffinePt ternaryCurve => Z.1.1) hQeq').symm
    · intro hxeq
      have hQeq' : Q₂ = negAffinePt ternaryCurve Q₁ := by
        rcases fiber_eq_or_neg ternaryCurve hxeq.symm with rfl | h
        · exact (hQ12 rfl).elim
        · exact h
      have hQ0 : toPoint ternaryCurve Q₁ + toPoint ternaryCurve Q₂ = 0 := by
        rw [hQeq', ← neg_toPoint_eq, add_neg_cancel]
      simpa [hQ0] using hsum_all
  rw [hsum_iff]
  have h1not : P₁ ∉ ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)) := by
    intro h; rw [insert_eq_of_mem h] at hc4
    have : ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    omega
  have hc3' : ({P₂, P₃, P₄} : Finset (AffinePt ternaryCurve)).card = 3 := by
    rw [card_insert_of_notMem h1not] at hc4; omega
  have h2not : P₂ ∉ ({P₃, P₄} : Finset (AffinePt ternaryCurve)) := by
    intro h; rw [insert_eq_of_mem h] at hc3'
    have := card_le_two (a := P₃) (b := P₄); omega
  have hc2' : ({P₃, P₄} : Finset (AffinePt ternaryCurve)).card = 2 := by
    rw [card_insert_of_notMem h2not] at hc3'; omega
  have h34 : P₃ ≠ P₄ := by
    intro h; subst h; rw [pair_eq_singleton, card_singleton] at hc2'; omega
  have h12 : P₁ ≠ P₂ := fun h => h1not (by simp [h])
  have h13 : P₁ ≠ P₃ := fun h => h1not (by simp [h])
  have h14 : P₁ ≠ P₄ := fun h => h1not (by simp [h])
  have h23 : P₂ ≠ P₃ := fun h => h2not (by simp [h])
  have h24 : P₂ ≠ P₄ := fun h => h2not (by simp [h])
  have hQ1not : Q₁ ∉ ({P₁, P₂, P₃, P₄} : Finset _) :=
    (mem_sdiff.mp (by rw [hQeq]; simp : Q₁ ∈ Qset)).2
  have hQ2not : Q₂ ∉ ({P₁, P₂, P₃, P₄} : Finset _) :=
    (mem_sdiff.mp (by rw [hQeq]; simp : Q₂ ∈ Qset)).2
  constructor
  · intro hnotli
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    rcases hnotli with ⟨g, hcomb, i₀, hi₀⟩
    let e : AffinePt ternaryCurve → ZMod 3 :=
      Pi.single P₁ (g 0) + Pi.single P₂ (g 1) + Pi.single P₃ (g 2) + Pi.single P₄ (g 3)
    have heH : H4.mulVec e = 0 := by
      show H4.mulVecLin (Pi.single P₁ (g 0) + Pi.single P₂ (g 1) +
        Pi.single P₃ (g 2) + Pi.single P₄ (g 3)) = 0
      rw [map_add, map_add, map_add]
      show H4.mulVec (Pi.single P₁ (g 0)) + H4.mulVec (Pi.single P₂ (g 1)) +
        H4.mulVec (Pi.single P₃ (g 2)) + H4.mulVec (Pi.single P₄ (g 3)) = 0
      rw [mulVec_single, mulVec_single, mulVec_single, mulVec_single]
      rw [Fin.sum_univ_four] at hcomb
      simpa [add_assoc] using hcomb
    rcases (mem_codeC2_iff ternaryCurve e).mp (by rw [← H4_ker_eq_codeC2]; exact heH) with ⟨a, b, hab⟩
    have he_ne : e ≠ 0 := by
      intro h0
      apply hi₀
      fin_cases i₀
      · simpa [e, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h14] using
          congrFun h0 P₁
      · simpa [e, Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24] using
          congrFun h0 P₂
      · simpa [e, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm, Pi.single_eq_of_ne h34] using
          congrFun h0 P₃
      · simpa [e, Pi.single_eq_of_ne h14.symm, Pi.single_eq_of_ne h24.symm,
          Pi.single_eq_of_ne h34.symm] using congrFun h0 P₄
    have hz1 : a + b * Q₁.1.1 = 0 := by
      simp only [mem_insert, mem_singleton, not_or] at hQ1not
      simpa [e, Pi.single_eq_of_ne hQ1not.1, Pi.single_eq_of_ne hQ1not.2.1,
        Pi.single_eq_of_ne hQ1not.2.2.1, Pi.single_eq_of_ne hQ1not.2.2.2] using (congrFun hab Q₁).symm
    have hz2 : a + b * Q₂.1.1 = 0 := by
      simp only [mem_insert, mem_singleton, not_or] at hQ2not
      simpa [e, Pi.single_eq_of_ne hQ2not.1, Pi.single_eq_of_ne hQ2not.2.1,
        Pi.single_eq_of_ne hQ2not.2.2.1, Pi.single_eq_of_ne hQ2not.2.2.2] using (congrFun hab Q₂).symm
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul, add_zero] at hz1
      apply he_ne; rw [hab, hz1, hb0]; ext Z; simp
    have : b * (Q₁.1.1 - Q₂.1.1) = 0 := by linear_combination hz1 - hz2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  · intro hxeq hli
    let c : AffinePt ternaryCurve → ZMod 3 := fun Z => Z.1.1 - Q₁.1.1
    have hc_mem : c ∈ LinearMap.ker H4.mulVecLin := by
      rw [H4_ker_eq_codeC2, mem_codeC2_iff]
      exact ⟨-Q₁.1.1, 1, by ext Z; simp [c]; ring⟩
    have hc_eq : c = Pi.single P₁ (c P₁) + Pi.single P₂ (c P₂) +
        Pi.single P₃ (c P₃) + Pi.single P₄ (c P₄) := by
      ext Z
      by_cases hZ : Z ∈ ({P₁, P₂, P₃, P₄} : Finset _)
      · simp only [mem_insert, mem_singleton] at hZ
        rcases hZ with rfl | rfl | rfl | rfl
        · simp [Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h14]
        · simp [Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24]
        · simp [Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm, Pi.single_eq_of_ne h34]
        · simp [Pi.single_eq_of_ne h14.symm, Pi.single_eq_of_ne h24.symm, Pi.single_eq_of_ne h34.symm]
      · have hZQ : Z ∈ Qset := mem_sdiff.mpr ⟨mem_univ _, hZ⟩
        rw [hQeq, mem_insert, mem_singleton] at hZQ
        simp only [mem_insert, mem_singleton, not_or] at hZ
        simp only [Pi.add_apply, Pi.single_eq_of_ne hZ.1, Pi.single_eq_of_ne hZ.2.1,
          Pi.single_eq_of_ne hZ.2.2.1, Pi.single_eq_of_ne hZ.2.2.2, add_zero]
        rcases hZQ with rfl | rfl
        · simp [c]
        · simp [c, hxeq]
    have hcomb : ∑ i : Fin 4, (![c P₁, c P₂, c P₃, c P₄] i) •
        ![colVec H4 P₁, colVec H4 P₂, colVec H4 P₃, colVec H4 P₄] i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hH0 : H4.mulVec c = 0 := hc_mem
      rw [hc_eq] at hH0
      change H4.mulVecLin (Pi.single P₁ (c P₁) + Pi.single P₂ (c P₂) +
        Pi.single P₃ (c P₃) + Pi.single P₄ (c P₄)) = 0 at hH0
      rw [map_add, map_add, map_add] at hH0
      change H4.mulVec (Pi.single P₁ (c P₁)) + H4.mulVec (Pi.single P₂ (c P₂)) +
        H4.mulVec (Pi.single P₃ (c P₃)) + H4.mulVec (Pi.single P₄ (c P₄)) = 0 at hH0
      rw [mulVec_single, mulVec_single, mulVec_single, mulVec_single] at hH0
      simpa [add_assoc] using hH0
    have hz := Fintype.linearIndependent_iff.mp hli ![c P₁, c P₂, c P₃, c P₄] hcomb
    have hP1 : c P₁ = 0 := by simpa using hz 0
    have hP1x : P₁.1.1 = Q₁.1.1 := sub_eq_zero.mp hP1
    have h3pts : ({P₁, Q₁, Q₂} : Finset (AffinePt ternaryCurve)) ⊆
        Finset.univ.filter (fun Z => Z.1.1 = Q₁.1.1) := by
      intro Z hZ; simp only [mem_insert, mem_singleton] at hZ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hZ with rfl | rfl | rfl
      · exact hP1x
      · rfl
      · exact hxeq.symm
    have hcard3 : ({P₁, Q₁, Q₂} : Finset (AffinePt ternaryCurve)).card = 3 := by
      have hP1Q1 : P₁ ≠ Q₁ := fun h => hQ1not (by simp [← h])
      have hP1Q2 : P₁ ≠ Q₂ := fun h => hQ2not (by simp [← h])
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hQ12]
      · simp [hP1Q1, hP1Q2]
    have hle2 := card_fiber_le_two ternaryCurve Q₁.1.1
    have hle3 := card_le_card h3pts
    omega

private lemma H3_hcol2 :
    ∀ P Q : AffinePt ternaryCurve, P ≠ Q →
      LinearIndependent (ZMod 3) ![colVec H3 P, colVec H3 Q] := by
  intro P Q hPQ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let e : AffinePt ternaryCurve → ZMod 3 := Pi.single P (g 0) + Pi.single Q (g 1)
  have heH : H3.mulVec e = 0 := by
    show H3.mulVecLin (Pi.single P (g 0) + Pi.single Q (g 1)) = 0
    rw [map_add]
    show H3.mulVec (Pi.single P (g 0)) + H3.mulVec (Pi.single Q (g 1)) = 0
    rw [mulVec_single, mulVec_single]
    rw [Fin.sum_univ_two] at hg
    simpa using hg
  rcases (mem_codeC3_iff ternaryCurve e).mp (by rw [← H3_ker_eq_codeC3]; exact heH) with ⟨a, b, c, habc⟩
  have hzero_outside : ∀ Z : AffinePt ternaryCurve, Z ∉ ({P, Q} : Finset _) →
      a + b * Z.1.1 + c * Z.1.2 = 0 := by
    intro Z hZ
    simp only [mem_insert, mem_singleton, not_or] at hZ
    simpa [e, Pi.single_eq_of_ne hZ.1, Pi.single_eq_of_ne hZ.2] using (congrFun habc Z).symm
  have hcomp_card : ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q}).card = 4 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, ternary_card_affinePt, card_pair hPQ]
  have hc0 : c = 0 := by
    by_contra hcne
    have hsub : (Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q} ⊆
        Finset.univ.filter (fun Z => signWord ternaryCurve a b c (fun _ => true) Z = 0 + 0 * Z.1.1) := by
      intro Z hZ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [signWord] using hzero_outside Z (mem_sdiff.mp hZ).2
    have hle3 := signWord_agree_card_le_three ternaryCurve a b c 0 0 hcne (fun _ => true)
    have h4le := card_le_card hsub
    omega
  have heC2 : e ∈ codeC2 ternaryCurve := by
    rw [mem_codeC2_iff]
    exact ⟨a, b, by rw [habc, hc0]; ext Z; simp⟩
  have hroots : 2 ≤ (((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q}).image
      (fun Z => Z.1.1)).card := by
    by_contra hlt
    have hle1 : (((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q}).image
        (fun Z => Z.1.1)).card ≤ 1 := by omega
    have h4le : ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q}).card ≤ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q})
        (t := ((Finset.univ : Finset (AffinePt ternaryCurve)) \ {P, Q}).image (fun Z => Z.1.1))
        (f := fun Z => Z.1.1) (fun Z hZ => mem_image_of_mem _ hZ)
      rw [hfib]
      calc ∑ x ∈ _, _ ≤ ∑ _x ∈ ((Finset.univ \ {P, Q}).image (fun Z : AffinePt ternaryCurve => Z.1.1)), 2 :=
            Finset.sum_le_sum (fun x _ =>
              (card_le_card (filter_subset_filter _ (subset_univ _))).trans
                (card_fiber_le_two ternaryCurve x))
        _ = _ * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hle1
        _ = 2 := by norm_num
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (((Finset.univ : Finset (AffinePt ternaryCurve)) \
      {P, Q}).image (fun Z => Z.1.1)).card) with ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩
  rcases mem_image.mp hx₁ with ⟨Z₁, hZ₁, rfl⟩
  rcases mem_image.mp hx₂ with ⟨Z₂, hZ₂, rfl⟩
  have hz1 : a + b * Z₁.1.1 = 0 := by simpa [hc0] using hzero_outside Z₁ (mem_sdiff.mp hZ₁).2
  have hz2 : a + b * Z₂.1.1 = 0 := by simpa [hc0] using hzero_outside Z₂ (mem_sdiff.mp hZ₂).2
  have hb0 : b = 0 := by
    have : b * (Z₁.1.1 - Z₂.1.1) = 0 := by linear_combination hz1 - hz2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx₁₂)
  have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hz1; exact hz1
  have he0 : e = 0 := by rw [habc, ha0, hb0, hc0]; ext Z; simp
  intro i
  fin_cases i
  · simpa [e, Pi.single_eq_of_ne hPQ] using congrFun he0 P
  · simpa [e, Pi.single_eq_of_ne hPQ.symm] using congrFun he0 Q

end ExplicitParityCheckMatrices

section ConcreteTheoremInstantiations

/-- Concrete instantiation of `C1` (`dim2_deep_holes_and_sign_family`) on `ternaryCurve`. -/
lemma instantiation_C1 :
    coveringRadius (codeC2 ternaryCurve) = 3 ∧
    (signFamily ternaryCurve).card = 72 := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have h := dim2_deep_holes_and_sign_family hodd ternaryCurve hN
  exact ⟨by rw [h.2.1, ternary_card_affinePt],
    by rw [h.2.2.2.1, ternary_card_pairedAbscissas, ZMod.card]; norm_num⟩

/-- Concrete instantiation of `C3` (`redundancy_three_deep_holes_and_strictness`) on
`ternaryCurve` with explicit `3 × 6` parity-check matrix `H3` and extension `ker H2`. -/
lemma instantiation_C3 :
    coveringRadius (LinearMap.ker H3.mulVecLin) = 2 ∧
    (avoidingPointsR3 H3).card = 7 ∧
    (deepHoles (LinearMap.ker H3.mulVecLin)).card = 378 ∧
    (deepHoles (LinearMap.ker H3.mulVecLin) \
      proposedWords (LinearMap.ker H3.mulVecLin) (LinearMap.ker H2.mulVecLin)).card = 324 := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have hle : LinearMap.ker H3.mulVecLin ≤ LinearMap.ker H2.mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    ext i
    fin_cases i
    · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 0
    · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 1
  have hdim : Module.finrank (ZMod 3) (LinearMap.ker H2.mulVecLin) =
      Module.finrank (ZMod 3) (LinearMap.ker H3.mulVecLin) + 1 := by
    have hk2 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H2 H2_surj).1
    have hk3 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H3 H3_surj).1
    rw [hk2, hk3, ternary_card_affinePt]
  have hdist : ∀ w ∈ LinearMap.ker H2.mulVecLin, w ∉ LinearMap.ker H3.mulVecLin →
      2 ≤ codeDist (LinearMap.ker H3.mulVecLin) w := by
    intro w hw2 hw3
    by_contra hlt
    have hle1 : codeDist (LinearMap.ker H3.mulVecLin) w ≤ 1 := by omega
    rcases (codeDist_ker_le_one_iff H3 w).mp hle1 with h0 | ⟨P, a, hPa⟩
    · exact hw3 h0
    · have hw2_0 : H3.mulVec w 0 = 0 := by simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw2 0
      have hw2_1 : H3.mulVec w 1 = 0 := by simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw2 1
      have ha0 : a ≠ 0 := by
        intro h; apply hw3; change H3.mulVec w = 0; rw [hPa, h, zero_smul]
      have h0' : a * colVec H3 P 0 = 0 := by simpa [Pi.smul_apply, smul_eq_mul, hw2_0] using congrFun hPa.symm 0
      have h1' : a * colVec H3 P 1 = 0 := by simpa [Pi.smul_apply, smul_eq_mul, hw2_1] using congrFun hPa.symm 1
      have hc0 : colVec H3 P 0 = 0 := (mul_eq_zero.mp h0').resolve_left ha0
      have hc1 : colVec H3 P 1 = 0 := (mul_eq_zero.mp h1').resolve_left ha0
      exact (H3_col01_ne_zero P).elim (fun h => h hc0) (fun h => h hc1)
  have hC3 := redundancy_three_deep_holes_and_strictness hodd ternaryCurve hN H3 H3_surj H3_hcol2
    (LinearMap.ker H2.mulVecLin) hle hdim hdist
  have hM3 : (avoidingPointsR3 H3).card = 7 := by
    rw [hC3.2.2.1, ZMod.card, ternary_card_affinePt]; norm_num
  have hdh : (deepHoles (LinearMap.ker H3.mulVecLin)).card = 378 := by
    rw [hC3.2.2.2.2.2.1, hM3, ZMod.card, ternary_card_affinePt]; norm_num
  have hmiss : (deepHoles (LinearMap.ker H3.mulVecLin) \
      proposedWords (LinearMap.ker H3.mulVecLin) (LinearMap.ker H2.mulVecLin)).card = 324 := by
    rw [hC3.2.2.2.2.2.2.1, hM3, ZMod.card, ternary_card_affinePt]; norm_num
  exact ⟨hC3.1, hM3, hdh, hmiss⟩

/-- Concrete instantiation of `C4` and `C5` on `ternaryCurve` with `H4`, using `C2`'s
already-proved `216` deep holes together with `C4` to derive `M₄ = 12` and applying `C5`
to identify `quarticFormula ternaryCurve = 12`. -/
lemma instantiation_C4_and_C5 :
    coveringRadius (LinearMap.ker H4.mulVecLin) = 3 ∧
    (avoidingPointsR4 H4).card = 12 ∧
    (2 : ℤ) ∣ quarticTwiceCorrection ternaryCurve ∧
    quarticFormula ternaryCurve = 12 := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have hle : LinearMap.ker H4.mulVecLin ≤ codeC3 ternaryCurve := by
    rw [H4_ker_eq_codeC2]
    intro w hw
    rcases (mem_codeC2_iff ternaryCurve w).mp hw with ⟨a, b, rfl⟩
    exact (mem_codeC3_iff ternaryCurve _).mpr ⟨a, b, 0, by ext P; simp⟩
  have hdim : Module.finrank (ZMod 3) (codeC3 ternaryCurve) =
      Module.finrank (ZMod 3) (LinearMap.ker H4.mulVecLin) + 1 := by
    rw [← H3_ker_eq_codeC3]
    have hk3 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H3 H3_surj).1
    have hk4 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H4 H4_surj).1
    rw [hk3, hk4, ternary_card_affinePt]
  have hdist : ∀ w ∈ codeC3 ternaryCurve, w ∉ LinearMap.ker H4.mulVecLin →
      3 ≤ codeDist (LinearMap.ker H4.mulVecLin) w := by
    rw [H4_ker_eq_codeC2]
    intro w hw3 hw2
    rcases (mem_codeC3_iff ternaryCurve w).mp hw3 with ⟨a, b, c, rfl⟩
    have hc : c ≠ 0 := by
      intro h; apply hw2
      exact (mem_codeC2_iff ternaryCurve _).mpr ⟨a, b, by ext P; simp [h]⟩
    have hge := signWord_dist_ge ternaryCurve a b c hc (fun _ => true)
    rw [ternary_card_affinePt] at hge
    have hfeq : signWord ternaryCurve a b c (fun _ => true) = fun P => a + b * P.1.1 + c * P.1.2 := by
      ext P; simp [signWord]
    rwa [hfeq] at hge
  have hC4 := redundancy_four_deep_holes_characterization hodd ternaryCurve hN H4 H4_surj H4_hcol3
    (codeC3 ternaryCurve) hle hdim hdist
  have hC5 := redundancy_four_M4_exact_group_formula ternaryCurve
    (by rw [ternary_card_affinePt]; norm_num) H4 H4_hcol3 H4_coplanar
  have hdh216 : (deepHoles (LinearMap.ker H4.mulVecLin)).card = 216 := by
    rw [H4_ker_eq_codeC2]; exact ternary_card_deepHoles
  have hM4 : (avoidingPointsR4 H4).card = 12 := by
    have h := hC4.2.2.2.1
    rw [hdh216, ZMod.card, ternary_card_affinePt] at h
    omega
  have hqf : quarticFormula ternaryCurve = 12 := by
    rw [← hC5.2, hM4]; norm_num
  exact ⟨hC4.1, hM4, hC5.1, hqf⟩

/-- Concrete instantiations of `C6` and `C7` on `ternaryCurve`. -/
lemma instantiation_C6_and_C7 :
    1 < quarticFormula ternaryCurve ∧
    |(quarticFormula ternaryCurve : ℝ) - (5 / 8 : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ 3| ≤
      16 * (Fintype.card (ZMod 3) : ℝ) ^ ((5 : ℝ) / 2) := by
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  exact ⟨redundancy_four_M4_gt_one hodd ternaryCurve hN sanity_hasse_ternary,
    redundancy_four_M4_uniform_asymptotic hodd ternaryCurve hN sanity_hasse_ternary⟩

/-! ## Hypothesis-Satisfiability Witnesses for `C1` and `C3`–`C7` -/

lemma witness_dim2_deep_holes_and_sign_family :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], trivial⟩

lemma witness_redundancy_three_deep_holes_and_strictness :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (H : Matrix (Fin 3) (AffinePt W) K)
      (_ : Function.Surjective H.mulVec)
      (_ : ∀ P Q : AffinePt W, P ≠ Q → LinearIndependent K ![colVec H P, colVec H Q])
      (Cext : Submodule K (AffinePt W → K))
      (_ : LinearMap.ker H.mulVecLin ≤ Cext)
      (_ : Module.finrank K Cext = Module.finrank K (LinearMap.ker H.mulVecLin) + 1)
      (_ : ∀ w ∈ Cext, w ∉ LinearMap.ker H.mulVecLin →
        2 ≤ codeDist (LinearMap.ker H.mulVecLin) w), True := by
  refine ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], H3, H3_surj, H3_hcol2,
    LinearMap.ker H2.mulVecLin, ?_, ?_, ?_, trivial⟩
  · intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    ext i
    fin_cases i
    · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 0
    · simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw 1
  · have hk2 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H2 H2_surj).1
    have hk3 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H3 H3_surj).1
    rw [hk2, hk3, ternary_card_affinePt]
  · intro w hw2 hw3
    by_contra hlt
    have hle1 : codeDist (LinearMap.ker H3.mulVecLin) w ≤ 1 := by omega
    rcases (codeDist_ker_le_one_iff H3 w).mp hle1 with h0 | ⟨P, a, hPa⟩
    · exact hw3 h0
    · have hw2_0 : H3.mulVec w 0 = 0 := by simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw2 0
      have hw2_1 : H3.mulVec w 1 = 0 := by simpa [H2, Matrix.mulVec, dotProduct] using congrFun hw2 1
      have ha0 : a ≠ 0 := by
        intro h; apply hw3; change H3.mulVec w = 0; rw [hPa, h, zero_smul]
      have hc0 : colVec H3 P 0 = 0 :=
        (mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul, hw2_0] using congrFun hPa.symm 0)).resolve_left ha0
      have hc1 : colVec H3 P 1 = 0 :=
        (mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul, hw2_1] using congrFun hPa.symm 1)).resolve_left ha0
      exact (H3_col01_ne_zero P).elim (fun h => h hc0) (fun h => h hc1)

lemma witness_redundancy_four_deep_holes_characterization :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (H : Matrix (Fin 4) (AffinePt W) K)
      (_ : Function.Surjective H.mulVec)
      (_ : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
        LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
      (Cext : Submodule K (AffinePt W → K))
      (_ : LinearMap.ker H.mulVecLin ≤ Cext)
      (_ : Module.finrank K Cext = Module.finrank K (LinearMap.ker H.mulVecLin) + 1)
      (_ : ∀ w ∈ Cext, w ∉ LinearMap.ker H.mulVecLin →
        3 ≤ codeDist (LinearMap.ker H.mulVecLin) w), True := by
  refine ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], H4, H4_surj, H4_hcol3,
    codeC3 ternaryCurve, ?_, ?_, ?_, trivial⟩
  · rw [H4_ker_eq_codeC2]
    intro w hw
    rcases (mem_codeC2_iff ternaryCurve w).mp hw with ⟨a, b, rfl⟩
    exact (mem_codeC3_iff ternaryCurve _).mpr ⟨a, b, 0, by ext P; simp⟩
  · rw [← H3_ker_eq_codeC3]
    have hk3 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H3 H3_surj).1
    have hk4 := (card_ker_mulVecLin (by rw [ternary_card_affinePt]; norm_num) H4 H4_surj).1
    rw [hk3, hk4, ternary_card_affinePt]
  · rw [H4_ker_eq_codeC2]
    intro w hw3 hw2
    rcases (mem_codeC3_iff ternaryCurve w).mp hw3 with ⟨a, b, c, rfl⟩
    have hc : c ≠ 0 := by
      intro h; apply hw2
      exact (mem_codeC2_iff ternaryCurve _).mpr ⟨a, b, by ext P; simp [h]⟩
    have hge := signWord_dist_ge ternaryCurve a b c hc (fun _ => true)
    rw [ternary_card_affinePt] at hge
    have hfeq : signWord ternaryCurve a b c (fun _ => true) = fun P => a + b * P.1.1 + c * P.1.2 := by
      ext P; simp [signWord]
    rwa [hfeq] at hge

lemma witness_redundancy_four_M4_exact_group_formula :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (_ : 3 ≤ Fintype.card (AffinePt W))
      (H : Matrix (Fin 4) (AffinePt W) K)
      (_ : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
        LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
      (_ : CoplanarQuadrupleCriterion W H), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance,
    ternaryCurve, ternaryCurve_isElliptic, by rw [ternary_card_affinePt]; norm_num,
    H4, H4_hcol3, H4_coplanar, trivial⟩

/-- The hypotheses of `C5` other than the matrix hypothesis `CoplanarQuadrupleCriterion` hold
together, for `ternaryCurve` and the matrix `H4`. -/
theorem redundancy_four_M4_exact_group_formula_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (_ : 3 ≤ Fintype.card (AffinePt W))
      (H : Matrix (Fin 4) (AffinePt W) K),
      ∃ (_ : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
        LinearIndependent K ![colVec H P, colVec H Q, colVec H R]), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance,
    ternaryCurve, ternaryCurve_isElliptic, by rw [ternary_card_affinePt]; norm_num,
    H4, H4_hcol3, trivial⟩

lemma witness_redundancy_four_M4_gt_one :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (_ : HasseBound W), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], sanity_hasse_ternary, trivial⟩

lemma witness_redundancy_four_M4_uniform_asymptotic :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (_ : HasseBound W), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], sanity_hasse_ternary, trivial⟩

/-! ## Standalone negative checks for the 32 definitions of `Defs.lean` and affirmative checks for 10 -/

lemma sanity_affinePoints_neg : ((0 : ZMod 3), (0 : ZMod 3)) ∉ affinePoints ternaryCurve :=
  sanity_affinePoints.2

lemma sanity_AffinePt_neg : Fintype.card (AffinePt ternaryCurve) ≠ 5 := by
  rw [ternary_card_affinePt]; decide

lemma sanity_toPoint_neg : toPoint ternaryCurve p01 ≠ 0 :=
  sanity_allPoints.2.1

lemma sanity_allPoints_neg : (allPoints ternaryCurve).card ≠ 6 := by
  rw [sanity_allPoints.2.2]; decide

lemma sanity_codeDist_neg : codeDist (codeC2 ternaryCurve) ternaryWitness ≠ 0 := by
  rw [ternary_dim2_counterexample.2.2.2.2.2.1]; decide

lemma sanity_coveringRadius_neg : coveringRadius (codeC2 ternaryCurve) ≠ 2 := by
  rw [ternary_dim2_counterexample.2.2.2.2.1]; decide

lemma sanity_IsDeepHole_neg : ¬ IsDeepHole (codeC2 ternaryCurve) 0 :=
  sanity_codeDist_and_deepHole.2.1

lemma sanity_deepHoles_neg : (0 : AffinePt ternaryCurve → ZMod 3) ∉ deepHoles (codeC2 ternaryCurve) := by
  unfold deepHoles
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  intro h
  exact sanity_IsDeepHole_neg h.2

lemma sanity_proposedWords_neg :
    ternaryWitness ∉ proposedWords (codeC2 ternaryCurve) (codeC3 ternaryCurve) :=
  sanity_codeDist_and_deepHole.2.2.2.2.1

lemma sanity_codeC2_neg : ternaryWitness ∉ codeC2 ternaryCurve := by
  intro h
  have hd : codeDist (codeC2 ternaryCurve) ternaryWitness = 0 :=
    Nat.eq_zero_of_le_zero ((codeDist_le_of_mem h).trans (by simp))
  exact sanity_codeDist_neg hd

lemma sanity_codeC3_neg : ternaryWitness ∉ codeC3 ternaryCurve :=
  ternary_dim2_counterexample.2.2.2.2.2.2.1

lemma sanity_pairedAbscissas_neg :
    (0 : ZMod 3) ∉ pairedAbscissas (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve (ZMod 3)) :=
  sanity_pairedAbscissas.2

lemma sanity_signWord_neg : signWord ternaryCurve 0 0 1 (fun _ => true) p01 ≠ 0 := by
  simp [signWord, p01, tPt]

lemma sanity_signFamily_neg : (0 : AffinePt ternaryCurve → ZMod 3) ∉ signFamily ternaryCurve := by
  intro h
  have hodd : (2 : ZMod 3) ≠ 0 := by decide
  have hN : Fintype.card (ZMod 3) + 3 ≤ Fintype.card (AffinePt ternaryCurve) := by
    rw [ZMod.card, ternary_card_affinePt]
  have hsub := (dim2_deep_holes_and_sign_family hodd ternaryCurve hN).2.2.1
  exact sanity_deepHoles_neg (hsub h)

lemma sanity_ternaryCurve_neg : ternaryCurve.a₆ ≠ 0 := by decide

lemma sanity_ternaryCoords_aff : ternaryCoords 0 = (0, 1) := rfl

lemma sanity_ternaryCoords_neg : ternaryCoords 0 ≠ (0, 0) := by decide

lemma sanity_ternaryWitness_neg : ternaryWitness p01 ≠ 1 := by
  simp [ternaryWitness, signWord, p01, tPt]
  decide

lemma sanity_colVec_aff : colVec H3 p01 2 = 1 := rfl

lemma sanity_colVec_neg : colVec H3 p01 2 ≠ 0 := by
  change (1 : ZMod 3) ≠ 0; decide

lemma sanity_projAll_aff :
    Projectivization.mk (ZMod 3) (![1, 0, 0] : Fin 3 → ZMod 3) (by decide) ∈ projAll (ZMod 3) 3 :=
  mem_projAll _

lemma sanity_projAll_neg : (projAll (ZMod 3) 3).card ≠ 0 := by
  have hpos : 0 < (projAll (ZMod 3) 3).card := Finset.card_pos.2 ⟨_, sanity_projAll_aff⟩
  omega

lemma sanity_colProjSet_aff :
    Projectivization.mk (ZMod 3) (colVec H3 p01)
      (by intro h; have := congrFun h 2; exact absurd this (by decide)) ∈ colProjSet H3 := by
  unfold colProjSet
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨mem_projAll _, p01, _, rfl⟩

lemma sanity_colProjSet_neg :
    Projectivization.mk (ZMod 3) (![1, 0, 0] : Fin 3 → ZMod 3) (by decide) ∉
      colProjSet (0 : Matrix (Fin 3) (AffinePt ternaryCurve) (ZMod 3)) := by
  unfold colProjSet
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  rintro ⟨_, _, hne, _⟩
  exact hne (by ext i; rfl)

lemma sanity_avoidingPointsR3_neg : (avoidingPointsR3 H3).card ≠ 0 := by
  rw [instantiation_C3.2.1]; decide

lemma sanity_onSecantLine_aff :
    onSecantLine H4 (Projectivization.mk (ZMod 3) (colVec H4 p01)
      (by intro h; have := congrFun h 0; simp [colVec, H4, p01, tPt] at this)) := by
  set hv : colVec H4 p01 ≠ 0 := by
    intro h; have := congrFun h 0; simp [colVec, H4, p01, tPt] at this
  set p := Projectivization.mk (ZMod 3) (colVec H4 p01) hv
  rcases (Projectivization.mk_eq_mk_iff (ZMod 3) p.rep (colVec H4 p01) p.rep_nonzero hv).mp p.mk_rep with ⟨u, hu⟩
  refine ⟨p01, p02, (u : ZMod 3), 0,
    by intro h; exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide), ?_⟩
  rw [zero_smul, add_zero, ← hu]
  rfl

lemma sanity_onSecantLine_neg :
    ¬ onSecantLine (0 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3))
      (Projectivization.mk (ZMod 3) (![1, 0, 0, 0] : Fin 4 → ZMod 3) (by decide)) := by
  rintro ⟨P, Q, a, b, _, hrep⟩
  have hzero : colVec (0 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3)) P = 0 := by ext i; rfl
  have hzero' : colVec (0 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3)) Q = 0 := by ext i; rfl
  rw [hzero, hzero', smul_zero, smul_zero, add_zero] at hrep
  exact Projectivization.rep_nonzero _ hrep

lemma sanity_avoidingPointsR4_neg : (avoidingPointsR4 H4).card ≠ 0 := by
  rw [instantiation_C4_and_C5.2.1]; decide

lemma sanity_totalSum_aff : totalSum ternaryCurve = 0 :=
  ternary_totalSum_eq_zero

lemma sanity_totalSum_neg : totalSum ternaryCurve ≠ toPoint ternaryCurve p01 := by
  rw [ternary_totalSum_eq_zero]
  exact (toPoint_ne_zero ternaryCurve p01).symm

lemma sanity_pairSumCount_aff : 0 < pairSumCount ternaryCurve 0 := by
  have h := n_sub_five_le_two_mul_pairSumCount (by decide : (2 : ZMod 3) ≠ 0) ternaryCurve 0
  rw [ternary_card_affinePt] at h
  omega

lemma sanity_pairSumCount_neg : pairSumCount ternaryCurve 0 ≠ 0 := by
  have := sanity_pairSumCount_aff
  omega

lemma sanity_commonEndpointCount_aff : commonEndpointCount ternaryCurve 0 0 ≤ 6 := by
  have h := commonEndpointCount_le_n ternaryCurve 0 0
  rwa [ternary_card_affinePt] at h

lemma sanity_commonEndpointCount_neg : commonEndpointCount ternaryCurve 0 0 ≠ 7 := by
  have := sanity_commonEndpointCount_aff
  omega

lemma sanity_quarticBase_neg : quarticBase 7 12 ≠ 4 := by decide

lemma sanity_quarticTwiceCorrection_neg : quarticTwiceCorrection ternaryCurve ≠ 1 := by
  rcases instantiation_C4_and_C5.2.2.1 with ⟨k, hk⟩
  omega

lemma sanity_quarticBundleCorrection_aff : 0 ≤ quarticBundleCorrection ternaryCurve :=
  quarticBundleCorrection_nonneg ternaryCurve

lemma sanity_quarticBundleCorrection_neg : quarticBundleCorrection ternaryCurve ≠ -1 := by
  have := sanity_quarticBundleCorrection_aff
  omega

lemma sanity_quarticFormula_neg : quarticFormula ternaryCurve ≠ 0 := by
  rw [instantiation_C4_and_C5.2.2.2]; decide

lemma sanity_CoplanarQuadrupleCriterion_aff : CoplanarQuadrupleCriterion ternaryCurve H4 :=
  H4_coplanar

lemma sanity_CoplanarQuadrupleCriterion_neg :
    ¬ CoplanarQuadrupleCriterion ternaryCurve (0 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3)) := by
  intro hcopl
  have hcard4 : ({p01, p02, p11, p21} : Finset (AffinePt ternaryCurve)).card = 4 := by
    have h01 : p01 ∉ ({p02, p11, p21} : Finset (AffinePt ternaryCurve)) := by
      simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;>
        intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
    have h02 : p02 ∉ ({p11, p21} : Finset (AffinePt ternaryCurve)) := by
      simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;>
        intro h <;> exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
    have h12 : p11 ∉ ({p21} : Finset (AffinePt ternaryCurve)) := by
      simp only [mem_singleton]; intro h
      exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) h) (by decide)
    rw [card_insert_of_notMem h01, card_insert_of_notMem h02, card_insert_of_notMem h12, card_singleton]
  have hdep : ¬ LinearIndependent (ZMod 3)
      ![colVec (0 : Matrix (Fin 4) (AffinePt ternaryCurve) (ZMod 3)) p01,
        colVec 0 p02, colVec 0 p11, colVec 0 p21] := by
    intro hli
    have hne := hli.ne_zero (0 : Fin 4)
    exact hne (by ext i; rfl)
  have hsum := (hcopl p01 p02 p11 p21 hcard4).mp hdep
  rw [ternary_totalSum_eq_zero] at hsum
  have h0 : toPoint ternaryCurve p02 = -(toPoint ternaryCurve p01) := by
    rw [neg_toPoint_eq]; rfl
  rw [h0, add_neg_cancel, zero_add] at hsum
  have hneg : toPoint ternaryCurve p21 = -(toPoint ternaryCurve p11) := eq_neg_of_add_eq_zero_right hsum
  have h12 : -(toPoint ternaryCurve p11) = toPoint ternaryCurve p12 := by
    rw [neg_toPoint_eq]; rfl
  rw [h12] at hneg
  have heq : p21 = p12 := toPoint_injective ternaryCurve hneg
  exact absurd (congrArg (fun Z : AffinePt ternaryCurve => Z.1) heq) (by decide)

lemma sanity_HasseBound_neg :
    ¬ (HasseBound ternaryCurve → Fintype.card (AffinePt ternaryCurve) = Fintype.card (ZMod 3)) := by
  intro h
  have h63 := h sanity_hasse_ternary
  rw [ternary_card_affinePt, ZMod.card] at h63
  exact absurd h63 (by decide)

end ConcreteTheoremInstantiations

/-! ## Evaluation codes on `ternaryCurve` -/

open Polynomial in
open scoped Polynomial.Bivariate in
/-- `x` has pole order at most two at infinity, and `y` does not. -/
lemma sanity_poleSpace :
    algebraMap (ZMod 3)[X] ternaryCurve.toAffine.CoordinateRing X ∈ poleSpace ternaryCurve 2 ∧
    WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y ∉
      poleSpace ternaryCurve 2 := by
  rw [mem_poleSpace_iff, mem_poleSpace_iff, natDegree_norm_coordinate_x,
    natDegree_norm_coordinate_y]
  decide

open Polynomial in
open scoped Polynomial.Bivariate in
/-- `x ∈ L(2O)` and `y ∉ L(2O)` for the definition of `L(jO)` in the function field. -/
lemma sanity_hasPoleBound :
    HasPoleBound ternaryCurve 2 (algebraMap _ ternaryCurve.toAffine.FunctionField
      (algebraMap (ZMod 3)[X] ternaryCurve.toAffine.CoordinateRing X)) ∧
    ¬ HasPoleBound ternaryCurve 2 (algebraMap _ ternaryCurve.toAffine.FunctionField
      (WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y)) := by
  refine ⟨(hasPoleBound_iff _ _ _).mpr ⟨_, sanity_poleSpace.1, rfl⟩, fun h => ?_⟩
  obtain ⟨g, hg, he⟩ := (hasPoleBound_iff _ _ _).mp h
  exact sanity_poleSpace.2 (IsFractionRing.injective _ ternaryCurve.toAffine.FunctionField he ▸ hg)

/-- `H4` and `H3` are parity-check matrices of the evaluation codes `C_{n-4}` and `C_{n-3}` of
`ternaryCurve`, so the hypothesis of `evalCode_redundancy_four` and `evalCode_redundancy_three`
holds there. -/
lemma instantiation_evalCode_ker :
    LinearMap.ker H4.mulVecLin =
      evalCode ternaryCurve (Fintype.card (AffinePt ternaryCurve) - 4) ∧
    LinearMap.ker H3.mulVecLin =
      evalCode ternaryCurve (Fintype.card (AffinePt ternaryCurve) - 3) := by
  rw [ternary_card_affinePt]
  exact ⟨H4_ker_eq_codeC2.trans (evalCode_two ternaryCurve).symm,
    H3_ker_eq_codeC3.trans (evalCode_three ternaryCurve).symm⟩

lemma sanity_evalCode_neg : ternaryWitness ∉ evalCode ternaryCurve 3 := by
  rw [evalCode_three]
  exact ternary_dim2_counterexample.2.2.2.2.2.2.1

/-- `conjecture_fails` on `ternaryCurve`, where `n = 6` and `HasseBound` is proved. -/
lemma instantiation_conjecture_fails :
    deepHoles (evalCode ternaryCurve 2) ≠
      proposedWords (evalCode ternaryCurve 2) (evalCode ternaryCurve 3) ∧
    deepHoles (evalCode ternaryCurve 3) ≠
      proposedWords (evalCode ternaryCurve 3) (evalCode ternaryCurve 4) := by
  have h := conjecture_fails (by decide) ternaryCurve
    (by rw [ZMod.card, ternary_card_affinePt])
  rw [ternary_card_affinePt] at h
  exact ⟨h.2.2 sanity_hasse_ternary, h.2.1⟩

/-! ## Witnesses for `C8` and `C9` -/

lemma witness_evalCode_redundancy_four :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (H : Matrix (Fin 4) (AffinePt W) K)
      (_ : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 4)), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], H4, instantiation_evalCode_ker.1, trivial⟩

lemma witness_evalCode_redundancy_four_refutation :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : (2 : K) ≠ 0)
      (W : WeierstrassCurve K) (_ : W.IsElliptic) (_ : W.IsCharNeTwoNF)
      (_ : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
      (_ : HasseBound W), True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    ternaryCurve, ternaryCurve_isElliptic, instIsCharNeTwoNF_ternaryCurve,
    by rw [ZMod.card, ternary_card_affinePt], sanity_hasse_ternary, trivial⟩

/-! ## Witnesses and tests for the definitions behind `C8` and `C9` -/

lemma witness_mem_affinePoints_iff :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : WeierstrassCurve K) (_ : K × K), True :=
  ⟨ZMod 3, inferInstance, inferInstance, ternaryCurve, (0, 1), trivial⟩

lemma witness_equation_affinePt :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (W : WeierstrassCurve K) (_ : AffinePt W), True :=
  ⟨ZMod 3, inferInstance, inferInstance, ternaryCurve, p01, trivial⟩

open Polynomial in
lemma witness_natDegree_norm_le_iff :
    ∃ (K : Type) (_ : Field K) (_ : WeierstrassCurve K) (_ : ℕ) (_ : K[X]) (_ : K[X]), True :=
  ⟨ZMod 3, inferInstance, ternaryCurve, 2, X, 0, trivial⟩

lemma witness_natDegree_norm_zero_le :
    ∃ (K : Type) (_ : Field K) (_ : WeierstrassCurve K) (_ : ℕ), True :=
  ⟨ZMod 3, inferInstance, ternaryCurve, 0, trivial⟩

open Polynomial in
lemma witness_natDegree_norm_add_le :
    ∃ (K : Type) (_ : Field K) (W : WeierstrassCurve K) (j : ℕ) (f : W.toAffine.CoordinateRing)
      (g : W.toAffine.CoordinateRing) (_ : (Algebra.norm K[X] f).natDegree ≤ j)
      (_ : (Algebra.norm K[X] g).natDegree ≤ j), True :=
  ⟨ZMod 3, inferInstance, ternaryCurve, 2, _, _, sanity_poleSpace.1, sanity_poleSpace.1, trivial⟩

open Polynomial in
lemma witness_natDegree_norm_smul_le :
    ∃ (K : Type) (_ : Field K) (W : WeierstrassCurve K) (j : ℕ) (_ : K)
      (f : W.toAffine.CoordinateRing) (_ : (Algebra.norm K[X] f).natDegree ≤ j), True :=
  ⟨ZMod 3, inferInstance, ternaryCurve, 2, 1, _, sanity_poleSpace.1, trivial⟩

section EvaluationTests

open Polynomial
open scoped Polynomial.Bivariate

lemma sanity_poleSpace_neg :
    ¬ WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y ∈
      poleSpace ternaryCurve 2 :=
  sanity_poleSpace.2

/-- The value of `y` at `(0, 1)` is `1`. -/
lemma sanity_evalAt_aff :
    evalAt ternaryCurve p01
      (WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y) = 1 :=
  evalAt_Y ternaryCurve p01

lemma sanity_evalAt_neg :
    evalAt ternaryCurve p01
      (WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y) ≠ 0 := by
  rw [sanity_evalAt_aff]
  exact one_ne_zero

lemma sanity_evalMap_aff :
    evalMap ternaryCurve
      (WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y) p01 = 1 :=
  (evalMap_apply _ _ _).trans sanity_evalAt_aff

lemma sanity_evalMap_neg :
    evalMap ternaryCurve
      (WeierstrassCurve.Affine.CoordinateRing.mk ternaryCurve.toAffine Y) p01 ≠ 0 := by
  rw [sanity_evalMap_aff]
  exact one_ne_zero

end EvaluationTests

end EllipticCurveDeepHoles.Sanity
