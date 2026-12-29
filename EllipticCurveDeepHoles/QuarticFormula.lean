/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.Syndrome
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Elliptic-Group Formula for `M₄` (`C5`)

Proves `redundancy_four_M4_exact_group_formula` (`C5`): assuming `n ≥ 3`
(`3 ≤ Fintype.card (AffinePt W)`), 3-column linear independence of `H`, and the
coplanar-quadruple sum criterion `CoplanarQuadrupleCriterion W H`,
`quarticTwiceCorrection W` is even and `(avoidingPointsR4 H).card = quarticFormula W`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace EllipticCurveDeepHoles

open Finset

section ColumnLinearAlgebra

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {W : WeierstrassCurve K}

private lemma exists_third_pt (hn : 3 ≤ Fintype.card (AffinePt W))
    {P Q : AffinePt W} (hPQ : P ≠ Q) :
    ∃ R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 := by
  have hlt : ({P, Q} : Finset (AffinePt W)).card < (Finset.univ : Finset (AffinePt W)).card := by
    rw [card_pair hPQ, card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨R, _, hRnot⟩
  simp only [mem_insert, mem_singleton, not_or] at hRnot
  refine ⟨R, ?_⟩
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Ne.symm hRnot.2]
  · simp [hPQ, Ne.symm hRnot.1]

private lemma col_three_coeffs_zero
    {H : Matrix (Fin 4) (AffinePt W) K}
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    {P Q R : AffinePt W} (hcard : ({P, Q, R} : Finset (AffinePt W)).card = 3)
    {a b c : K} (h0 : a • colVec H P + b • colVec H Q + c • colVec H R = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hcomb : ∑ i : Fin 3, (![a, b, c] i) • ![colVec H P, colVec H Q, colVec H R] i = 0 := by
    rw [Fin.sum_univ_three]
    simpa [add_assoc] using h0
  have hli := Fintype.linearIndependent_iff.mp (hcol3 P Q R hcard) ![a, b, c] hcomb
  exact ⟨by simpa using hli 0, by simpa using hli 1, by simpa using hli 2⟩

private lemma col_pair_coeffs_zero (hn : 3 ≤ Fintype.card (AffinePt W))
    {H : Matrix (Fin 4) (AffinePt W) K}
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    {P Q : AffinePt W} (hPQ : P ≠ Q)
    {a b : K} (h0 : a • colVec H P + b • colVec H Q = 0) :
    a = 0 ∧ b = 0 := by
  rcases exists_third_pt hn hPQ with ⟨R, hc3⟩
  have h0' : a • colVec H P + b • colVec H Q + (0 : K) • colVec H R = 0 := by simpa using h0
  have h := col_three_coeffs_zero hcol3 hc3 h0'
  exact ⟨h.1, h.2.1⟩

private lemma col_ne_zero4 (hn : 3 ≤ Fintype.card (AffinePt W))
    {H : Matrix (Fin 4) (AffinePt W) K}
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (P : AffinePt W) : colVec H P ≠ 0 := by
  have hlt : ({P} : Finset (AffinePt W)).card < (Finset.univ : Finset (AffinePt W)).card := by
    rw [card_singleton, card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨Q, _, hQnot⟩
  have hPQ : P ≠ Q := Ne.symm (by simpa using hQnot)
  intro h0
  have hpair : (1 : K) • colVec H P + (0 : K) • colVec H Q = 0 := by simp [h0]
  exact one_ne_zero (col_pair_coeffs_zero hn hcol3 hPQ hpair).1

private lemma card_colProjSet4 (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R]) :
    (colProjSet H).card = Fintype.card (AffinePt W) := by
  let _ : DecidableEq (ℙ K (Fin 4 → K)) := Classical.decEq _
  let toP : AffinePt W → ℙ K (Fin 4 → K) := fun P =>
    Projectivization.mk K (colVec H P) (col_ne_zero4 hn hcol3 P)
  have hinj : Function.Injective toP := by
    intro P Q heq
    by_contra hne
    rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq.symm with ⟨u, hu⟩
    have h0 : (u : K) • colVec H P + (-1 : K) • colVec H Q = 0 := by
      rw [neg_smul, one_smul, ← sub_eq_add_neg, Units.smul_def] at *
      exact sub_eq_zero.mpr hu
    exact one_ne_zero (neg_eq_zero.mp (col_pair_coeffs_zero hn hcol3 hne h0).2)
  have himg : colProjSet H = (Finset.univ : Finset (AffinePt W)).image toP := by
    ext p
    unfold colProjSet
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_image]
    constructor
    · rintro ⟨_, P, _, rfl⟩
      exact ⟨P, mem_univ _, rfl⟩
    · rintro ⟨P, _, rfl⟩
      exact ⟨mem_projAll _, P, col_ne_zero4 hn hcol3 P, rfl⟩
  rw [himg, card_image_of_injective _ hinj, card_univ]

private lemma card_four_of_disjoint_pairs {α : Type*} [DecidableEq α]
    {P₁ P₂ P₃ P₄ : α} (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hdisj : Disjoint ({P₁, P₂} : Finset α) {P₃, P₄}) :
    ({P₁, P₂, P₃, P₄} : Finset α).card = 4 := by
  have h13 : P₁ ≠ P₃ := fun h =>
    Finset.disjoint_left.mp hdisj (mem_insert_self P₁ _) (by rw [h]; exact mem_insert_self P₃ _)
  have h14 : P₁ ≠ P₄ := fun h =>
    Finset.disjoint_left.mp hdisj (mem_insert_self P₁ _)
      (by rw [h]; exact mem_insert_of_mem (mem_singleton_self P₄))
  have h23 : P₂ ≠ P₃ := fun h =>
    Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
      (by rw [h]; exact mem_insert_self P₃ _)
  have h24 : P₂ ≠ P₄ := fun h =>
    Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
      (by rw [h]; exact mem_insert_of_mem (mem_singleton_self P₄))
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro h
  have ha : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
  have hb : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
  have hc : c ∈ ({a, b} : Finset α) := by rw [h]; simp
  have hd : d ∈ ({a, b} : Finset α) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto

end ColumnLinearAlgebra

section OpenSecants

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {W : WeierstrassCurve K}

/-- The representative of a projective point is a combination, with both coefficients nonzero, of
the columns at the two distinct indices in `s`. When those columns are independent, the
points of this form are their secant line with both endpoints removed. -/
private def onOpenSecant (H : Matrix (Fin 4) (AffinePt W) K)
    (s : Finset (AffinePt W)) (p : ℙ K (Fin 4 → K)) : Prop :=
  ∃ (P Q : AffinePt W) (a b : K),
    s = {P, Q} ∧ P ≠ Q ∧ a ≠ 0 ∧ b ≠ 0 ∧ p.rep = a • colVec H P + b • colVec H Q

private noncomputable def openSecant (H : Matrix (Fin 4) (AffinePt W) K)
    (s : Finset (AffinePt W)) : Finset (ℙ K (Fin 4 → K)) :=
  @Finset.filter (ℙ K (Fin 4 → K)) (onOpenSecant H s) (Classical.decPred _) (projAll K 4)

private lemma mem_openSecant_iff (H : Matrix (Fin 4) (AffinePt W) K)
    (s : Finset (AffinePt W)) (p : ℙ K (Fin 4 → K)) :
    p ∈ openSecant H s ↔ onOpenSecant H s p := by
  unfold openSecant
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h => h.2, fun h => ⟨mem_projAll p, h⟩⟩

private lemma mem_openSecant_pair_iff (H : Matrix (Fin 4) (AffinePt W) K)
    {P Q : AffinePt W} (hPQ : P ≠ Q) (p : ℙ K (Fin 4 → K)) :
    p ∈ openSecant H {P, Q} ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ p.rep = a • colVec H P + b • colVec H Q := by
  rw [mem_openSecant_iff]
  constructor
  · rintro ⟨P', Q', a, b, hseq, _, ha, hb, hrep⟩
    rcases pair_eq_pair_iff hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, ha, hb, hrep⟩
    · exact ⟨b, a, hb, ha, by rw [hrep, add_comm]⟩
  · rintro ⟨a, b, ha, hb, hrep⟩
    exact ⟨P, Q, a, b, rfl, hPQ, ha, hb, hrep⟩

private lemma mk_mem_openSecant_pair (H : Matrix (Fin 4) (AffinePt W) K)
    {P Q : AffinePt W} (hPQ : P ≠ Q) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : a • colVec H P + b • colVec H Q ≠ 0) :
    Projectivization.mk K (a • colVec H P + b • colVec H Q) hv ∈ openSecant H {P, Q} := by
  rw [mem_openSecant_pair_iff H hPQ]
  let p := Projectivization.mk K (a • colVec H P + b • colVec H Q) hv
  rcases (Projectivization.mk_eq_mk_iff K _ _ hv p.rep_nonzero).mp p.mk_rep.symm with ⟨u, hu⟩
  refine ⟨(u⁻¹ : K) * a, (u⁻¹ : K) * b, mul_ne_zero (inv_ne_zero u.ne_zero) ha,
    mul_ne_zero (inv_ne_zero u.ne_zero) hb, ?_⟩
  have h1 : (u : K) • p.rep = a • colVec H P + b • colVec H Q := hu
  calc p.rep = (u⁻¹ : K) • ((u : K) • p.rep) := by
        rw [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
    _ = (u⁻¹ : K) • (a • colVec H P + b • colVec H Q) := by rw [h1]
    _ = ((u⁻¹ : K) * a) • colVec H P + ((u⁻¹ : K) * b) • colVec H Q := by
        rw [smul_add, smul_smul, smul_smul]

private lemma card_openSecant (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    {s : Finset (AffinePt W)} (hs : s.card = 2) :
    (openSecant H s).card = Fintype.card K - 1 := by
  let _ : DecidableEq (ℙ K (Fin 4 → K)) := Classical.decEq _
  rcases Finset.card_eq_two.mp hs with ⟨P, Q, hPQ, rfl⟩
  have hnz : ∀ u : Kˣ, colVec H P + (u : K) • colVec H Q ≠ 0 := by
    intro u h0
    have h0' : (1 : K) • colVec H P + (u : K) • colVec H Q = 0 := by simpa using h0
    exact one_ne_zero (col_pair_coeffs_zero hn hcol3 hPQ h0').1
  let phi : Kˣ → ℙ K (Fin 4 → K) := fun u =>
    Projectivization.mk K (colVec H P + (u : K) • colVec H Q) (hnz u)
  have hinj : Function.Injective phi := by
    intro u₁ u₂ heq
    rcases (Projectivization.mk_eq_mk_iff K _ _ (hnz u₂) (hnz u₁)).mp heq.symm with ⟨c, hc⟩
    have hc' : (c : K) • (colVec H P + (u₁ : K) • colVec H Q) =
        colVec H P + (u₂ : K) • colVec H Q := hc
    have h0 : ((c : K) - 1) • colVec H P + ((c : K) * (u₁ : K) - (u₂ : K)) • colVec H Q = 0 := by
      rw [smul_add, smul_smul] at hc'
      rw [sub_smul, sub_smul, one_smul]
      have : (c : K) • colVec H P + ((c : K) * (u₁ : K)) • colVec H Q -
          (colVec H P + (u₂ : K) • colVec H Q) = 0 := sub_eq_zero.mpr hc'
      rw [← this]; abel
    have hcz := col_pair_coeffs_zero hn hcol3 hPQ h0
    have hc1 : (c : K) = 1 := sub_eq_zero.mp hcz.1
    have hu : (u₁ : K) = (u₂ : K) := by
      have := hcz.2
      rw [hc1, one_mul] at this
      exact sub_eq_zero.mp this
    exact Units.ext hu
  have himg : (Finset.univ : Finset Kˣ).image phi = openSecant H {P, Q} := by
    ext p
    rw [mem_image, mem_openSecant_pair_iff H hPQ]
    constructor
    · rintro ⟨u, _, rfl⟩
      have hmem := mk_mem_openSecant_pair H hPQ one_ne_zero u.ne_zero (by simpa using hnz u)
      simpa [phi, mem_openSecant_pair_iff H hPQ] using hmem
    · rintro ⟨a, b, ha, hb, hrep⟩
      let u : Kˣ := Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb)
      refine ⟨u, mem_univ _, ?_⟩
      rw [← p.mk_rep]
      dsimp only [phi]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_⟩
      change a⁻¹ • p.rep = colVec H P + (a⁻¹ * b) • colVec H Q
      rw [hrep, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_units]

private lemma disjoint_colProjSet_openSecant (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (s : Finset (AffinePt W)) :
    Disjoint (colProjSet H) (openSecant H s) := by
  rw [Finset.disjoint_left]
  intro p hpcol hpsec
  unfold colProjSet at hpcol
  rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpcol).2 with ⟨R, hRnz, hpR⟩
  rcases (mem_openSecant_iff H s p).mp hpsec with ⟨P, Q, a, b, _, hPQ, ha, hb, hrep⟩
  have hpR' : Projectivization.mk K p.rep p.rep_nonzero = Projectivization.mk K (colVec H R) hRnz := by
    rw [p.mk_rep, hpR]
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpR'.symm with ⟨u, hu⟩
  have hlin : (u : K) • (a • colVec H P + b • colVec H Q) = colVec H R := by
    rw [← hrep]; exact hu
  by_cases hRP : R = P
  · subst hRP
    have h0 : ((u : K) * a - 1) • colVec H R + ((u : K) * b) • colVec H Q = 0 := by
      rw [smul_add, smul_smul, smul_smul] at hlin
      have : ((u : K) * a) • colVec H R + ((u : K) * b) • colVec H Q - colVec H R = 0 :=
        sub_eq_zero.mpr hlin
      rw [sub_smul, one_smul, ← this]; abel
    exact mul_ne_zero u.ne_zero hb (col_pair_coeffs_zero hn hcol3 hPQ h0).2
  · by_cases hRQ : R = Q
    · subst hRQ
      have h0 : ((u : K) * a) • colVec H P + ((u : K) * b - 1) • colVec H R = 0 := by
        rw [smul_add, smul_smul, smul_smul] at hlin
        have : ((u : K) * a) • colVec H P + ((u : K) * b) • colVec H R - colVec H R = 0 :=
          sub_eq_zero.mpr hlin
        rw [sub_smul, one_smul, ← this]; abel
      exact mul_ne_zero u.ne_zero ha (col_pair_coeffs_zero hn hcol3 hPQ h0).1
    · have hc3 : ({P, Q, R} : Finset (AffinePt W)).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [Ne.symm hRQ]
        · simp [hPQ, Ne.symm hRP]
      have h0 : ((u : K) * a) • colVec H P + ((u : K) * b) • colVec H Q + (-1 : K) • colVec H R = 0 := by
        rw [smul_add, smul_smul, smul_smul] at hlin
        have : ((u : K) * a) • colVec H P + ((u : K) * b) • colVec H Q - colVec H R = 0 :=
          sub_eq_zero.mpr hlin
        rw [neg_smul, one_smul, ← sub_eq_add_neg]; exact this
      exact one_ne_zero (neg_eq_zero.mp (col_three_coeffs_zero hcol3 hc3 h0).2.2)

private lemma disjoint_openSecant_of_not_disjoint
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    {s₁ s₂ : Finset (AffinePt W)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2)
    (hne : s₁ ≠ s₂) (hnot : ¬ Disjoint s₁ s₂) :
    Disjoint (openSecant H s₁) (openSecant H s₂) := by
  rw [Finset.not_disjoint_iff] at hnot
  rcases hnot with ⟨P, hP1, hP2⟩
  have h1c : (s₁.erase P).card = 1 := by rw [card_erase_of_mem hP1, hs₁]
  have h2c : (s₂.erase P).card = 1 := by rw [card_erase_of_mem hP2, hs₂]
  rcases Finset.card_eq_one.mp h1c with ⟨Q₁, hQ₁⟩
  rcases Finset.card_eq_one.mp h2c with ⟨Q₂, hQ₂⟩
  have hs₁eq : s₁ = {P, Q₁} := by rw [← insert_erase hP1, hQ₁]
  have hs₂eq : s₂ = {P, Q₂} := by rw [← insert_erase hP2, hQ₂]
  have hPQ₁ : P ≠ Q₁ := by
    intro h; subst h
    have : P ∈ s₁.erase P := by rw [hQ₁]; simp
    exact (mem_erase.mp this).1 rfl
  have hPQ₂ : P ≠ Q₂ := by
    intro h; subst h
    have : P ∈ s₂.erase P := by rw [hQ₂]; simp
    exact (mem_erase.mp this).1 rfl
  have hQ₁₂ : Q₁ ≠ Q₂ := by
    intro h; subst h; exact hne (hs₁eq.trans hs₂eq.symm)
  have hc3 : ({P, Q₁, Q₂} : Finset (AffinePt W)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hQ₁₂]
    · simp [hPQ₁, hPQ₂]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [hs₁eq, mem_openSecant_pair_iff H hPQ₁] at hp1
  rw [hs₂eq, mem_openSecant_pair_iff H hPQ₂] at hp2
  rcases hp1 with ⟨a₁, b₁, _, hb₁, hr1⟩
  rcases hp2 with ⟨a₂, b₂, _, _, hr2⟩
  have h0 : (a₁ - a₂) • colVec H P + b₁ • colVec H Q₁ + (-b₂) • colVec H Q₂ = 0 := by
    have heq : (a₁ • colVec H P + b₁ • colVec H Q₁) - (a₂ • colVec H P + b₂ • colVec H Q₂) = 0 :=
      sub_eq_zero.mpr (hr1.symm.trans hr2)
    rw [sub_smul, neg_smul, ← heq]; abel
  exact hb₁ (col_three_coeffs_zero hcol3 hc3 h0).2.1

private lemma inter_openSecant_nonempty_iff [W.IsElliptic]
    (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (hcopl : CoplanarQuadrupleCriterion W H)
    {s₁ s₂ : Finset (AffinePt W)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2)
    (hdisj : Disjoint s₁ s₂) :
    (∃ p : ℙ K (Fin 4 → K), p ∈ openSecant H s₁ ∧ p ∈ openSecant H s₂) ↔
      s₁.sum (toPoint W) + s₂.sum (toPoint W) = totalSum W := by
  rcases Finset.card_eq_two.mp hs₁ with ⟨P₁, P₂, h12, rfl⟩
  rcases Finset.card_eq_two.mp hs₂ with ⟨P₃, P₄, h34, rfl⟩
  have hc4 : ({P₁, P₂, P₃, P₄} : Finset (AffinePt W)).card = 4 :=
    card_four_of_disjoint_pairs h12 h34 hdisj
  have hsum : ({P₁, P₂} : Finset (AffinePt W)).sum (toPoint W) +
      ({P₃, P₄} : Finset (AffinePt W)).sum (toPoint W) =
      toPoint W P₁ + toPoint W P₂ + toPoint W P₃ + toPoint W P₄ := by
    rw [Finset.sum_pair h12, Finset.sum_pair h34]; abel
  rw [hsum, ← hcopl P₁ P₂ P₃ P₄ hc4]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rw [mem_openSecant_pair_iff H h12] at hp1
    rw [mem_openSecant_pair_iff H h34] at hp2
    rcases hp1 with ⟨a₁, b₁, ha₁, _, hr1⟩
    rcases hp2 with ⟨a₂, b₂, _, _, hr2⟩
    intro hli
    have hcomb : ∑ i : Fin 4, (![a₁, b₁, -a₂, -b₂] i) •
        ![colVec H P₁, colVec H P₂, colVec H P₃, colVec H P₄] i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul]
      have heq : (a₁ • colVec H P₁ + b₁ • colVec H P₂) -
          (a₂ • colVec H P₃ + b₂ • colVec H P₄) = 0 := sub_eq_zero.mpr (hr1.symm.trans hr2)
      rw [← heq]; abel
    have h0 := (Fintype.linearIndependent_iff.mp hli ![a₁, b₁, -a₂, -b₂] hcomb) (0 : Fin 4)
    exact ha₁ (by simpa using h0)
  · intro hnotli
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    rcases hnotli with ⟨g, hcomb, i₀, hi₀⟩
    have hsum4 : g 0 • colVec H P₁ + g 1 • colVec H P₂ +
        g 2 • colVec H P₃ + g 3 • colVec H P₄ = 0 := by
      rw [Fin.sum_univ_four] at hcomb
      simpa [add_assoc] using hcomb
    have h13 : P₁ ≠ P₃ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_self P₁ _) (by rw [h]; exact mem_insert_self P₃ _)
    have h14 : P₁ ≠ P₄ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_self P₁ _)
        (by rw [h]; exact mem_insert_of_mem (mem_singleton_self P₄))
    have h23 : P₂ ≠ P₃ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
        (by rw [h]; exact mem_insert_self P₃ _)
    have h24 : P₂ ≠ P₄ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
        (by rw [h]; exact mem_insert_of_mem (mem_singleton_self P₄))
    have hall_ne : ∀ i : Fin 4, g i ≠ 0 := by
      intro i hi
      fin_cases i
      · have hc3 : ({P₂, P₃, P₄} : Finset (AffinePt W)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h34]
          · simp [h23, h24]
        have hi0 : g 0 = 0 := hi
        have h0 : g 1 • colVec H P₂ + g 2 • colVec H P₃ + g 3 • colVec H P₄ = 0 := by
          simpa [hi0] using hsum4
        have hz := col_three_coeffs_zero hcol3 hc3 h0
        fin_cases i₀ <;> simp_all
      · have hc3 : ({P₁, P₃, P₄} : Finset (AffinePt W)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h34]
          · simp [h13, h14]
        have hi1 : g 1 = 0 := hi
        have h0 : g 0 • colVec H P₁ + g 2 • colVec H P₃ + g 3 • colVec H P₄ = 0 := by
          simpa [hi1] using hsum4
        have hz := col_three_coeffs_zero hcol3 hc3 h0
        fin_cases i₀ <;> simp_all
      · have hc3 : ({P₁, P₂, P₄} : Finset (AffinePt W)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h24]
          · simp [h12, h14]
        have hi2 : g 2 = 0 := hi
        have h0 : g 0 • colVec H P₁ + g 1 • colVec H P₂ + g 3 • colVec H P₄ = 0 := by
          simpa [hi2] using hsum4
        have hz := col_three_coeffs_zero hcol3 hc3 h0
        fin_cases i₀ <;> simp_all
      · have hc3 : ({P₁, P₂, P₃} : Finset (AffinePt W)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h23]
          · simp [h12, h13]
        have hi3 : g 3 = 0 := hi
        have h0 : g 0 • colVec H P₁ + g 1 • colVec H P₂ + g 2 • colVec H P₃ = 0 := by
          simpa [hi3] using hsum4
        have hz := col_three_coeffs_zero hcol3 hc3 h0
        fin_cases i₀ <;> simp_all
    have hv : g 0 • colVec H P₁ + g 1 • colVec H P₂ ≠ 0 := fun h0 =>
      hall_ne 0 (col_pair_coeffs_zero hn hcol3 h12 h0).1
    have hveq : g 0 • colVec H P₁ + g 1 • colVec H P₂ =
        (-g 2) • colVec H P₃ + (-g 3) • colVec H P₄ := by
      have : (g 0 • colVec H P₁ + g 1 • colVec H P₂) +
          (g 2 • colVec H P₃ + g 3 • colVec H P₄) = 0 := by
        rw [← add_assoc]; exact hsum4
      have hneg := eq_neg_of_add_eq_zero_left this
      rw [hneg, neg_add, neg_smul, neg_smul]
    refine ⟨Projectivization.mk K (g 0 • colVec H P₁ + g 1 • colVec H P₂) hv, ?_, ?_⟩
    · exact mk_mem_openSecant_pair H h12 (hall_ne 0) (hall_ne 1) hv
    · have hv' : (-g 2) • colVec H P₃ + (-g 3) • colVec H P₄ ≠ 0 := by rw [← hveq]; exact hv
      have heq_p : Projectivization.mk K (g 0 • colVec H P₁ + g 1 • colVec H P₂) hv =
          Projectivization.mk K ((-g 2) • colVec H P₃ + (-g 3) • colVec H P₄) hv' := by
        congr 1
      rw [heq_p]
      exact mk_mem_openSecant_pair H h34 (neg_ne_zero.mpr (hall_ne 2))
        (neg_ne_zero.mpr (hall_ne 3)) hv'

private lemma inter_openSecant_subsingleton
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    {s₁ s₂ : Finset (AffinePt W)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2)
    (hne : s₁ ≠ s₂) {p q : ℙ K (Fin 4 → K)}
    (hp1 : p ∈ openSecant H s₁) (hp2 : p ∈ openSecant H s₂)
    (hq1 : q ∈ openSecant H s₁) (hq2 : q ∈ openSecant H s₂) :
    p = q := by
  by_cases hdisj : Disjoint s₁ s₂
  · rcases Finset.card_eq_two.mp hs₁ with ⟨P₁, P₂, h12, rfl⟩
    rcases Finset.card_eq_two.mp hs₂ with ⟨P₃, P₄, h34, rfl⟩
    have h23 : P₂ ≠ P₃ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
        (by rw [h]; exact mem_insert_self P₃ _)
    have h24 : P₂ ≠ P₄ := fun h =>
      Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self P₂))
        (by rw [h]; exact mem_insert_of_mem (mem_singleton_self P₄))
    have hc3 : ({P₂, P₃, P₄} : Finset (AffinePt W)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h34]
      · simp [h23, h24]
    rcases (mem_openSecant_pair_iff H h12 p).mp hp1 with ⟨a₁, b₁, ha₁, _, hrp1⟩
    rcases (mem_openSecant_pair_iff H h34 p).mp hp2 with ⟨c₁, d₁, _, _, hrp2⟩
    rcases (mem_openSecant_pair_iff H h12 q).mp hq1 with ⟨a₂, b₂, ha₂, _, hrq1⟩
    rcases (mem_openSecant_pair_iff H h34 q).mp hq2 with ⟨c₂, d₂, _, _, hrq2⟩
    have h0 : (a₂ * b₁ - a₁ * b₂) • colVec H P₂ +
        (-(a₂ * c₁ - a₁ * c₂)) • colVec H P₃ +
        (-(a₂ * d₁ - a₁ * d₂)) • colVec H P₄ = 0 := by
      have heq1 : a₂ • (a₁ • colVec H P₁ + b₁ • colVec H P₂) -
          a₁ • (a₂ • colVec H P₁ + b₂ • colVec H P₂) =
          a₂ • (c₁ • colVec H P₃ + d₁ • colVec H P₄) -
          a₁ • (c₂ • colVec H P₃ + d₂ • colVec H P₄) := by
        rw [← hrp1, ← hrq1, hrp2, hrq2]
      have hsub := sub_eq_zero.mpr heq1
      simp only [smul_add, smul_smul, sub_smul, neg_smul] at hsub ⊢
      have hcomm : a₂ * a₁ = a₁ * a₂ := mul_comm a₂ a₁
      rw [hcomm] at hsub
      rw [← hsub]; abel
    have hbz : a₂ * b₁ - a₁ * b₂ = 0 := (col_three_coeffs_zero hcol3 hc3 h0).1
    have hscale : (a₂ * a₁⁻¹) • p.rep = q.rep := by
      rw [hrp1, hrq1, smul_add, smul_smul, smul_smul]
      have h1 : a₂ * a₁⁻¹ * a₁ = a₂ := by rw [mul_assoc, inv_mul_cancel₀ ha₁, mul_one]
      have h2 : a₂ * a₁⁻¹ * b₁ = b₂ := by
        have hba : a₂ * b₁ = a₁ * b₂ := sub_eq_zero.mp hbz
        calc a₂ * a₁⁻¹ * b₁ = a₁⁻¹ * (a₂ * b₁) := by ring
          _ = a₁⁻¹ * (a₁ * b₂) := by rw [hba]
          _ = b₂ := inv_mul_cancel_left₀ ha₁ b₂
      rw [h1, h2]
    symm
    rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (a₂ * a₁⁻¹) (mul_ne_zero ha₂ (inv_ne_zero ha₁)), hscale⟩
  · exact (Finset.disjoint_left.mp
      (disjoint_openSecant_of_not_disjoint H hcol3 hs₁ hs₂ hne hdisj) hp1 hp2).elim

private lemma disjoint_of_same_pairSum [W.IsElliptic]
    {s₁ s₂ : Finset (AffinePt W)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2)
    (hne : s₁ ≠ s₂) (hsum : s₁.sum (toPoint W) = s₂.sum (toPoint W)) :
    Disjoint s₁ s₂ := by
  by_contra hnot
  rw [Finset.not_disjoint_iff] at hnot
  rcases hnot with ⟨P, hP1, hP2⟩
  rcases Finset.card_eq_one.mp (by rw [card_erase_of_mem hP1, hs₁] : (s₁.erase P).card = 1) with ⟨Q₁, hQ₁⟩
  rcases Finset.card_eq_one.mp (by rw [card_erase_of_mem hP2, hs₂] : (s₂.erase P).card = 1) with ⟨Q₂, hQ₂⟩
  have hs₁eq : s₁ = {P, Q₁} := by rw [← insert_erase hP1, hQ₁]
  have hs₂eq : s₂ = {P, Q₂} := by rw [← insert_erase hP2, hQ₂]
  have hPQ₁ : P ≠ Q₁ := by
    intro h; subst h; exact (mem_erase.mp (by rw [hQ₁]; simp : P ∈ s₁.erase P)).1 rfl
  have hPQ₂ : P ≠ Q₂ := by
    intro h; subst h; exact (mem_erase.mp (by rw [hQ₂]; simp : P ∈ s₂.erase P)).1 rfl
  rw [hs₁eq, hs₂eq, Finset.sum_pair hPQ₁, Finset.sum_pair hPQ₂] at hsum
  have hQeq : Q₁ = Q₂ := toPoint_injective W (add_left_cancel hsum)
  exact hne (by rw [hs₁eq, hs₂eq, hQeq])

/-- Concurrency of the `2A = T` bundle: any three distinct pairs of sum `A` with `2A = T`
meet at the same projective point (via elimination onto the non-coplanar quadruple
`{P₁, P₂, P₃, P₅}`). -/
private lemma bundle_concurrent [W.IsElliptic]
    (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (hcopl : CoplanarQuadrupleCriterion W H)
    {A : W.toAffine.Point} (h2A : A + A = totalSum W)
    {s₁ s₂ s₃ : Finset (AffinePt W)}
    (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2) (hs₃ : s₃.card = 2)
    (hsum1 : s₁.sum (toPoint W) = A) (hsum2 : s₂.sum (toPoint W) = A)
    (hsum3 : s₃.sum (toPoint W) = A)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    {p : ℙ K (Fin 4 → K)} (hp1 : p ∈ openSecant H s₁) (hp2 : p ∈ openSecant H s₂) :
    p ∈ openSecant H s₃ := by
  have hd12 : Disjoint s₁ s₂ := disjoint_of_same_pairSum hs₁ hs₂ h12 (hsum1.trans hsum2.symm)
  have hd13 : Disjoint s₁ s₃ := disjoint_of_same_pairSum hs₁ hs₃ h13 (hsum1.trans hsum3.symm)
  have hd23 : Disjoint s₂ s₃ := disjoint_of_same_pairSum hs₂ hs₃ h23 (hsum2.trans hsum3.symm)
  have hne13 : ∃ q : ℙ K (Fin 4 → K), q ∈ openSecant H s₁ ∧ q ∈ openSecant H s₃ :=
    (inter_openSecant_nonempty_iff hn H hcol3 hcopl hs₁ hs₃ hd13).mpr (by rw [hsum1, hsum3, h2A])
  have hne23 : ∃ q : ℙ K (Fin 4 → K), q ∈ openSecant H s₂ ∧ q ∈ openSecant H s₃ :=
    (inter_openSecant_nonempty_iff hn H hcol3 hcopl hs₂ hs₃ hd23).mpr (by rw [hsum2, hsum3, h2A])
  rcases hne13 with ⟨p₁₃, hp₁₃⟩
  rcases hne23 with ⟨p₂₃, hp₂₃⟩
  rcases Finset.card_eq_two.mp hs₁ with ⟨P₁, P₂, hP12, rfl⟩
  rcases Finset.card_eq_two.mp hs₂ with ⟨P₃, P₄, hP34, rfl⟩
  rcases Finset.card_eq_two.mp hs₃ with ⟨P₅, P₆, hP56, rfl⟩
  rcases (mem_openSecant_pair_iff H hP12 p).mp hp1 with ⟨a₁, b₁, ha₁, hb₁, hrp1⟩
  rcases (mem_openSecant_pair_iff H hP34 p).mp hp2 with ⟨c₁, d₁, hc₁, hd₁, hrp2⟩
  rcases (mem_openSecant_pair_iff H hP12 p₁₃).mp hp₁₃.1 with ⟨a₂, b₂, ha₂, hb₂, hr13_1⟩
  rcases (mem_openSecant_pair_iff H hP56 p₁₃).mp hp₁₃.2 with ⟨e₁, f₁, he₁, hf₁, hr13_3⟩
  rcases (mem_openSecant_pair_iff H hP34 p₂₃).mp hp₂₃.1 with ⟨c₂, d₂, hc₂, hd₂, hr23_2⟩
  rcases (mem_openSecant_pair_iff H hP56 p₂₃).mp hp₂₃.2 with ⟨e₂, f₂, he₂, hf₂, hr23_3⟩
  -- Check {P₁, P₂, P₃, P₅} has card 4 and sum ≠ T
  have hdisj_12_35 : Disjoint ({P₁, P₂} : Finset (AffinePt W)) {P₃, P₅} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact Finset.disjoint_left.mp hd12 hx1 (mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hd13 hx1 (mem_insert_self _ _)
  have hP35 : P₃ ≠ P₅ := fun h =>
    Finset.disjoint_left.mp hd23 (mem_insert_self P₃ _) (by rw [h]; exact mem_insert_self P₅ _)
  have hc4 : ({P₁, P₂, P₃, P₅} : Finset (AffinePt W)).card = 4 :=
    card_four_of_disjoint_pairs hP12 hP35 hdisj_12_35
  have hsum_ne : toPoint W P₁ + toPoint W P₂ + toPoint W P₃ + toPoint W P₅ ≠ totalSum W := by
    intro hT
    have hA1 : toPoint W P₁ + toPoint W P₂ = A := by simpa [Finset.sum_pair hP12] using hsum1
    have hA2 : toPoint W P₃ + toPoint W P₄ = A := by simpa [Finset.sum_pair hP34] using hsum2
    have h35 : toPoint W P₃ + toPoint W P₅ = A := by
      have : A + (toPoint W P₃ + toPoint W P₅) = A + A := by
        rw [h2A, ← hA1, ← add_assoc]; exact hT
      exact add_left_cancel this
    have hP54 : P₅ = P₄ := toPoint_injective W (add_left_cancel (h35.trans hA2.symm))
    exact Finset.disjoint_left.mp hd23 (by simp : P₄ ∈ ({P₃, P₄} : Finset (AffinePt W)))
      (by simp [hP54])
  have hli : LinearIndependent K ![colVec H P₁, colVec H P₂, colVec H P₃, colVec H P₅] := by
    by_contra hnot
    exact hsum_ne ((hcopl P₁ P₂ P₃ P₅ hc4).mp hnot)
  -- Eliminate colVec H P₄ and colVec H P₆
  let α₁ : K := d₁ * f₂ * a₂ - f₁ * d₂ * a₁
  let α₂ : K := d₁ * f₂ * b₂ - f₁ * d₂ * b₁
  let α₃ : K := f₁ * d₂ * c₁ - d₁ * f₁ * c₂
  let α₅ : K := d₁ * f₁ * e₂ - d₁ * f₂ * e₁
  have hcomb : ∑ i : Fin 4, (![α₁, α₂, α₃, α₅] i) •
      ![colVec H P₁, colVec H P₂, colVec H P₃, colVec H P₅] i = 0 := by
    have he1 : a₁ • colVec H P₁ + b₁ • colVec H P₂ - (c₁ • colVec H P₃ + d₁ • colVec H P₄) = 0 :=
      sub_eq_zero.mpr (hrp1.symm.trans hrp2)
    have he2 : a₂ • colVec H P₁ + b₂ • colVec H P₂ - (e₁ • colVec H P₅ + f₁ • colVec H P₆) = 0 :=
      sub_eq_zero.mpr (hr13_1.symm.trans hr13_3)
    have he3 : c₂ • colVec H P₃ + d₂ • colVec H P₄ - (e₂ • colVec H P₅ + f₂ • colVec H P₆) = 0 :=
      sub_eq_zero.mpr (hr23_2.symm.trans hr23_3)
    have htot : (d₁ * f₂) • (a₂ • colVec H P₁ + b₂ • colVec H P₂ - (e₁ • colVec H P₅ + f₁ • colVec H P₆)) -
        (d₁ * f₁) • (c₂ • colVec H P₃ + d₂ • colVec H P₄ - (e₂ • colVec H P₅ + f₂ • colVec H P₆)) -
        (f₁ * d₂) • (a₁ • colVec H P₁ + b₁ • colVec H P₂ - (c₁ • colVec H P₃ + d₁ • colVec H P₄)) = 0 := by
      rw [he1, he2, he3]; simp
    ext j
    have hj := congrFun htot j
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, α₁, α₂, α₃, α₅] at hj ⊢
    linear_combination hj
  have hzero := Fintype.linearIndependent_iff.mp hli ![α₁, α₂, α₃, α₅] hcomb
  have hα1 : d₁ * f₂ * a₂ = f₁ * d₂ * a₁ := sub_eq_zero.mp (by simpa [α₁] using hzero 0)
  have hα2 : d₁ * f₂ * b₂ = f₁ * d₂ * b₁ := sub_eq_zero.mp (by simpa [α₂] using hzero 1)
  have hpeq : p = p₁₃ := by
    symm
    rw [← p.mk_rep, ← p₁₃.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((f₁ * d₂) * (d₁ * f₂)⁻¹)
      (mul_ne_zero (mul_ne_zero hf₁ hd₂) (inv_ne_zero (mul_ne_zero hd₁ hf₂))), ?_⟩
    change ((f₁ * d₂) * (d₁ * f₂)⁻¹) • p.rep = p₁₃.rep
    ext j
    have h1 := congrFun hrp1 j
    have h2 := congrFun hr13_1 j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
    have hdf : d₁ * f₂ ≠ 0 := mul_ne_zero hd₁ hf₂
    apply mul_left_cancel₀ hdf
    calc (d₁ * f₂) * (f₁ * d₂ * (d₁ * f₂)⁻¹ * (a₁ * colVec H P₁ j + b₁ * colVec H P₂ j))
        = ((d₁ * f₂) * (d₁ * f₂)⁻¹) * ((f₁ * d₂ * a₁) * colVec H P₁ j +
            (f₁ * d₂ * b₁) * colVec H P₂ j) := by ring
      _ = 1 * ((d₁ * f₂ * a₂) * colVec H P₁ j + (d₁ * f₂ * b₂) * colVec H P₂ j) := by
            rw [mul_inv_cancel₀ hdf, hα1, hα2]
      _ = d₁ * f₂ * (a₂ * colVec H P₁ j + b₂ * colVec H P₂ j) := by ring
  rw [hpeq]
  exact hp₁₃.2

end OpenSecants

section MainFormula

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {W : WeierstrassCurve K} [W.IsElliptic]

private lemma card_disjoint_pairs_of_sums {A B : W.toAffine.Point} (hAB : A ≠ B) :
    let PA := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = A)
      (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)
    let PB := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = B)
      (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)
    ((PA ×ˢ PB).filter (fun ab => Disjoint ab.1 ab.2)).card + commonEndpointCount W A B =
      pairSumCount W A * pairSumCount W B := by
  intro PA PB
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  have hpart := Finset.card_filter_add_card_filter_not (s := PA ×ˢ PB)
    (p := fun ab : Finset (AffinePt W) × Finset (AffinePt W) => Disjoint ab.1 ab.2)
  rw [card_product] at hpart
  have hnd : ((PA ×ˢ PB).filter (fun ab => ¬ Disjoint ab.1 ab.2)).card =
      commonEndpointCount W A B := by
    let Common := @Finset.filter (AffinePt W)
      (fun P =>
        (∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A) ∧
        (∃ R : AffinePt W, R ≠ P ∧ toPoint W P + toPoint W R = B))
      (Classical.decPred _) Finset.univ
    let f : AffinePt W → Finset (AffinePt W) × Finset (AffinePt W) := fun P =>
      if hP : P ∈ Common then
        let hA := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.1
        let hB := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.2
        ({P, Classical.choose hA}, {P, Classical.choose hB})
      else (∅, ∅)
    have hinj : Set.InjOn f ↑Common := by
      intro P₁ hP₁ P₂ hP₂ heq
      rw [mem_coe] at hP₁ hP₂
      by_contra hne
      simp only [f, dite_eq_left hP₁, dite_eq_left hP₂, Prod.mk.injEq] at heq
      have hA₁ := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1
      have hB₁ := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2
      have hP₂A : P₂ ∈ ({P₁, Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1} :
          Finset (AffinePt W)) := by rw [heq.1]; simp
      have hP₂B : P₂ ∈ ({P₁, Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2} :
          Finset (AffinePt W)) := by rw [heq.2]; simp
      simp only [mem_insert, mem_singleton] at hP₂A hP₂B
      have hqA : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1 = P₂ :=
        (hP₂A.resolve_left (Ne.symm hne)).symm
      have hqB : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2 = P₂ :=
        (hP₂B.resolve_left (Ne.symm hne)).symm
      exact hAB ((by rw [← hqA]; exact hA₁.2 : toPoint W P₁ + toPoint W P₂ = A).symm.trans
        (by rw [← hqB]; exact hB₁.2))
    have himg : Common.image f = (PA ×ˢ PB).filter (fun ab => ¬ Disjoint ab.1 ab.2) := by
      ext ⟨s₁, s₂⟩
      rw [mem_image, mem_filter, mem_product]
      constructor
      · rintro ⟨P, hP, heq⟩
        simp only [f, dite_eq_left hP, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hA := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.1
        have hB := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.2
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [show PA = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hA.1.symm⟩, ?_⟩
          rw [Finset.sum_pair hA.1.symm]; exact hA.2
        · rw [show PB = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hB.1.symm⟩, ?_⟩
          rw [Finset.sum_pair hB.1.symm]; exact hB.2
        · rw [Finset.not_disjoint_iff]
          exact ⟨P, by simp, by simp⟩
      · rintro ⟨⟨hs₁, hs₂⟩, hnd⟩
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨P, hP1, hP2⟩
        dsimp only at hs₁ hs₂ hP1 hP2
        have hs₁' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs₁
        have hs₂' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs₂
        have hc1 : s₁.card = 2 := (mem_powersetCard.mp hs₁'.1).2
        have hc2 : s₂.card = 2 := (mem_powersetCard.mp hs₂'.1).2
        rcases Finset.card_eq_one.mp (by rw [card_erase_of_mem hP1, hc1] : (s₁.erase P).card = 1)
          with ⟨Q, hQ⟩
        rcases Finset.card_eq_one.mp (by rw [card_erase_of_mem hP2, hc2] : (s₂.erase P).card = 1)
          with ⟨R, hR⟩
        have hs₁eq : s₁ = {P, Q} := by rw [← insert_erase hP1, hQ]
        have hs₂eq : s₂ = {P, R} := by rw [← insert_erase hP2, hR]
        have hQP : Q ≠ P := by
          intro h; subst h; exact (mem_erase.mp (by rw [hQ]; simp : Q ∈ s₁.erase Q)).1 rfl
        have hRP : R ≠ P := by
          intro h; subst h; exact (mem_erase.mp (by rw [hR]; simp : R ∈ s₂.erase R)).1 rfl
        have hsum1 : toPoint W P + toPoint W Q = A := by
          simpa [hs₁eq, Finset.sum_pair hQP.symm] using hs₁'.2
        have hsum2 : toPoint W P + toPoint W R = B := by
          simpa [hs₂eq, Finset.sum_pair hRP.symm] using hs₂'.2
        have hPmem : P ∈ Common := by
          rw [show Common = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨mem_univ _, ⟨Q, hQP, hsum1⟩, ⟨R, hRP, hsum2⟩⟩
        refine ⟨P, hPmem, ?_⟩
        simp only [f, dite_eq_left hPmem, Prod.mk.injEq]
        have hA := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hPmem).2.1
        have hB := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hPmem).2.2
        have hQeq : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hPmem).2.1 = Q :=
          toPoint_injective W (add_left_cancel (hA.2.trans hsum1.symm))
        have hReq : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hPmem).2.2 = R :=
          toPoint_injective W (add_left_cancel (hB.2.trans hsum2.symm))
        rw [hQeq, hReq, ← hs₁eq, ← hs₂eq]
        exact ⟨rfl, rfl⟩
    rw [← himg, card_image_of_injOn hinj]
    rfl
  rw [← hnd]
  exact hpart

end MainFormula

/-- **C5 (Exact elliptic-group formula for `M₄`, conditional on `n ≥ 3`, 3-column independence,
and `CoplanarQuadrupleCriterion`).** -/
theorem redundancy_four_M4_exact_group_formula
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hn : 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (hcopl : CoplanarQuadrupleCriterion W H) :
    (2 : ℤ) ∣ quarticTwiceCorrection W ∧
    ((avoidingPointsR4 H).card : ℤ) = quarticFormula W := by
  let _ : DecidableEq (ℙ K (Fin 4 → K)) := Classical.decEq _
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let Pairs : Finset (Finset (AffinePt W)) := (Finset.univ : Finset (AffinePt W)).powersetCard 2
  let U : Finset (ℙ K (Fin 4 → K)) := Pairs.biUnion (openSecant H)
  let secThrough : ℙ K (Fin 4 → K) → Finset (Finset (AffinePt W)) :=
    fun p => Pairs.filter (fun s => p ∈ openSecant H s)
  -- Step 1: Partition projAll K 4 = avoidingPointsR4 H ∪ colProjSet H ∪ U
  have hdisj_col_U : Disjoint (colProjSet H) U := by
    rw [Finset.disjoint_biUnion_right]
    intro s _
    exact disjoint_colProjSet_openSecant hn H hcol3 s
  have hcover : projAll K 4 \ avoidingPointsR4 H = colProjSet H ∪ U := by
    ext p
    rw [mem_sdiff, mem_union, mem_biUnion]
    unfold avoidingPointsR4
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    constructor
    · rintro ⟨hpAll, hnotav⟩
      have hon : onSecantLine H p := by
        by_contra h
        exact hnotav ⟨hpAll, h⟩
      rcases hon with ⟨P, Q, a, b, hPQ, hrep⟩
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · exfalso; apply p.rep_nonzero; simp [hrep, ha, hb]
        · left
          unfold colProjSet
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨hpAll, Q, col_ne_zero4 hn hcol3 Q, ?_⟩
          rw [← p.mk_rep, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 b hb, ?_⟩
          change b • colVec H Q = p.rep
          rw [hrep, ha, zero_smul, zero_add]
      · by_cases hb : b = 0
        · left
          unfold colProjSet
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨hpAll, P, col_ne_zero4 hn hcol3 P, ?_⟩
          rw [← p.mk_rep, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 a ha, ?_⟩
          change a • colVec H P = p.rep
          rw [hrep, hb, zero_smul, add_zero]
        · right
          refine ⟨{P, Q}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hPQ⟩, ?_⟩
          exact (mem_openSecant_pair_iff H hPQ p).mpr ⟨a, b, ha, hb, hrep⟩
    · rintro (hpcol | ⟨s, _, hpsec⟩)
      · unfold colProjSet at hpcol
        rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpcol).2 with ⟨P, hPnz, hpP⟩
        refine ⟨mem_projAll p, fun h => h.2 ?_⟩
        have hlt : ({P} : Finset (AffinePt W)).card < (Finset.univ : Finset (AffinePt W)).card := by
          rw [card_singleton, card_univ]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨Q, _, hQnot⟩
        have hPQ : P ≠ Q := Ne.symm (by simpa using hQnot)
        have hpP' : Projectivization.mk K (colVec H P) hPnz =
            Projectivization.mk K p.rep p.rep_nonzero := by rw [p.mk_rep, hpP]
        rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpP'.symm with ⟨u, hu⟩
        exact ⟨P, Q, (u : K), 0, hPQ, by simpa [Units.smul_def] using hu.symm⟩
      · rcases (mem_openSecant_iff H s p).mp hpsec with ⟨P, Q, a, b, _, hPQ, _, _, hrep⟩
        exact ⟨mem_projAll p, fun h => h.2 ⟨P, Q, a, b, hPQ, hrep⟩⟩
  have hav_sub : avoidingPointsR4 H ⊆ projAll K 4 := by
    intro p hp
    unfold avoidingPointsR4 at hp
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1
  have hproj_card : (avoidingPointsR4 H).card + Fintype.card (AffinePt W) + U.card =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hav_sub
    rw [hcover, Finset.card_union_of_disjoint hdisj_col_U, card_colProjSet4 hn H hcol3,
      card_projAll] at hdiff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at hdiff
    omega
  -- Step 2: Double-count open secant incidences
  have hdouble : ∑ s ∈ Pairs, (openSecant H s).card = ∑ p ∈ U, (secThrough p).card := by
    have h1 : ∀ s ∈ Pairs, (openSecant H s).card =
        ∑ p ∈ U, if p ∈ openSecant H s then 1 else 0 := by
      intro s hs
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨fun hp => ⟨mem_biUnion.mpr ⟨s, hs, hp⟩, hp⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hLHS : ∑ s ∈ Pairs, (openSecant H s).card =
      (Fintype.card (AffinePt W)).choose 2 * (Fintype.card K - 1) := by
    have hterm : ∀ s ∈ Pairs, (openSecant H s).card = Fintype.card K - 1 := fun s hs =>
      card_openSecant hn H hcol3 (mem_powersetCard.mp hs).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    simp [Pairs, Finset.card_powersetCard]
  have hm_pos : ∀ p ∈ U, 1 ≤ (secThrough p).card := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨s, hs, hps⟩
    exact Finset.card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hps⟩⟩
  let Multi : Finset (ℙ K (Fin 4 → K)) := U.filter (fun p => 2 ≤ (secThrough p).card)
  have hU_excess : (U.card : ℤ) + ∑ p ∈ Multi, (((secThrough p).card : ℤ) - 1) =
      ((Fintype.card K : ℤ) - 1) * (((Fintype.card (AffinePt W)).choose 2 : ℕ) : ℤ) := by
    have hsumU : ∑ p ∈ U, (((secThrough p).card : ℤ) - 1) =
        ∑ p ∈ Multi, (((secThrough p).card : ℤ) - 1) := by
      symm
      refine Finset.sum_subset (filter_subset _ _) ?_
      intro p hpU hpnot
      have hm1 : 1 ≤ (secThrough p).card := hm_pos p hpU
      have hm2 : ¬ 2 ≤ (secThrough p).card := fun h => hpnot (mem_filter.mpr ⟨hpU, h⟩)
      have : (secThrough p).card = 1 := by omega
      simp [this]
    have hcast_q : ((Fintype.card K - 1 : ℕ) : ℤ) = (Fintype.card K : ℤ) - 1 :=
      Nat.cast_sub Fintype.card_pos
    have hdZ : (∑ p ∈ U, ((secThrough p).card : ℤ)) =
        ((Fintype.card (AffinePt W)).choose 2 : ℤ) * ((Fintype.card K : ℤ) - 1) := by
      have := congrArg (Nat.cast (R := ℤ)) (hLHS.symm.trans hdouble)
      push_cast at this
      rw [hcast_q] at this
      exact this.symm
    rw [← hsumU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdZ]
    ring
  have hav_excess : ((avoidingPointsR4 H).card : ℤ) =
      quarticBase (Fintype.card K) (Fintype.card (AffinePt W)) +
        ∑ p ∈ Multi, (((secThrough p).card : ℤ) - 1) := by
    unfold quarticBase
    have hpZ : ((avoidingPointsR4 H).card : ℤ) + (Fintype.card (AffinePt W) : ℤ) + (U.card : ℤ) =
        (Fintype.card K : ℤ) ^ 3 + (Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) + 1 := by
      exact_mod_cast hproj_card
    linarith
  -- Step 3: Split Multi into MultiInv (all secants have 2A = T) and MultiNonInv
  let MultiInv : Finset (ℙ K (Fin 4 → K)) :=
    Multi.filter (fun p => ∀ s ∈ secThrough p, s.sum (toPoint W) + s.sum (toPoint W) = totalSum W)
  let MultiNonInv : Finset (ℙ K (Fin 4 → K)) :=
    Multi.filter (fun p => ¬ ∀ s ∈ secThrough p, s.sum (toPoint W) + s.sum (toPoint W) = totalSum W)
  have hMulti_split : ∑ p ∈ Multi, (((secThrough p).card : ℤ) - 1) =
      (∑ p ∈ MultiNonInv, (((secThrough p).card : ℤ) - 1)) +
      (∑ p ∈ MultiInv, (((secThrough p).card : ℤ) - 1)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Multi _ _).symm
  -- For two distinct open secants containing p, their endpoint pairs are disjoint
  -- and the four endpoints sum to T.
  have hpair_through : ∀ {p : ℙ K (Fin 4 → K)} {s₁ s₂ : Finset (AffinePt W)},
      s₁ ∈ secThrough p → s₂ ∈ secThrough p → s₁ ≠ s₂ →
      Disjoint s₁ s₂ ∧ s₁.sum (toPoint W) + s₂.sum (toPoint W) = totalSum W := by
    intro p s₁ s₂ hs₁ hs₂ hne
    have h1c : s₁.card = 2 := (mem_powersetCard.mp (mem_filter.mp hs₁).1).2
    have h2c : s₂.card = 2 := (mem_powersetCard.mp (mem_filter.mp hs₂).1).2
    have hp1 : p ∈ openSecant H s₁ := (mem_filter.mp hs₁).2
    have hp2 : p ∈ openSecant H s₂ := (mem_filter.mp hs₂).2
    have hdisj : Disjoint s₁ s₂ := by
      by_contra hnd
      exact Finset.disjoint_left.mp
        (disjoint_openSecant_of_not_disjoint H hcol3 h1c h2c hne hnd) hp1 hp2
    have hsum := (inter_openSecant_nonempty_iff hn H hcol3 hcopl h1c h2c hdisj).mp ⟨p, hp1, hp2⟩
    exact ⟨hdisj, hsum⟩
  -- Step 4: Evaluate MultiInv sum = quarticBundleCorrection W
  let Inv : Finset W.toAffine.Point :=
    @Finset.filter W.toAffine.Point (fun A => A + A = totalSum W) (Classical.decPred _) (allPoints W)
  let Inv2 : Finset W.toAffine.Point := Inv.filter (fun A => 2 ≤ pairSumCount W A)
  have hInv_pt : ∀ A ∈ Inv2, ∃ p ∈ MultiInv,
      secThrough p = Pairs.filter (fun s => s.sum (toPoint W) = A) := by
    intro A hA
    have hAinv : A + A = totalSum W :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (mem_filter.mp hA).1).2
    have hA2 : 2 ≤ pairSumCount W A := (mem_filter.mp hA).2
    let PA := Pairs.filter (fun s => s.sum (toPoint W) = A)
    have hPA_card : PA.card = pairSumCount W A := by
      unfold pairSumCount
      congr 1
    have hPA_gt : 1 < PA.card := by omega
    rcases Finset.one_lt_card.mp hPA_gt with ⟨s₁, hs₁, s₂, hs₂, h12⟩
    have h1c : s₁.card = 2 := (mem_powersetCard.mp (mem_filter.mp hs₁).1).2
    have h2c : s₂.card = 2 := (mem_powersetCard.mp (mem_filter.mp hs₂).1).2
    have hsum1 : s₁.sum (toPoint W) = A := (mem_filter.mp hs₁).2
    have hsum2 : s₂.sum (toPoint W) = A := (mem_filter.mp hs₂).2
    have hd12 : Disjoint s₁ s₂ := disjoint_of_same_pairSum h1c h2c h12 (hsum1.trans hsum2.symm)
    have hne : ∃ p : ℙ K (Fin 4 → K), p ∈ openSecant H s₁ ∧ p ∈ openSecant H s₂ :=
      (inter_openSecant_nonempty_iff hn H hcol3 hcopl h1c h2c hd12).mpr (by rw [hsum1, hsum2, hAinv])
    rcases hne with ⟨p, hp⟩
    have hsec_eq : secThrough p = PA := by
      ext s
      simp only [secThrough, PA, mem_filter]
      constructor
      · rintro ⟨hsP, hps⟩
        refine ⟨hsP, ?_⟩
        by_cases hs1 : s = s₁
        · rw [hs1, hsum1]
        · have hp1 : s₁ ∈ secThrough p := mem_filter.mpr ⟨(mem_filter.mp hs₁).1, hp.1⟩
          have hps' : s ∈ secThrough p := mem_filter.mpr ⟨hsP, hps⟩
          have hsum := (hpair_through hp1 hps' (Ne.symm hs1)).2
          rw [hsum1] at hsum
          exact add_left_cancel (hsum.trans hAinv.symm)
      · rintro ⟨hsP, hsum⟩
        refine ⟨hsP, ?_⟩
        by_cases hs1 : s = s₁
        · rw [hs1]; exact hp.1
        · by_cases hs2 : s = s₂
          · rw [hs2]; exact hp.2
          · exact bundle_concurrent hn H hcol3 hcopl hAinv h1c h2c
              (mem_powersetCard.mp hsP).2 hsum1 hsum2 hsum h12 (Ne.symm hs1) (Ne.symm hs2)
              hp.1 hp.2
    have hpU : p ∈ U := mem_biUnion.mpr ⟨s₁, (mem_filter.mp hs₁).1, hp.1⟩
    have hpM : p ∈ Multi := mem_filter.mpr ⟨hpU, by rw [hsec_eq, hPA_card]; exact hA2⟩
    have hpMI : p ∈ MultiInv := by
      refine mem_filter.mpr ⟨hpM, ?_⟩
      intro s hs
      rw [hsec_eq] at hs
      rw [(mem_filter.mp hs).2, hAinv]
    exact ⟨p, hpMI, hsec_eq⟩
  have hMultiInv_sum : ∑ p ∈ MultiInv, (((secThrough p).card : ℤ) - 1) =
      quarticBundleCorrection W := by
    let g : W.toAffine.Point → ℙ K (Fin 4 → K) := fun A =>
      if hA : A ∈ Inv2 then Classical.choose (hInv_pt A hA)
      else Projectivization.mk K (Pi.single (0 : Fin 4) (1 : K))
        (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (0 : Fin 4)))
    have hg_spec : ∀ A (hA : A ∈ Inv2), g A ∈ MultiInv ∧
        secThrough (g A) = Pairs.filter (fun s => s.sum (toPoint W) = A) := by
      intro A hA
      simpa [g, dite_eq_left hA] using Classical.choose_spec (hInv_pt A hA)
    have hg_bij : Set.BijOn g ↑Inv2 ↑MultiInv := by
      refine ⟨fun A hA => (hg_spec A hA).1, ?_, ?_⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        have hs1 := (hg_spec A₁ hA₁).2
        have hs2 := (hg_spec A₂ hA₂).2
        rw [heq] at hs1
        have hPA_ne : (Pairs.filter (fun s => s.sum (toPoint W) = A₁)).Nonempty := by
          have h2 : 2 ≤ pairSumCount W A₁ := (mem_filter.mp hA₁).2
          have hcard : (Pairs.filter (fun s => s.sum (toPoint W) = A₁)).card = pairSumCount W A₁ := by
            unfold pairSumCount; congr 1
          exact Finset.card_pos.mp (by omega)
        rcases hPA_ne with ⟨s, hs⟩
        have hs' : s ∈ Pairs.filter (fun t => t.sum (toPoint W) = A₂) := by
          rw [← hs2, hs1]; exact hs
        exact (mem_filter.mp hs).2.symm.trans (mem_filter.mp hs').2
      · intro p hp
        have hpM : p ∈ Multi := (mem_filter.mp hp).1
        have hp2 : 2 ≤ (secThrough p).card := (mem_filter.mp hpM).2
        have hall : ∀ s ∈ secThrough p, s.sum (toPoint W) + s.sum (toPoint W) = totalSum W :=
          (mem_filter.mp hp).2
        rcases Finset.one_lt_card.mp (by omega : 1 < (secThrough p).card) with ⟨s₁, hs₁, s₂, hs₂, h12⟩
        let A := s₁.sum (toPoint W)
        have hAinv : A + A = totalSum W := hall s₁ hs₁
        have hA2_sum : s₂.sum (toPoint W) = A := by
          have h12sum := (hpair_through hs₁ hs₂ h12).2
          exact add_left_cancel (h12sum.trans hAinv.symm)
        have hsec_sub : secThrough p ⊆ Pairs.filter (fun s => s.sum (toPoint W) = A) := by
          intro s hs
          refine mem_filter.mpr ⟨(mem_filter.mp hs).1, ?_⟩
          by_cases hss1 : s = s₁
          · rw [hss1]
          · have hsum := (hpair_through hs₁ hs (Ne.symm hss1)).2
            exact add_left_cancel (hsum.trans hAinv.symm)
        have hA_card : 2 ≤ pairSumCount W A := by
          have hle := card_le_card hsec_sub
          have heq : (Pairs.filter (fun s => s.sum (toPoint W) = A)).card = pairSumCount W A := by
            unfold pairSumCount; congr 1
          omega
        have hA_Inv2 : A ∈ Inv2 := by
          refine mem_filter.mpr ⟨?_, hA_card⟩
          rw [show Inv = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨mem_allPoints W A, hAinv⟩
        refine ⟨A, hA_Inv2, ?_⟩
        have hgp := (hg_spec A hA_Inv2).2
        have hs1g : s₁ ∈ secThrough (g A) := by
          rw [hgp]; exact mem_filter.mpr ⟨(mem_filter.mp hs₁).1, rfl⟩
        have hs2g : s₂ ∈ secThrough (g A) := by
          rw [hgp]; exact mem_filter.mpr ⟨(mem_filter.mp hs₂).1, hA2_sum⟩
        exact inter_openSecant_subsingleton H hcol3
          (mem_powersetCard.mp (mem_filter.mp hs₁).1).2
          (mem_powersetCard.mp (mem_filter.mp hs₂).1).2 h12
          (mem_filter.mp hs1g).2 (mem_filter.mp hs2g).2
          (mem_filter.mp hs₁).2 (mem_filter.mp hs₂).2
    have hsum_bij : ∑ p ∈ MultiInv, (((secThrough p).card : ℤ) - 1) =
        ∑ A ∈ Inv2, (((secThrough (g A)).card : ℤ) - 1) :=
      (Finset.sum_bij (fun A _ => g A)
        (fun A hA => (hg_spec A hA).1)
        (fun A₁ hA₁ A₂ hA₂ h => hg_bij.injOn hA₁ hA₂ h)
        (fun p hp => by rcases hg_bij.surjOn hp with ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_bij]
    have hterm : ∀ A ∈ Inv2, (((secThrough (g A)).card : ℤ) - 1) =
        max ((pairSumCount W A : ℤ) - 1) 0 := by
      intro A hA
      have hsec := (hg_spec A hA).2
      have hcard : (Pairs.filter (fun s => s.sum (toPoint W) = A)).card = pairSumCount W A := by
        unfold pairSumCount; congr 1
      have h2 : 2 ≤ pairSumCount W A := (mem_filter.mp hA).2
      rw [hsec, hcard, max_eq_left (by omega)]
    rw [Finset.sum_congr rfl hterm]
    unfold quarticBundleCorrection
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro A hA hnot
    have hlt : ¬ 2 ≤ pairSumCount W A := fun h => hnot (mem_filter.mpr ⟨hA, h⟩)
    rw [max_eq_right (by omega)]
  -- Step 5: Evaluate MultiNonInv sum = quarticTwiceCorrection W / 2 and prove 2 ∣ quarticTwiceCorrection W
  have hNonInv_card2 : ∀ p ∈ MultiNonInv, (secThrough p).card = 2 := by
    intro p hp
    have hpM : p ∈ Multi := (mem_filter.mp hp).1
    have hp2 : 2 ≤ (secThrough p).card := (mem_filter.mp hpM).2
    have hex_non : ∃ s₁ ∈ secThrough p, s₁.sum (toPoint W) + s₁.sum (toPoint W) ≠ totalSum W := by
      have h := (mem_filter.mp hp).2
      push Not at h
      exact h
    rcases hex_non with ⟨s₁, hs₁, h2s₁⟩
    have hne_er : ((secThrough p).erase s₁).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem hs₁]; omega
    rcases hne_er with ⟨s₂, hs₂er⟩
    have hs₂ : s₂ ∈ secThrough p := mem_of_mem_erase hs₂er
    have h12 : s₁ ≠ s₂ := (mem_erase.mp hs₂er).1.symm
    have h12sum := (hpair_through hs₁ hs₂ h12).2
    have hsub : secThrough p = {s₁, s₂} := by
      ext s
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hs
        by_contra hnot
        push Not at hnot
        have h1s := (hpair_through hs₁ hs hnot.1.symm).2
        have h2s := (hpair_through hs₂ hs hnot.2.symm).2
        have hs_eq2 : s.sum (toPoint W) = s₂.sum (toPoint W) :=
          add_left_cancel (h1s.trans h12sum.symm)
        have hs_eq1 : s.sum (toPoint W) = s₁.sum (toPoint W) := by
          have : s₂.sum (toPoint W) + s.sum (toPoint W) = s₂.sum (toPoint W) + s₁.sum (toPoint W) := by
            rw [h2s, add_comm, h12sum]
          exact add_left_cancel this
        have h1eq2 : s₁.sum (toPoint W) = s₂.sum (toPoint W) := hs_eq1.symm.trans hs_eq2
        apply h2s₁
        rw [← h12sum, h1eq2]
      · rintro (rfl | rfl)
        · exact hs₁
        · exact hs₂
    rw [hsub, card_pair h12]
  have hMultiNonInv_sum : ∑ p ∈ MultiNonInv, (((secThrough p).card : ℤ) - 1) =
      (MultiNonInv.card : ℤ) := by
    have hterm : ∀ p ∈ MultiNonInv, (((secThrough p).card : ℤ) - 1) = 1 := by
      intro p hp; rw [hNonInv_card2 p hp]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Count ordered disjoint pairs with non-involutive complementary sums
  let OrdPairs : Finset (Finset (AffinePt W) × Finset (AffinePt W)) :=
    (Pairs ×ˢ Pairs).filter (fun ab =>
      Disjoint ab.1 ab.2 ∧
      ab.1.sum (toPoint W) + ab.2.sum (toPoint W) = totalSum W ∧
      ab.1.sum (toPoint W) + ab.1.sum (toPoint W) ≠ totalSum W)
  have hOrd_nonempty : ∀ ab ∈ OrdPairs,
      ∃ p : ℙ K (Fin 4 → K), p ∈ openSecant H ab.1 ∧ p ∈ openSecant H ab.2 := by
    intro ab hab
    have h1 := mem_product.mp (mem_filter.mp hab).1
    have h2 := (mem_filter.mp hab).2
    exact (inter_openSecant_nonempty_iff hn H hcol3 hcopl
      (mem_powersetCard.mp h1.1).2 (mem_powersetCard.mp h1.2).2 h2.1).mpr h2.2.1
  let meetPt : Finset (AffinePt W) × Finset (AffinePt W) → ℙ K (Fin 4 → K) := fun ab =>
    if hab : ab ∈ OrdPairs then Classical.choose (hOrd_nonempty ab hab)
    else Projectivization.mk K (Pi.single (0 : Fin 4) (1 : K))
      (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (0 : Fin 4)))
  have hmeet_maps : ∀ ab ∈ OrdPairs, meetPt ab ∈ MultiNonInv := by
    intro ab hab
    have hmem := Classical.choose_spec (hOrd_nonempty ab hab)
    have hp1 : ab.1 ∈ Pairs := (mem_product.mp (mem_filter.mp hab).1).1
    have hp2 : ab.2 ∈ Pairs := (mem_product.mp (mem_filter.mp hab).1).2
    have hcond := (mem_filter.mp hab).2
    have hne : ab.1 ≠ ab.2 := by
      intro heq
      rw [heq] at hcond
      exact hcond.2.2 hcond.2.1
    have hp_def : meetPt ab = Classical.choose (hOrd_nonempty ab hab) := by simp [meetPt, dite_eq_left hab]
    rw [hp_def]
    have h1in : ab.1 ∈ secThrough (Classical.choose (hOrd_nonempty ab hab)) :=
      mem_filter.mpr ⟨hp1, hmem.1⟩
    have h2in : ab.2 ∈ secThrough (Classical.choose (hOrd_nonempty ab hab)) :=
      mem_filter.mpr ⟨hp2, hmem.2⟩
    have hU : Classical.choose (hOrd_nonempty ab hab) ∈ U := mem_biUnion.mpr ⟨ab.1, hp1, hmem.1⟩
    have h2le : 2 ≤ (secThrough (Classical.choose (hOrd_nonempty ab hab))).card := by
      have hsub : ({ab.1, ab.2} : Finset (Finset (AffinePt W))) ⊆
          secThrough (Classical.choose (hOrd_nonempty ab hab)) := by
        intro s hs; simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      calc 2 = ({ab.1, ab.2} : Finset (Finset (AffinePt W))).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hU, h2le⟩, ?_⟩
    intro hall
    exact hcond.2.2 (hall ab.1 h1in)
  have hOrd_eq_two : OrdPairs.card = 2 * MultiNonInv.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmeet_maps]
    have hfib : ∀ p ∈ MultiNonInv, (OrdPairs.filter (fun ab => meetPt ab = p)).card = 2 := by
      intro p hp
      rcases Finset.card_eq_two.mp (hNonInv_card2 p hp) with ⟨s₁, s₂, h12, hsec⟩
      have hs₁ : s₁ ∈ secThrough p := by rw [hsec]; simp
      have hs₂ : s₂ ∈ secThrough p := by rw [hsec]; simp
      have hpair := hpair_through hs₁ hs₂ h12
      have hnot2s₁ : s₁.sum (toPoint W) + s₁.sum (toPoint W) ≠ totalSum W := by
        intro h2
        have h2' : s₂.sum (toPoint W) + s₂.sum (toPoint W) = totalSum W := by
          have heq : s₂.sum (toPoint W) = s₁.sum (toPoint W) :=
            add_left_cancel (hpair.2.trans h2.symm)
          rw [heq, h2]
        apply (mem_filter.mp hp).2
        intro s hs
        rw [hsec] at hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hnot2s₂ : s₂.sum (toPoint W) + s₂.sum (toPoint W) ≠ totalSum W := by
        intro h2
        have heq : s₁.sum (toPoint W) = s₂.sum (toPoint W) := by
          have : s₂.sum (toPoint W) + s₁.sum (toPoint W) = s₂.sum (toPoint W) + s₂.sum (toPoint W) := by
            rw [add_comm, hpair.2, h2]
          exact add_left_cancel this
        exact hnot2s₁ (by rw [heq, h2])
      have hab12 : (s₁, s₂) ∈ OrdPairs :=
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs₁).1, (mem_filter.mp hs₂).1⟩,
          hpair.1, hpair.2, hnot2s₁⟩
      have hab21 : (s₂, s₁) ∈ OrdPairs :=
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs₂).1, (mem_filter.mp hs₁).1⟩,
          hpair.1.symm, by rw [add_comm]; exact hpair.2, hnot2s₂⟩
      have hfeq : OrdPairs.filter (fun ab => meetPt ab = p) = {(s₁, s₂), (s₂, s₁)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hmp⟩
          have hmem := Classical.choose_spec (hOrd_nonempty (a, b) hab)
          have hchoose : Classical.choose (hOrd_nonempty (a, b) hab) = p := by
            simpa [meetPt, dite_eq_left hab] using hmp
          rw [hchoose] at hmem
          have ha_in : a ∈ secThrough p :=
            mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).1, hmem.1⟩
          have hb_in : b ∈ secThrough p :=
            mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2, hmem.2⟩
          have hab_ne : a ≠ b := by
            intro h; subst h
            have hc := (mem_filter.mp hab).2
            exact hc.2.2 hc.2.1
          rw [hsec, mem_insert, mem_singleton] at ha_in hb_in
          rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
          · exact (hab_ne rfl).elim
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact (hab_ne rfl).elim
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · rw [ha, hb]
            refine ⟨hab12, ?_⟩
            simp only [meetPt, dite_eq_left hab12]
            have hmem := Classical.choose_spec (hOrd_nonempty (s₁, s₂) hab12)
            exact inter_openSecant_subsingleton H hcol3
              (mem_powersetCard.mp (mem_filter.mp hs₁).1).2
              (mem_powersetCard.mp (mem_filter.mp hs₂).1).2 h12
              hmem.1 hmem.2 (mem_filter.mp hs₁).2 (mem_filter.mp hs₂).2
          · rw [ha, hb]
            refine ⟨hab21, ?_⟩
            simp only [meetPt, dite_eq_left hab21]
            have hmem := Classical.choose_spec (hOrd_nonempty (s₂, s₁) hab21)
            exact inter_openSecant_subsingleton H hcol3
              (mem_powersetCard.mp (mem_filter.mp hs₂).1).2
              (mem_powersetCard.mp (mem_filter.mp hs₁).1).2 h12.symm
              hmem.1 hmem.2 (mem_filter.mp hs₂).2 (mem_filter.mp hs₁).2
      have hne_pair : (s₁, s₂) ≠ (s₂, s₁) := fun h => h12 (Prod.mk.inj h).1
      rw [hfeq, card_pair hne_pair]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count OrdPairs by A := ab.1.sum (toPoint W) ∈ NonInv
  let NonInv : Finset W.toAffine.Point :=
    @Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
      (Classical.decPred _) (allPoints W)
  have hOrd_eq_twice : (OrdPairs.card : ℤ) = quarticTwiceCorrection W := by
    have hfibA : OrdPairs.card =
        ∑ A ∈ NonInv, (OrdPairs.filter (fun ab => ab.1.sum (toPoint W) = A)).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro ab hab
      rw [Finset.mem_coe] at hab ⊢
      rw [show NonInv = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨mem_allPoints W _, (mem_filter.mp hab).2.2.2⟩
    rw [hfibA, Nat.cast_sum]
    unfold quarticTwiceCorrection
    refine Finset.sum_congr rfl ?_
    intro A hA
    have h2A : A + A ≠ totalSum W :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA).2
    have hAne : A ≠ totalSum W - A := by
      intro h
      apply h2A
      calc A + A = A + (totalSum W - A) := by nth_rw 2 [h]
        _ = totalSum W := add_sub_cancel _ _
    let PA := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = A)
      (Classical.decPred _) Pairs
    let PB := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = totalSum W - A)
      (Classical.decPred _) Pairs
    have hfeq : OrdPairs.filter (fun ab => ab.1.sum (toPoint W) = A) =
        (PA ×ˢ PB).filter (fun ab => Disjoint ab.1 ab.2) := by
      ext ⟨s₁, s₂⟩
      simp only [OrdPairs, PA, PB, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hs₁, hs₂⟩, hdisj, hsum, _⟩, hs₁A⟩
        refine ⟨⟨⟨hs₁, hs₁A⟩, ⟨hs₂, ?_⟩⟩, hdisj⟩
        rw [← hsum, hs₁A, add_sub_cancel_left]
      · rintro ⟨⟨⟨hs₁, hs₁A⟩, ⟨hs₂, hs₂B⟩⟩, hdisj⟩
        refine ⟨⟨⟨hs₁, hs₂⟩, hdisj, ?_, ?_⟩, hs₁A⟩
        · rw [hs₁A, hs₂B, add_sub_cancel]
        · rw [hs₁A]; exact h2A
    rw [hfeq]
    have hcnt := card_disjoint_pairs_of_sums (W := W) hAne
    have hcntZ : (((PA ×ˢ PB).filter (fun ab => Disjoint ab.1 ab.2)).card : ℤ) +
        (commonEndpointCount W A (totalSum W - A) : ℤ) =
        (pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) := by
      exact_mod_cast hcnt
    linarith
  -- Step 6: Conclude divisibility and exact formula
  have htwice_eq : quarticTwiceCorrection W = 2 * (MultiNonInv.card : ℤ) := by
    rw [← hOrd_eq_twice]
    exact_mod_cast hOrd_eq_two
  refine ⟨⟨(MultiNonInv.card : ℤ), htwice_eq⟩, ?_⟩
  unfold quarticFormula
  rw [hav_excess, hMulti_split, hMultiNonInv_sum, hMultiInv_sum, htwice_eq]
  have hdiv : (2 * (MultiNonInv.card : ℤ)) / 2 = (MultiNonInv.card : ℤ) :=
    Int.mul_ediv_cancel_left _ (by norm_num)
  rw [hdiv]
  ring

end EllipticCurveDeepHoles
