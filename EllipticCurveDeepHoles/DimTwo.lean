/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dimension-Two Deep Holes and Fiber-Sign Construction (`C1`)

Proves foundational finite-field, elliptic-curve fiber/2-torsion, and Hamming-distance
lemmas together with `dim2_deep_holes_and_sign_family` (`C1`) for the normal-form
coordinate spans `C₂ = span{1, x}` and `C₃ = span{1, x, y}` (`n ≥ q + 3`), establishing
`ρ(C₂) = n - 3` (with the decisive distance lower bound proved directly by injecting
matching abscissas into the roots of a cubic polynomial), the exact fiber-sign family
of `2^(s - 1) (q - 1) q²` deep holes, identification of `C₃ \ C₂` as the constant-sign
subset, and at least `(2^(s - 1) - 1) (q - 1) q² > 0` missed deep holes.
-/

@[expose] public section

namespace EllipticCurveDeepHoles

open Finset Polynomial

section FieldAndCurve

private lemma even_card_of_free_invol {α : Type*} [DecidableEq α] (f : α → α)
    (S : Finset α) (hmap : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x)
    (hinv : ∀ x ∈ S, f (f x) = x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · subst hE; exact ⟨0, by rw [← hn, card_empty]⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨x, hx⟩
      have hfx : f x ∈ S := hmap x hx
      have hne_x : f x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hcard : S'.card + 2 = S.card := by
        have hfx' : f x ∈ S.erase x := mem_erase.mpr ⟨hne_x, hfx⟩
        have h1 : S'.card + 1 = (S.erase x).card := card_erase_add_one hfx'
        have h2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        omega
      have hS' : Even S'.card := by
        refine ih S'.card (by omega) S' ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 : y ≠ f x := (mem_erase.mp hy).1
          have hy2 : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
          have hyS : y ∈ S := (mem_erase.mp (mem_erase.mp hy).2).2
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmap y hyS⟩⟩
          · intro h; exact hy2 (by rw [← hinv y hyS, h, hinv x hx])
          · intro h; exact hy1 (by rw [← hinv y hyS, h])
        · intro y hy
          exact hne y (mem_of_mem_erase (mem_of_mem_erase hy))
        · intro y hy
          exact hinv y (mem_of_mem_erase (mem_of_mem_erase hy))
      rcases hS' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

lemma three_le_card_field {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) : 3 ≤ Fintype.card K := by
  have h1 : (0 : K) ≠ 1 := zero_ne_one
  have h2 : (0 : K) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.mp h.symm)
  have h3 : (1 : K) ≠ -1 := by
    intro h
    exact hodd (by linear_combination h)
  have hcard : ({0, 1, -1} : Finset K).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h3]
    · simp [h1, h2]
  calc 3 = ({0, 1, -1} : Finset K).card := hcard.symm
    _ ≤ Finset.univ.card := card_le_univ _
    _ = Fintype.card K := rfl

lemma odd_card_field {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) : Odd (Fintype.card K) := by
  let S : Finset K := Finset.univ.erase 0
  have hS : S.card + 1 = Fintype.card K := by
    simpa [S] using card_erase_add_one (mem_univ (0 : K))
  have heven : Even S.card := by
    refine even_card_of_free_invol (fun x => -x) S ?_ ?_ ?_
    · intro x hx
      simp only [S, mem_erase, mem_univ, and_true] at hx ⊢
      exact neg_ne_zero.mpr hx
    · intro x hx hfix
      simp only [S, mem_erase, mem_univ, and_true] at hx
      have h2x : (2 : K) * x = 0 := by linear_combination -hfix
      exact (mul_eq_zero.mp h2x).elim hodd hx
    · intro x _
      exact neg_neg x
  rcases heven with ⟨m, hm⟩
  exact ⟨m, by omega⟩

lemma equation_charNeTwo_iff {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsCharNeTwoNF] (x y : K) :
    W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [W.toAffine.equation_iff, W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF]
  constructor <;> intro h <;> linear_combination h

lemma mem_affinePoints_iff {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) (p : K × K) :
    p ∈ affinePoints W ↔ W.toAffine.Equation p.1 p.2 := by
  unfold affinePoints
  rw [@Finset.mem_filter (K × K) (fun q => W.toAffine.Equation q.1 q.2) (Classical.decPred _)]
  simp

lemma affinePt_eq_cubic {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] (P : AffinePt W) :
    P.1.2 ^ 2 = P.1.1 ^ 3 + W.a₂ * P.1.1 ^ 2 + W.a₄ * P.1.1 + W.a₆ :=
  (equation_charNeTwo_iff W P.1.1 P.1.2).mp ((mem_affinePoints_iff W P.1).mp P.2)

def negAffinePt {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] (P : AffinePt W) : AffinePt W :=
  ⟨(P.1.1, -P.1.2), (mem_affinePoints_iff W _).mpr <|
    (equation_charNeTwo_iff W P.1.1 (-P.1.2)).mpr <| by
      rw [neg_sq]
      exact affinePt_eq_cubic W P⟩

lemma fiber_y_eq_or_neg {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] {P Q : AffinePt W} (hx : Q.1.1 = P.1.1) :
    Q.1.2 = P.1.2 ∨ Q.1.2 = -P.1.2 := by
  have hsq : Q.1.2 ^ 2 = P.1.2 ^ 2 := by
    rw [affinePt_eq_cubic W Q, affinePt_eq_cubic W P, hx]
  have hmul : (Q.1.2 - P.1.2) * (Q.1.2 + P.1.2) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

lemma fiber_eq_or_neg {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] {P Q : AffinePt W} (hx : Q.1.1 = P.1.1) :
    Q = P ∨ Q = negAffinePt W P := by
  rcases fiber_y_eq_or_neg W hx with hy | hy
  · left; exact Subtype.ext (Prod.ext hx hy)
  · right; exact Subtype.ext (Prod.ext hx hy)

lemma card_fiber_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] (x : K) :
    ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x)).card ≤ 2 := by
  by_cases hne : ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x)).Nonempty
  · rcases hne with ⟨P, hP⟩
    have hx : P.1.1 = x := (mem_filter.mp hP).2
    have hsub : (Finset.univ.filter (fun Q : AffinePt W => Q.1.1 = x)) ⊆
        {P, negAffinePt W P} := by
      intro Q hQ
      have hQx : Q.1.1 = P.1.1 := by rw [(mem_filter.mp hQ).2, hx]
      rcases fiber_eq_or_neg W hQx with rfl | rfl <;> simp
    exact (card_le_card hsub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le 2

lemma card_affinePt_le_two_mul_q {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] :
    Fintype.card (AffinePt W) ≤ 2 * Fintype.card K := by
  have hsum : (Finset.univ : Finset (AffinePt W)).card =
      ∑ x ∈ (Finset.univ : Finset K),
        ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun P : AffinePt W => P.1.1)
      (t := (Finset.univ : Finset K)) (fun _ _ => mem_univ _)]
  calc Fintype.card (AffinePt W)
      = ∑ x ∈ (Finset.univ : Finset K),
          ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x)).card := hsum
    _ ≤ ∑ _x ∈ (Finset.univ : Finset K), 2 :=
        Finset.sum_le_sum (fun x _ => card_fiber_le_two W x)
    _ = 2 * Fintype.card K := by simp [mul_comm]

lemma mem_pairedAbscissas_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF] (x : K) :
    x ∈ pairedAbscissas W ↔ ∃ P : AffinePt W, P.1.1 = x ∧ P.1.2 ≠ 0 := by
  unfold pairedAbscissas
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hcard
    have hgt : 1 < (Finset.univ.filter (fun P : AffinePt W => P.1.1 = x)).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨P, hP, Q, hQ, hPQ⟩
    have hPx : P.1.1 = x := (mem_filter.mp hP).2
    have hQx : Q.1.1 = P.1.1 := by rw [(mem_filter.mp hQ).2, hPx]
    refine ⟨P, hPx, ?_⟩
    intro hy0
    rcases fiber_eq_or_neg W hQx with rfl | rfl
    · exact hPQ rfl
    · apply hPQ
      exact Subtype.ext (Prod.ext rfl (by simp [negAffinePt, hy0]))
  · rintro ⟨P, hPx, hPy⟩
    have hne : P ≠ negAffinePt W P := by
      intro h
      have hy : P.1.2 = -P.1.2 := congrArg (fun Z : AffinePt W => Z.1.2) h
      have h2y : (2 : K) * P.1.2 = 0 := by linear_combination hy
      exact (mul_eq_zero.mp h2y).elim hodd hPy
    have heq : (Finset.univ.filter (fun Q : AffinePt W => Q.1.1 = x)) = {P, negAffinePt W P} := by
      ext Q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hQx
        exact fiber_eq_or_neg W (by rw [hQx, hPx])
      · rintro (rfl | rfl)
        · exact hPx
        · simpa [negAffinePt] using hPx
    rw [heq, card_pair hne]

lemma y_eq_zero_of_not_mem_pairedAbscissas {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    {P : AffinePt W} (hx : P.1.1 ∉ pairedAbscissas W) : P.1.2 = 0 := by
  by_contra hy
  exact hx ((mem_pairedAbscissas_iff hodd W P.1.1).mpr ⟨P, rfl, hy⟩)

lemma mem_pairedAbscissas_of_y_ne_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    {P : AffinePt W} (hy : P.1.2 ≠ 0) : P.1.1 ∈ pairedAbscissas W :=
  (mem_pairedAbscissas_iff hodd W P.1.1).mpr ⟨P, rfl, hy⟩

lemma cubic_poly_roots_le_three {K : Type*} [Field K]
    (c a₂ a₄ a₆ d₀ d₁ : K) (hc : c ≠ 0) :
    let F : K[X] := C (c ^ 2) * (X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆) -
      (C d₀ + C d₁ * X) ^ 2
    F ≠ 0 ∧ F.natDegree ≤ 3 := by
  intro F
  have hdeg_lin : (C d₀ + C d₁ * X : K[X]).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hdeg_sq : ((C d₀ + C d₁ * X) ^ 2 : K[X]).natDegree ≤ 2 := by
    calc ((C d₀ + C d₁ * X) ^ 2).natDegree
        ≤ 2 * (C d₀ + C d₁ * X).natDegree := natDegree_pow_le
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hdeg_lin
      _ = 2 := by norm_num
  have hcoeff3 : F.coeff 3 = c ^ 2 := by
    have hc2 : ((C d₀ + C d₁ * X) ^ 2).coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [show F = C (c ^ 2) * (X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆) -
        (C d₀ + C d₁ * X) ^ 2 from rfl,
      coeff_sub, hc2, sub_zero, coeff_C_mul]
    simp [coeff_add, coeff_C_mul, coeff_X_pow]
  have hFne : F ≠ 0 := by
    intro h0
    have : F.coeff 3 = 0 := by rw [h0, coeff_zero]
    rw [hcoeff3] at this
    exact pow_ne_zero 2 hc this
  have hdeg : F.natDegree ≤ 3 := by
    have h1 : (C (c ^ 2) * (X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆)).natDegree ≤ 3 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by simp)))
      exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact (natDegree_sub_le _ _).trans (max_le h1 (hdeg_sq.trans (by norm_num)))
  exact ⟨hFne, hdeg⟩

lemma card_zeroY_le_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF] :
    ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)).card ≤ 3 := by
  let F : K[X] := C ((1 : K) ^ 2) * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) -
    (C (0 : K) + C (0 : K) * X) ^ 2
  have hF := cubic_poly_roots_le_three (1 : K) W.a₂ W.a₄ W.a₆ 0 0 one_ne_zero
  have hinj : Set.InjOn (fun P : AffinePt W => P.1.1)
      ↑((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)) := by
    intro P hP Q hQ hxy
    rw [mem_coe, mem_filter] at hP hQ
    exact Subtype.ext (Prod.ext hxy (by rw [hP.2, hQ.2]))
  have hmaps : ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)).image
      (fun P => P.1.1) ⊆ F.roots.toFinset := by
    intro x hx
    rcases mem_image.mp hx with ⟨P, hP, rfl⟩
    have hy0 : P.1.2 = 0 := (mem_filter.mp hP).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF.1, Polynomial.IsRoot.def]
    have hcub := affinePt_eq_cubic W P
    rw [hy0] at hcub
    simp only [eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X]
    linear_combination -hcub
  calc ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)).card
      = (((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)).image
          (fun P => P.1.1)).card := (card_image_of_injOn hinj).symm
    _ ≤ F.roots.toFinset.card := card_le_card hmaps
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ F.natDegree := Polynomial.card_roots' F
    _ ≤ 3 := hF.2

lemma two_le_card_pairedAbscissas {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    2 ≤ (pairedAbscissas W).card := by
  have hpart : Fintype.card (AffinePt W) =
      ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)).card +
      ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).card := by
    simpa [card_univ] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AffinePt W))) (p := fun P : AffinePt W => P.1.2 = 0)).symm
  have hnz : ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).card =
      2 * (pairedAbscissas W).card := by
    have hfib : ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).card =
        ∑ x ∈ pairedAbscissas W,
          (((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).filter
            (fun P => P.1.1 = x)).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro P hP
      exact mem_pairedAbscissas_of_y_ne_zero hodd W (mem_filter.mp hP).2
    rw [hfib]
    have hterm : ∀ x ∈ pairedAbscissas W,
        (((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).filter
          (fun P => P.1.1 = x)).card = 2 := by
      intro x hx
      have heq : ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 ≠ 0)).filter
          (fun P => P.1.1 = x) =
          (Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x) := by
        ext P
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hPx
          refine ⟨?_, hPx⟩
          rcases (mem_pairedAbscissas_iff hodd W x).mp hx with ⟨Q, hQx, hQy⟩
          rcases fiber_y_eq_or_neg W (P := Q) (Q := P) (by rw [hPx, hQx]) with hy | hy
          · rw [hy]; exact hQy
          · rw [hy]; exact neg_ne_zero.mpr hQy
      rw [heq]
      unfold pairedAbscissas at hx
      exact (mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hz3 := card_zeroY_le_three W
  have hq3 := three_le_card_field hodd
  omega

lemma toPoint_injective {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Injective (toPoint W) := by
  intro P Q hPQ
  unfold toPoint WeierstrassCurve.Affine.Point.mk at hPQ
  have h1 := WeierstrassCurve.Affine.Point.some.inj hPQ
  exact Subtype.ext (Prod.ext h1.1 h1.2)

lemma toPoint_ne_zero {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : AffinePt W) :
    toPoint W P ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

lemma mem_allPoints {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] (x : W.toAffine.Point) :
    x ∈ allPoints W := by
  unfold allPoints
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let _ : DecidableEq K := Classical.decEq _
  rcases x with _ | ⟨x, y, h⟩
  · exact mem_insert_self 0 _
  · refine mem_insert_of_mem ?_
    rw [mem_image]
    have heq : W.toAffine.Equation x y := W.toAffine.equation_iff_nonsingular.mpr h
    exact ⟨⟨(x, y), (mem_affinePoints_iff W (x, y)).mpr heq⟩, mem_univ _, rfl⟩

lemma card_allPoints {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (allPoints W).card = Fintype.card (AffinePt W) + 1 := by
  unfold allPoints
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let _ : DecidableEq K := Classical.decEq _
  have hnot : (0 : W.toAffine.Point) ∉
      (Finset.univ : Finset (AffinePt W)).image (toPoint W) := by
    rw [mem_image]
    rintro ⟨P, _, hP⟩
    exact toPoint_ne_zero W P hP
  rw [card_insert_of_notMem hnot, card_image_of_injective _ (toPoint_injective W), card_univ]

lemma neg_toPoint_eq {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF] (P : AffinePt W) :
    -(toPoint W P) = toPoint W (negAffinePt W P) := by
  unfold toPoint negAffinePt WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  simp [WeierstrassCurve.Affine.negY]

lemma card_twoTorsion_le_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF] :
    (@Finset.filter W.toAffine.Point (fun P => P + P = 0)
      (Classical.decPred _) (allPoints W)).card ≤ 4 := by
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let S := @Finset.filter W.toAffine.Point (fun P => P + P = 0)
    (Classical.decPred _) (allPoints W)
  let Z := (Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.2 = 0)
  have hsub : S ⊆ insert 0 (Z.image (toPoint W)) := by
    intro P hP
    have hPP : P + P = 0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2
    rcases P with _ | ⟨x, y, hns⟩
    · exact mem_insert_self 0 _
    · refine mem_insert_of_mem ?_
      rw [mem_image]
      have heq : W.toAffine.Equation x y := W.toAffine.equation_iff_nonsingular.mpr hns
      let Q : AffinePt W := ⟨(x, y), (mem_affinePoints_iff W (x, y)).mpr heq⟩
      have hQeq : toPoint W Q = WeierstrassCurve.Affine.Point.some x y hns := rfl
      have hneg : toPoint W Q = -(toPoint W Q) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [hQeq] using hPP
      rw [neg_toPoint_eq W Q] at hneg
      have hQneg := toPoint_injective W hneg
      have hy : y = -y := congrArg (fun R : AffinePt W => R.1.2) hQneg
      have hy0 : y = 0 := by
        have h2y : (2 : K) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.mp h2y).elim (fun h => (hodd h).elim) id
      exact ⟨Q, mem_filter.mpr ⟨mem_univ _, hy0⟩, hQeq⟩
  calc S.card ≤ (insert (0 : W.toAffine.Point) (Z.image (toPoint W))).card := card_le_card hsub
    _ ≤ (Z.image (toPoint W)).card + 1 := card_insert_le _ _
    _ ≤ Z.card + 1 := Nat.add_le_add_right card_image_le 1
    _ ≤ 3 + 1 := Nat.add_le_add_right (card_zeroY_le_three W) 1
    _ = 4 := by norm_num

end FieldAndCurve

section CodeDistAPI

lemma codeDist_nonempty {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (C : Submodule K (ι → K)) (w : ι → K) :
    { d : ℕ | ∃ c ∈ C, hammingDist w c = d }.Nonempty :=
  ⟨hammingDist w 0, 0, C.zero_mem, rfl⟩

lemma exists_mem_codeDist {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (C : Submodule K (ι → K)) (w : ι → K) :
    ∃ c ∈ C, hammingDist w c = codeDist C w :=
  Nat.sInf_mem (codeDist_nonempty C w)

lemma codeDist_le_of_mem {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {C : Submodule K (ι → K)} {w c : ι → K} (hc : c ∈ C) :
    codeDist C w ≤ hammingDist w c :=
  Nat.sInf_le ⟨c, hc, rfl⟩

lemma le_codeDist_iff {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {C : Submodule K (ι → K)} {w : ι → K} {d : ℕ} :
    d ≤ codeDist C w ↔ ∀ c ∈ C, d ≤ hammingDist w c := by
  constructor
  · intro h c hc
    exact h.trans (codeDist_le_of_mem hc)
  · intro h
    rcases exists_mem_codeDist C w with ⟨c, hc, hwc⟩
    rw [← hwc]
    exact h c hc

lemma codeDist_le_iff {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {C : Submodule K (ι → K)} {w : ι → K} {d : ℕ} :
    codeDist C w ≤ d ↔ ∃ c ∈ C, hammingDist w c ≤ d := by
  constructor
  · intro h
    rcases exists_mem_codeDist C w with ⟨c, hc, hwc⟩
    exact ⟨c, hc, hwc.le.trans h⟩
  · rintro ⟨c, hc, hwc⟩
    exact (codeDist_le_of_mem hc).trans hwc

lemma codeDist_le_coveringRadius {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] (C : Submodule K (ι → K)) (w : ι → K) :
    codeDist C w ≤ coveringRadius C :=
  Finset.le_sup (f := codeDist C) (mem_univ w)

lemma coveringRadius_le_iff {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] {C : Submodule K (ι → K)} {ρ : ℕ} :
    coveringRadius C ≤ ρ ↔ ∀ w : ι → K, codeDist C w ≤ ρ := by
  unfold coveringRadius
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left]

lemma coveringRadius_eq_of_bounds {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] {C : Submodule K (ι → K)} {ρ : ℕ}
    (hle : ∀ w : ι → K, codeDist C w ≤ ρ) (hge : ∃ w : ι → K, ρ ≤ codeDist C w) :
    coveringRadius C = ρ := by
  apply le_antisymm (coveringRadius_le_iff.mpr hle)
  rcases hge with ⟨w, hw⟩
  exact hw.trans (codeDist_le_coveringRadius C w)

lemma hammingDist_add_right {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (u v c : ι → K) :
    hammingDist (u + c) (v + c) = hammingDist u v := by
  unfold hammingDist
  congr 1
  ext i
  simp

lemma codeDist_add_mem {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {C : Submodule K (ι → K)} {w c : ι → K} (hc : c ∈ C) :
    codeDist C (w + c) = codeDist C w := by
  apply le_antisymm
  · rcases exists_mem_codeDist C w with ⟨c₀, hc₀, hwc₀⟩
    rw [← hwc₀]
    calc codeDist C (w + c) ≤ hammingDist (w + c) (c₀ + c) :=
          codeDist_le_of_mem (C.add_mem hc₀ hc)
      _ = hammingDist w c₀ := hammingDist_add_right w c₀ c
  · rcases exists_mem_codeDist C (w + c) with ⟨c₀, hc₀, hwc₀⟩
    rw [← hwc₀]
    have hmem : c₀ - c ∈ C := C.sub_mem hc₀ hc
    calc codeDist C w ≤ hammingDist w (c₀ - c) := codeDist_le_of_mem hmem
      _ = hammingDist (w + c) ((c₀ - c) + c) := (hammingDist_add_right _ _ _).symm
      _ = hammingDist (w + c) c₀ := by simp

lemma hammingDist_smul {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {a : K} (ha : a ≠ 0) (u v : ι → K) :
    hammingDist (a • u) (a • v) = hammingDist u v := by
  unfold hammingDist
  congr 1
  ext i
  simp [Pi.smul_apply, smul_eq_mul, mul_right_inj' ha]

lemma codeDist_smul {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    {C : Submodule K (ι → K)} {a : K} (ha : a ≠ 0) (w : ι → K) :
    codeDist C (a • w) = codeDist C w := by
  apply le_antisymm
  · rcases exists_mem_codeDist C w with ⟨c₀, hc₀, hwc₀⟩
    rw [← hwc₀]
    calc codeDist C (a • w) ≤ hammingDist (a • w) (a • c₀) :=
          codeDist_le_of_mem (C.smul_mem a hc₀)
      _ = hammingDist w c₀ := hammingDist_smul ha w c₀
  · rcases exists_mem_codeDist C (a • w) with ⟨c₀, hc₀, hwc₀⟩
    rw [← hwc₀]
    have hmem : a⁻¹ • c₀ ∈ C := C.smul_mem a⁻¹ hc₀
    calc codeDist C w ≤ hammingDist w (a⁻¹ • c₀) := codeDist_le_of_mem hmem
      _ = hammingDist (a • w) (a • (a⁻¹ • c₀)) := (hammingDist_smul ha _ _).symm
      _ = hammingDist (a • w) c₀ := by simp [smul_smul, mul_inv_cancel₀ ha]

lemma hammingDist_eq_card_sub_agree {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (u v : ι → K) :
    hammingDist u v + (Finset.univ.filter (fun i => u i = v i)).card = Fintype.card ι := by
  unfold hammingDist
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i => u i = v i)
  have hne : (Finset.univ.filter (fun i => ¬ u i = v i)) =
      Finset.univ.filter (fun i => u i ≠ v i) := rfl
  rw [card_univ, hne] at h
  omega

end CodeDistAPI

section DimTwoProof

lemma mem_codeC2_iff {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) (c : AffinePt W → K) :
    c ∈ codeC2 W ↔ ∃ a b : K, c = fun P => a + b * P.1.1 := by
  unfold codeC2
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by ext P; simp [smul_eq_mul]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by ext P; simp [smul_eq_mul]⟩

lemma mem_codeC3_iff {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) (w : AffinePt W → K) :
    w ∈ codeC3 W ↔ ∃ a b c : K, w = fun P => a + b * P.1.1 + c * P.1.2 := by
  unfold codeC3
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, v, hv, rfl⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨b, c, rfl⟩
    exact ⟨a, b, c, by ext P; simp [smul_eq_mul, add_assoc]⟩
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a, b • (fun P : AffinePt W => P.1.1) + c • (fun P : AffinePt W => P.1.2), ?_, ?_⟩
    · rw [Submodule.mem_span_pair]; exact ⟨b, c, rfl⟩
    · ext P; simp [smul_eq_mul, add_assoc]

lemma signWord_agree_card_le_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (a b c a' b' : K) (hc : c ≠ 0) (ε : K → Bool) :
    ((Finset.univ : Finset (AffinePt W)).filter
      (fun P => signWord W a b c ε P = a' + b' * P.1.1)).card ≤ 3 := by
  let S := (Finset.univ : Finset (AffinePt W)).filter
    (fun P => signWord W a b c ε P = a' + b' * P.1.1)
  let F : K[X] := C (c ^ 2) * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) -
    (C (a' - a) + C (b' - b) * X) ^ 2
  have hF := cubic_poly_roots_le_three c W.a₂ W.a₄ W.a₆ (a' - a) (b' - b) hc
  have hsgn_ne : ∀ x : K, (if ε x then (1 : K) else -1) ≠ 0 := by
    intro x; split_ifs <;> simp
  have hsgn_sq : ∀ x : K, (if ε x then (1 : K) else -1) ^ 2 = 1 := by
    intro x; split_ifs <;> ring
  have hinj : Set.InjOn (fun P : AffinePt W => P.1.1) ↑S := by
    intro P hP Q hQ hxy
    dsimp only at hxy
    rw [mem_coe, mem_filter] at hP hQ
    have hPe : a + b * P.1.1 + c * (if ε P.1.1 then (1 : K) else -1) * P.1.2 =
        a' + b' * P.1.1 := hP.2
    have hQe : a + b * Q.1.1 + c * (if ε Q.1.1 then (1 : K) else -1) * Q.1.2 =
        a' + b' * Q.1.1 := hQ.2
    have hPy : c * (if ε P.1.1 then (1 : K) else -1) * P.1.2 =
        (a' - a) + (b' - b) * P.1.1 := by linear_combination hPe
    have hQy : c * (if ε P.1.1 then (1 : K) else -1) * Q.1.2 =
        (a' - a) + (b' - b) * P.1.1 := by rw [hxy]; linear_combination hQe
    have hmul : (c * (if ε P.1.1 then (1 : K) else -1)) * P.1.2 =
        (c * (if ε P.1.1 then (1 : K) else -1)) * Q.1.2 := by rw [hPy, hQy]
    have hcy : P.1.2 = Q.1.2 := mul_left_cancel₀ (mul_ne_zero hc (hsgn_ne P.1.1)) hmul
    exact Subtype.ext (Prod.ext hxy hcy)
  have hmaps : S.image (fun P : AffinePt W => P.1.1) ⊆ F.roots.toFinset := by
    intro x hx
    rcases mem_image.mp hx with ⟨P, hP, rfl⟩
    have hPe : a + b * P.1.1 + c * (if ε P.1.1 then (1 : K) else -1) * P.1.2 =
        a' + b' * P.1.1 := (mem_filter.mp hP).2
    have hPy : c * (if ε P.1.1 then (1 : K) else -1) * P.1.2 =
        (a' - a) + (b' - b) * P.1.1 := by linear_combination hPe
    have hcub := affinePt_eq_cubic W P
    have hsq : c ^ 2 * (P.1.1 ^ 3 + W.a₂ * P.1.1 ^ 2 + W.a₄ * P.1.1 + W.a₆) =
        ((a' - a) + (b' - b) * P.1.1) ^ 2 := by
      rw [← hcub, ← hPy]
      have hss := hsgn_sq P.1.1
      calc c ^ 2 * P.1.2 ^ 2 = c ^ 2 * 1 * P.1.2 ^ 2 := by ring
        _ = c ^ 2 * (if ε P.1.1 then (1 : K) else -1) ^ 2 * P.1.2 ^ 2 := by rw [hss]
        _ = (c * (if ε P.1.1 then (1 : K) else -1) * P.1.2) ^ 2 := by ring
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF.1, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X]
    linear_combination hsq
  calc S.card = (S.image (fun P : AffinePt W => P.1.1)).card := (card_image_of_injOn hinj).symm
    _ ≤ F.roots.toFinset.card := card_le_card hmaps
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ F.natDegree := Polynomial.card_roots' F
    _ ≤ 3 := hF.2

lemma signWord_dist_ge {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (a b c : K) (hc : c ≠ 0) (ε : K → Bool) :
    Fintype.card (AffinePt W) - 3 ≤ codeDist (codeC2 W) (signWord W a b c ε) := by
  rw [le_codeDist_iff]
  intro c₂ hc₂
  rcases (mem_codeC2_iff W c₂).mp hc₂ with ⟨a', b', rfl⟩
  have hsum := hammingDist_eq_card_sub_agree (signWord W a b c ε) (fun P => a' + b' * P.1.1)
  have hle := signWord_agree_card_le_three W a b c a' b' hc ε
  omega

lemma codeDist_codeC2_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) (w : AffinePt W → K) :
    codeDist (codeC2 W) w ≤ Fintype.card (AffinePt W) - 3 := by
  have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
  have hne : (pairedAbscissas W).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨x₀, hx₀⟩
  rcases (mem_pairedAbscissas_iff hodd W x₀).mp hx₀ with ⟨P₀, hP₀x, _⟩
  let F₀ : Finset (AffinePt W) := Finset.univ.filter (fun Q => Q.1.1 = x₀)
  let S : Finset (AffinePt W) := Finset.univ.filter (fun Q => Q.1.1 ≠ x₀)
  have hF₀ : F₀.card = 2 := by
    unfold pairedAbscissas at hx₀
    exact (mem_filter.mp hx₀).2
  have hS : S.card = Fintype.card (AffinePt W) - 2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AffinePt W))) (p := fun Q : AffinePt W => Q.1.1 = x₀)
    rw [card_univ] at h
    have hF₀' : F₀.card + S.card = Fintype.card (AffinePt W) := h
    omega
  have hlt : (Finset.univ : Finset K).card < S.card := by
    rw [card_univ]; omega
  let slope : AffinePt W → K := fun Q => (w Q - w P₀) / (Q.1.1 - x₀)
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => mem_univ _) with
    ⟨Q₁, hQ₁S, Q₂, hQ₂S, hQ₁₂, hsl⟩
  have hQ₁x : Q₁.1.1 - x₀ ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hQ₁S).2
  have hQ₂x : Q₂.1.1 - x₀ ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hQ₂S).2
  let m : K := slope Q₁
  let a : K := w P₀ - m * x₀
  let c₂ : AffinePt W → K := fun P => a + m * P.1.1
  have hc₂ : c₂ ∈ codeC2 W := (mem_codeC2_iff W c₂).mpr ⟨a, m, rfl⟩
  have hagree0 : w P₀ = c₂ P₀ := by simp only [c₂, a, hP₀x]; ring
  have hagree1 : w Q₁ = c₂ Q₁ := by
    simp only [c₂, a, m, slope]
    field_simp [hQ₁x]
    ring
  have hagree2 : w Q₂ = c₂ Q₂ := by
    have hm2 : m = (w Q₂ - w P₀) / (Q₂.1.1 - x₀) := hsl
    simp only [c₂, a]
    rw [hm2]
    field_simp [hQ₂x]
    ring
  have hP₀Q₁ : P₀ ≠ Q₁ := fun h => hQ₁x (by rw [← h, hP₀x, sub_self])
  have hP₀Q₂ : P₀ ≠ Q₂ := fun h => hQ₂x (by rw [← h, hP₀x, sub_self])
  have hsub : ({P₀, Q₁, Q₂} : Finset (AffinePt W)) ⊆
      Finset.univ.filter (fun P => w P = c₂ P) := by
    intro P hP
    simp only [mem_insert, mem_singleton] at hP
    simp only [mem_filter, mem_univ, true_and]
    rcases hP with rfl | rfl | rfl
    · exact hagree0
    · exact hagree1
    · exact hagree2
  have hcard3 : ({P₀, Q₁, Q₂} : Finset (AffinePt W)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hQ₁₂]
    · simp [hP₀Q₁, hP₀Q₂]
  have hag : 3 ≤ (Finset.univ.filter (fun P => w P = c₂ P)).card := by
    rw [← hcard3]; exact card_le_card hsub
  have hsum := hammingDist_eq_card_sub_agree w c₂
  exact (codeDist_le_of_mem hc₂).trans (by omega)

lemma signWord_eq_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    {a₁ b₁ c₁ a₂ b₂ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {ε₁ ε₂ : K → Bool}
    (hε₁ : ∀ x ∉ pairedAbscissas W, ε₁ x = true)
    (hε₂ : ∀ x ∉ pairedAbscissas W, ε₂ x = true) :
    signWord W a₁ b₁ c₁ ε₁ = signWord W a₂ b₂ c₂ ε₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧
      ((c₁ = c₂ ∧ ε₁ = ε₂) ∨
       (c₁ = -c₂ ∧ ∀ x ∈ pairedAbscissas W, ε₁ x = !(ε₂ x))) := by
  constructor
  · intro heq
    have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
    have hlin : ∀ x ∈ pairedAbscissas W,
        a₁ + b₁ * x = a₂ + b₂ * x ∧
        c₁ * (if ε₁ x then (1 : K) else -1) = c₂ * (if ε₂ x then (1 : K) else -1) := by
      intro x hx
      rcases (mem_pairedAbscissas_iff hodd W x).mp hx with ⟨P, hPx, hPy⟩
      have h1 := congrFun heq P
      have h2 := congrFun heq (negAffinePt W P)
      simp only [signWord, negAffinePt, hPx] at h1 h2
      have hadd : (2 : K) * (a₁ + b₁ * x) = (2 : K) * (a₂ + b₂ * x) := by
        linear_combination h1 + h2
      have hsub : (2 : K) * (c₁ * (if ε₁ x then (1 : K) else -1)) * P.1.2 =
          (2 : K) * (c₂ * (if ε₂ x then (1 : K) else -1)) * P.1.2 := by
        linear_combination h1 - h2
      refine ⟨mul_left_cancel₀ hodd hadd, ?_⟩
      exact mul_left_cancel₀ hodd (mul_right_cancel₀ hPy hsub)
    have hgt : 1 < (pairedAbscissas W).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩
    have hl1 := (hlin x₁ hx₁).1
    have hl2 := (hlin x₂ hx₂).1
    have hb : b₁ = b₂ := by
      have hdiff : (b₁ - b₂) * (x₁ - x₂) = 0 := by linear_combination hl1 - hl2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx₁₂))
    have ha : a₁ = a₂ := by rw [hb] at hl1; linear_combination hl1
    refine ⟨ha, hb, ?_⟩
    have hc_rel := (hlin x₁ hx₁).2
    by_cases hsame : ε₁ x₁ = ε₂ x₁
    · left
      rw [hsame] at hc_rel
      have hc : c₁ = c₂ := by
        cases hε : ε₂ x₁ <;> rw [hε] at hc_rel <;> simp at hc_rel <;> exact hc_rel
      refine ⟨hc, ?_⟩
      ext x
      by_cases hx : x ∈ pairedAbscissas W
      · have hcx := (hlin x hx).2
        rw [hc] at hcx
        have hsg := mul_left_cancel₀ hc₂ hcx
        cases h1 : ε₁ x <;> cases h2 : ε₂ x <;> rw [h1, h2] at hsg <;> simp at hsg ⊢
        · exact (hodd (by linear_combination -hsg)).elim
        · exact (hodd (by linear_combination hsg)).elim
      · rw [hε₁ x hx, hε₂ x hx]
    · right
      have hc : c₁ = -c₂ := by
        cases h1 : ε₁ x₁ <;> cases h2 : ε₂ x₁ <;> rw [h1, h2] at hsame hc_rel <;>
          simp at hsame hc_rel
        · linear_combination -hc_rel
        · linear_combination hc_rel
      refine ⟨hc, ?_⟩
      intro x hx
      have hcx := (hlin x hx).2
      rw [hc] at hcx
      have hsg : -(if ε₁ x then (1 : K) else -1) = (if ε₂ x then (1 : K) else -1) := by
        apply mul_left_cancel₀ hc₂
        linear_combination hcx
      cases h1 : ε₁ x <;> cases h2 : ε₂ x <;> rw [h1, h2] at hsg <;> simp at hsg ⊢
      · exact (hodd (by linear_combination hsg)).elim
      · exact (hodd (by linear_combination -hsg)).elim
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, hflip⟩⟩
    · rfl
    · ext P
      simp only [signWord]
      by_cases hx : P.1.1 ∈ pairedAbscissas W
      · have hf := hflip P.1.1 hx
        cases h2 : ε₂ P.1.1 <;> rw [h2] at hf <;> rw [hf] <;> simp
      · have hy0 := y_eq_zero_of_not_mem_pairedAbscissas hodd W hx
        simp [hy0]

lemma card_signFamily {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    (signFamily W).card =
      2 ^ ((pairedAbscissas W).card - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 := by
  have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
  rcases Finset.card_pos.mp (by omega : 0 < (pairedAbscissas W).card) with ⟨x₀, hx₀⟩
  let Rest : Finset K := (pairedAbscissas W).erase x₀
  have hRest : Rest.card = (pairedAbscissas W).card - 1 := card_erase_of_mem hx₀
  let Param := K × K × { c : K // c ≠ 0 } × (Rest → Bool)
  let mkEps : (Rest → Bool) → K → Bool := fun f x =>
    if hx : x ∈ Rest then f ⟨x, hx⟩ else true
  let phi : Param → (AffinePt W → K) := fun ⟨a, b, c, f⟩ => signWord W a b c.1 (mkEps f)
  have hmkEps_out : ∀ f x, x ∉ pairedAbscissas W → mkEps f x = true := by
    intro f x hx
    have hnr : x ∉ Rest := fun hr => hx (mem_of_mem_erase hr)
    simp [mkEps, hnr]
  have hmkEps_x0 : ∀ f, mkEps f x₀ = true := by
    intro f
    simp [mkEps, Rest]
  have hinj : Function.Injective phi := by
    rintro ⟨a₁, b₁, ⟨c₁, hc₁⟩, f₁⟩ ⟨a₂, b₂, ⟨c₂, hc₂⟩, f₂⟩ heq
    have hrel := (signWord_eq_iff hodd W hN hc₁ hc₂ (hmkEps_out f₁) (hmkEps_out f₂)).mp heq
    rcases hrel with ⟨rfl, rfl, ⟨rfl, hε⟩ | ⟨_, hflip⟩⟩
    · have hf : f₁ = f₂ := by
        ext ⟨x, hx⟩
        have := congrFun hε x
        simpa [mkEps, hx] using this
      simp [hf]
    · have h0 := hflip x₀ hx₀
      rw [hmkEps_x0 f₁, hmkEps_x0 f₂] at h0
      simp at h0
  have himg : (Finset.univ : Finset Param).image phi = signFamily W := by
    ext w
    rw [mem_image]
    unfold signFamily
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b, ⟨c, hc⟩, f⟩, rfl⟩
      exact ⟨a, b, c, mkEps f, hc, hmkEps_out f, rfl⟩
    · rintro ⟨a, b, c, ε, hc, hεout, rfl⟩
      by_cases h0 : ε x₀ = true
      · let f : Rest → Bool := fun x => ε x.1
        refine ⟨⟨a, b, ⟨c, hc⟩, f⟩, ?_⟩
        show signWord W a b c (mkEps f) = signWord W a b c ε
        rw [signWord_eq_iff hodd W hN hc hc (hmkEps_out f) hεout]
        refine ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
        ext x
        by_cases hx : x ∈ pairedAbscissas W
        · by_cases hxx0 : x = x₀
          · subst hxx0; rw [hmkEps_x0, h0]
          · have hxr : x ∈ Rest := mem_erase.mpr ⟨hxx0, hx⟩
            simp [mkEps, f, hxr]
        · rw [hmkEps_out f x hx, hεout x hx]
      · have h0f : ε x₀ = false := Bool.eq_false_iff.mpr h0
        let f : Rest → Bool := fun x => !(ε x.1)
        refine ⟨⟨a, b, ⟨-c, neg_ne_zero.mpr hc⟩, f⟩, ?_⟩
        show signWord W a b (-c) (mkEps f) = signWord W a b c ε
        rw [signWord_eq_iff hodd W hN (neg_ne_zero.mpr hc) hc (hmkEps_out f) hεout]
        refine ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
        intro x hx
        by_cases hxx0 : x = x₀
        · subst hxx0; rw [hmkEps_x0, h0f]; rfl
        · have hxr : x ∈ Rest := mem_erase.mpr ⟨hxx0, hx⟩
          simp [mkEps, f, hxr]
  rw [← himg, card_image_of_injective _ hinj, card_univ]
  have hParam : Fintype.card Param =
      Fintype.card K * (Fintype.card K * ((Fintype.card K - 1) * 2 ^ Rest.card)) := by
    simp only [Param, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hnz : Fintype.card { c : K // c ≠ 0 } = Fintype.card K - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hnz]
  rw [hParam, hRest]
  ring

lemma proposedWords_eq_const_sign {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    proposedWords (codeC2 W) (codeC3 W) =
      @Finset.filter (AffinePt W → K)
        (fun w => ∃ (a b c : K) (s0 : Bool), c ≠ 0 ∧
          w = signWord W a b c (fun x => if x ∈ pairedAbscissas W then s0 else true))
        (Classical.decPred _) (signFamily W) := by
  ext w
  unfold proposedWords signFamily
  rw [@Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨hw3, hw2⟩
    rcases (mem_codeC3_iff W w).mp hw3 with ⟨a, b, c, rfl⟩
    have hc : c ≠ 0 := by
      intro hc0
      apply hw2
      rw [mem_codeC2_iff]
      exact ⟨a, b, by ext P; simp [hc0]⟩
    have hsw : (fun P : AffinePt W => a + b * P.1.1 + c * P.1.2) =
        signWord W a b c (fun _ => true) := by
      ext P; simp [signWord]
    refine ⟨⟨a, b, c, fun _ => true, hc, fun _ _ => rfl, hsw⟩,
            a, b, c, true, hc, ?_⟩
    ext P; simp [signWord]
  · rintro ⟨_, a, b, c, s0, hc, rfl⟩
    let c' : K := if s0 then c else -c
    have hc' : c' ≠ 0 := by cases s0 <;> simp [c', hc]
    have hEq : signWord W a b c (fun x => if x ∈ pairedAbscissas W then s0 else true) =
        fun P => a + b * P.1.1 + c' * P.1.2 := by
      ext P
      simp only [signWord, c']
      by_cases hx : P.1.1 ∈ pairedAbscissas W
      · cases s0 <;> simp [hx]
      · have hy0 := y_eq_zero_of_not_mem_pairedAbscissas hodd W hx
        simp [hx, hy0]
    rw [hEq]
    refine ⟨(mem_codeC3_iff W _).mpr ⟨a, b, c', rfl⟩, ?_⟩
    intro h2
    rcases (mem_codeC2_iff W _).mp h2 with ⟨a', b', hab⟩
    have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
    rcases Finset.card_pos.mp (by omega : 0 < (pairedAbscissas W).card) with ⟨x, hx⟩
    rcases (mem_pairedAbscissas_iff hodd W x).mp hx with ⟨P, hPx, hPy⟩
    have h1 := congrFun hab P
    have h2' := congrFun hab (negAffinePt W P)
    simp only [negAffinePt] at h2'
    have hdiff : (2 : K) * c' * P.1.2 = 0 := by linear_combination h1 - h2'
    exact (mul_eq_zero.mp hdiff).elim (fun h => (mul_eq_zero.mp h).elim hodd hc') hPy

lemma card_proposedWords_C2_C3 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    (proposedWords (codeC2 W) (codeC3 W)).card =
      (Fintype.card K - 1) * Fintype.card K ^ 2 := by
  let Param := K × K × { c : K // c ≠ 0 }
  let phi : Param → (AffinePt W → K) := fun ⟨a, b, c⟩ => signWord W a b c.1 (fun _ => true)
  have hinj : Function.Injective phi := by
    rintro ⟨a₁, b₁, ⟨c₁, hc₁⟩⟩ ⟨a₂, b₂, ⟨c₂, hc₂⟩⟩ heq
    have hrel := (signWord_eq_iff hodd W hN hc₁ hc₂ (fun _ _ => rfl) (fun _ _ => rfl)).mp heq
    rcases hrel with ⟨rfl, rfl, ⟨rfl, _⟩ | ⟨_, hflip⟩⟩
    · rfl
    · have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
      rcases Finset.card_pos.mp (by omega : 0 < (pairedAbscissas W).card) with ⟨x, hx⟩
      have := hflip x hx
      simp at this
  have himg : (Finset.univ : Finset Param).image phi = proposedWords (codeC2 W) (codeC3 W) := by
    rw [proposedWords_eq_const_sign hodd W hN]
    ext w
    rw [mem_image, @Finset.mem_filter _ _ (Classical.decPred _)]
    unfold signFamily
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b, ⟨c, hc⟩⟩, rfl⟩
      refine ⟨⟨a, b, c, fun _ => true, hc, fun _ _ => rfl, rfl⟩,
              a, b, c, true, hc, ?_⟩
      ext P; simp [phi, signWord]
    · rintro ⟨_, a, b, c, s0, hc, rfl⟩
      let c' : K := if s0 then c else -c
      have hc' : c' ≠ 0 := by cases s0 <;> simp [c', hc]
      refine ⟨⟨a, b, ⟨c', hc'⟩⟩, ?_⟩
      ext P
      simp only [phi, signWord, c']
      by_cases hx : P.1.1 ∈ pairedAbscissas W
      · cases s0 <;> simp [hx]
      · have hy0 := y_eq_zero_of_not_mem_pairedAbscissas hodd W hx
        simp [hx, hy0]
  rw [← himg, card_image_of_injective _ hinj, card_univ]
  have hParam : Fintype.card Param =
      Fintype.card K * (Fintype.card K * (Fintype.card K - 1)) := by
    simp only [Param, Fintype.card_prod]
    have hnz : Fintype.card { c : K // c ≠ 0 } = Fintype.card K - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hnz]
  rw [hParam]
  ring

/-- **C1 (`k = 2` coordinate-span refutation and sign-family classification, unconditional
for smooth `char ≠ 2` normal-form curves with `n ≥ q + 3`). The spans are identified with
`C_L(D, 2O)` and `C_L(D, 3O)` in `EvaluationCode.lean`.** -/
theorem dim2_deep_holes_and_sign_family
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    2 ≤ (pairedAbscissas W).card ∧
    coveringRadius (codeC2 W) = Fintype.card (AffinePt W) - 3 ∧
    signFamily W ⊆ deepHoles (codeC2 W) ∧
    (signFamily W).card =
      2 ^ ((pairedAbscissas W).card - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 ∧
    proposedWords (codeC2 W) (codeC3 W) =
      @Finset.filter (AffinePt W → K)
        (fun w => ∃ (a b c : K) (s0 : Bool), c ≠ 0 ∧
          w = signWord W a b c (fun x => if x ∈ pairedAbscissas W then s0 else true))
        (Classical.decPred _) (signFamily W) ∧
    (proposedWords (codeC2 W) (codeC3 W)).card =
      (Fintype.card K - 1) * Fintype.card K ^ 2 ∧
    (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 ≤
      (deepHoles (codeC2 W) \ proposedWords (codeC2 W) (codeC3 W)).card ∧
    0 < (deepHoles (codeC2 W) \ proposedWords (codeC2 W) (codeC3 W)).card := by
  have hs : 2 ≤ (pairedAbscissas W).card := two_le_card_pairedAbscissas hodd W hN
  have hρ : coveringRadius (codeC2 W) = Fintype.card (AffinePt W) - 3 :=
    coveringRadius_eq_of_bounds (codeDist_codeC2_le hodd W hN)
      ⟨signWord W 0 0 1 (fun _ => true), signWord_dist_ge W 0 0 1 one_ne_zero _⟩
  have hsub_dh : signFamily W ⊆ deepHoles (codeC2 W) := by
    intro w hw
    unfold signFamily at hw
    rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2 with
      ⟨a, b, c, ε, hc, _, rfl⟩
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_univ _, ?_⟩
    unfold IsDeepHole
    rw [hρ]
    exact le_antisymm (codeDist_codeC2_le hodd W hN _) (signWord_dist_ge W a b c hc ε)
  have hcsf := card_signFamily hodd W hN
  have hprop_eq := proposedWords_eq_const_sign hodd W hN
  have hprop_sub : proposedWords (codeC2 W) (codeC3 W) ⊆ signFamily W := by
    rw [hprop_eq]
    exact @Finset.filter_subset _ _ (Classical.decPred _) _
  have hcprop := card_proposedWords_C2_C3 hodd W hN
  have hsdiff_card : (signFamily W \ proposedWords (codeC2 W) (codeC3 W)).card =
      (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 := by
    rw [Finset.card_sdiff_of_subset hprop_sub, hcsf, hcprop]
    have hpow : 1 ≤ 2 ^ ((pairedAbscissas W).card - 1) := Nat.one_le_two_pow
    have hmul : (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) *
          Fintype.card K ^ 2 +
        (Fintype.card K - 1) * Fintype.card K ^ 2 =
        2 ^ ((pairedAbscissas W).card - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 := by
      have := Nat.sub_add_cancel hpow
      calc (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 +
            (Fintype.card K - 1) * Fintype.card K ^ 2
          = ((2 ^ ((pairedAbscissas W).card - 1) - 1) + 1) *
              ((Fintype.card K - 1) * Fintype.card K ^ 2) := by ring
        _ = 2 ^ ((pairedAbscissas W).card - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 := by
          rw [this]; ring
    omega
  have hmissed_ge :
      (2 ^ ((pairedAbscissas W).card - 1) - 1) * (Fintype.card K - 1) * Fintype.card K ^ 2 ≤
        (deepHoles (codeC2 W) \ proposedWords (codeC2 W) (codeC3 W)).card := by
    rw [← hsdiff_card]
    exact card_le_card (Finset.sdiff_subset_sdiff hsub_dh (Subset.refl _))
  have hpos : 0 < (deepHoles (codeC2 W) \ proposedWords (codeC2 W) (codeC3 W)).card := by
    have hq3 := three_le_card_field hodd
    have h2pow : 2 ≤ 2 ^ ((pairedAbscissas W).card - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((pairedAbscissas W).card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 0 < 2 ^ ((pairedAbscissas W).card - 1) - 1 := by omega
    have h2 : 0 < Fintype.card K - 1 := by omega
    have h3 : 0 < Fintype.card K ^ 2 := by positivity
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos h1 h2) h3) hmissed_ge
  exact ⟨hs, hρ, hsub_dh, hcsf, hprop_eq, hcprop, hmissed_ge, hpos⟩

end DimTwoProof

end EllipticCurveDeepHoles
