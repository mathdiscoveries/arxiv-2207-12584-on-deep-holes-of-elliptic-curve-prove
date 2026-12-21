/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DimTwo
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictness (`Φ(E) > 1`) and Uniform Asymptotic (`Φ(E) = (5/8) q³ + O(q^(5/2))`) (`C6`, `C7`)

Proves `redundancy_four_M4_gt_one` (`C6`: `1 < quarticFormula W`) and
`redundancy_four_M4_uniform_asymptotic` (`C7`: `|quarticFormula W - (5/8) q³| ≤ 16 q^(5/2)`)
for `Φ(E) = quarticFormula W` on every odd-characteristic smooth `char ≠ 2` normal-form
elliptic curve with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`, using the
proved elliptic 2-torsion bound `|E(K)[2]| ≤ 4` and covering all odd prime powers `q`
including the involution lower-bound cases `(7, 12)` and `(9, 15)`. Transferring these
bounds to `M₄ = (avoidingPointsR4 H).card` uses `C5`'s matrix hypotheses (`n ≥ 3`, 3-column
linear independence, and `CoplanarQuadrupleCriterion W H`).
-/

@[expose] public section

namespace EllipticCurveDeepHoles

open Finset

section GroupBounds

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma card_double_eq_le_four (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsCharNeTwoNF] (B : W.toAffine.Point) :
    (@Finset.filter W.toAffine.Point (fun P => P + P = B)
      (Classical.decPred _) (allPoints W)).card ≤ 4 := by
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let S := @Finset.filter W.toAffine.Point (fun P => P + P = B)
    (Classical.decPred _) (allPoints W)
  let T2 := @Finset.filter W.toAffine.Point (fun P => P + P = 0)
    (Classical.decPred _) (allPoints W)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨P₀, hP₀⟩
    have hP₀B : P₀ + P₀ = B := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₀).2
    have hinj : Function.Injective (fun P : W.toAffine.Point => P - P₀) :=
      fun _ _ h => sub_left_inj.mp h
    have hsub : S.image (fun P => P - P₀) ⊆ T2 := by
      intro x hx
      rcases mem_image.mp hx with ⟨P, hP, rfl⟩
      have hPB : P + P = B := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2
      rw [show T2 = @Finset.filter W.toAffine.Point (fun Q => Q + Q = 0)
        (Classical.decPred _) (allPoints W) from rfl]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_allPoints W _, ?_⟩
      calc (P - P₀) + (P - P₀) = (P + P) - (P₀ + P₀) := by abel
        _ = B - B := by rw [hPB, hP₀B]
        _ = 0 := sub_self B
    calc S.card = (S.image (fun P => P - P₀)).card := (card_image_of_injective _ hinj).symm
      _ ≤ T2.card := card_le_card hsub
      _ ≤ 4 := card_twoTorsion_le_four hodd W
  · change S.card ≤ 4
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le 4

lemma two_mul_pairSumCount_eq_card_good (W : WeierstrassCurve K) [W.IsElliptic]
    (A : W.toAffine.Point) :
    2 * pairSumCount W A =
      (@Finset.filter (AffinePt W)
        (fun P => ∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A)
        (Classical.decPred _) Finset.univ).card := by
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let Pairs := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = A)
    (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)
  let Good := @Finset.filter (AffinePt W)
    (fun P => ∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A)
    (Classical.decPred _) Finset.univ
  have hpartner : ∀ P ∈ Good, ∃! Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A := by
    intro P hP
    rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2 with ⟨Q, hQP, hPQ⟩
    refine ⟨Q, ⟨hQP, hPQ⟩, ?_⟩
    rintro Q' ⟨_, hPQ'⟩
    apply toPoint_injective W
    have : toPoint W P + toPoint W Q' = toPoint W P + toPoint W Q := hPQ'.trans hPQ.symm
    exact add_left_cancel this
  let toPair : AffinePt W → Finset (AffinePt W) := fun P =>
    if hP : P ∈ Good then {P, Classical.choose (hpartner P hP)} else ∅
  have hmaps : ∀ P ∈ Good, toPair P ∈ Pairs := by
    intro P hP
    have hch := (Classical.choose_spec (hpartner P hP)).1
    simp only [toPair, dite_eq_left hP]
    rw [show Pairs = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hch.1.symm⟩, ?_⟩
    rw [Finset.sum_pair hch.1.symm]
    exact hch.2
  have hfib : Good.card = ∑ s ∈ Pairs, (Good.filter (fun P => toPair P = s)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have htwo : ∀ s ∈ Pairs, (Good.filter (fun P => toPair P = s)).card = 2 := by
    intro s hs
    have hs' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
    have hcard2 : s.card = 2 := (mem_powersetCard.mp hs'.1).2
    rcases Finset.card_eq_two.mp hcard2 with ⟨P, Q, hPQ, rfl⟩
    have hsumA : toPoint W P + toPoint W Q = A := by
      simpa [Finset.sum_pair hPQ] using hs'.2
    have hPgood : P ∈ Good := by
      rw [show Good = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨mem_univ _, Q, hPQ.symm, hsumA⟩
    have hQgood : Q ∈ Good := by
      rw [show Good = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨mem_univ _, P, hPQ, by rw [add_comm]; exact hsumA⟩
    have hPpair : toPair P = {P, Q} := by
      simp only [toPair, dite_eq_left hPgood]
      have hQeq : Classical.choose (hpartner P hPgood) = Q :=
        (Classical.choose_spec (hpartner P hPgood)).2 Q ⟨hPQ.symm, hsumA⟩ |>.symm
      rw [hQeq]
    have hQpair : toPair Q = {P, Q} := by
      simp only [toPair, dite_eq_left hQgood]
      have hPeq : Classical.choose (hpartner Q hQgood) = P :=
        (Classical.choose_spec (hpartner Q hQgood)).2 P ⟨hPQ, by rw [add_comm]; exact hsumA⟩ |>.symm
      rw [hPeq, Finset.pair_comm]
    have hfeq : Good.filter (fun R => toPair R = {P, Q}) = {P, Q} := by
      ext R
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hRgood, hRpair⟩
        have hRin : R ∈ toPair R := by simp [toPair, dite_eq_left hRgood]
        rw [hRpair] at hRin
        simpa using hRin
      · rintro (rfl | rfl)
        · exact ⟨hPgood, hPpair⟩
        · exact ⟨hQgood, hQpair⟩
    rw [hfeq, card_pair hPQ]
  rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

lemma two_mul_pairSumCount_le_n (W : WeierstrassCurve K) [W.IsElliptic]
    (A : W.toAffine.Point) :
    2 * pairSumCount W A ≤ Fintype.card (AffinePt W) := by
  rw [two_mul_pairSumCount_eq_card_good W A]
  exact card_le_univ _

lemma n_sub_five_le_two_mul_pairSumCount (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsCharNeTwoNF] (A : W.toAffine.Point) :
    Fintype.card (AffinePt W) ≤ 2 * pairSumCount W A + 5 := by
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  rw [two_mul_pairSumCount_eq_card_good W A]
  let Good := @Finset.filter (AffinePt W)
    (fun P => ∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A)
    (Classical.decPred _) Finset.univ
  let Bad := (Finset.univ : Finset (AffinePt W)) \ Good
  have hpart : Good.card + Bad.card = Fintype.card (AffinePt W) := by
    have hsub : Good ⊆ Finset.univ := subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_univ] at this
    change Bad.card + Good.card = Fintype.card (AffinePt W) at this
    omega
  let BadA := (Finset.univ : Finset (AffinePt W)).filter (fun P => toPoint W P = A)
  let Bad2 := (Finset.univ : Finset (AffinePt W)).filter (fun P => toPoint W P + toPoint W P = A)
  have hBad_sub : Bad ⊆ BadA ∪ Bad2 := by
    intro P hP
    have hnot : P ∉ Good := (mem_sdiff.mp hP).2
    rw [mem_union]
    by_cases hA : toPoint W P = A
    · left; exact mem_filter.mpr ⟨mem_univ _, hA⟩
    · right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra h2
      apply hnot
      rw [show Good = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_univ _, ?_⟩
      have hne0 : A - toPoint W P ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
      have hmem := mem_allPoints W (A - toPoint W P)
      unfold allPoints at hmem
      rcases mem_insert.mp hmem with h0 | him
      · exact (hne0 h0).elim
      · rcases mem_image.mp him with ⟨Q, _, hQ⟩
        refine ⟨Q, ?_, ?_⟩
        · intro hQP
          subst hQP
          apply h2
          calc toPoint W Q + toPoint W Q = (A - toPoint W Q) + toPoint W Q := by rw [← hQ]
            _ = A := sub_add_cancel A _
        · calc toPoint W P + toPoint W Q = toPoint W P + (A - toPoint W P) := by rw [hQ]
            _ = A := add_sub_cancel _ A
  have hBadA : BadA.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro P hP Q hQ
    exact toPoint_injective W ((mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm)
  have hBad2 : Bad2.card ≤ 4 := by
    let D2 := @Finset.filter W.toAffine.Point (fun x => x + x = A)
      (Classical.decPred _) (allPoints W)
    have hsub2 : Bad2.image (toPoint W) ⊆ D2 := by
      intro x hx
      rcases mem_image.mp hx with ⟨P, hP, rfl⟩
      rw [show D2 = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨mem_allPoints W _, (mem_filter.mp hP).2⟩
    calc Bad2.card = (Bad2.image (toPoint W)).card :=
          (card_image_of_injective _ (toPoint_injective W)).symm
      _ ≤ D2.card := card_le_card hsub2
      _ ≤ 4 := card_double_eq_le_four hodd W A
  have hBad_le : Bad.card ≤ 5 := by
    calc Bad.card ≤ (BadA ∪ Bad2).card := card_le_card hBad_sub
      _ ≤ BadA.card + Bad2.card := card_union_le _ _
      _ ≤ 1 + 4 := Nat.add_le_add hBadA hBad2
      _ = 5 := by norm_num
  change Fintype.card (AffinePt W) ≤ Good.card + 5
  omega

lemma commonEndpointCount_le_mul (W : WeierstrassCurve K) [W.IsElliptic]
    {A B : W.toAffine.Point} (hAB : A ≠ B) :
    commonEndpointCount W A B ≤ pairSumCount W A * pairSumCount W B := by
  let _ : DecidableEq W.toAffine.Point := Classical.decEq _
  let Common := @Finset.filter (AffinePt W)
    (fun P =>
      (∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A) ∧
      (∃ R : AffinePt W, R ≠ P ∧ toPoint W P + toPoint W R = B))
    (Classical.decPred _) Finset.univ
  let PA := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = A)
    (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)
  let PB := @Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = B)
    (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)
  let f : AffinePt W → Finset (AffinePt W) × Finset (AffinePt W) := fun P =>
    if hP : P ∈ Common then
      let hA := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.1
      let hB := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.2
      ({P, Classical.choose hA}, {P, Classical.choose hB})
    else (∅, ∅)
  have hmaps : Common.image f ⊆ PA ×ˢ PB := by
    intro x hx
    rcases mem_image.mp hx with ⟨P, hP, rfl⟩
    simp only [f, dite_eq_left hP, mem_product]
    have hA := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.1
    have hB := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2.2
    constructor
    · rw [show PA = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hA.1.symm⟩, ?_⟩
      rw [Finset.sum_pair hA.1.symm]; exact hA.2
    · rw [show PB = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hB.1.symm⟩, ?_⟩
      rw [Finset.sum_pair hB.1.symm]; exact hB.2
  have hinj : Set.InjOn f ↑Common := by
    intro P₁ hP₁ P₂ hP₂ heq
    rw [mem_coe] at hP₁ hP₂
    by_contra hne
    simp only [f, dite_eq_left hP₁, dite_eq_left hP₂, Prod.mk.injEq] at heq
    have hA₁ := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1
    have hB₁ := Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2
    have hP₂inA : P₂ ∈ ({P₁, Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1} :
        Finset (AffinePt W)) := by rw [heq.1]; simp
    have hP₂inB : P₂ ∈ ({P₁, Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2} :
        Finset (AffinePt W)) := by rw [heq.2]; simp
    simp only [mem_insert, mem_singleton] at hP₂inA hP₂inB
    have hqA : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.1 = P₂ :=
      (hP₂inA.resolve_left (Ne.symm hne)).symm
    have hqB : Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP₁).2.2 = P₂ :=
      (hP₂inB.resolve_left (Ne.symm hne)).symm
    have h1 : toPoint W P₁ + toPoint W P₂ = A := by rw [← hqA]; exact hA₁.2
    have h2 : toPoint W P₁ + toPoint W P₂ = B := by rw [← hqB]; exact hB₁.2
    exact hAB (h1.symm.trans h2)
  calc commonEndpointCount W A B = Common.card := rfl
    _ = (Common.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (PA ×ˢ PB).card := card_le_card hmaps
    _ = PA.card * PB.card := card_product PA PB
    _ = pairSumCount W A * pairSumCount W B := rfl

lemma commonEndpointCount_le_n (W : WeierstrassCurve K) [W.IsElliptic]
    (A B : W.toAffine.Point) :
    commonEndpointCount W A B ≤ Fintype.card (AffinePt W) :=
  card_le_univ _

lemma quarticTwiceCorrection_nonneg (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ quarticTwiceCorrection W := by
  unfold quarticTwiceCorrection
  refine Finset.sum_nonneg ?_
  intro A hA
  have h2A : A + A ≠ totalSum W := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA).2
  have hne : A ≠ totalSum W - A := by
    intro h
    apply h2A
    calc A + A = A + (totalSum W - A) := by nth_rw 2 [h]
      _ = totalSum W := add_sub_cancel _ _
  have hle := commonEndpointCount_le_mul W hne
  exact sub_nonneg.mpr (by exact_mod_cast hle)

lemma quarticBundleCorrection_nonneg (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ quarticBundleCorrection W := by
  unfold quarticBundleCorrection
  exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)

lemma card_nonInv_bounds (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsCharNeTwoNF] :
    let NonInv := @Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
      (Classical.decPred _) (allPoints W)
    let Inv := @Finset.filter W.toAffine.Point (fun A => A + A = totalSum W)
      (Classical.decPred _) (allPoints W)
    Inv.card ≤ 4 ∧
    NonInv.card + Inv.card = Fintype.card (AffinePt W) + 1 := by
  intro NonInv Inv
  refine ⟨card_double_eq_le_four hodd W (totalSum W), ?_⟩
  have h := @Finset.card_filter_add_card_filter_not W.toAffine.Point
    (allPoints W) (fun A => A + A = totalSum W)
    (Classical.decPred _) (Classical.decPred _)
  change NonInv.card + Inv.card = Fintype.card (AffinePt W) + 1
  rw [add_comm, ← card_allPoints W]
  exact h

end GroupBounds

section StrictnessAndAsymptotic

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma choose_two_eq_int (n : ℕ) :
    2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases hev with ⟨m, hm⟩
    omega
  cases n with
  | zero => simp
  | succ k =>
    have h' : (2 : ℤ) * ((Nat.choose (k + 1) 2 : ℕ) : ℤ) =
        (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

private lemma quarticBase_gt_one_of_ge_25 {q n : ℕ} (hq : 25 ≤ q)
    (hhasse : ((n : ℤ) - (q : ℤ)) ^ 2 ≤ 4 * (q : ℤ)) :
    1 < quarticBase q n := by
  unfold quarticBase
  have hc := choose_two_eq_int n
  have h5n : 5 * (n : ℤ) ≤ 7 * (q : ℤ) := by
    nlinarith
  have hqZ : (25 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  nlinarith

private lemma two_mul_quarticBase (q n : ℕ) :
    2 * quarticBase q n =
      2 * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) - 2 * (n : ℤ) -
        ((q : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) := by
  unfold quarticBase
  have hc := choose_two_eq_int n
  linarith [show ((q : ℤ) - 1) * (2 * ((n.choose 2 : ℕ) : ℤ)) =
      ((q : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 1)) by rw [hc]]

private lemma quarticBase_gt_one_of_bound {q n U : ℕ} (hq : 3 ≤ q) (hnU : n ≤ U)
    (hBU : 1 < quarticBase q U) : 1 < quarticBase q n := by
  have h1 := two_mul_quarticBase q n
  have h2 := two_mul_quarticBase q U
  have hdiff : 2 * quarticBase q n - 2 * quarticBase q U =
      ((U : ℤ) - (n : ℤ)) * (((q : ℤ) - 1) * ((U : ℤ) + (n : ℤ) - 1) + 2) := by
    linarith [show ((q : ℤ) - 1) * (U : ℤ) * ((U : ℤ) - 1) -
        ((q : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) + 2 * (U : ℤ) - 2 * (n : ℤ) =
        ((U : ℤ) - (n : ℤ)) * (((q : ℤ) - 1) * ((U : ℤ) + (n : ℤ) - 1) + 2) by ring]
  have hqZ : (3 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq
  have hnZ : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hUn : (0 : ℤ) ≤ (U : ℤ) - (n : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr hnU)
  by_cases hU0 : U = 0
  · subst hU0; have : n = 0 := by omega
    subst this; exact hBU
  · have hU1 : (1 : ℤ) ≤ (U : ℤ) := Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr hU0)
    have hpos : 0 ≤ ((q : ℤ) - 1) * ((U : ℤ) + (n : ℤ) - 1) + 2 := by nlinarith
    have hge : 0 ≤ 2 * quarticBase q n - 2 * quarticBase q U := by
      rw [hdiff]; exact mul_nonneg hUn hpos
    linarith

private lemma quarticBase_gt_one_of_11_to_24 {q n : ℕ} (hq1 : 11 ≤ q) (hq2 : q ≤ 24)
    (hhasse : ((n : ℤ) - (q : ℤ)) ^ 2 ≤ 4 * (q : ℤ)) :
    1 < quarticBase q n := by
  have hbound : ∀ (q0 U0 : ℕ), 3 ≤ q0 → q0 ≤ U0 → ((n : ℤ) - (q0 : ℤ)) ^ 2 ≤ 4 * (q0 : ℤ) →
      (4 * (q0 : ℤ) < ((U0 : ℤ) + 1 - (q0 : ℤ)) ^ 2) → 1 < quarticBase q0 U0 →
      1 < quarticBase q0 n := by
    intro q0 U0 hq3 hqU hh hsq hBU
    have hnU : n ≤ U0 := by
      by_contra hlt
      have hge : (U0 : ℤ) + 1 ≤ (n : ℤ) := by omega
      have hqU' : (q0 : ℤ) ≤ (U0 : ℤ) := by exact_mod_cast hqU
      nlinarith only [hge, hqU', hh, hsq]
    exact quarticBase_gt_one_of_bound hq3 hnU hBU
  interval_cases q
  · exact hbound 11 17 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 12 18 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 13 20 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 14 21 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 15 22 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 16 24 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 17 25 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 18 26 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 19 27 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 20 28 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 21 30 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 22 31 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 23 32 (by decide) (by decide) hhasse (by norm_num) (by decide)
  · exact hbound 24 33 (by decide) (by decide) hhasse (by norm_num) (by decide)

/-- **C6 (Strictness `Φ(E) > 1` for `Φ(E) = quarticFormula W` on odd-characteristic smooth
`char ≠ 2` normal-form curves with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`;
transfers to `M₄` under `C5`'s hypotheses `n ≥ 3`, 3-column independence, and
`CoplanarQuadrupleCriterion W H`).** -/
theorem redundancy_four_M4_gt_one
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    1 < quarticFormula W := by
  unfold quarticFormula
  have _ := hN
  have htw_nn : 0 ≤ quarticTwiceCorrection W := quarticTwiceCorrection_nonneg W
  have hdiv_nn : 0 ≤ quarticTwiceCorrection W / 2 := Int.ediv_nonneg htw_nn (by norm_num)
  have hbd_nn : 0 ≤ quarticBundleCorrection W := quarticBundleCorrection_nonneg W
  set q := Fintype.card K
  set n := Fintype.card (AffinePt W)
  have hq3 : 3 ≤ q := three_le_card_field hodd
  have hqodd : Odd q := odd_card_field hodd
  have hhasse' : ((n : ℤ) - (q : ℤ)) ^ 2 ≤ 4 * (q : ℤ) := hhasse
  by_cases h25 : 25 ≤ q
  · have hB := quarticBase_gt_one_of_ge_25 h25 hhasse'
    linarith
  · by_cases h11 : 11 ≤ q
    · have hB := quarticBase_gt_one_of_11_to_24 h11 (by omega) hhasse'
      linarith
    · have hqsmall : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 := by
        rcases hqodd with ⟨m, hm⟩
        omega
      have hc := choose_two_eq_int n
      rcases hqsmall with hq | hq | hq | hq
      · have hn6 : n ≤ 6 := by
          have hh : ((n : ℤ) - 3) ^ 2 ≤ 12 := by simpa [hq] using hhasse'
          have : (n : ℤ) ≤ 6 := by nlinarith only [hh]
          omega
        have hB : 1 < quarticBase q n := by
          rw [hq]; exact quarticBase_gt_one_of_bound (by decide) hn6 (by decide)
        linarith
      · have hn9 : n ≤ 9 := by
          have hh : ((n : ℤ) - 5) ^ 2 ≤ 20 := by simpa [hq] using hhasse'
          have : (n : ℤ) ≤ 9 := by nlinarith only [hh]
          omega
        have hB : 1 < quarticBase q n := by
          rw [hq]; exact quarticBase_gt_one_of_bound (by decide) hn9 (by decide)
        linarith
      · by_cases hn12 : n = 12
        · have hB : quarticBase q n = -8 := by
            rw [hq, hn12]; decide
          have hni := card_nonInv_bounds hodd W
          have hcard9 : (9 : ℤ) ≤ ((@Finset.filter W.toAffine.Point
              (fun A => A + A ≠ totalSum W) (Classical.decPred _) (allPoints W)).card : ℤ) := by
            have : 9 ≤ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
              (Classical.decPred _) (allPoints W)).card := by omega
            exact_mod_cast this
          have hterm : ∀ A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
              (Classical.decPred _) (allPoints W)),
              (4 : ℤ) ≤ (pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) -
                (commonEndpointCount W A (totalSum W - A) : ℤ) := by
            intro A _
            have h1 := n_sub_five_le_two_mul_pairSumCount hodd W A
            have h2 := n_sub_five_le_two_mul_pairSumCount hodd W (totalSum W - A)
            have hj := commonEndpointCount_le_n W A (totalSum W - A)
            have h1' : (4 : ℤ) ≤ (pairSumCount W A : ℤ) := by exact_mod_cast (show 4 ≤ pairSumCount W A by omega)
            have h2' : (4 : ℤ) ≤ (pairSumCount W (totalSum W - A) : ℤ) := by
              exact_mod_cast (show 4 ≤ pairSumCount W (totalSum W - A) by omega)
            have hj' : (commonEndpointCount W A (totalSum W - A) : ℤ) ≤ 12 := by
              exact_mod_cast (show commonEndpointCount W A (totalSum W - A) ≤ 12 by omega)
            nlinarith
          have hsum36 : (36 : ℤ) ≤ quarticTwiceCorrection W := by
            unfold quarticTwiceCorrection
            calc (36 : ℤ) = 9 * 4 := by norm_num
              _ ≤ ((@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
                  (Classical.decPred _) (allPoints W)).card : ℤ) * 4 := by linarith
              _ = ∑ _A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
                  (Classical.decPred _) (allPoints W)), (4 : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum hterm
          have hdiv18 : (18 : ℤ) ≤ quarticTwiceCorrection W / 2 := by omega
          linarith
        · have hn11 : n ≤ 11 := by
            have hh : ((n : ℤ) - 7) ^ 2 ≤ 28 := by simpa [hq] using hhasse'
            have : (n : ℤ) ≤ 12 := by nlinarith only [hh]
            omega
          have hB : 1 < quarticBase q n := by
            rw [hq]; exact quarticBase_gt_one_of_bound (by decide) hn11 (by decide)
          linarith
      · by_cases hn15 : n = 15
        · have hB : quarticBase q n = -35 := by
            rw [hq, hn15]; decide
          have hni := card_nonInv_bounds hodd W
          have hcard12 : (12 : ℤ) ≤ ((@Finset.filter W.toAffine.Point
              (fun A => A + A ≠ totalSum W) (Classical.decPred _) (allPoints W)).card : ℤ) := by
            have : 12 ≤ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
              (Classical.decPred _) (allPoints W)).card := by omega
            exact_mod_cast this
          have hterm : ∀ A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
              (Classical.decPred _) (allPoints W)),
              (10 : ℤ) ≤ (pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) -
                (commonEndpointCount W A (totalSum W - A) : ℤ) := by
            intro A _
            have h1 := n_sub_five_le_two_mul_pairSumCount hodd W A
            have h2 := n_sub_five_le_two_mul_pairSumCount hodd W (totalSum W - A)
            have hj := commonEndpointCount_le_n W A (totalSum W - A)
            have h1' : (5 : ℤ) ≤ (pairSumCount W A : ℤ) := by exact_mod_cast (show 5 ≤ pairSumCount W A by omega)
            have h2' : (5 : ℤ) ≤ (pairSumCount W (totalSum W - A) : ℤ) := by
              exact_mod_cast (show 5 ≤ pairSumCount W (totalSum W - A) by omega)
            have hj' : (commonEndpointCount W A (totalSum W - A) : ℤ) ≤ 15 := by
              exact_mod_cast (show commonEndpointCount W A (totalSum W - A) ≤ 15 by omega)
            nlinarith
          have hsum120 : (120 : ℤ) ≤ quarticTwiceCorrection W := by
            unfold quarticTwiceCorrection
            calc (120 : ℤ) = 12 * 10 := by norm_num
              _ ≤ ((@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
                  (Classical.decPred _) (allPoints W)).card : ℤ) * 10 := by linarith
              _ = ∑ _A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
                  (Classical.decPred _) (allPoints W)), (10 : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum hterm
          have hdiv60 : (60 : ℤ) ≤ quarticTwiceCorrection W / 2 := by omega
          linarith
        · have hn14 : n ≤ 14 := by
            have hh : ((n : ℤ) - 9) ^ 2 ≤ 36 := by simpa [hq] using hhasse'
            have : (n : ℤ) ≤ 15 := by nlinarith only [hh]
            omega
          have hB : 1 < quarticBase q n := by
            rw [hq]; exact quarticBase_gt_one_of_bound (by decide) hn14 (by decide)
          linarith

private lemma asymp_bounds_real {Q R t b tw bd : ℝ}
    (hq3 : 3 ≤ Q) (hRsq : R ^ 2 = Q) (hR1 : 1 ≤ R)
    (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * R)
    (hb : b = Q ^ 3 + Q ^ 2 + Q + 1 - (Q + t) - (Q - 1) * (Q + t) * (Q + t - 1) / 2)
    (htw_lo : (Q + t - 3) * ((Q + t - 5) ^ 2 / 4 - (Q + t)) / 2 - 1 / 2 ≤ tw)
    (htw_hi : tw ≤ (Q + t + 1) * ((Q + t) ^ 2 / 4) / 2)
    (hbd_lo : 0 ≤ bd) (hbd_hi : bd ≤ 2 * (Q + t)) :
    |b + tw + bd - (5 / 8 : ℝ) * Q ^ 3| ≤ 16 * (Q ^ 2 * R) := by
  have hQ0 : 0 ≤ Q := by linarith only [hq3]
  have hR0 : 0 ≤ R := by linarith only [hR1]
  have ht0 : 0 ≤ t := by linarith only [ht_lo]
  have hR_le_Q : R ≤ Q := by nlinarith only [hRsq, hR1]
  have hQ2_pos : 0 ≤ Q ^ 2 := by positivity
  have hQ2R0 : 0 ≤ Q ^ 2 * R := by positivity
  have h3Q_le_Q2 : 3 * Q ≤ Q ^ 2 := by nlinarith only [hq3, hQ0]
  have hQ_le_Q2R : 3 * Q ≤ Q ^ 2 * R := by nlinarith only [h3Q_le_Q2, hR1, hQ2_pos]
  have hQR_le_Q2R : 3 * (Q * R) ≤ Q ^ 2 * R := by nlinarith only [h3Q_le_Q2, hR0]
  have hQ2_le_Q2R : Q ^ 2 ≤ Q ^ 2 * R := by nlinarith only [hQ2_pos, hR1]
  have ht2_le : t ^ 2 ≤ 4 * Q := by nlinarith only [ht0, ht_hi, hRsq]
  have ht3_le : t ^ 3 ≤ 8 * (Q * R) := by
    have : t ^ 2 * t ≤ (4 * Q) * (2 * R) :=
      mul_le_mul ht2_le ht_hi ht0 (by linarith only [hQ0])
    linarith only [this]
  have htQ2_le : t * Q ^ 2 ≤ 2 * (Q ^ 2 * R) := by nlinarith only [ht_hi, hQ2_pos]
  have htQ_le : t * Q ≤ 2 * (Q * R) := by nlinarith only [ht_hi, hQ0]
  have ht2Q_le : t ^ 2 * Q ≤ 4 * Q ^ 2 := by nlinarith only [ht2_le, hQ0]
  have h1 : b - (1 / 2 : ℝ) * Q ^ 3 =
      (2 - t) * Q ^ 2 - (t ^ 2 - 3 * t + 1) / 2 * Q + (t ^ 2 - 3 * t + 2) / 2 := by
    rw [hb]; ring
  rw [abs_le]
  constructor
  · have h2 : (Q + t - 3) * ((Q + t - 5) ^ 2 / 4 - (Q + t)) / 2 - 1 / 2 - (1 / 8 : ℝ) * Q ^ 3 =
        (3 * t - 17) / 8 * Q ^ 2 + (3 * t ^ 2 - 34 * t + 67) / 8 * Q +
          (t ^ 3 - 17 * t ^ 2 + 67 * t - 79) / 8 := by ring
    have hb_ge : -2 * (Q ^ 2 * R) ≤ b - (1 / 2 : ℝ) * Q ^ 3 := by
      have hp1 : 0 ≤ (t ^ 2 - 3 * t + 2) / 2 := by nlinarith only [ht_lo]
      have hp2 : (t ^ 2 - 3 * t + 1) / 2 * Q ≤ 2 * Q ^ 2 := by nlinarith only [ht_lo, ht2Q_le, hQ0]
      linarith only [h1, hp1, hp2, htQ2_le]
    have htw_ge : -8 * (Q ^ 2 * R) ≤ tw - (1 / 8 : ℝ) * Q ^ 3 := by
      have ha1 : -Q ^ 2 ≤ (3 * t - 17) / 8 * Q ^ 2 := by nlinarith only [ht_lo, hQ2_pos]
      have ha2 : -(17 / 2 : ℝ) * (Q * R) ≤ (3 * t ^ 2 - 34 * t + 67) / 8 * Q := by
        nlinarith only [ht0, htQ_le, hQ0]
      have ha3 : -(17 / 2 : ℝ) * Q ≤ (t ^ 3 - 17 * t ^ 2 + 67 * t - 79) / 8 := by
        have ht30 : 0 ≤ t ^ 3 := by positivity
        nlinarith only [ht_lo, ht2_le, ht30]
      linarith only [htw_lo, h2, ha1, ha2, ha3, hQ2_le_Q2R, hQR_le_Q2R, hQ_le_Q2R, hQ2R0]
    linarith only [hb_ge, htw_ge, hbd_lo, hQ2R0]
  · have h2 : (Q + t + 1) * ((Q + t) ^ 2 / 4) / 2 - (1 / 8 : ℝ) * Q ^ 3 =
        (3 * t + 1) / 8 * Q ^ 2 + (3 * t ^ 2 + 2 * t) / 8 * Q + (t ^ 3 + t ^ 2) / 8 := by ring
    have hb_le : b - (1 / 2 : ℝ) * Q ^ 3 ≤ 2 * (Q ^ 2 * R) := by
      have hn1 : (2 - t) * Q ^ 2 ≤ 0 := by nlinarith only [ht_lo, hQ2_pos]
      have hn2a : 0 ≤ t ^ 2 - 3 * t + 1 := by nlinarith only [ht_lo]
      have hn2 : 0 ≤ (t ^ 2 - 3 * t + 1) / 2 * Q := mul_nonneg (by linarith only [hn2a]) hQ0
      have hn3 : (t ^ 2 - 3 * t + 2) / 2 ≤ 2 * Q := by nlinarith only [ht_lo, ht2_le]
      linarith only [h1, hn1, hn2, hn3, hQ_le_Q2R, hQ2R0]
    have htw_le : tw - (1 / 8 : ℝ) * Q ^ 3 ≤ 6 * (Q ^ 2 * R) := by
      have ha1 : (3 * t + 1) / 8 * Q ^ 2 ≤ Q ^ 2 * R := by nlinarith only [htQ2_le, hQ2_le_Q2R]
      have ha2 : (3 * t ^ 2 + 2 * t) / 8 * Q ≤ 2 * (Q ^ 2 * R) := by
        nlinarith only [ht2Q_le, htQ_le, hQ2_le_Q2R, hQR_le_Q2R]
      have ha3 : (t ^ 3 + t ^ 2) / 8 ≤ 2 * (Q ^ 2 * R) := by
        nlinarith only [ht3_le, ht2_le, hQR_le_Q2R, hQ_le_Q2R]
      linarith only [htw_hi, h2, ha1, ha2, ha3, hQ2R0]
    have hbd_le : bd ≤ 4 * (Q ^ 2 * R) := by
      linarith only [hbd_hi, ht_hi, hR_le_Q, hQ_le_Q2R, hQ2R0]
    linarith only [hb_le, htw_le, hbd_le, hQ2R0]

/-- **C7 (Uniform leading term `Φ(E) = (5/8) q³ + O(q^(5/2))` for `Φ(E) = quarticFormula W`
on odd-characteristic smooth `char ≠ 2` normal-form curves with `n ≥ q + 3` (`N ≥ q + 4`)
satisfying atomic `HasseBound W`; transfers to `M₄` under `C5`'s hypotheses `n ≥ 3`, 3-column
independence, and `CoplanarQuadrupleCriterion W H`).** -/
theorem redundancy_four_M4_uniform_asymptotic
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    |(quarticFormula W : ℝ) - (5 / 8 : ℝ) * (Fintype.card K : ℝ) ^ 3| ≤
      16 * (Fintype.card K : ℝ) ^ ((5 : ℝ) / 2) := by
  let q := Fintype.card K
  let n := Fintype.card (AffinePt W)
  let Q : ℝ := (q : ℝ)
  let N : ℝ := (n : ℝ)
  let R : ℝ := Real.sqrt Q
  have hq3 : (3 : ℝ) ≤ Q := by
    have := Nat.cast_le (α := ℝ).mpr (three_le_card_field hodd)
    simpa [Q, q] using this
  have hQ0 : 0 ≤ Q := by linarith
  have hRsq : R ^ 2 = Q := Real.sq_sqrt hQ0
  have hR1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpow52 : Q ^ ((5 : ℝ) / 2) = Q ^ 2 * R := by
    have hsplit : (5 : ℝ) / 2 = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by linarith : (0 : ℝ) < Q), Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hNlo : Q + 3 ≤ N := by
    have := Nat.cast_le (α := ℝ).mpr hN
    simpa [Q, N, q, n] using this
  have hHasseR : (N - Q) ^ 2 ≤ 4 * Q := by
    have := Int.cast_le (R := ℝ).mpr hhasse
    simpa [Q, N, q, n] using this
  have hNhi : N ≤ Q + 2 * R := by nlinarith only [hHasseR, hRsq, hR1]
  have hbase : (quarticBase q n : ℝ) =
      Q ^ 3 + Q ^ 2 + Q + 1 - N - (Q - 1) * N * (N - 1) / 2 := by
    have hc : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = N * (N - 1) := by
      have := congrArg (Int.cast (R := ℝ)) (choose_two_eq_int n)
      simpa [N] using this
    have hc' : ((n.choose 2 : ℕ) : ℝ) = N * (N - 1) / 2 := by linarith only [hc]
    unfold quarticBase
    push_cast
    change Q ^ 3 + Q ^ 2 + Q + 1 - N - (Q - 1) * ((n.choose 2 : ℕ) : ℝ) = _
    rw [hc']
    ring
  have hni := card_nonInv_bounds hodd W
  let NonInv := @Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
    (Classical.decPred _) (allPoints W)
  let Inv := @Finset.filter W.toAffine.Point (fun A => A + A = totalSum W)
    (Classical.decPred _) (allPoints W)
  have hNonInv_hi : (NonInv.card : ℝ) ≤ N + 1 := by
    have h1 : NonInv.card ≤ n + 1 := by
      have h2 := hni.2
      change NonInv.card + Inv.card = n + 1 at h2
      omega
    have := Nat.cast_le (α := ℝ).mpr h1
    simpa [N] using this
  have hNonInv_lo : N - 3 ≤ (NonInv.card : ℝ) := by
    have h1 : n ≤ NonInv.card + 3 := by
      have h2 := hni.1
      have h3 := hni.2
      change Inv.card ≤ 4 at h2
      change NonInv.card + Inv.card = n + 1 at h3
      omega
    have hR := Nat.cast_le (α := ℝ).mpr h1
    push_cast at hR
    change N ≤ (NonInv.card : ℝ) + 3 at hR
    linarith
  have htw_hi : (quarticTwiceCorrection W : ℝ) ≤ (N + 1) * (N ^ 2 / 4) := by
    have hterm : ∀ A ∈ NonInv,
        ((pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) -
          (commonEndpointCount W A (totalSum W - A) : ℤ) : ℝ) ≤ N ^ 2 / 4 := by
      intro A _
      have h1 : (2 : ℝ) * (pairSumCount W A : ℝ) ≤ N := by
        have := Nat.cast_le (α := ℝ).mpr (two_mul_pairSumCount_le_n W A)
        simpa [N, n] using this
      have h2 : (2 : ℝ) * (pairSumCount W (totalSum W - A) : ℝ) ≤ N := by
        have := Nat.cast_le (α := ℝ).mpr (two_mul_pairSumCount_le_n W (totalSum W - A))
        simpa [N, n] using this
      have hj0 : (0 : ℝ) ≤ (commonEndpointCount W A (totalSum W - A) : ℝ) := Nat.cast_nonneg _
      have hp1 : (0 : ℝ) ≤ (pairSumCount W A : ℝ) := Nat.cast_nonneg _
      have hp2 : (0 : ℝ) ≤ (pairSumCount W (totalSum W - A) : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith only [h1, h2, hj0, hp1, hp2]
    have hsum : (quarticTwiceCorrection W : ℝ) ≤ ∑ _A ∈ NonInv, (N ^ 2 / 4) := by
      unfold quarticTwiceCorrection
      push_cast
      exact Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hnn : (0 : ℝ) ≤ N ^ 2 / 4 := by positivity
    nlinarith only [hsum, hNonInv_hi, hnn]
  have htw_lo : (N - 3) * ((N - 5) ^ 2 / 4 - N) ≤ (quarticTwiceCorrection W : ℝ) := by
    have hterm : ∀ A ∈ NonInv,
        (N - 5) ^ 2 / 4 - N ≤
        ((pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) -
          (commonEndpointCount W A (totalSum W - A) : ℤ) : ℝ) := by
      intro A _
      have h1 : N - 5 ≤ (2 : ℝ) * (pairSumCount W A : ℝ) := by
        have hR := Nat.cast_le (α := ℝ).mpr (n_sub_five_le_two_mul_pairSumCount hodd W A)
        push_cast at hR
        change N ≤ 2 * (pairSumCount W A : ℝ) + 5 at hR
        linarith only [hR]
      have h2 : N - 5 ≤ (2 : ℝ) * (pairSumCount W (totalSum W - A) : ℝ) := by
        have hR := Nat.cast_le (α := ℝ).mpr (n_sub_five_le_two_mul_pairSumCount hodd W (totalSum W - A))
        push_cast at hR
        change N ≤ 2 * (pairSumCount W (totalSum W - A) : ℝ) + 5 at hR
        linarith only [hR]
      have hj : (commonEndpointCount W A (totalSum W - A) : ℝ) ≤ N := by
        have := Nat.cast_le (α := ℝ).mpr (commonEndpointCount_le_n W A (totalSum W - A))
        simpa [N, n] using this
      have hN5 : 0 ≤ N - 5 := by linarith only [hq3, hNlo]
      push_cast
      nlinarith only [h1, h2, hj, hN5]
    have hsum : ∑ _A ∈ NonInv, ((N - 5) ^ 2 / 4 - N) ≤ (quarticTwiceCorrection W : ℝ) := by
      unfold quarticTwiceCorrection
      push_cast
      exact Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    by_cases hpos : 0 ≤ (N - 5) ^ 2 / 4 - N
    · nlinarith only [hsum, hNonInv_lo, hpos]
    · have htw0 : (0 : ℝ) ≤ (quarticTwiceCorrection W : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr (quarticTwiceCorrection_nonneg W)
        simpa using this
      have hN3 : 0 ≤ N - 3 := by linarith only [hq3, hNlo]
      nlinarith only [htw0, hN3, hpos]
  have hdiv_hi : ((quarticTwiceCorrection W / 2 : ℤ) : ℝ) ≤ (quarticTwiceCorrection W : ℝ) / 2 := by
    have h : 2 * (quarticTwiceCorrection W / 2) ≤ quarticTwiceCorrection W := by omega
    have hR := Int.cast_le (R := ℝ).mpr h
    push_cast at hR
    linarith only [hR]
  have hdiv_lo : ((quarticTwiceCorrection W : ℝ) - 1) / 2 ≤ ((quarticTwiceCorrection W / 2 : ℤ) : ℝ) := by
    have h : quarticTwiceCorrection W - 1 ≤ 2 * (quarticTwiceCorrection W / 2) := by omega
    have hR := Int.cast_le (R := ℝ).mpr h
    push_cast at hR
    linarith only [hR]
  have hbd_lo : (0 : ℝ) ≤ (quarticBundleCorrection W : ℝ) := by
    have := Int.cast_le (R := ℝ).mpr (quarticBundleCorrection_nonneg W)
    simpa using this
  have hbd_hi : (quarticBundleCorrection W : ℝ) ≤ 2 * N := by
    have hterm : ∀ A ∈ Inv, (max ((pairSumCount W A : ℤ) - 1) 0 : ℝ) ≤ N / 2 := by
      intro A _
      have h1 : (2 : ℝ) * (pairSumCount W A : ℝ) ≤ N := by
        have := Nat.cast_le (α := ℝ).mpr (two_mul_pairSumCount_le_n W A)
        simpa [N, n] using this
      have hN0 : 0 ≤ N / 2 := by linarith only [hq3, hNlo]
      have hm : (max ((pairSumCount W A : ℤ) - 1) 0 : ℝ) =
          max ((pairSumCount W A : ℝ) - 1) 0 := by
        push_cast; rfl
      rw [hm]
      exact max_le (by linarith only [h1]) hN0
    have hsum : (quarticBundleCorrection W : ℝ) ≤ ∑ _A ∈ Inv, (N / 2) := by
      unfold quarticBundleCorrection
      push_cast
      exact Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hInv4 : (Inv.card : ℝ) ≤ 4 := by
      have := Nat.cast_le (α := ℝ).mpr hni.1
      simpa [Inv] using this
    have hN0 : 0 ≤ N / 2 := by linarith only [hq3, hNlo]
    nlinarith only [hsum, hInv4, hN0]
  have hform : (quarticFormula W : ℝ) =
      (quarticBase q n : ℝ) + ((quarticTwiceCorrection W / 2 : ℤ) : ℝ) +
        (quarticBundleCorrection W : ℝ) := by
    unfold quarticFormula
    push_cast
    rfl
  change |(quarticFormula W : ℝ) - (5 / 8 : ℝ) * Q ^ 3| ≤ 16 * Q ^ ((5 : ℝ) / 2)
  rw [hform, hpow52]
  exact asymp_bounds_real (t := N - Q) hq3 hRsq hR1 (by linarith only [hNlo]) (by linarith only [hNhi])
    (by rw [hbase]; ring)
    (by have hring : (Q + (N - Q) - 3) * ((Q + (N - Q) - 5) ^ 2 / 4 - (Q + (N - Q))) / 2 - 1 / 2 =
          (N - 3) * ((N - 5) ^ 2 / 4 - N) / 2 - 1 / 2 := by ring
        linarith only [hring, htw_lo, hdiv_lo])
    (by have hring : (Q + (N - Q) + 1) * ((Q + (N - Q)) ^ 2 / 4) / 2 =
          (N + 1) * (N ^ 2 / 4) / 2 := by ring
        linarith only [hring, htw_hi, hdiv_hi])
    hbd_lo (by linarith only [hbd_hi])

end StrictnessAndAsymptotic

end EllipticCurveDeepHoles
