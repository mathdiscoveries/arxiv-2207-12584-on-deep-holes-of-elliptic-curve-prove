/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DimTwo
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syndrome Classifications at Redundancies Three and Four (`C3`, `C4`)

Proves `redundancy_three_deep_holes_and_strictness` (`C3`) and
`redundancy_four_deep_holes_characterization` (`C4`) via a unified quotient-pigeonhole
covering lemma for 3-dimensional vector spaces over finite fields and exact syndrome-fiber
counting.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace EllipticCurveDeepHoles

open Finset

section ProjectiveAndSyndromeHelpers

lemma card_projAll (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    (projAll K r).card = ∑ i ∈ Finset.range r, Fintype.card K ^ i := by
  unfold projAll
  have h1 : (Set.toFinite (Set.univ : Set (ℙ K (Fin r → K)))).toFinset.card =
      Nat.card (ℙ K (Fin r → K)) := by
    let _ : Fintype (ℙ K (Fin r → K)) := Fintype.ofFinite _
    rw [← Fintype.card_eq_nat_card]
    have heq : (Set.toFinite (Set.univ : Set (ℙ K (Fin r → K)))).toFinset = Finset.univ := by
      ext x; simp
    rw [heq, card_univ]
  rw [h1, Projectivization.card_of_finrank K (Fin r → K) (Module.finrank_fin_fun K)]
  simp [Nat.card_eq_fintype_card]

lemma mem_projAll {K : Type*} [Field K] [Fintype K] {r : ℕ} (p : ℙ K (Fin r → K)) :
    p ∈ projAll K r := by
  unfold projAll
  simp

lemma mulVec_single {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (H : Matrix (Fin r) ι K) (P : ι) (a : K) :
    H.mulVec (Pi.single P a) = a • colVec H P := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, colVec, mul_comm]

lemma codeDist_ker_le_one_iff {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [DecidableEq K] (H : Matrix (Fin r) ι K) (w : ι → K) :
    codeDist (LinearMap.ker H.mulVecLin) w ≤ 1 ↔
      H.mulVec w = 0 ∨ ∃ (P : ι) (a : K), H.mulVec w = a • colVec H P := by
  rw [codeDist_le_iff]
  constructor
  · rintro ⟨c, hc, hle⟩
    have hc0 : H.mulVecLin c = 0 := hc
    let e : ι → K := w - c
    have heH : H.mulVec e = H.mulVec w := by
      show H.mulVecLin (w - c) = H.mulVecLin w
      rw [map_sub, hc0, sub_zero]
    have hcard : (Finset.univ.filter (fun i => e i ≠ 0)).card ≤ 1 := by
      have heq : Finset.univ.filter (fun i => e i ≠ 0) =
          Finset.univ.filter (fun i => w i ≠ c i) := by
        ext i; simp [e, sub_ne_zero]
      rw [heq]
      exact hle
    by_cases h0 : (Finset.univ.filter (fun i => e i ≠ 0)).card = 0
    · left
      rw [← heH]
      have he0 : e = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < (Finset.univ.filter (fun j => e j ≠ 0)).card :=
          Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        omega
      simp [he0]
    · right
      have h1 : (Finset.univ.filter (fun i => e i ≠ 0)).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨P, hP⟩
      refine ⟨P, e P, ?_⟩
      have heeq : e = Pi.single P (e P) := by
        ext i
        by_cases hi : i = P
        · subst hi; simp
        · simp only [Pi.single_eq_of_ne hi]
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun j => e j ≠ 0) :=
            mem_filter.mpr ⟨mem_univ _, hne⟩
          rw [hP, mem_singleton] at hmem
          exact hi hmem
      calc H.mulVec w = H.mulVec e := heH.symm
        _ = H.mulVec (Pi.single P (e P)) := congrArg H.mulVec heeq
        _ = e P • colVec H P := mulVec_single H P (e P)
  · rintro (h0 | ⟨P, a, hPa⟩)
    · refine ⟨w, h0, ?_⟩
      simp
    · let e : ι → K := Pi.single P a
      let c : ι → K := w - e
      have hc : c ∈ LinearMap.ker H.mulVecLin := by
        show H.mulVecLin (w - e) = 0
        rw [map_sub]
        show H.mulVec w - H.mulVec e = 0
        rw [mulVec_single, hPa, sub_self]
      refine ⟨c, hc, ?_⟩
      have hsub : Finset.univ.filter (fun i => w i ≠ c i) ⊆ {P} := by
        intro i hi
        rw [mem_singleton]
        by_contra hne
        have hne' := (mem_filter.mp hi).2
        simp [c, e, Pi.single_eq_of_ne hne] at hne'
      calc hammingDist w c ≤ ({P} : Finset ι).card := card_le_card hsub
        _ = 1 := card_singleton P

lemma codeDist_ker_le_two_iff {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [DecidableEq K] (h2 : 2 ≤ Fintype.card ι)
    (H : Matrix (Fin r) ι K) (w : ι → K) :
    codeDist (LinearMap.ker H.mulVecLin) w ≤ 2 ↔
      ∃ (P Q : ι) (a b : K), P ≠ Q ∧ H.mulVec w = a • colVec H P + b • colVec H Q := by
  rw [codeDist_le_iff]
  constructor
  · rintro ⟨c, hc, hle⟩
    have hc0 : H.mulVecLin c = 0 := hc
    let e : ι → K := w - c
    have heH : H.mulVec e = H.mulVec w := by
      show H.mulVecLin (w - c) = H.mulVecLin w
      rw [map_sub, hc0, sub_zero]
    let S := Finset.univ.filter (fun i => e i ≠ 0)
    have hScard : S.card ≤ 2 := by
      have heq : S = Finset.univ.filter (fun i => w i ≠ c i) := by
        ext i; simp [S, e, sub_ne_zero]
      rw [heq]; exact hle
    have hpair : ∃ P Q : ι, P ≠ Q ∧ S ⊆ {P, Q} := by
      rcases Finset.one_lt_card.mp (by rw [card_univ]; omega : 1 < (Finset.univ : Finset ι).card)
        with ⟨u, _, v, _, huv⟩
      by_cases h0 : S.card = 0
      · exact ⟨u, v, huv, by rw [Finset.card_eq_zero.mp h0]; exact empty_subset _⟩
      · by_cases h1 : S.card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨P, hP⟩
          have hex : ∃ Q : ι, P ≠ Q := by
            by_cases hu : P = u
            · exact ⟨v, hu ▸ huv⟩
            · exact ⟨u, hu⟩
          rcases hex with ⟨Q, hPQ⟩
          exact ⟨P, Q, hPQ, by rw [hP]; intro x hx; simp [mem_singleton.mp hx]⟩
        · have h2s : S.card = 2 := by omega
          rcases Finset.card_eq_two.mp h2s with ⟨P, Q, hPQ, hS⟩
          exact ⟨P, Q, hPQ, by rw [hS]⟩
    rcases hpair with ⟨P, Q, hPQ, hSsub⟩
    refine ⟨P, Q, e P, e Q, hPQ, ?_⟩
    have heeq : e = Pi.single P (e P) + Pi.single Q (e Q) := by
      ext i
      by_cases hiP : i = P
      · subst hiP; simp [Pi.single_eq_of_ne hPQ]
      · by_cases hiQ : i = Q
        · subst hiQ; simp [Pi.single_eq_of_ne (Ne.symm hPQ)]
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hiP, Pi.single_eq_of_ne hiQ, add_zero]
          by_contra hne
          have hmem : i ∈ ({P, Q} : Finset ι) := hSsub (mem_filter.mpr ⟨mem_univ _, hne⟩)
          simp [hiP, hiQ] at hmem
    calc H.mulVec w = H.mulVec e := heH.symm
      _ = H.mulVec (Pi.single P (e P) + Pi.single Q (e Q)) := congrArg H.mulVec heeq
      _ = H.mulVec (Pi.single P (e P)) + H.mulVec (Pi.single Q (e Q)) := by
            show H.mulVecLin (Pi.single P (e P) + Pi.single Q (e Q)) = _
            rw [map_add]; rfl
      _ = e P • colVec H P + e Q • colVec H Q := by rw [mulVec_single, mulVec_single]
  · rintro ⟨P, Q, a, b, _, hPQ⟩
    let e : ι → K := Pi.single P a + Pi.single Q b
    let c : ι → K := w - e
    have heH : H.mulVec e = H.mulVec w := by
      show H.mulVecLin (Pi.single P a + Pi.single Q b) = H.mulVec w
      rw [map_add]
      show H.mulVec (Pi.single P a) + H.mulVec (Pi.single Q b) = H.mulVec w
      rw [mulVec_single, mulVec_single, hPQ]
    have hc : c ∈ LinearMap.ker H.mulVecLin := by
      show H.mulVecLin (w - e) = 0
      rw [map_sub]
      show H.mulVec w - H.mulVec e = 0
      rw [heH, sub_self]
    refine ⟨c, hc, ?_⟩
    have hsub : Finset.univ.filter (fun i => w i ≠ c i) ⊆ {P, Q} := by
      intro i hi
      simp only [mem_insert, mem_singleton]
      by_contra hnot
      push Not at hnot
      have hne' := (mem_filter.mp hi).2
      simp [c, e, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2] at hne'
    exact (card_le_card hsub).trans card_le_two

lemma codeDist_ker_le_three_of_span {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [DecidableEq K] (H : Matrix (Fin r) ι K) (w : ι → K)
    {P Q R : ι} {a b c : K}
    (hH : H.mulVec w = a • colVec H P + b • colVec H Q + c • colVec H R) :
    codeDist (LinearMap.ker H.mulVecLin) w ≤ 3 := by
  rw [codeDist_le_iff]
  let e : ι → K := Pi.single P a + Pi.single Q b + Pi.single R c
  let cw : ι → K := w - e
  have heH : H.mulVec e = H.mulVec w := by
    show H.mulVecLin (Pi.single P a + Pi.single Q b + Pi.single R c) = H.mulVec w
    rw [map_add, map_add]
    show H.mulVec (Pi.single P a) + H.mulVec (Pi.single Q b) + H.mulVec (Pi.single R c) =
      H.mulVec w
    rw [mulVec_single, mulVec_single, mulVec_single, hH]
  have hcw : cw ∈ LinearMap.ker H.mulVecLin := by
    show H.mulVecLin (w - e) = 0
    rw [map_sub]
    show H.mulVec w - H.mulVec e = 0
    rw [heH, sub_self]
  refine ⟨cw, hcw, ?_⟩
  have hsub : Finset.univ.filter (fun i => w i ≠ cw i) ⊆ {P, Q, R} := by
    intro i hi
    simp only [mem_insert, mem_singleton]
    by_contra hnot
    push Not at hnot
    have hne' := (mem_filter.mp hi).2
    simp [cw, e, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2.1,
      Pi.single_eq_of_ne hnot.2.2] at hne'
  calc hammingDist w cw ≤ ({P, Q, R} : Finset ι).card := card_le_card hsub
    _ ≤ ({Q, R} : Finset ι).card + 1 := card_insert_le _ _
    _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
    _ = 3 := by norm_num

/-- Unified 3D projective covering lemma: in any 3-dimensional vector space `V` over `F_q`,
any collection of at least `q + 2` pairwise linearly independent vectors spans every vector
of `V` as a linear combination of at most two of them. -/
lemma exists_span_two_in_dim_three {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card K + 1 < Fintype.card ι)
    (f : ι → V)
    (hind : ∀ P Q : ι, P ≠ Q → LinearIndependent K ![f P, f Q])
    (v : V) :
    ∃ (P Q : ι) (a b : K), P ≠ Q ∧ v = a • f P + b • f Q := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have h2 : 2 ≤ Fintype.card ι := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  rcases Finset.one_lt_card.mp (by rw [card_univ]; omega : 1 < (Finset.univ : Finset ι).card)
    with ⟨P₀, _, Q₀, _, hP₀Q₀⟩
  by_cases hv0 : v = 0
  · exact ⟨P₀, Q₀, 0, 0, hP₀Q₀, by simp [hv0]⟩
  · by_cases hcol : ∃ (P : ι) (c : K), v = c • f P
    · rcases hcol with ⟨P, c, rfl⟩
      have hex : ∃ Q : ι, P ≠ Q := by
        by_cases h : P = P₀
        · exact ⟨Q₀, h ▸ hP₀Q₀⟩
        · exact ⟨P₀, h⟩
      rcases hex with ⟨Q, hPQ⟩
      exact ⟨P, Q, c, 0, hPQ, by simp⟩
    · push Not at hcol
      let L : Submodule K V := Submodule.span K {v}
      let Qv := V ⧸ L
      have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv0
      have hdimQ : Module.finrank K Qv = 2 := by
        have hadd := Submodule.finrank_quotient_add_finrank L
        change Module.finrank K Qv + Module.finrank K L = Module.finrank K V at hadd
        omega
      let _ : Finite Qv := Finite.of_surjective L.mkQ L.mkQ_surjective
      let _ : Fintype (ℙ K Qv) := Fintype.ofFinite _
      have hcardPQ : Fintype.card (ℙ K Qv) = Fintype.card K + 1 := by
        rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank_two K Qv hdimQ,
          Nat.card_eq_fintype_card]
      have hne_q : ∀ P : ι, L.mkQ (f P) ≠ 0 := by
        intro P h0
        have hmem : f P ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h0
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc
          have hex : ∃ Q : ι, P ≠ Q := by
            by_cases h : P = P₀
            · exact ⟨Q₀, h ▸ hP₀Q₀⟩
            · exact ⟨P₀, h⟩
          rcases hex with ⟨Q, hPQ⟩
          have hnz := (hind P Q hPQ).ne_zero (0 : Fin 2)
          exact hnz (by simpa using hc.symm)
        · exact hcol P c⁻¹ (by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])
      let g : ι → ℙ K Qv := fun P => Projectivization.mk K (L.mkQ (f P)) (hne_q P)
      have hlt : (Finset.univ : Finset (ℙ K Qv)).card < (Finset.univ : Finset ι).card := by
        rw [card_univ, card_univ, hcardPQ]; exact hcard
      rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => mem_univ _) with
        ⟨P, _, Q, _, hPQ, hg⟩
      rcases (Projectivization.mk_eq_mk_iff K (L.mkQ (f Q)) (L.mkQ (f P))
          (hne_q Q) (hne_q P)).mp hg.symm with ⟨u, hu⟩
      have hsub0 : L.mkQ (f Q - (u : K) • f P) = 0 := by
        rw [map_sub, map_smul, Units.smul_def] at *
        have hu' : (u : K) • L.mkQ (f P) = L.mkQ (f Q) := hu
        rw [hu', sub_self]
      have hmemL : f Q - (u : K) • f P ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hsub0
      rcases Submodule.mem_span_singleton.mp hmemL with ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at ht
        have hlin := hind P Q hPQ
        have hsum : (-(u : K)) • ![f P, f Q] 0 + (1 : K) • ![f P, f Q] 1 = 0 := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
          rw [← sub_eq_neg_add, ht]
        have hcomb : ∑ i : Fin 2, (![-(u : K), 1] i) • ![f P, f Q] i = 0 := by
          rw [Fin.sum_univ_two]; exact hsum
        have h10 := (Fintype.linearIndependent_iff.mp hlin ![-(u : K), 1] hcomb) (1 : Fin 2)
        simp at h10
      refine ⟨P, Q, -(t⁻¹ * (u : K)), t⁻¹, hPQ, ?_⟩
      have h1 : t • v = f Q - (u : K) • f P := ht
      calc v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
        _ = t⁻¹ • (f Q - (u : K) • f P) := by rw [h1]
        _ = (-(t⁻¹ * (u : K))) • f P + t⁻¹ • f Q := by
          rw [smul_sub, smul_smul, sub_eq_neg_add, neg_smul]

lemma card_ker_mulVecLin {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K]
    (hr : r ≤ Fintype.card ι) (H : Matrix (Fin r) ι K)
    (hsurj : Function.Surjective H.mulVec) :
    Module.finrank K (LinearMap.ker H.mulVecLin) = Fintype.card ι - r ∧
    Nat.card (LinearMap.ker H.mulVecLin) = Fintype.card K ^ (Fintype.card ι - r) := by
  let _ : Fintype (LinearMap.ker H.mulVecLin) := Fintype.ofFinite _
  have hrng : LinearMap.range H.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hadd := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [hrng, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hadd
  have hdim : Module.finrank K (LinearMap.ker H.mulVecLin) = Fintype.card ι - r := by omega
  have hcard : Nat.card (LinearMap.ker H.mulVecLin) =
      Fintype.card K ^ (Fintype.card ι - r) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hdim]
  exact ⟨hdim, hcard⟩

lemma card_proposedWords_codim_one {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K]
    (hr : r ≤ Fintype.card ι) (H : Matrix (Fin r) ι K)
    (hsurj : Function.Surjective H.mulVec)
    (Cext : Submodule K (ι → K))
    (hle : LinearMap.ker H.mulVecLin ≤ Cext)
    (hdim : Module.finrank K Cext = Module.finrank K (LinearMap.ker H.mulVecLin) + 1) :
    (proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card ι - r) := by
  let _ : Fintype (LinearMap.ker H.mulVecLin) := Fintype.ofFinite _
  let _ : Fintype Cext := Fintype.ofFinite _
  have hker := card_ker_mulVecLin hr H hsurj
  let Sker := @Finset.filter (ι → K) (fun w => w ∈ LinearMap.ker H.mulVecLin)
    (Classical.decPred _) Finset.univ
  let Sext := @Finset.filter (ι → K) (fun w => w ∈ Cext)
    (Classical.decPred _) Finset.univ
  have hsub : Sker ⊆ Sext := by
    intro w hw
    rw [show Sext = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨mem_univ _, hle ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2⟩
  have hdiff : proposedWords (LinearMap.ker H.mulVecLin) Cext = Sext \ Sker := by
    ext w
    unfold proposedWords
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_sdiff,
      @Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _)]
    simp
  have hSker : Sker.card = Fintype.card K ^ (Fintype.card ι - r) := by
    have : Sker.card = Nat.card (LinearMap.ker H.mulVecLin) := by
      rw [Nat.card_eq_fintype_card]
      let _ : DecidablePred (fun w : ι → K => w ∈ LinearMap.ker H.mulVecLin) := Classical.decPred _
      have h1 : Sker.card = Fintype.card { w : ι → K // w ∈ LinearMap.ker H.mulVecLin } := by
        simpa [Sker] using (Fintype.card_subtype (fun w : ι → K => w ∈ LinearMap.ker H.mulVecLin)).symm
      rw [h1]
    rw [this, hker.2]
  have hSext : Sext.card = Fintype.card K ^ (Fintype.card ι - r + 1) := by
    have : Sext.card = Fintype.card Cext := by
      let _ : DecidablePred (fun w : ι → K => w ∈ Cext) := Classical.decPred _
      have h1 : Sext.card = Fintype.card { w : ι → K // w ∈ Cext } := by
        simpa [Sext] using (Fintype.card_subtype (fun w : ι → K => w ∈ Cext)).symm
      rw [h1]
    rw [this, Module.card_eq_pow_finrank (K := K), hdim, hker.1]
  rw [hdiff, Finset.card_sdiff_of_subset hsub, hSext, hSker, pow_succ']
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hmul : (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card ι - r) +
      Fintype.card K ^ (Fintype.card ι - r) =
      Fintype.card K * Fintype.card K ^ (Fintype.card ι - r) := by
    calc (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card ι - r) +
          Fintype.card K ^ (Fintype.card ι - r)
        = ((Fintype.card K - 1) + 1) * Fintype.card K ^ (Fintype.card ι - r) := by ring
      _ = Fintype.card K * Fintype.card K ^ (Fintype.card ι - r) := by rw [Nat.sub_add_cancel hq]
  omega

lemma card_words_mapping_to_projSet {r : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K]
    (hr : r ≤ Fintype.card ι) (H : Matrix (Fin r) ι K)
    (hsurj : Function.Surjective H.mulVec)
    (S : Finset (ℙ K (Fin r → K))) :
    (@Finset.filter (ι → K)
      (fun w => ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ S)
      (Classical.decPred _) Finset.univ).card =
      S.card * (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card ι - r) := by
  let _ : DecidableEq (ℙ K (Fin r → K)) := Classical.decEq _
  let _ : Fintype (LinearMap.ker H.mulVecLin) := Fintype.ofFinite _
  have hker := card_ker_mulVecLin hr H hsurj
  let Wset := @Finset.filter (ι → K)
    (fun w => ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ S)
    (Classical.decPred _) Finset.univ
  let Vset := @Finset.filter (Fin r → K)
    (fun v => ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ S)
    (Classical.decPred _) Finset.univ
  -- First show Wset.card = Vset.card * q^(n - r)
  have hW_fib : Wset.card = ∑ v ∈ Vset, (Wset.filter (fun w => H.mulVec w = v)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro w hw
    rw [Finset.mem_coe] at hw ⊢
    have hw' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
    rw [show Vset = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨mem_univ _, hw'⟩
  have hW_fiber : ∀ v ∈ Vset,
      (Wset.filter (fun w => H.mulVec w = v)).card = Fintype.card K ^ (Fintype.card ι - r) := by
    intro v hv
    rcases hsurj v with ⟨w₀, hw₀⟩
    have hv' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).2
    let shift : LinearMap.ker H.mulVecLin → (ι → K) := fun c => w₀ + c.1
    have hinj : Function.Injective shift := fun c₁ c₂ h => Subtype.ext (add_left_cancel h)
    have himg : (Finset.univ : Finset (LinearMap.ker H.mulVecLin)).image shift =
        Wset.filter (fun w => H.mulVec w = v) := by
      ext w
      rw [mem_image, mem_filter]
      constructor
      · rintro ⟨⟨c, hc⟩, _, rfl⟩
        have hHw : H.mulVec (w₀ + c) = v := by
          show H.mulVecLin (w₀ + c) = v
          rw [map_add, hc, add_zero]; exact hw₀
        refine ⟨?_, hHw⟩
        rw [show Wset = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨mem_univ _, ?_⟩
        change ∃ hv : H.mulVec (w₀ + c) ≠ 0, Projectivization.mk K (H.mulVec (w₀ + c)) hv ∈ S
        rw [hHw]
        exact hv'
      · rintro ⟨_, hHw⟩
        have hmem : w - w₀ ∈ LinearMap.ker H.mulVecLin := by
          show H.mulVecLin (w - w₀) = 0
          rw [map_sub]
          show H.mulVec w - H.mulVec w₀ = 0
          rw [hHw, hw₀, sub_self]
        exact ⟨⟨w - w₀, hmem⟩, mem_univ _, add_sub_cancel w₀ w⟩
    rw [← himg, card_image_of_injective _ hinj, card_univ, ← Nat.card_eq_fintype_card, hker.2]
  have hWcard : Wset.card = Vset.card * Fintype.card K ^ (Fintype.card ι - r) := by
    rw [hW_fib, Finset.sum_congr rfl hW_fiber, Finset.sum_const, smul_eq_mul]
  -- Next show Vset.card = S.card * (q - 1)
  let phi : S × Kˣ → (Fin r → K) := fun ⟨p, u⟩ => (u : K) • p.1.rep
  have hphi_inj : Function.Injective phi := by
    rintro ⟨⟨p₁, hp₁⟩, u₁⟩ ⟨⟨p₂, hp₂⟩, u₂⟩ heq
    have hp12 : p₁ = p₂ := by
      have h1 : Projectivization.mk K ((u₁ : K) • p₁.rep)
          (smul_ne_zero u₁.ne_zero p₁.rep_nonzero) = p₁ := by
        conv_rhs => rw [← p₁.mk_rep]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨u₁, rfl⟩
      have h2 : Projectivization.mk K ((u₂ : K) • p₂.rep)
          (smul_ne_zero u₂.ne_zero p₂.rep_nonzero) = p₂ := by
        conv_rhs => rw [← p₂.mk_rep]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨u₂, rfl⟩
      rw [← h1, ← h2]
      congr 1
    subst hp12
    have hu : (u₁ : K) = (u₂ : K) := by
      have hsub : ((u₁ : K) - (u₂ : K)) • p₁.rep = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr heq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right p₁.rep_nonzero)
    exact Prod.ext rfl (Units.ext hu)
  have hphi_img : (Finset.univ : Finset (S × Kˣ)).image phi = Vset := by
    ext v
    rw [mem_image]
    rw [show Vset = _ from rfl, @Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨p, hp⟩, u⟩, rfl⟩
      refine ⟨smul_ne_zero u.ne_zero p.rep_nonzero, ?_⟩
      have heq : Projectivization.mk K ((u : K) • p.rep)
          (smul_ne_zero u.ne_zero p.rep_nonzero) = p := by
        conv_rhs => rw [← p.mk_rep]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨u, rfl⟩
      rw [heq]; exact hp
    · rintro ⟨hv, hpS⟩
      let p := Projectivization.mk K v hv
      have hp : Projectivization.mk K v hv = Projectivization.mk K p.rep p.rep_nonzero := p.mk_rep.symm
      rcases (Projectivization.mk_eq_mk_iff K v p.rep hv p.rep_nonzero).mp hp with ⟨u, hu⟩
      exact ⟨⟨⟨p, hpS⟩, u⟩, hu⟩
  have hVcard : Vset.card = S.card * (Fintype.card K - 1) := by
    rw [← hphi_img, card_image_of_injective _ hphi_inj, card_univ,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_units]
  rw [hWcard, hVcard]

end ProjectiveAndSyndromeHelpers

section RedundancyThree

/-- **C3 (Redundancy `r = 3` deep-hole classification, exact count, and strictness `M₃ > 1`).** -/
theorem redundancy_three_deep_holes_and_strictness
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 3) (AffinePt W) K)
    (hsurj : Function.Surjective H.mulVec)
    (hcol2 : ∀ P Q : AffinePt W, P ≠ Q → LinearIndependent K ![colVec H P, colVec H Q])
    (Cext : Submodule K (AffinePt W → K))
    (hle : LinearMap.ker H.mulVecLin ≤ Cext)
    (hdim : Module.finrank K Cext = Module.finrank K (LinearMap.ker H.mulVecLin) + 1)
    (hdist : ∀ w ∈ Cext, w ∉ LinearMap.ker H.mulVecLin →
      2 ≤ codeDist (LinearMap.ker H.mulVecLin) w) :
    coveringRadius (LinearMap.ker H.mulVecLin) = 2 ∧
    (∀ w : AffinePt W → K, IsDeepHole (LinearMap.ker H.mulVecLin) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR3 H) ∧
    (avoidingPointsR3 H).card =
      Fintype.card K ^ 2 + Fintype.card K + 1 - Fintype.card (AffinePt W) ∧
    1 < (avoidingPointsR3 H).card ∧
    proposedWords (LinearMap.ker H.mulVecLin) Cext ⊆ deepHoles (LinearMap.ker H.mulVecLin) ∧
    (deepHoles (LinearMap.ker H.mulVecLin)).card =
      (avoidingPointsR3 H).card * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 3) ∧
    (deepHoles (LinearMap.ker H.mulVecLin) \
        proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      ((avoidingPointsR3 H).card - 1) * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 3) ∧
    0 < (deepHoles (LinearMap.ker H.mulVecLin) \
      proposedWords (LinearMap.ker H.mulVecLin) Cext).card := by
  have hq3 : 3 ≤ Fintype.card K := three_le_card_field hodd
  have hn6 : 6 ≤ Fintype.card (AffinePt W) := by omega
  have hle2 : ∀ w : AffinePt W → K, codeDist (LinearMap.ker H.mulVecLin) w ≤ 2 := by
    intro w
    rw [codeDist_ker_le_two_iff (by omega) H w]
    exact exists_span_two_in_dim_three (Module.finrank_fin_fun K) (by omega) (colVec H) hcol2
      (H.mulVec w)
  have hprop_card : (proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 3) :=
    card_proposedWords_codim_one (by omega) H hsurj Cext hle hdim
  have hprop_pos : 0 < (proposedWords (LinearMap.ker H.mulVecLin) Cext).card := by
    rw [hprop_card]
    exact Nat.mul_pos (by omega) (by positivity)
  have hρ : coveringRadius (LinearMap.ker H.mulVecLin) = 2 := by
    refine coveringRadius_eq_of_bounds hle2 ?_
    rcases Finset.card_pos.mp hprop_pos with ⟨w, hw⟩
    unfold proposedWords at hw
    have hw' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
    exact ⟨w, hdist w hw'.1 hw'.2⟩
  have hdh_iff : ∀ w : AffinePt W → K, IsDeepHole (LinearMap.ker H.mulVecLin) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR3 H := by
    intro w
    unfold IsDeepHole avoidingPointsR3 colProjSet
    rw [hρ]
    have hle1_iff := codeDist_ker_le_one_iff H w
    have hle2w := hle2 w
    constructor
    · intro h2
      have hnot1 : ¬ codeDist (LinearMap.ker H.mulVecLin) w ≤ 1 := by omega
      rw [hle1_iff] at hnot1
      push Not at hnot1
      refine ⟨hnot1.1, ?_⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_projAll _, ?_⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      push Not
      intro _ P hP heq
      rcases (Projectivization.mk_eq_mk_iff K _ _ hnot1.1 hP).mp heq with ⟨u, hu⟩
      exact hnot1.2 P (u : K) hu.symm
    · rintro ⟨hv, hav⟩
      have hnot_col := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hav).2
      have hnot1 : ¬ codeDist (LinearMap.ker H.mulVecLin) w ≤ 1 := by
        rw [hle1_iff]
        rintro (h0 | ⟨P, a, hPa⟩)
        · exact hv h0
        · apply hnot_col
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨mem_projAll _, P, ?_, ?_⟩
          · intro h0; apply hv; simp [hPa, h0]
          · have ha : a ≠ 0 := by intro h0; apply hv; simp [hPa, h0]
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 a ha, hPa.symm⟩
      omega
  -- Count colProjSet H = n
  let _ : DecidableEq (ℙ K (Fin 3 → K)) := Classical.decEq _
  have hcol_ne : ∀ P : AffinePt W, colVec H P ≠ 0 := by
    intro P
    rcases Finset.one_lt_card.mp (by rw [card_univ]; omega : 1 < (Finset.univ : Finset (AffinePt W)).card)
      with ⟨u, _, v, _, huv⟩
    have hex : ∃ Q : AffinePt W, P ≠ Q := if h : P = u then ⟨v, h ▸ huv⟩ else ⟨u, h⟩
    rcases hex with ⟨Q, hPQ⟩
    have hnz := (hcol2 P Q hPQ).ne_zero (0 : Fin 2)
    simpa using hnz
  let toProj : AffinePt W → ℙ K (Fin 3 → K) := fun P =>
    Projectivization.mk K (colVec H P) (hcol_ne P)
  have htoProj_inj : Function.Injective toProj := by
    intro P Q hPQ
    by_contra hne
    rcases (Projectivization.mk_eq_mk_iff K _ _ (hcol_ne Q) (hcol_ne P)).mp hPQ.symm with ⟨u, hu⟩
    have hlin := hcol2 P Q hne
    have hcomb : ∑ i : Fin 2, (![(u : K), -1] i) • ![colVec H P, colVec H Q] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
      rw [← sub_eq_add_neg, Units.smul_def] at *
      exact sub_eq_zero.mpr hu
    have h10 := (Fintype.linearIndependent_iff.mp hlin ![(u : K), -1] hcomb) (1 : Fin 2)
    simp at h10
  have hcolProj_eq : colProjSet H = (Finset.univ : Finset (AffinePt W)).image toProj := by
    ext p
    unfold colProjSet
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_image]
    constructor
    · rintro ⟨_, P, hP, rfl⟩
      exact ⟨P, mem_univ _, rfl⟩
    · rintro ⟨P, _, rfl⟩
      exact ⟨mem_projAll _, P, hcol_ne P, rfl⟩
  have hcolProj_card : (colProjSet H).card = Fintype.card (AffinePt W) := by
    rw [hcolProj_eq, card_image_of_injective _ htoProj_inj, card_univ]
  have hM3 : (avoidingPointsR3 H).card =
      Fintype.card K ^ 2 + Fintype.card K + 1 - Fintype.card (AffinePt W) := by
    have hsub : colProjSet H ⊆ projAll K 3 := by
      intro p hp
      unfold colProjSet at hp
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1
    have hdiff : avoidingPointsR3 H = projAll K 3 \ colProjSet H := by
      ext p
      unfold avoidingPointsR3
      rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_sdiff]
    rw [hdiff, Finset.card_sdiff_of_subset hsub, card_projAll, hcolProj_card]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add]
    ring_nf
  have hM3_gt1 : 1 < (avoidingPointsR3 H).card := by
    have hle2q : Fintype.card (AffinePt W) ≤ 2 * Fintype.card K := card_affinePt_le_two_mul_q W
    have hsq : 2 * Fintype.card K + 1 < Fintype.card K ^ 2 + Fintype.card K + 1 := by nlinarith
    rw [hM3]
    omega
  have hprop_sub : proposedWords (LinearMap.ker H.mulVecLin) Cext ⊆
      deepHoles (LinearMap.ker H.mulVecLin) := by
    intro w hw
    unfold proposedWords at hw
    have hw' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_univ _, ?_⟩
    unfold IsDeepHole
    rw [hρ]
    exact le_antisymm (hle2 w) (hdist w hw'.1 hw'.2)
  have hdh_eq : deepHoles (LinearMap.ker H.mulVecLin) =
      @Finset.filter (AffinePt W → K)
        (fun w => ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR3 H)
        (Classical.decPred _) Finset.univ := by
    ext w
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _)]
    simp [hdh_iff]
  have hdh_card : (deepHoles (LinearMap.ker H.mulVecLin)).card =
      (avoidingPointsR3 H).card * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 3) := by
    rw [hdh_eq]
    exact card_words_mapping_to_projSet (by omega) H hsurj (avoidingPointsR3 H)
  have hmissed_card : (deepHoles (LinearMap.ker H.mulVecLin) \
        proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      ((avoidingPointsR3 H).card - 1) * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 3) := by
    rw [Finset.card_sdiff_of_subset hprop_sub, hdh_card, hprop_card]
    have hmul : ((avoidingPointsR3 H).card - 1) * (Fintype.card K - 1) *
          Fintype.card K ^ (Fintype.card (AffinePt W) - 3) +
        (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 3) =
        (avoidingPointsR3 H).card * (Fintype.card K - 1) *
          Fintype.card K ^ (Fintype.card (AffinePt W) - 3) := by
      have h1 : 1 ≤ (avoidingPointsR3 H).card := by omega
      calc ((avoidingPointsR3 H).card - 1) * (Fintype.card K - 1) *
              Fintype.card K ^ (Fintype.card (AffinePt W) - 3) +
            (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 3)
          = (((avoidingPointsR3 H).card - 1) + 1) *
              ((Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 3)) := by ring
        _ = (avoidingPointsR3 H).card * (Fintype.card K - 1) *
              Fintype.card K ^ (Fintype.card (AffinePt W) - 3) := by
            rw [Nat.sub_add_cancel h1]; ring
    omega
  have hmissed_pos : 0 < (deepHoles (LinearMap.ker H.mulVecLin) \
      proposedWords (LinearMap.ker H.mulVecLin) Cext).card := by
    rw [hmissed_card]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
  exact ⟨hρ, hdh_iff, hM3, hM3_gt1, hprop_sub, hdh_card, hmissed_card, hmissed_pos⟩

end RedundancyThree

section RedundancyFour

/-- **C4 (Redundancy `r = 4` deep-hole characterization and exact counts).** -/
theorem redundancy_four_deep_holes_characterization
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hsurj : Function.Surjective H.mulVec)
    (hcol3 : ∀ P Q R : AffinePt W, ({P, Q, R} : Finset (AffinePt W)).card = 3 →
      LinearIndependent K ![colVec H P, colVec H Q, colVec H R])
    (Cext : Submodule K (AffinePt W → K))
    (hle : LinearMap.ker H.mulVecLin ≤ Cext)
    (hdim : Module.finrank K Cext = Module.finrank K (LinearMap.ker H.mulVecLin) + 1)
    (hdist : ∀ w ∈ Cext, w ∉ LinearMap.ker H.mulVecLin →
      3 ≤ codeDist (LinearMap.ker H.mulVecLin) w) :
    coveringRadius (LinearMap.ker H.mulVecLin) = 3 ∧
    (∀ w : AffinePt W → K, IsDeepHole (LinearMap.ker H.mulVecLin) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR4 H) ∧
    proposedWords (LinearMap.ker H.mulVecLin) Cext ⊆ deepHoles (LinearMap.ker H.mulVecLin) ∧
    (deepHoles (LinearMap.ker H.mulVecLin)).card =
      (avoidingPointsR4 H).card * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 4) ∧
    (deepHoles (LinearMap.ker H.mulVecLin) \
        proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      ((avoidingPointsR4 H).card - 1) * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 4) := by
  have hq3 : 3 ≤ Fintype.card K := three_le_card_field hodd
  have hn6 : 6 ≤ Fintype.card (AffinePt W) := by omega
  -- Pick one fixed column P₀ and quotient Fin 4 → K by span {colVec H P₀}
  rcases Finset.card_pos.mp (by rw [card_univ]; omega : 0 < (Finset.univ : Finset (AffinePt W)).card)
    with ⟨P₀, _⟩
  have hP₀_ne : colVec H P₀ ≠ 0 := by
    have hgt : 2 < ((Finset.univ : Finset (AffinePt W)).erase P₀).card := by
      rw [card_erase_of_mem (mem_univ P₀), card_univ]; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ : Finset (AffinePt W)).erase P₀).card)
      with ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩
    have h01 : P₀ ≠ P₁ := (mem_erase.mp hP₁).1.symm
    have h02 : P₀ ≠ P₂ := (mem_erase.mp hP₂).1.symm
    have hc3 : ({P₀, P₁, P₂} : Finset (AffinePt W)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hP₁₂]
      · simp [h01, h02]
    have hnz := (hcol3 P₀ P₁ P₂ hc3).ne_zero (0 : Fin 3)
    simpa using hnz
  let L₀ : Submodule K (Fin 4 → K) := Submodule.span K {colVec H P₀}
  let Q₃ := (Fin 4 → K) ⧸ L₀
  have hdimQ₃ : Module.finrank K Q₃ = 3 := by
    have h1 := Submodule.finrank_quotient_add_finrank L₀
    rw [finrank_span_singleton hP₀_ne, Module.finrank_fin_fun] at h1
    change Module.finrank K Q₃ + 1 = 4 at h1
    omega
  let Rest := { P : AffinePt W // P ≠ P₀ }
  have hRest_card : Fintype.card K + 1 < Fintype.card Rest := by
    have hrc : Fintype.card Rest = Fintype.card (AffinePt W) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let qcol : Rest → Q₃ := fun P => L₀.mkQ (colVec H P.1)
  have hqcol_ind : ∀ P Q : Rest, P ≠ Q → LinearIndependent K ![qcol P, qcol Q] := by
    intro P Q hPQ
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsumQ : L₀.mkQ (g 0 • colVec H P.1 + g 1 • colVec H Q.1) = 0 := by
      rw [map_add, map_smul, map_smul]
      simpa [Fin.sum_univ_two, qcol] using hg
    have hmem : g 0 • colVec H P.1 + g 1 • colVec H Q.1 ∈ L₀ :=
      (Submodule.Quotient.mk_eq_zero L₀).mp hsumQ
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc3 : ({P₀, P.1, Q.1} : Finset (AffinePt W)).card = 3 := by
      have hPQ' : P.1 ≠ Q.1 := fun h => hPQ (Subtype.ext h)
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hPQ']
      · simp [P.2.symm, Q.2.symm]
    have h3 := Fintype.linearIndependent_iff.mp (hcol3 P₀ P.1 Q.1 hc3) ![-c, g 0, g 1]
    have hcomb3 : ∑ i : Fin 3, (![-c, g 0, g 1] i) • ![colVec H P₀, colVec H P.1, colVec H Q.1] i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, neg_smul]
      rw [hc, add_assoc]
      abel
    intro i
    fin_cases i
    · simpa using h3 hcomb3 (1 : Fin 3)
    · simpa using h3 hcomb3 (2 : Fin 3)
  have hle3 : ∀ w : AffinePt W → K, codeDist (LinearMap.ker H.mulVecLin) w ≤ 3 := by
    intro w
    rcases exists_span_two_in_dim_three hdimQ₃ hRest_card qcol hqcol_ind (L₀.mkQ (H.mulVec w)) with
      ⟨P, Q, a, b, _, hq⟩
    have hsub0 : L₀.mkQ (H.mulVec w - (a • colVec H P.1 + b • colVec H Q.1)) = 0 := by
      rw [map_sub, map_add, map_smul, map_smul]
      exact sub_eq_zero.mpr hq
    rcases Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L₀).mp hsub0) with ⟨c, hc⟩
    have hspan : H.mulVec w = a • colVec H P.1 + b • colVec H Q.1 + c • colVec H P₀ := by
      have : H.mulVec w - (a • colVec H P.1 + b • colVec H Q.1) = c • colVec H P₀ := hc.symm
      exact eq_add_of_sub_eq' this
    exact codeDist_ker_le_three_of_span H w hspan
  have hprop_card : (proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 4) :=
    card_proposedWords_codim_one (by omega) H hsurj Cext hle hdim
  have hprop_pos : 0 < (proposedWords (LinearMap.ker H.mulVecLin) Cext).card := by
    rw [hprop_card]
    exact Nat.mul_pos (by omega) (by positivity)
  have hρ : coveringRadius (LinearMap.ker H.mulVecLin) = 3 := by
    refine coveringRadius_eq_of_bounds hle3 ?_
    rcases Finset.card_pos.mp hprop_pos with ⟨w, hw⟩
    unfold proposedWords at hw
    have hw' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
    exact ⟨w, hdist w hw'.1 hw'.2⟩
  have hdh_iff : ∀ w : AffinePt W → K, IsDeepHole (LinearMap.ker H.mulVecLin) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR4 H := by
    intro w
    unfold IsDeepHole avoidingPointsR4
    rw [hρ]
    have hle2_iff := codeDist_ker_le_two_iff (by omega) H w
    have hle3w := hle3 w
    constructor
    · intro h3
      have hnot2 : ¬ codeDist (LinearMap.ker H.mulVecLin) w ≤ 2 := by omega
      rw [hle2_iff] at hnot2
      have hv : H.mulVec w ≠ 0 := by
        intro h0
        apply hnot2
        rcases Finset.one_lt_card.mp (by rw [card_univ]; omega : 1 < (Finset.univ : Finset (AffinePt W)).card)
          with ⟨u, _, v, _, huv⟩
        exact ⟨u, v, 0, 0, huv, by simp [h0]⟩
      refine ⟨hv, ?_⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨mem_projAll _, ?_⟩
      rintro ⟨P, Q, a, b, hPQ, hrep⟩
      let p := Projectivization.mk K (H.mulVec w) hv
      rcases (Projectivization.mk_eq_mk_iff K p.rep (H.mulVec w) p.rep_nonzero hv).mp p.mk_rep with ⟨u, hu⟩
      apply hnot2
      refine ⟨P, Q, (u⁻¹ : K) * a, (u⁻¹ : K) * b, hPQ, ?_⟩
      have hu' : (u : K) • H.mulVec w = p.rep := hu
      calc H.mulVec w = (u⁻¹ : K) • ((u : K) • H.mulVec w) := by
            rw [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
        _ = (u⁻¹ : K) • p.rep := by rw [hu']
        _ = (u⁻¹ : K) • (a • colVec H P + b • colVec H Q) := by rw [hrep]
        _ = ((u⁻¹ : K) * a) • colVec H P + ((u⁻¹ : K) * b) • colVec H Q := by
            rw [smul_add, smul_smul, smul_smul]
    · rintro ⟨hv, hav⟩
      have hnot_sec : ¬ onSecantLine H (Projectivization.mk K (H.mulVec w) hv) :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hav).2
      have hnot2 : ¬ codeDist (LinearMap.ker H.mulVecLin) w ≤ 2 := by
        rw [hle2_iff]
        rintro ⟨P, Q, a, b, hPQ, hEq⟩
        apply hnot_sec
        let p := Projectivization.mk K (H.mulVec w) hv
        rcases (Projectivization.mk_eq_mk_iff K (H.mulVec w) p.rep hv p.rep_nonzero).mp p.mk_rep.symm with ⟨u, hu⟩
        refine ⟨P, Q, (u⁻¹ : K) * a, (u⁻¹ : K) * b, hPQ, ?_⟩
        change p.rep = _
        have hu' : (u : K) • p.rep = H.mulVec w := hu
        calc p.rep = (u⁻¹ : K) • ((u : K) • p.rep) := by
              rw [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
          _ = (u⁻¹ : K) • H.mulVec w := by rw [hu']
          _ = (u⁻¹ : K) • (a • colVec H P + b • colVec H Q) := by rw [hEq]
          _ = ((u⁻¹ : K) * a) • colVec H P + ((u⁻¹ : K) * b) • colVec H Q := by
              rw [smul_add, smul_smul, smul_smul]
      omega
  have hprop_sub : proposedWords (LinearMap.ker H.mulVecLin) Cext ⊆
      deepHoles (LinearMap.ker H.mulVecLin) := by
    intro w hw
    unfold proposedWords at hw
    have hw' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨mem_univ _, ?_⟩
    unfold IsDeepHole
    rw [hρ]
    exact le_antisymm (hle3 w) (hdist w hw'.1 hw'.2)
  have hdh_eq : deepHoles (LinearMap.ker H.mulVecLin) =
      @Finset.filter (AffinePt W → K)
        (fun w => ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR4 H)
        (Classical.decPred _) Finset.univ := by
    ext w
    unfold deepHoles
    rw [@Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _)]
    simp [hdh_iff]
  have hdh_card : (deepHoles (LinearMap.ker H.mulVecLin)).card =
      (avoidingPointsR4 H).card * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 4) := by
    rw [hdh_eq]
    exact card_words_mapping_to_projSet (by omega) H hsurj (avoidingPointsR4 H)
  have hM4_ge1 : 1 ≤ (avoidingPointsR4 H).card := by
    have hle_dh : (proposedWords (LinearMap.ker H.mulVecLin) Cext).card ≤
        (deepHoles (LinearMap.ker H.mulVecLin)).card := card_le_card hprop_sub
    rw [hprop_card, hdh_card] at hle_dh
    have hpos_fac : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 4) :=
      Nat.mul_pos (by omega) (by positivity)
    by_contra h0
    have hz : (avoidingPointsR4 H).card = 0 := by omega
    rw [hz] at hle_dh
    simp at hle_dh
    omega
  have hmissed_card : (deepHoles (LinearMap.ker H.mulVecLin) \
        proposedWords (LinearMap.ker H.mulVecLin) Cext).card =
      ((avoidingPointsR4 H).card - 1) * (Fintype.card K - 1) *
        Fintype.card K ^ (Fintype.card (AffinePt W) - 4) := by
    rw [Finset.card_sdiff_of_subset hprop_sub, hdh_card, hprop_card]
    have hmul : ((avoidingPointsR4 H).card - 1) * (Fintype.card K - 1) *
          Fintype.card K ^ (Fintype.card (AffinePt W) - 4) +
        (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 4) =
        (avoidingPointsR4 H).card * (Fintype.card K - 1) *
          Fintype.card K ^ (Fintype.card (AffinePt W) - 4) := by
      calc ((avoidingPointsR4 H).card - 1) * (Fintype.card K - 1) *
              Fintype.card K ^ (Fintype.card (AffinePt W) - 4) +
            (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 4)
          = (((avoidingPointsR4 H).card - 1) + 1) *
              ((Fintype.card K - 1) * Fintype.card K ^ (Fintype.card (AffinePt W) - 4)) := by ring
        _ = (avoidingPointsR4 H).card * (Fintype.card K - 1) *
              Fintype.card K ^ (Fintype.card (AffinePt W) - 4) := by
            rw [Nat.sub_add_cancel hM4_ge1]; ring
    omega
  exact ⟨hρ, hdh_iff, hprop_sub, hdh_card, hmissed_card⟩

end RedundancyFour

end EllipticCurveDeepHoles
