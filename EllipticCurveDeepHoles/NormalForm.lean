/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.EllipticCodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Arbitrary Weierstrass equations, and the failure of the conjecture

Section 1 of the written proof completes the square in a Weierstrass equation. Over a field of odd
characteristic, `evalCode_squareForm` shows that this only relabels the coordinates of the codes
`C_L(D, jO)`. `conjecture_fails` then states the failure of Conjecture 1.4 at `k = 2`, `k = n - 3`
and, under the cited `HasseBound`, `k = n - 4`, for every smooth Weierstrass curve with `O` at
infinity and `n ≥ q + 3` affine points.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine


namespace EllipticCurveDeepHoles

section Relabel

variable {ι ι' K : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq ι] [DecidableEq ι'] [Fintype K] in
/-- Relabelling coordinates by a bijection keeps the distance to a code. -/
lemma codeDist_relabel (e : ι ≃ ι') {C : Submodule K (ι → K)} {C' : Submodule K (ι' → K)}
    (h : ∀ w, w ∈ C' ↔ w ∘ e ∈ C) (w : ι' → K) : codeDist C (w ∘ e) = codeDist C' w := by
  have hd : ∀ u v : ι' → K, hammingDist (u ∘ e) (v ∘ e) = hammingDist u v := by
    intro u v
    unfold hammingDist
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact e.injective hij
    · intro j hj
      refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
      simpa using (Finset.mem_filter.mp hj).2
  apply le_antisymm
  · rw [le_codeDist_iff]
    intro c hc
    rw [← hd]
    exact codeDist_le_of_mem ((h c).mp hc)
  · rw [le_codeDist_iff]
    intro c hc
    have e1 : c = (c ∘ e.symm) ∘ e := by ext i; simp
    rw [e1, hd]
    exact codeDist_le_of_mem ((h _).mpr (by rwa [← e1]))

lemma isDeepHole_relabel (e : ι ≃ ι') {C : Submodule K (ι → K)} {C' : Submodule K (ι' → K)}
    (h : ∀ w, w ∈ C' ↔ w ∘ e ∈ C) (w : ι' → K) : IsDeepHole C (w ∘ e) ↔ IsDeepHole C' w := by
  have hr : coveringRadius C = coveringRadius C' := by
    apply le_antisymm
    · rw [coveringRadius_le_iff]
      intro u
      have e1 : u = (u ∘ e.symm) ∘ e := by ext i; simp
      rw [e1, codeDist_relabel e h]
      exact codeDist_le_coveringRadius _ _
    · rw [coveringRadius_le_iff]
      intro u
      rw [← codeDist_relabel e h]
      exact codeDist_le_coveringRadius _ _
  unfold IsDeepHole
  rw [codeDist_relabel e h, hr]

lemma deepHoles_eq_proposed_relabel (e : ι ≃ ι') {C D : Submodule K (ι → K)}
    {C' D' : Submodule K (ι' → K)} (hC : ∀ w, w ∈ C' ↔ w ∘ e ∈ C)
    (hD : ∀ w, w ∈ D' ↔ w ∘ e ∈ D) (h : deepHoles C = proposedWords C D) :
    deepHoles C' = proposedWords C' D' := by
  ext w
  have h1 := Finset.ext_iff.mp h (w ∘ e)
  unfold deepHoles proposedWords at h1 ⊢
  rw [@Finset.mem_filter _ _ (Classical.decPred _),
    @Finset.mem_filter _ _ (Classical.decPred _)] at h1 ⊢
  rw [isDeepHole_relabel e hC, ← hC, ← hD] at h1
  simpa using h1

end Relabel

variable {K : Type*} [Field K]

/-- The Weierstrass curve obtained from `W` by completing the square, that is, by the substitution
`y ↦ y + (a₁ x + a₃) / 2`. It is used over fields of characteristic other than two. -/
def squareForm (W : WeierstrassCurve K) : WeierstrassCurve K :=
  ⟨0, W.a₂ + (W.a₁ / 2) ^ 2, 0, W.a₄ + 2 * (W.a₁ / 2) * (W.a₃ / 2), W.a₆ + (W.a₃ / 2) ^ 2⟩

instance instIsCharNeTwoNF_squareForm (W : WeierstrassCurve K) :
    (squareForm W).IsCharNeTwoNF := ⟨rfl, rfl⟩

lemma squareForm_isElliptic (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] :
    (squareForm W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have h1 : W.a₁ = 2 * (W.a₁ / 2) := by field_simp
  have h3 : W.a₃ = 2 * (W.a₃ / 2) := by field_simp
  have h2 : (squareForm W).b₂ = W.b₂ := by
    simp only [WeierstrassCurve.b₂, squareForm]
    linear_combination -(W.a₁ + 2 * (W.a₁ / 2)) * h1
  have h4 : (squareForm W).b₄ = W.b₄ := by
    simp only [WeierstrassCurve.b₄, squareForm]
    linear_combination -W.a₃ * h1 - 2 * (W.a₁ / 2) * h3
  have h6 : (squareForm W).b₆ = W.b₆ := by
    simp only [WeierstrassCurve.b₆, squareForm]
    linear_combination -(W.a₃ + 2 * (W.a₃ / 2)) * h3
  have h8 : (squareForm W).b₈ = W.b₈ := by
    have h40 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero hodd hodd
    apply mul_left_cancel₀ h40
    rw [WeierstrassCurve.b_relation, WeierstrassCurve.b_relation, h2, h4, h6]
  have h : (squareForm W).Δ = W.Δ := by
    rw [WeierstrassCurve.Δ, WeierstrassCurve.Δ, h2, h4, h6, h8]
  rw [h]
  exact W.isUnit_Δ

variable [Fintype K]

/-- The bijection `(x, y) ↦ (x, y + (a₁ x + a₃) / 2)` from the affine points of `W` to those of
`squareForm W`. -/
def squareEquiv (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) :
    AffinePt W ≃ AffinePt (squareForm W) :=
  have key : ∀ x y : K, W.toAffine.Equation x y ↔
      (squareForm W).toAffine.Equation x (y + W.a₁ / 2 * x + W.a₃ / 2) := fun x y => by
    have h1 : W.a₁ = 2 * (W.a₁ / 2) := by field_simp
    have h3 : W.a₃ = 2 * (W.a₃ / 2) := by field_simp
    rw [equation_charNeTwo_iff (squareForm W), WeierstrassCurve.Affine.equation_iff]
    simp only [squareForm]
    generalize W.a₁ / 2 = b at *
    generalize W.a₃ / 2 = c at *
    rw [h1, h3]
    constructor <;> intro h <;> linear_combination h
  { toFun := fun P => ⟨(P.1.1, P.1.2 + W.a₁ / 2 * P.1.1 + W.a₃ / 2),
      (mem_affinePoints_iff _ _).mpr ((key _ _).mp (equation_affinePt W P))⟩
    invFun := fun P => ⟨(P.1.1, P.1.2 - W.a₁ / 2 * P.1.1 - W.a₃ / 2),
      (mem_affinePoints_iff _ _).mpr ((key _ _).mpr (by
        have h := equation_affinePt (squareForm W) P
        convert h using 1
        ring))⟩
    left_inv := fun P => Subtype.ext (Prod.ext rfl (by dsimp only; ring))
    right_inv := fun P => Subtype.ext (Prod.ext rfl (by dsimp only; ring)) }

lemma squareEquiv_val (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (P : AffinePt W) :
    (squareEquiv hodd W P).1 = (P.1.1, P.1.2 + W.a₁ / 2 * P.1.1 + W.a₃ / 2) := by
  unfold squareEquiv
  exact rfl

lemma squareEquiv_fst (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (P : AffinePt W) :
    (squareEquiv hodd W P).1.1 = P.1.1 := by
  rw [squareEquiv_val]

lemma squareEquiv_snd (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (P : AffinePt W) :
    (squareEquiv hodd W P).1.2 = P.1.2 + W.a₁ / 2 * P.1.1 + W.a₃ / 2 := by
  rw [squareEquiv_val]

omit [Fintype K] in
lemma add_mul_linear_mem_degreeLT {j : ℕ} {p q : K[X]} (hp : p ∈ degreeLT K (j / 2 + 1))
    (hq : q ∈ degreeLT K ((j - 1) / 2)) (b c : K) :
    p + q * (C b * X + C c) ∈ degreeLT K (j / 2 + 1) := by
  refine Submodule.add_mem _ hp ?_
  by_cases hq0 : q = 0
  · rw [hq0, zero_mul]; exact Submodule.zero_mem _
  · rw [mem_degreeLT] at hq ⊢
    rw [degree_eq_natDegree hq0, Nat.cast_lt] at hq
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (degree_eq_natDegree hq0).le degree_linear_le) ?_
    have : q.natDegree + 1 < j / 2 + 1 := by omega
    exact_mod_cast this

omit [Fintype K] in
lemma eval_add_mul_linear (p q : K[X]) (b c x : K) :
    (p + q * (C b * X + C c)).eval x = p.eval x + q.eval x * (b * x + c) := by
  simp

lemma evalCode_squareForm_comp (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (j : ℕ)
    {w : AffinePt (squareForm W) → K} (hw : w ∈ evalCode (squareForm W) j) :
    w ∘ squareEquiv hodd W ∈ evalCode W j := by
  obtain ⟨p, hp, q, hq, h⟩ := (mem_evalCode_iff (squareForm W) j w).mp hw
  refine (mem_evalCode_iff W j _).mpr ⟨_, add_mul_linear_mem_degreeLT hp hq (W.a₁ / 2) (W.a₃ / 2),
    q, hq, funext fun P => ?_⟩
  have alg : ∀ a b x y u v : K, a + b * (y + u * x + v) = a + b * (u * x + v) + b * y := by
    intros; ring
  have h1 : w (squareEquiv hodd W P) = p.eval (squareEquiv hodd W P).1.1 +
      q.eval (squareEquiv hodd W P).1.1 * (squareEquiv hodd W P).1.2 := congrFun h _
  rw [squareEquiv_fst, squareEquiv_snd, alg] at h1
  rw [eval_add_mul_linear]
  exact h1

lemma mem_evalCode_squareForm_of_comp (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (j : ℕ)
    {w : AffinePt (squareForm W) → K} (hw : w ∘ squareEquiv hodd W ∈ evalCode W j) :
    w ∈ evalCode (squareForm W) j := by
  obtain ⟨p, hp, q, hq, h⟩ := (mem_evalCode_iff W j _).mp hw
  refine (mem_evalCode_iff (squareForm W) j w).mpr
    ⟨_, add_mul_linear_mem_degreeLT hp hq (-(W.a₁ / 2)) (-(W.a₃ / 2)), q, hq, funext fun P => ?_⟩
  have alg : ∀ a b x y u v : K,
      a + b * y = a + b * (-u * x + -v) + b * (y + u * x + v) := by
    intros; ring
  obtain ⟨Q, rfl⟩ := (squareEquiv hodd W).surjective P
  have h1 : w (squareEquiv hodd W Q) = p.eval Q.1.1 + q.eval Q.1.1 * Q.1.2 := congrFun h Q
  rw [alg _ _ Q.1.1 Q.1.2 (W.a₁ / 2) (W.a₃ / 2)] at h1
  rw [eval_add_mul_linear, squareEquiv_fst, squareEquiv_snd]
  exact h1

/-- Completing the square carries `C_L(D, jO)` to the same code with relabelled coordinates. -/
theorem evalCode_squareForm (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) (j : ℕ)
    (w : AffinePt (squareForm W) → K) :
    w ∈ evalCode (squareForm W) j ↔ w ∘ squareEquiv hodd W ∈ evalCode W j :=
  ⟨evalCode_squareForm_comp hodd W j, mem_evalCode_squareForm_of_comp hodd W j⟩

/-- The equality `DH(C_k) = C_{k+1} \ C_k` of Conjecture 1.4 fails for `C_k = C_L(D, kO)` at `k = 2`,
at `k = n - 3` and, if `W` satisfies the cited `HasseBound`, at `k = n - 4`. Here `W` is any smooth
Weierstrass curve over a finite field of odd characteristic with point `O` at infinity and
`n ≥ q + 3` affine points. -/
theorem conjecture_fails [DecidableEq K] (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W)) :
    let n := Fintype.card (AffinePt W)
    deepHoles (evalCode W 2) ≠ proposedWords (evalCode W 2) (evalCode W 3) ∧
    deepHoles (evalCode W (n - 3)) ≠ proposedWords (evalCode W (n - 3)) (evalCode W (n - 2)) ∧
    (HasseBound W → deepHoles (evalCode W (n - 4)) ≠
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))) := by
  have := squareForm_isElliptic hodd W
  have hcard := Fintype.card_congr (squareEquiv hodd W)
  have hq := three_le_card_field hodd
  have hN' := hN
  rw [hcard] at hN'
  have key : ∀ i j, 0 < (deepHoles (evalCode (squareForm W) i) \
      proposedWords (evalCode (squareForm W) i) (evalCode (squareForm W) j)).card →
      deepHoles (evalCode W i) ≠ proposedWords (evalCode W i) (evalCode W j) := by
    intro i j hpos h
    have h1 := deepHoles_eq_proposed_relabel (squareEquiv hodd W)
      (evalCode_squareForm hodd W i) (evalCode_squareForm hodd W j) h
    rw [h1, Finset.sdiff_self] at hpos
    simp at hpos
  refine ⟨key _ _ (evalCode_dim_two hodd (squareForm W) hN').2.2.2.2.2, key _ _ ?_,
    fun hhasse => key _ _ ?_⟩
  · obtain ⟨H, hH⟩ := exists_parityCheck (squareForm W) (r := 3) (by omega) (by omega)
    rw [hcard]
    exact (evalCode_redundancy_three hodd (squareForm W) hN' H hH).2.2.2.2.2.2.2
  · obtain ⟨H, hH⟩ := exists_parityCheck (squareForm W) (r := 4) (by omega) (by omega)
    have hh : HasseBound (squareForm W) := by
      unfold HasseBound at hhasse ⊢
      rwa [← hcard]
    rw [hcard]
    exact (evalCode_redundancy_four_strict hodd (squareForm W) hN' hh H hH).2.2

end EllipticCurveDeepHoles
