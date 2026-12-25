/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EllipticCurveDeepHoles.DimTwo
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The evaluation codes `C_L(D, jO)` of a Weierstrass curve

Section 1 of the written proof for a Weierstrass curve `W` over a finite field `K`, with `D` its
set of `n` affine points and `O` its point at infinity. No theorem here assumes Riemann–Roch.

* `HasPoleBound` defines `L(jO)` in the function field, and `hasPoleBound_iff` identifies it with
  the subspace `poleSpace W j` of the coordinate ring `K[x, y]`.
* `finrank_poleSpace` proves `dim L(jO) = j` for `j ≥ 1`, and `card_zeros_le` bounds the number of
  zeros in `D` of a nonzero function of `K[x, y]` by its pole order at `O`.
* `evalCode W j` is `C_L(D, jO)`. `finrank_evalCode` proves `dim C_j = j` for `1 ≤ j < n`, and
  `codeDist_evalCode_ge` proves that a word of `C_{k+1} \ C_k` has distance at least `n - k - 1`
  from `C_k`.
* `evalCode_two` and `evalCode_three` identify `C_2` and `C_3` with the coordinate spans `codeC2 W`
  and `codeC3 W`.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

namespace EllipticCurveDeepHoles

variable {K : Type*} [Field K] [Fintype K]

lemma equation_affinePt (W : WeierstrassCurve K) (P : AffinePt W) :
    W.toAffine.Equation P.1.1 P.1.2 :=
  (mem_affinePoints_iff W P.1).mp P.2

/-- The value at `P ∈ D` of a function in the affine coordinate ring `K[x, y]` of `W`. -/
noncomputable def evalAt (W : WeierstrassCurve K) (P : AffinePt W) :
    W.toAffine.CoordinateRing →ₐ[K] K :=
  (CoordinateRing.quotientXYIdealEquiv (W' := W.toAffine) (x := P.1.1) (y := C P.1.2)
    (equation_affinePt W P)).toAlgHom.comp
    (Ideal.Quotient.mkₐ K (CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2)))

lemma evalAt_eq_zero_iff (W : WeierstrassCurve K) (P : AffinePt W)
    (f : W.toAffine.CoordinateRing) :
    evalAt W P f = 0 ↔ f ∈ CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2) := by
  unfold evalAt
  rw [AlgHom.comp_apply]
  refine (EmbeddingLike.map_eq_zero_iff (f := CoordinateRing.quotientXYIdealEquiv
    (W' := W.toAffine) (x := P.1.1) (y := C P.1.2) (equation_affinePt W P))).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem

lemma evalAt_algebraMap (W : WeierstrassCurve K) (P : AffinePt W) (p : K[X]) :
    evalAt W P (algebraMap K[X] W.toAffine.CoordinateRing p) = p.eval P.1.1 := by
  have h : (evalAt W P).toRingHom.comp (algebraMap K[X] W.toAffine.CoordinateRing) =
      evalRingHom P.1.1 := by
    apply Polynomial.ringHom_ext
    · intro a
      have h1 : algebraMap K[X] W.toAffine.CoordinateRing (C a) =
          algebraMap K W.toAffine.CoordinateRing a := rfl
      change evalAt W P (algebraMap K[X] W.toAffine.CoordinateRing (C a)) = _
      rw [h1, AlgHom.commutes]
      simp
    · have hX : evalAt W P (CoordinateRing.XClass W.toAffine P.1.1) = 0 :=
        (evalAt_eq_zero_iff W P _).mpr (Ideal.subset_span (Set.mem_insert _ _))
      have h1 : algebraMap K[X] W.toAffine.CoordinateRing X =
          CoordinateRing.XClass W.toAffine P.1.1 +
            algebraMap K W.toAffine.CoordinateRing P.1.1 := by
        have h2 : algebraMap K W.toAffine.CoordinateRing P.1.1 =
          CoordinateRing.mk W.toAffine (C (C P.1.1)) := rfl
        have h3 : algebraMap K[X] W.toAffine.CoordinateRing X =
          CoordinateRing.mk W.toAffine (C X) := rfl
        rw [h2, h3, CoordinateRing.XClass, ← map_add, ← C_add, sub_add_cancel]
      change evalAt W P (algebraMap K[X] W.toAffine.CoordinateRing X) = _
      rw [h1, map_add, hX, AlgHom.commutes]
      simp
  exact congrArg (fun g : K[X] →+* K => g p) h

lemma evalAt_Y (W : WeierstrassCurve K) (P : AffinePt W) :
    evalAt W P (CoordinateRing.mk W.toAffine Y) = P.1.2 := by
  have hY : evalAt W P (CoordinateRing.YClass W.toAffine (C P.1.2)) = 0 :=
    (evalAt_eq_zero_iff W P _).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h1 : CoordinateRing.mk W.toAffine Y = CoordinateRing.YClass W.toAffine (C P.1.2) +
      algebraMap K W.toAffine.CoordinateRing P.1.2 := by
    have h2 : algebraMap K W.toAffine.CoordinateRing P.1.2 =
      CoordinateRing.mk W.toAffine (C (C P.1.2)) := rfl
    rw [h2, CoordinateRing.YClass, ← map_add, sub_add_cancel]
  rw [h1, map_add, hY, AlgHom.commutes]
  simp

lemma evalAt_basis (W : WeierstrassCurve K) (P : AffinePt W) (p q : K[X]) :
    evalAt W P (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) =
      p.eval P.1.1 + q.eval P.1.1 * P.1.2 := by
  rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_one, mul_one,
    evalAt_algebraMap, evalAt_algebraMap, evalAt_Y]

omit [Fintype K] in
lemma natDegree_norm_le_iff (W : WeierstrassCurve K) (j : ℕ) (p q : K[X]) :
    (Algebra.norm K[X] (p • (1 : W.toAffine.CoordinateRing) +
      q • CoordinateRing.mk W.toAffine Y)).natDegree ≤ j ↔
      p ∈ degreeLT K (j / 2 + 1) ∧ q ∈ degreeLT K ((j - 1) / 2) := by
  rw [natDegree_le_iff_degree_le, CoordinateRing.degree_norm_smul_basis, max_le_iff,
    mem_degreeLT, mem_degreeLT]
  refine and_congr ?_ ?_
  · by_cases hp : p = 0
    · simp [hp]
    · rw [degree_eq_natDegree hp]
      have e : 2 • (p.natDegree : WithBot ℕ) = ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
        rw [two_nsmul, two_mul, Nat.cast_add]
      rw [e, Nat.cast_le, Nat.cast_lt, Nat.lt_add_one_iff, Nat.le_div_iff_mul_le Nat.two_pos,
        Nat.mul_comm 2]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [degree_eq_natDegree hq]
      have e : 2 • (q.natDegree : WithBot ℕ) + 3 = ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [two_nsmul, two_mul, Nat.cast_add, Nat.cast_add]; rfl
      rw [e, Nat.cast_le, Nat.cast_lt, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le Nat.two_pos,
        Nat.mul_comm 2, Nat.add_one_mul q.natDegree 2]
      exact ⟨fun h => Nat.le_sub_of_add_le (a := q.natDegree * 2 + 2) (b := 1) h,
        fun h => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h (Nat.sub_lt
          (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans h (Nat.sub_le j 1))) Nat.one_pos))⟩

omit [Fintype K] in
/-- The norm-degree bound holds for zero. -/
lemma natDegree_norm_zero_le (W : WeierstrassCurve K) (j : ℕ) :
    (Algebra.norm K[X] (0 : W.toAffine.CoordinateRing)).natDegree ≤ j := by
  rw [← zero_add (0 : W.toAffine.CoordinateRing)]
  have h := (natDegree_norm_le_iff W j 0 0).mpr ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  simpa using h

omit [Fintype K] in
/-- The norm-degree bound is closed under addition. -/
lemma natDegree_norm_add_le (W : WeierstrassCurve K) (j : ℕ) {f g : W.toAffine.CoordinateRing}
    (hf : (Algebra.norm K[X] f).natDegree ≤ j) (hg : (Algebra.norm K[X] g).natDegree ≤ j) :
    (Algebra.norm K[X] (f + g)).natDegree ≤ j := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  obtain ⟨p', q', rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  have h1 := (natDegree_norm_le_iff W j p q).mp hf
  have h2 := (natDegree_norm_le_iff W j p' q').mp hg
  have h3 := (natDegree_norm_le_iff W j (p + p') (q + q')).mpr
    ⟨Submodule.add_mem _ h1.1 h2.1, Submodule.add_mem _ h1.2 h2.2⟩
  have e : p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y +
      (p' • (1 : W.toAffine.CoordinateRing) + q' • CoordinateRing.mk W.toAffine Y) =
      (p + p') • (1 : W.toAffine.CoordinateRing) +
        (q + q') • CoordinateRing.mk W.toAffine Y := by
    rw [add_smul, add_smul, add_add_add_comm]
  rw [e]
  exact h3

omit [Fintype K] in
/-- The norm-degree bound is closed under scalar multiples. -/
lemma natDegree_norm_smul_le (W : WeierstrassCurve K) (j : ℕ) (a : K)
    {f : W.toAffine.CoordinateRing} (hf : (Algebra.norm K[X] f).natDegree ≤ j) :
    (Algebra.norm K[X] (a • f)).natDegree ≤ j := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have h1 := (natDegree_norm_le_iff W j p q).mp hf
  have h3 := (natDegree_norm_le_iff W j (a • p) (a • q)).mpr
    ⟨Submodule.smul_mem _ a h1.1, Submodule.smul_mem _ a h1.2⟩
  rw [smul_add, ← smul_assoc, ← smul_assoc]
  exact h3

/-- The Riemann–Roch space `L(jO)` of a Weierstrass curve `W` with point `O` at infinity, as a
subspace of the affine coordinate ring `K[x, y]`. A function without poles away from `O` lies in
`K[x, y]`, and its pole order at `O` is the degree of its norm to `K[x]`, which is `2` for `x` and
`3` for `y`. `hasPoleBound_iff` compares this with the definition in the function field. -/
noncomputable def poleSpace (W : WeierstrassCurve K) (j : ℕ) :
    Submodule K W.toAffine.CoordinateRing where
  carrier := {f | (Algebra.norm K[X] f).natDegree ≤ j}
  zero_mem' := natDegree_norm_zero_le W j
  add_mem' := fun hf hg => natDegree_norm_add_le W j hf hg
  smul_mem' := fun a _ hf => natDegree_norm_smul_le W j a hf

omit [Fintype K] in
lemma mem_poleSpace_iff (W : WeierstrassCurve K) (j : ℕ) (f : W.toAffine.CoordinateRing) :
    f ∈ poleSpace W j ↔ (Algebra.norm K[X] f).natDegree ≤ j := Iff.rfl

omit [Fintype K] in
lemma mem_poleSpace_basis_iff (W : WeierstrassCurve K) (j : ℕ) (p q : K[X]) :
    p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y ∈ poleSpace W j ↔
      p ∈ degreeLT K (j / 2 + 1) ∧ q ∈ degreeLT K ((j - 1) / 2) :=
  natDegree_norm_le_iff W j p q

/-- The evaluation map `f ↦ (f(P))_{P ∈ D}`. -/
noncomputable def evalMap (W : WeierstrassCurve K) :
    W.toAffine.CoordinateRing →ₗ[K] (AffinePt W → K) :=
  LinearMap.pi fun P => (evalAt W P).toLinearMap

lemma evalMap_apply (W : WeierstrassCurve K) (f : W.toAffine.CoordinateRing) (P : AffinePt W) :
    evalMap W f P = evalAt W P f := rfl

/-- The evaluation code `C_j = C_L(D, jO) = {(f(P))_{P ∈ D} : f ∈ L(jO)}` on the affine points
`D` of `W`, for the point `O` at infinity. -/
noncomputable def evalCode (W : WeierstrassCurve K) (j : ℕ) : Submodule K (AffinePt W → K) :=
  (poleSpace W j).map (evalMap W)

/-- The words of `C_j` in coordinates, used to compare `C_2` and `C_3` with `codeC2` and `codeC3`
and to pass to another Weierstrass equation. -/
lemma mem_evalCode_iff (W : WeierstrassCurve K) (j : ℕ) (w : AffinePt W → K) :
    w ∈ evalCode W j ↔ ∃ p ∈ degreeLT K (j / 2 + 1), ∃ q ∈ degreeLT K ((j - 1) / 2),
      w = fun P => p.eval P.1.1 + q.eval P.1.1 * P.1.2 := by
  unfold evalCode
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    obtain ⟨hp, hq⟩ := (mem_poleSpace_basis_iff W j p q).mp hf
    exact ⟨p, hp, q, hq, funext fun P => evalAt_basis W P p q⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨_, (mem_poleSpace_basis_iff W j p q).mpr ⟨hp, hq⟩,
      funext fun P => evalAt_basis W P p q⟩

lemma XYIdeal_isMaximal (W : WeierstrassCurve K) (P : AffinePt W) :
    (CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2)).IsMaximal := by
  have h : CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2) =
      RingHom.ker (evalAt W P).toRingHom := by
    ext f
    exact (evalAt_eq_zero_iff W P f).symm
  rw [h]
  refine RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap K _ a, ?_⟩
  exact (evalAt W P).commutes a

lemma XYIdeal_injective (W : WeierstrassCurve K) {P Q : AffinePt W}
    (h : CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2) =
      CoordinateRing.XYIdeal W.toAffine Q.1.1 (C Q.1.2)) : P = Q := by
  have key : ∀ f, evalAt W P f = 0 ↔ evalAt W Q f = 0 := fun f => by
    rw [evalAt_eq_zero_iff, evalAt_eq_zero_iff, h]
  have hx := (key (algebraMap K[X] _ (X - C P.1.1))).mp (by rw [evalAt_algebraMap]; simp)
  have hy := (key (CoordinateRing.mk W.toAffine Y - algebraMap K _ P.1.2)).mp (by
    rw [map_sub, evalAt_Y, AlgHom.commutes]; simp)
  rw [evalAt_algebraMap] at hx
  rw [map_sub, evalAt_Y, AlgHom.commutes] at hy
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simpa [sub_eq_zero, eq_comm] using hx
  · simpa [sub_eq_zero, eq_comm] using hy

lemma XYIdeal_pairwise_isCoprime (W : WeierstrassCurve K) :
    Pairwise (Function.onFun IsCoprime
      fun P : AffinePt W => CoordinateRing.XYIdeal W.toAffine P.1.1 (C P.1.2)) := by
  intro P Q hPQ
  have := XYIdeal_isMaximal W P
  have := XYIdeal_isMaximal W Q
  exact Ideal.isCoprime_of_isMaximal fun h => hPQ (XYIdeal_injective W h)

lemma evalMap_surjective (W : WeierstrassCurve K) : Function.Surjective (evalMap W) := by
  intro w
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal (XYIdeal_pairwise_isCoprime W)
    (fun P => algebraMap K W.toAffine.CoordinateRing (w P))
  refine ⟨f, funext fun P => ?_⟩
  have h := (evalAt_eq_zero_iff W P _).mpr (hf P)
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h

omit [Fintype K] in
lemma finite_quotient_span (W : WeierstrassCurve K) {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    Module.Finite K (W.toAffine.CoordinateRing ⧸ Ideal.span {f}) := by
  have h : Ideal.span {f} ≠ ⊥ := by simpa using hf
  have hi : ∀ i, Module.Finite K (K[X] ⧸ Ideal.span
      {Ideal.smithCoeffs (CoordinateRing.basis W.toAffine) (Ideal.span {f}) h i}) := fun i =>
    PowerBasis.finite <| AdjoinRoot.powerBasis <| Ideal.smithCoeffs_ne_zero _ _ h i
  exact Module.Finite.equiv
    (Ideal.quotientEquivDirectSum K (CoordinateRing.basis W.toAffine) h).symm

/-- The evaluation map restricted to a finite set `S` of points of `D`. -/
noncomputable def evalOn (W : WeierstrassCurve K) (S : Finset (AffinePt W)) :
    W.toAffine.CoordinateRing →ₗ[K] (S → K) :=
  (LinearMap.funLeft K K (Subtype.val : S → AffinePt W)).comp (evalMap W)

lemma evalOn_surjective (W : WeierstrassCurve K) (S : Finset (AffinePt W)) :
    Function.Surjective (evalOn W S) :=
  (LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective).comp
    (evalMap_surjective W)

lemma mem_ker_evalOn (W : WeierstrassCurve K) (S : Finset (AffinePt W))
    (f : W.toAffine.CoordinateRing) :
    f ∈ LinearMap.ker (evalOn W S) ↔ ∀ P ∈ S, evalAt W P f = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h P hP
    exact congrFun h ⟨P, hP⟩
  · intro h
    exact funext fun P => h P.1 P.2

/-- The zero bound of Section 1 of the written proof. The second part, for a function with as many
zeros as its pole order allows, replaces the statement that such a function has divisor
`∑_{P ∈ S} (P) - |S| (O)` in Section 3. -/
lemma card_zeros_le (W : WeierstrassCurve K) {f : W.toAffine.CoordinateRing} (hf : f ≠ 0)
    {S : Finset (AffinePt W)} (hS : ∀ P ∈ S, evalAt W P f = 0) :
    S.card ≤ (Algebra.norm K[X] f).natDegree ∧
    ((Algebra.norm K[X] f).natDegree = S.card →
      ∀ g, (∀ P ∈ S, evalAt W P g = 0) → g ∈ Ideal.span {f}) := by
  have := finite_quotient_span W hf
  have hle : (Ideal.span {f}).restrictScalars K ≤ LinearMap.ker (evalOn W S) := by
    intro g hg
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hg
    rw [mem_ker_evalOn]
    intro P hP
    rw [map_mul, hS P hP, mul_zero]
  let φ : (W.toAffine.CoordinateRing ⧸ Ideal.span {f}) →ₗ[K] (S → K) :=
    ((Ideal.span {f}).restrictScalars K).liftQ (evalOn W S) hle
  have hφ : Function.Surjective φ := by
    intro w
    obtain ⟨g, hg⟩ := evalOn_surjective W S w
    exact ⟨Ideal.Quotient.mk _ g, hg⟩
  have hfin := finrank_quotient_span_eq_natDegree_norm (F := K)
    (CoordinateRing.basis W.toAffine) hf
  have hcard : Module.finrank K (S → K) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  constructor
  · rw [← hfin, ← hcard]
    exact LinearMap.finrank_le_finrank_of_surjective hφ
  · intro heq g hg
    have hinj : Function.Injective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hfin, hcard, heq])).mpr hφ
    have h0 : φ (Ideal.Quotient.mk _ g) = φ 0 := by
      rw [map_zero]
      exact (mem_ker_evalOn W S g).mpr hg
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)

section FunctionField

omit [Fintype K]

/-- `div(f) + jO ≥ 0`, or `f = 0`, for a rational function `f` on a smooth Weierstrass curve `W`
with point `O` at infinity. The first condition says that `f` is regular at every closed point other
than `O`, that is, `f` is a quotient `a / b` with `b` nonzero at that point. The second bounds the
pole order at `O`, which is the pole order of `a` minus that of `b`. -/
def HasPoleBound (W : WeierstrassCurve K) (j : ℕ) (f : W.toAffine.FunctionField) : Prop :=
  (∀ M : Ideal W.toAffine.CoordinateRing, M.IsMaximal → ∃ a b : W.toAffine.CoordinateRing,
    b ∉ M ∧ f * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a) ∧
  ∃ a b : W.toAffine.CoordinateRing, b ≠ 0 ∧
    f * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a ∧
    (Algebra.norm K[X] a).natDegree ≤ (Algebra.norm K[X] b).natDegree + j

lemma natDegree_norm_mul (W : WeierstrassCurve K) {a b : W.toAffine.CoordinateRing}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Algebra.norm K[X] (a * b)).natDegree =
      (Algebra.norm K[X] a).natDegree + (Algebra.norm K[X] b).natDegree := by
  rw [map_mul, natDegree_mul]
  · exact (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).mpr ha
  · exact (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).mpr hb

/-- The space `L(jO)` defined in the function field is the subspace `poleSpace W j` of the
coordinate ring. -/
theorem hasPoleBound_iff (W : WeierstrassCurve K) (j : ℕ) (f : W.toAffine.FunctionField) :
    HasPoleBound W j f ↔ ∃ g ∈ poleSpace W j, algebraMap _ W.toAffine.FunctionField g = f := by
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  constructor
  · rintro ⟨hreg, a, b, hb, hab, hdeg⟩
    let I : Ideal W.toAffine.CoordinateRing :=
      { carrier := {b | ∃ a : W.toAffine.CoordinateRing,
          f * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro x y ⟨a, ha⟩ ⟨a', ha'⟩
          exact ⟨a + a', by rw [map_add, mul_add, ha, ha', map_add]⟩
        smul_mem' := by
          rintro c x ⟨a, ha⟩
          exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ← ha]; ring⟩ }
    have hI : I = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      obtain ⟨a, b, hbM, h⟩ := hreg M hM
      exact hbM (hIM ⟨a, h⟩)
    obtain ⟨g, hg⟩ : (1 : W.toAffine.CoordinateRing) ∈ I := by rw [hI]; trivial
    rw [map_one, mul_one] at hg
    refine ⟨g, ?_, hg.symm⟩
    rw [mem_poleSpace_iff]
    have hgb : g * b = a := hinj (by rw [map_mul, ← hg, hab])
    by_cases hg0 : g = 0
    · rw [hg0]
      exact (poleSpace W j).zero_mem
    · rw [← hgb, natDegree_norm_mul W hg0 hb] at hdeg
      omega
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun M hM => ⟨g, 1, fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr h), by simp⟩,
      g, 1, one_ne_zero, by simp, ?_⟩
    exact le_add_left hg

/-- The pole order of `x` at infinity, from Section 1 of the written proof. -/
lemma natDegree_norm_coordinate_x (W : WeierstrassCurve K) :
    (Algebra.norm K[X] (algebraMap K[X] W.toAffine.CoordinateRing X)).natDegree = 2 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) (X : K[X]) 0
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one, degree_X, degree_zero] at h
  exact natDegree_eq_of_degree_eq_some (h.trans (by rfl))

/-- The pole order of `y` at infinity, from Section 1 of the written proof. -/
lemma natDegree_norm_coordinate_y (W : WeierstrassCurve K) :
    (Algebra.norm K[X] (CoordinateRing.mk W.toAffine Y)).natDegree = 3 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) (0 : K[X]) 1
  rw [zero_smul, zero_add, one_smul, degree_one, degree_zero] at h
  exact natDegree_eq_of_degree_eq_some (h.trans (by rfl))

/-- The `K`-linear map `(p, q) ↦ p(x) + q(x) y`. -/
noncomputable def basisMap (W : WeierstrassCurve K) :
    (K[X] × K[X]) →ₗ[K] W.toAffine.CoordinateRing :=
  ((LinearMap.toSpanSingleton K[X] W.toAffine.CoordinateRing 1).coprod
    (LinearMap.toSpanSingleton K[X] W.toAffine.CoordinateRing
      (CoordinateRing.mk W.toAffine Y))).restrictScalars K

lemma basisMap_apply (W : WeierstrassCurve K) (p q : K[X]) :
    basisMap W (p, q) = p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y :=
  rfl

lemma basisMap_injective (W : WeierstrassCurve K) : Function.Injective (basisMap W) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨p, q⟩ h
  obtain ⟨rfl, rfl⟩ := CoordinateRing.smul_basis_eq_zero h
  rfl

/-- `dim L(jO) = j` for `j ≥ 1`. -/
theorem finrank_poleSpace (W : WeierstrassCurve K) {j : ℕ} (hj : 1 ≤ j) :
    Module.finrank K (poleSpace W j) = j := by
  have h : poleSpace W j =
      ((degreeLT K (j / 2 + 1)).prod (degreeLT K ((j - 1) / 2))).map (basisMap W) := by
    ext f
    rw [Submodule.mem_map]
    constructor
    · intro hf
      obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
      exact ⟨(p, q), (mem_poleSpace_basis_iff W j p q).mp hf, rfl⟩
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact (mem_poleSpace_basis_iff W j p q).mpr hpq
  have h1 : ∀ m, Module.Finite K (degreeLT K m) := fun m =>
    Module.Finite.equiv (degreeLTEquiv K m).symm
  rw [h, ← (Submodule.equivMapOfInjective _ (basisMap_injective W) _).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq]
  rw [Module.finrank_prod, (degreeLTEquiv K _).finrank_eq, (degreeLTEquiv K _).finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun]
  omega

/-- `1, x` span `L(2O)`. -/
theorem poleSpace_two (W : WeierstrassCurve K) :
    poleSpace W 2 = Submodule.span K {1, algebraMap K[X] W.toAffine.CoordinateRing X} := by
  ext f
  rw [Submodule.mem_span_pair]
  constructor
  · intro hf
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    obtain ⟨hp, hq⟩ := (mem_poleSpace_basis_iff W 2 p q).mp hf
    have hq0 : q = 0 := by simpa [mem_degreeLT] using hq
    obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one
      (natDegree_le_of_degree_le (Order.le_of_lt_succ (mem_degreeLT.mp hp)))
    refine ⟨b, a, ?_⟩
    rw [hq0, zero_smul, add_zero, ← algebraMap_smul K[X] b, ← algebraMap_smul K[X] a,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← map_mul, mul_one, mul_one, ← map_add,
      add_comm]
    rfl
  · rintro ⟨a, b, rfl⟩
    refine Submodule.add_mem _ (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_)
    · rw [mem_poleSpace_iff, map_one]; simp
    · rw [mem_poleSpace_iff, natDegree_norm_coordinate_x]

/-- `1, x, y` span `L(3O)`. -/
theorem poleSpace_three (W : WeierstrassCurve K) :
    poleSpace W 3 = Submodule.span K
      {CoordinateRing.mk W.toAffine Y, 1, algebraMap K[X] W.toAffine.CoordinateRing X} := by
  ext f
  rw [Submodule.mem_span_insert, ← poleSpace_two]
  constructor
  · intro hf
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    obtain ⟨hp, hq⟩ := (mem_poleSpace_basis_iff W 3 p q).mp hf
    obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨_, eq_C_of_degree_le_zero (Order.le_of_lt_succ (mem_degreeLT.mp hq))⟩
    refine ⟨c, p • 1, ?_, ?_⟩
    · have h := (mem_poleSpace_basis_iff W 2 p 0).mpr ⟨hp, Submodule.zero_mem _⟩
      rwa [zero_smul, add_zero] at h
    · rw [add_comm, ← algebraMap_smul K[X] c]; rfl
  · rintro ⟨c, g, hg, rfl⟩
    refine Submodule.add_mem _ (Submodule.smul_mem _ c ?_) ?_
    · rw [mem_poleSpace_iff, natDegree_norm_coordinate_y]
    · exact le_trans hg (Nat.le_succ 2)

end FunctionField

lemma eq_zero_of_card_zeros_gt (W : WeierstrassCurve K) {j : ℕ} {f : W.toAffine.CoordinateRing}
    (hf : f ∈ poleSpace W j) {S : Finset (AffinePt W)} (hS : ∀ P ∈ S, evalAt W P f = 0)
    (hj : j < S.card) : f = 0 := by
  by_contra h
  have h1 := (card_zeros_le W h hS).1
  have h2 := (mem_poleSpace_iff W j f).mp hf
  omega

/-- Evaluation is injective on `L(jO)` for `j < n`. -/
lemma evalMap_injOn_poleSpace (W : WeierstrassCurve K) {j : ℕ}
    (hj : j < Fintype.card (AffinePt W)) {f g : W.toAffine.CoordinateRing}
    (hf : f ∈ poleSpace W j) (hg : g ∈ poleSpace W j) (h : evalMap W f = evalMap W g) :
    f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_card_zeros_gt W (Submodule.sub_mem _ hf hg) (S := Finset.univ)
    (fun P _ => ?_) (by rwa [Finset.card_univ])
  rw [map_sub, sub_eq_zero]
  exact congrFun h P

/-- `dim C_j = j` for `1 ≤ j < n`. -/
theorem finrank_evalCode (W : WeierstrassCurve K) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j < Fintype.card (AffinePt W)) : Module.finrank K (evalCode W j) = j := by
  have h : evalCode W j = LinearMap.range ((evalMap W).domRestrict (poleSpace W j)) := by
    rw [LinearMap.range_domRestrict]; rfl
  rw [h, LinearMap.finrank_range_of_inj, finrank_poleSpace W hj]
  intro f g hfg
  exact Subtype.ext (evalMap_injOn_poleSpace W hjn f.2 g.2 hfg)

lemma evalCode_mono (W : WeierstrassCurve K) {i j : ℕ} (h : i ≤ j) :
    evalCode W i ≤ evalCode W j :=
  Submodule.map_mono fun _ hf => le_trans hf h

/-- Two distinct words of `C_j` differ in at least `n - j` coordinates. -/
theorem hammingDist_evalCode_ge (W : WeierstrassCurve K) [DecidableEq K] {j : ℕ}
    {u v : AffinePt W → K} (hu : u ∈ evalCode W j) (hv : v ∈ evalCode W j) (huv : u ≠ v) :
    Fintype.card (AffinePt W) - j ≤ hammingDist u v := by
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨g, hg, rfl⟩ := hv
  have hne : f - g ≠ 0 := fun h => huv (by rw [sub_eq_zero.mp h])
  have hz := (card_zeros_le W hne
    (S := Finset.univ.filter fun P => evalMap W f P = evalMap W g P) (fun P hP => by
      rw [map_sub, sub_eq_zero]
      exact (Finset.mem_filter.mp hP).2)).1
  have hd := (mem_poleSpace_iff W j _).mp (Submodule.sub_mem _ hf hg)
  have h := hammingDist_eq_card_sub_agree (evalMap W f) (evalMap W g)
  omega

/-- Every word of `C_{k+1} \ C_k` has distance at least `n - k - 1` from `C_k`. -/
theorem codeDist_evalCode_ge (W : WeierstrassCurve K) [DecidableEq K] {k : ℕ}
    {w : AffinePt W → K} (hw : w ∈ evalCode W (k + 1)) (hw' : w ∉ evalCode W k) :
    Fintype.card (AffinePt W) - k - 1 ≤ codeDist (evalCode W k) w := by
  rw [le_codeDist_iff]
  intro c hc
  have h := hammingDist_evalCode_ge W hw (evalCode_mono W k.le_succ hc)
    (fun h => hw' (h ▸ hc))
  omega

/-- `C_L(D, 2O)` is the coordinate span `span{1, x}` of `C1` and `C2`. -/
theorem evalCode_two (W : WeierstrassCurve K) : evalCode W 2 = codeC2 W := by
  ext w
  rw [mem_evalCode_iff, mem_codeC2_iff]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    have hq0 : q = 0 := by simpa [mem_degreeLT] using hq
    obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one
      (natDegree_le_of_degree_le (by
        have := mem_degreeLT.mp hp
        exact Order.le_of_lt_succ this))
    exact ⟨b, a, by ext P; simp [hq0, add_comm]⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨C b * X + C a, ?_, 0, Submodule.zero_mem _, by ext P; simp [add_comm]⟩
    rw [mem_degreeLT]
    exact lt_of_le_of_lt degree_linear_le (by exact_mod_cast Nat.lt_succ_self 1)

/-- `C_L(D, 3O)` is the coordinate span `span{1, x, y}` of `C1` and `C2`. -/
theorem evalCode_three (W : WeierstrassCurve K) : evalCode W 3 = codeC3 W := by
  ext w
  rw [mem_evalCode_iff, mem_codeC3_iff]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨_, eq_C_of_degree_le_zero (Order.le_of_lt_succ (mem_degreeLT.mp hq))⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one
      (natDegree_le_of_degree_le (Order.le_of_lt_succ (mem_degreeLT.mp hp)))
    exact ⟨b, a, c, by ext P; simp [add_comm]⟩
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨C b * X + C a, ?_, C c, ?_, by ext P; simp [add_comm]⟩
    · rw [mem_degreeLT]
      exact lt_of_le_of_lt degree_linear_le (by exact_mod_cast Nat.lt_succ_self 1)
    · rw [mem_degreeLT]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.lt_succ_self 0)

end EllipticCurveDeepHoles
