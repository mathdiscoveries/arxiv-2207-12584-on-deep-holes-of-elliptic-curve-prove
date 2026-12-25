/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Counterexamples and Deep-Hole Classifications for Elliptic Curve Codes

Formal specification and all 9 compared theorems (`C1`–`C9`) addressing Conjecture 1.4
of Jun Zhang and Daqing Wan (*On Deep Holes of Elliptic Curve Codes*, `arXiv:2207.12584v1`,
*IEEE Trans. Inf. Theory* 69(7), 2023, `doi:10.1109/TIT.2023.3257320`): unconditional
dimension `k = 2` refutation for coordinate spans `C₂ = span{1, x}` vs. `C₃ = span{1, x, y}`
across every smooth `char ≠ 2` normal-form odd-characteristic elliptic curve with `n ≥ q + 3`
(`N = |E(F_q)| ≥ q + 4`, `C1`–`C2`), conditional general parity-check matrix / projective-syndrome
classifications at redundancies `r = n - k ∈ {3, 4}` (`C3`–`C4`), the exact group formula
`M₄ = quarticFormula W` (`C5`, conditional on `n ≥ 3`, 3-column independence, and the
criterion `CoplanarQuadrupleCriterion` on `H`), and the group-formula bounds `1 < Φ(E)` and
`|Φ(E) - (5/8) q³| ≤ 16 q^(5/2)` for `Φ(E) = quarticFormula W` on smooth `char ≠ 2`
normal-form odd-characteristic elliptic curves with `n ≥ q + 3` (`N ≥ q + 4`) satisfying
atomic `HasseBound` (`C6`–`C7`, transferring to `M₄` under `C5`'s hypotheses). For the
evaluation code `C_L(D, (n - 4) O)` with `O` at infinity, `C8` proves the group formula and the
deep-hole counts with no cited hypothesis, and `C9` proves the failure of the conjecture under
`HasseBound`. The library also proves, as supporting theorems outside this comparison, that
`C₂, C₃` are the codes `C_L(D, 2O), C_L(D, 3O)` and that `C3` applies to `C_L(D, (n - 3) O)`. The choice of a Weierstrass equation with a given rational point
at infinity is classical and is not formalized.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace EllipticCurveDeepHoles

/-- The finite set of affine rational points `D = E(K) \ {O}` on a Weierstrass curve `W`. -/
noncomputable def affinePoints {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) : Finset (K × K) :=
  @Finset.filter (K × K) (fun p => W.toAffine.Equation p.1 p.2)
    (Classical.decPred _) Finset.univ

/-- The finite subtype of affine rational points `D = E(K) \ {O}` on `W`. -/
abbrev AffinePt {K : Type*} [Field K] [Fintype K] (W : WeierstrassCurve K) : Type _ :=
  { p : K × K // p ∈ affinePoints W }

/-- Embed an affine point of an elliptic curve `W` into its additive group `W.toAffine.Point`. -/
def toPoint {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : AffinePt W) : W.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk ((@Finset.mem_filter (K × K)
    (fun p => W.toAffine.Equation p.1 p.2) (Classical.decPred _) Finset.univ P.1).mp P.2).2

/-- The finite set of all rational points `E(K) = D ∪ {O}` in `W.toAffine.Point`. -/
noncomputable def allPoints {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] : Finset W.toAffine.Point :=
  letI : DecidableEq W.toAffine.Point := Classical.decEq _
  letI : DecidableEq K := Classical.decEq _
  insert 0 ((Finset.univ : Finset (AffinePt W)).image (toPoint W))

/-- Hamming distance from a received word `w` to a linear code `C`. -/
noncomputable def codeDist {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (C : Submodule K (ι → K)) (w : ι → K) : ℕ :=
  sInf { d : ℕ | ∃ c ∈ C, hammingDist w c = d }

/-- Covering radius of a linear code `C` over a finite field `K`. -/
noncomputable def coveringRadius {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] (C : Submodule K (ι → K)) : ℕ :=
  Finset.univ.sup (codeDist C)

/-- A word `w` is a deep hole of `C` when its distance to `C` attains the covering radius. -/
def IsDeepHole {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] (C : Submodule K (ι → K)) (w : ι → K) : Prop :=
  codeDist C w = coveringRadius C

/-- The finite set of all deep holes of a linear code `C`. -/
noncomputable def deepHoles {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] (C : Submodule K (ι → K)) : Finset (ι → K) :=
  @Finset.filter (ι → K) (fun w => IsDeepHole C w) (Classical.decPred _) Finset.univ

/-- The proposed deep-hole set `C_ext \ C` for an ambient code `C_ext` containing `C`. -/
noncomputable def proposedWords {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] (C Cext : Submodule K (ι → K)) : Finset (ι → K) :=
  @Finset.filter (ι → K) (fun w => w ∈ Cext ∧ w ∉ C) (Classical.decPred _) Finset.univ

/-- The evaluation code `C₂ = span{1, x}` on `D`. -/
def codeC2 {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) : Submodule K (AffinePt W → K) :=
  Submodule.span K {(fun _ : AffinePt W => (1 : K)), (fun P : AffinePt W => P.1.1)}

/-- The evaluation code `C₃ = span{1, x, y}` on `D`. -/
def codeC3 {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) : Submodule K (AffinePt W → K) :=
  Submodule.span K
    {(fun _ : AffinePt W => (1 : K)), (fun P : AffinePt W => P.1.1), (fun P : AffinePt W => P.1.2)}

/-- Abscissas `x ∈ K` having two distinct affine points in `D = AffinePt W`. -/
noncomputable def pairedAbscissas {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) : Finset K :=
  Finset.univ.filter (fun x : K =>
    ((Finset.univ : Finset (AffinePt W)).filter (fun P => P.1.1 = x)).card = 2)

/-- Fiber-signed evaluation word `(a + b x(P) + c ε_{x(P)} y(P))_{P ∈ D}`. -/
def signWord {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) (a b c : K) (ε : K → Bool) : AffinePt W → K :=
  fun P => a + b * P.1.1 + c * (if ε P.1.1 then (1 : K) else -1) * P.1.2

/-- The fiber-sign family of words with `c ≠ 0` and sign `1` outside `pairedAbscissas W`. -/
noncomputable def signFamily {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) : Finset (AffinePt W → K) :=
  @Finset.filter (AffinePt W → K)
    (fun w => ∃ (a b c : K) (ε : K → Bool),
      c ≠ 0 ∧ (∀ x ∉ pairedAbscissas W, ε x = true) ∧ w = signWord W a b c ε)
    (Classical.decPred _) Finset.univ

/-- The explicit ternary curve `y² = x³ - x + 1` over `ZMod 3`. -/
def ternaryCurve : WeierstrassCurve (ZMod 3) :=
  ⟨0, 0, 0, -1, 1⟩

/-- The six affine coordinates of `ternaryCurve` in lexicographic order using `0, 1, 2`. -/
def ternaryCoords : Fin 6 → ZMod 3 × ZMod 3 :=
  ![(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]

/-- The explicit missed deep-hole word `(2, 1, 1, 2, 1, 2)` on `ternaryCurve`. -/
def ternaryWitness : AffinePt ternaryCurve → ZMod 3 :=
  signWord ternaryCurve 0 0 1 (fun x => decide (x ≠ 0))

/-- Column `P` of a parity-check matrix `H`. -/
def colVec {r : ℕ} {ι K : Type*} (H : Matrix (Fin r) ι K) (P : ι) : Fin r → K :=
  fun i => H i P

/-- All projective points in `ℙ K (Fin r → K)` as a `Finset`. -/
noncomputable def projAll (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    Finset (ℙ K (Fin r → K)) :=
  (Set.toFinite (Set.univ : Set (ℙ K (Fin r → K)))).toFinset

/-- Projective points represented by the columns of `H`. -/
noncomputable def colProjSet {r : ℕ} {ι K : Type*} [Field K] [Fintype K]
    (H : Matrix (Fin r) ι K) : Finset (ℙ K (Fin r → K)) :=
  @Finset.filter (ℙ K (Fin r → K))
    (fun p => ∃ (P : ι) (hv : colVec H P ≠ 0), p = Projectivization.mk K (colVec H P) hv)
    (Classical.decPred _) (projAll K r)

/-- The representative of a projective point is a linear combination of the columns of `H` at some
two distinct indices. When those two columns are independent, the points of this form are the
projective line through them. -/
def onSecantLine {r : ℕ} {ι K : Type*} [Field K]
    (H : Matrix (Fin r) ι K) (p : ℙ K (Fin r → K)) : Prop :=
  ∃ (P Q : ι) (a b : K), P ≠ Q ∧ p.rep = a • colVec H P + b • colVec H Q

/-- Projective points in `ℙ²(K)` avoiding every column of `H`. -/
noncomputable def avoidingPointsR3 {ι K : Type*} [Field K] [Fintype K]
    (H : Matrix (Fin 3) ι K) : Finset (ℙ K (Fin 3 → K)) :=
  @Finset.filter (ℙ K (Fin 3 → K)) (fun p => p ∉ colProjSet H)
    (Classical.decPred _) (projAll K 3)

/-- Projective points in `ℙ³(K)` whose representatives lie outside the span of every pair of
columns at distinct indices. -/
noncomputable def avoidingPointsR4 {ι K : Type*} [Field K] [Fintype K]
    (H : Matrix (Fin 4) ι K) : Finset (ℙ K (Fin 4 → K)) :=
  @Finset.filter (ℙ K (Fin 4 → K)) (fun p => ¬ onSecantLine H p)
    (Classical.decPred _) (projAll K 4)

/-- Sum `T = ∑_{P ∈ D} P` of all affine rational points in the elliptic curve group `E(K)`. -/
noncomputable def totalSum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : W.toAffine.Point :=
  ∑ P : AffinePt W, toPoint W P

/-- Number `h_A` of unordered pairs `{P, Q}` of distinct points in `D` summing to `A`. -/
noncomputable def pairSumCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : W.toAffine.Point) : ℕ :=
  (@Finset.filter (Finset (AffinePt W)) (fun s => s.sum (toPoint W) = A)
    (Classical.decPred _) ((Finset.univ : Finset (AffinePt W)).powersetCard 2)).card

/-- Number `j_{A, B}` of points `P ∈ D` occurring in both a pair of sum `A` and one of sum `B`. -/
noncomputable def commonEndpointCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A B : W.toAffine.Point) : ℕ :=
  (@Finset.filter (AffinePt W) (fun P =>
    (∃ Q : AffinePt W, Q ≠ P ∧ toPoint W P + toPoint W Q = A) ∧
    (∃ R : AffinePt W, R ≠ P ∧ toPoint W P + toPoint W R = B))
    (Classical.decPred _) Finset.univ).card

/-- Base term `B_q(n) = q³ + q² + q + 1 - n - (q - 1) C(n, 2)` in the `M₄` formula. -/
def quarticBase (q n : ℕ) : ℤ :=
  (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 - (n : ℤ) -
    ((q : ℤ) - 1) * ((n.choose 2 : ℕ) : ℤ)

/-- Twice the non-involutive secant-intersection correction `∑_{2A ≠ T} (h_A h_{T-A} - j_{A, T-A})`. -/
noncomputable def quarticTwiceCorrection {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℤ :=
  ∑ A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A ≠ totalSum W)
      (Classical.decPred _) (allPoints W)),
    ((pairSumCount W A : ℤ) * (pairSumCount W (totalSum W - A) : ℤ) -
      (commonEndpointCount W A (totalSum W - A) : ℤ))

/-- Concurrent-bundle correction `∑_{2A = T} max(h_A - 1, 0)`. -/
noncomputable def quarticBundleCorrection {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℤ :=
  ∑ A ∈ (@Finset.filter W.toAffine.Point (fun A => A + A = totalSum W)
      (Classical.decPred _) (allPoints W)),
    max ((pairSumCount W A : ℤ) - 1) 0

/-- Exact group-theoretic formula for the number `M₄` of avoiding projective points at `r = 4`. -/
noncomputable def quarticFormula {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℤ :=
  quarticBase (Fintype.card K) (Fintype.card (AffinePt W)) +
    quarticTwiceCorrection W / 2 + quarticBundleCorrection W

/-- A condition on the matrix `H`, not an assumption about the curve; the library proves it for
every `H` with kernel `C_L(D, (n - 4) O)` (`coplanarQuadrupleCriterion_of_ker_eq`): four distinct columns of the redundancy-4 parity-check matrix `H` are linearly dependent
if and only if their four points in `D` sum to `T = ∑_{P ∈ D} P` in `E(K)`. -/
def CoplanarQuadrupleCriterion {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (H : Matrix (Fin 4) (AffinePt W) K) : Prop :=
  ∀ P₁ P₂ P₃ P₄ : AffinePt W,
    ({P₁, P₂, P₃, P₄} : Finset (AffinePt W)).card = 4 →
      (¬ LinearIndependent K ![colVec H P₁, colVec H P₂, colVec H P₃, colVec H P₄] ↔
        toPoint W P₁ + toPoint W P₂ + toPoint W P₃ + toPoint W P₄ = totalSum W)

/-- Atomic cited classical input (Hasse's bound, 1936):
`|#E(K) - (q + 1)| ≤ 2 √q`, written integrally as `(n - q)² ≤ 4 q`. -/
def HasseBound {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) : Prop :=
  ((Fintype.card (AffinePt W) : ℤ) - (Fintype.card K : ℤ)) ^ 2 ≤ 4 * (Fintype.card K : ℤ)

/-! ## The evaluation codes `C_L(D, jO)` -/

lemma mem_affinePoints_iff {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) (p : K × K) :
    p ∈ affinePoints W ↔ W.toAffine.Equation p.1 p.2 := by
  unfold affinePoints
  rw [@Finset.mem_filter (K × K) (fun q => W.toAffine.Equation q.1 q.2) (Classical.decPred _)]
  simp

section EvaluationCode

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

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

/-- The evaluation map `f ↦ (f(P))_{P ∈ D}`. -/
noncomputable def evalMap (W : WeierstrassCurve K) :
    W.toAffine.CoordinateRing →ₗ[K] (AffinePt W → K) :=
  LinearMap.pi fun P => (evalAt W P).toLinearMap

/-- The evaluation code `C_j = C_L(D, jO) = {(f(P))_{P ∈ D} : f ∈ L(jO)}` on the affine points
`D` of `W`, for the point `O` at infinity. -/
noncomputable def evalCode (W : WeierstrassCurve K) (j : ℕ) : Submodule K (AffinePt W → K) :=
  (poleSpace W j).map (evalMap W)

end EvaluationCode

/-! ## Compared Theorems (`C1`–`C9`, all core) -/

/-- **C1 (`k = 2` coordinate-span refutation and sign-family classification, unconditional):**
For every odd-characteristic finite field `K` and smooth `char ≠ 2` normal-form Weierstrass
curve `W` with `n ≥ q + 3` (`N = n + 1 ≥ q + 4`), `s ≥ 2`, `ρ(C₂) = n - 3`, the fiber-sign
family consists of `2^(s - 1) (q - 1) q²` distinct deep holes of `C₂ = span{1, x}`, its
constant-sign subset equals `C₃ \ C₂` (`C₃ = span{1, x, y}`) of size `(q - 1) q²`, and at
least `(2^(s - 1) - 1) (q - 1) q² > 0` deep holes are missed. The library
proves separately that these spans are the codes `C_L(D, 2O), C_L(D, 3O)` for `O` at infinity. -/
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
  sorry

/-- **C2 (Explicit ternary `k = 2` counterexample, unconditional):**
Over `ZMod 3`, `y² = x³ - x + 1` is elliptic with `N = 7 = q + 4` (`n = 6`), its six
affine points in lexicographic order are `ternaryCoords`, `ternaryWitness` evaluates to
`(2, 1, 1, 2, 1, 2)` along `ternaryCoords` and is a deep hole outside `C₃`, and the exact
counts are `216` deep holes, `18` proposed, `198` missed, and `72` in the sign family. -/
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
  sorry

/-- **C3 (Redundancy `r = 3` deep-hole classification, exact count, and strictness `M₃ > 1`):**
For every odd-characteristic smooth `char ≠ 2` normal-form elliptic curve `W` with
`n ≥ q + 3` (`N ≥ q + 4`) and full-rank `3 × n`
parity-check matrix `H` whose pairwise columns are independent, with codimension-1
extension `C_ext` of distance `≥ 2`, `ρ(C_k) = 2`, deep holes are words whose projective
syndrome avoids all columns `X_P`, `M₃ = q² + q + 1 - n > 1`, total deep holes equal
`M₃ (q - 1) q^(n - 3)`, and missed deep holes equal `(M₃ - 1) (q - 1) q^(n - 3) > 0`. -/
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
  sorry

/-- **C4 (Redundancy `r = 4` deep-hole characterization and exact counts):**
For every odd-characteristic smooth `char ≠ 2` normal-form elliptic curve `W` with
`n ≥ q + 3` (`N ≥ q + 4`) and full-rank `4 × n`
parity-check matrix `H` whose triples of distinct columns are independent, with codimension-1
extension `C_ext` of distance `≥ 3`, `ρ(C_k) = 3`, deep holes are words whose projective
syndrome avoids all secant lines `X_P X_Q`, total deep holes equal `M₄ (q - 1) q^(n - 4)`,
and missed deep holes equal `(M₄ - 1) (q - 1) q^(n - 4)`. -/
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
  sorry

/-- **C5 (Exact elliptic-group formula for `M₄`, conditional on `n ≥ 3`, 3-column independence,
and `CoplanarQuadrupleCriterion`):**
Assuming `3 ≤ Fintype.card (AffinePt W)` (`n ≥ 3`), `3`-column linear independence of `H`,
and the coplanar-quadruple sum criterion for `H`, `quarticTwiceCorrection W` is
even and `(avoidingPointsR4 H).card = quarticFormula W`. -/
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
  sorry

/-- **C6 (Strictness `Φ(E) > 1` for admissible odd-characteristic curves with `n ≥ q + 3`
and atomic `HasseBound`):**
For every odd-characteristic finite field `K` and smooth `char ≠ 2` normal-form Weierstrass
curve `W` with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`,
`1 < quarticFormula W` (`Φ(E) > 1`). Transferring this strict lower bound to
`M₄ = (avoidingPointsR4 H).card` uses `C5`'s matrix hypotheses (`n ≥ 3`, 3-column
independence, and `CoplanarQuadrupleCriterion W H`). -/
theorem redundancy_four_M4_gt_one
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    1 < quarticFormula W := by
  sorry

/-- **C7 (Uniform leading term `Φ(E) = (5/8) q³ + O(q^(5/2))` for admissible
odd-characteristic curves with `n ≥ q + 3` and atomic `HasseBound`):**
For every odd-characteristic finite field `K` and smooth `char ≠ 2` normal-form Weierstrass
curve `W` with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`,
`|quarticFormula W - (5/8) q³| ≤ 16 q^(5/2)`. Transferring this bound to
`M₄ = (avoidingPointsR4 H).card` uses `C5`'s matrix hypotheses (`n ≥ 3`, 3-column
independence, and `CoplanarQuadrupleCriterion W H`). -/
theorem redundancy_four_M4_uniform_asymptotic
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    |(quarticFormula W : ℝ) - (5 / 8 : ℝ) * (Fintype.card K : ℝ) ^ 3| ≤
      16 * (Fintype.card K : ℝ) ^ ((5 : ℝ) / 2) := by
  sorry

/-- **C8 (The group formula for the code itself, unconditional):**
For every odd-characteristic finite field `K` and smooth `char ≠ 2` normal-form Weierstrass
curve `W` with `n ≥ q + 3` (`N ≥ q + 4`), and every `4 × n` matrix `H` whose kernel is the
evaluation code `C_L(D, (n - 4) O)`, the conclusions of `C4` hold for this code with the extension
`C_L(D, (n - 3) O)`, `quarticTwiceCorrection W` is even and `M₄ = quarticFormula W`. No condition
on the columns of `H` and no `CoplanarQuadrupleCriterion` is assumed. -/
theorem evalCode_redundancy_four
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (H : Matrix (Fin 4) (AffinePt W) K)
    (hH : LinearMap.ker H.mulVecLin = evalCode W (Fintype.card (AffinePt W) - 4)) :
    let n := Fintype.card (AffinePt W)
    let q := Fintype.card K
    coveringRadius (evalCode W (n - 4)) = 3 ∧
    (∀ w : AffinePt W → K, IsDeepHole (evalCode W (n - 4)) w ↔
      ∃ hv : H.mulVec w ≠ 0, Projectivization.mk K (H.mulVec w) hv ∈ avoidingPointsR4 H) ∧
    proposedWords (evalCode W (n - 4)) (evalCode W (n - 3)) ⊆ deepHoles (evalCode W (n - 4)) ∧
    (deepHoles (evalCode W (n - 4))).card =
      (avoidingPointsR4 H).card * (q - 1) * q ^ (n - 4) ∧
    (deepHoles (evalCode W (n - 4)) \
        proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card =
      ((avoidingPointsR4 H).card - 1) * (q - 1) * q ^ (n - 4) ∧
    (2 : ℤ) ∣ quarticTwiceCorrection W ∧
    ((avoidingPointsR4 H).card : ℤ) = quarticFormula W := by
  sorry

/-- **C9 (Refutation at `k = n - 4`, conditional on atomic `HasseBound`):**
For every odd-characteristic finite field `K` and smooth `char ≠ 2` normal-form Weierstrass
curve `W` with `n ≥ q + 3` (`N ≥ q + 4`) satisfying atomic `HasseBound W`: `Φ(E) > 1`, every
parity-check matrix of `C_L(D, (n - 4) O)` has `M₄ = Φ(E)`, the number of deep holes of this code
outside `C_L(D, (n - 3) O)` is `(Φ(E) - 1) (q - 1) q^(n - 4) > 0`, and so the deep holes are not
the proposed words. -/
theorem evalCode_redundancy_four_refutation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] (hN : Fintype.card K + 3 ≤ Fintype.card (AffinePt W))
    (hhasse : HasseBound W) :
    let n := Fintype.card (AffinePt W)
    let q := Fintype.card K
    1 < quarticFormula W ∧
    (∀ H : Matrix (Fin 4) (AffinePt W) K,
      LinearMap.ker H.mulVecLin = evalCode W (n - 4) →
        ((avoidingPointsR4 H).card : ℤ) = quarticFormula W) ∧
    ((deepHoles (evalCode W (n - 4)) \
        proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card : ℤ) =
      (quarticFormula W - 1) * ((q : ℤ) - 1) * (q : ℤ) ^ (n - 4) ∧
    0 < (deepHoles (evalCode W (n - 4)) \
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3))).card ∧
    deepHoles (evalCode W (n - 4)) ≠
      proposedWords (evalCode W (n - 4)) (evalCode W (n - 3)) := by
  sorry

end EllipticCurveDeepHoles
