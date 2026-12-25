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

/-!
# Counterexamples and Deep-Hole Classifications for Elliptic Curve Codes

Shared definitions for the compared theorems `C1`–`C7`, also used by `C8`–`C9`, addressing Conjecture 1.4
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
atomic `HasseBound` (`C6`–`C7`, transferring to `M₄` under `C5`'s hypotheses). The
library also proves, as supporting theorems outside this comparison, that `C₂, C₃` are the
codes `C_L(D, 2O), C_L(D, 3O)` for `O` at infinity and that `C3` applies to the evaluation code
`C_L(D, (n - 3) O)`. `C8` and `C9` are stated for `C_L(D, (n - 4) O)` itself, `C9` with the cited
hypothesis `HasseBound`. The choice of a Weierstrass equation with a given rational point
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

end EllipticCurveDeepHoles
