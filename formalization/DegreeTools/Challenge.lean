module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Controller degree at the boundary of simultaneous stabilization
Haibo Lu, 34-page revision, Theorems 1.2 and 1.3 on page 2.
The first result treats the boundary and the cost of bounded-degree control.
The second treats integer certificates after a loss of radius, allowing collisions.
Each namespace retains its own definitions and quantifiers.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate ENNReal
namespace Boundary12
/-- Ordered pair of real polynomials, used as a plant (d,n) or controller (Y,X). -/
abbrev PairR := Polynomial ℝ × Polynomial ℝ
/-- A row as a function of the disk coordinate. -/
abbrev Row := ℂ → ℂ × ℂ
/-- Real polynomial evaluated at a complex argument. -/
def atC (P : Polynomial ℝ) (z : ℂ) : ℂ := P.eval₂ (algebraMap ℝ ℂ) z
/-- Componentwise evaluation, with the denominator first. -/
def values (v : PairR) : Row := fun z => (atC v.1 z, atC v.2 z)
/-- Row times column, bilinear without any conjugation. -/
def product (v u : ℂ × ℂ) : ℂ := v.1 * u.1 + v.2 * u.2
/-- The rows of V evaluated at r z. The controller will be evaluated at z. -/
def radial {p : ℕ} (V : Fin p → PairR) (r : ℝ) : Fin p → Row :=
  fun i z => values (V i) (r * z)
/-- Coprime polynomial representatives of proper plants, at the original infinity point e. -/
def ProperRows {p : ℕ} (e : ℝ) (V : Fin p → PairR) : Prop :=
  ∀ i, IsCoprime (V i).1 (V i).2 ∧ (V i).1.eval e ≠ 0
/-- Distinct rational functions. A nonzero determinant polynomial may have zeros. -/
def DistinctPlants {p : ℕ} (V : Fin p → PairR) : Prop :=
  ∀ i j, i ≠ j → (V i).1 * (V j).2 - (V i).2 * (V j).1 ≠ 0
/-- Definition 1.1. A holomorphic, conjugation-symmetric column avoiding all kernels on
the open disk. No constraint on its first component at e is imposed here. -/
def Feasible {p : ℕ} (V : Fin p → PairR) (R : ℝ) : Prop :=
  ∃ u : ℂ → ℂ × ℂ, DifferentiableOn ℂ u {z | ‖z‖ < R} ∧
    ∀ z : ℂ, ‖z‖ < R →
      u (conj z) = (conj (u z).1, conj (u z).2) ∧
      ∀ i, product (values (V i) z) (u z) ≠ 0
/-- Equation (1.1) for any finite index type, including an empty subfamily.
This is a column condition and makes no properness assumption on the dilated rows. -/
def Works {ι : Type} (e : ℝ) (W : ι → Row) (u : PairR) : Prop :=
  u.1.eval e ≠ 0 ∧
    ∀ i (z : ℂ), ‖z‖ ≤ 1 → product (W i z) (values u z) ≠ 0
/-- An integer polynomial column (Y,X), with no requirement of reduction. -/
abbrev PairZ := Polynomial ℤ × Polynomial ℤ
/-- Regard both entries of the very same integer column as real polynomials. -/
def toRealPair (u : PairZ) : PairR :=
  (u.1.map (Int.castRingHom ℝ), u.2.map (Int.castRingHom ℝ))
/-- Exact coefficient cost, the ceiling of the binary logarithm of 2 + |a|. -/
def bits (a : ℤ) : ℕ := Nat.clog 2 (2 + a.natAbs)
/-- Simultaneous bound on the unreduced column degree and each individual coefficient
of both entries, in bits. The zero coefficient costs one bit. -/
def SizeAtMost (u : PairZ) (B : ℝ) : Prop :=
  ((max u.1.natDegree u.2.natDegree : ℕ) : ℝ) ≤ B ∧
    ∀ k : ℕ, (bits (u.1.coeff k) : ℝ) ≤ B ∧ (bits (u.2.coeff k) : ℝ) ≤ B
variable {p : ℕ}
/-- A rational representative near the closed disk. Use a common real polynomial
denominator Q without zeros there. D and N may have arbitrary degree, but cannot
vanish together on this neighborhood. Only the restriction to the disk is observed. -/
def Admissible (e : ℝ) (w : Row) : Prop :=
  (w e).1 ≠ 0 ∧
    ∃ D N Q : Polynomial ℝ, ∃ U : Set ℂ, IsOpen U ∧ {z | ‖z‖ ≤ 1} ⊆ U ∧
      ∀ z ∈ U, atC Q z ≠ 0 ∧ (atC D z ≠ 0 ∨ atC N z ≠ 0) ∧
        w z = (atC D z / atC Q z, atC N z / atC Q z)
/-- Ambient ordered tuples of proper plants represented by coprime rational rows. -/
def Ambient (e : ℝ) (W : Fin p → Row) : Prop := ∀ i, Admissible e (W i)
/-- The set S from the introduction, on representatives. -/
def S (e : ℝ) (p : ℕ) : Set (Fin p → Row) :=
  {W | Ambient e W ∧ ∃ u : PairR, Works e W u}
/-- Least controller degree in the extended naturals. The infimum of the empty set is top. -/
def nu (e : ℝ) (W : Fin p → Row) : ℕ∞ :=
  sInf {m | ∃ u : PairR, Works e W u ∧ m = ↑(max u.1.natDegree u.2.natDegree)}
/-- The extended feasible radius, including zero and allowing an unbounded set. -/
def radius (V : Fin p → PairR) : ℝ≥0∞ :=
  sSup (insert 0 (ENNReal.ofReal '' {R : ℝ | 0 < R ∧ Feasible V R}))
/-- The polynomial representatives themselves, without any renormalization. -/
def rows (V : Fin p → PairR) : Fin p → Row := fun i => values (V i)
/-- Criticality is open-disk feasibility together with failure of rational stabilization. -/
def Critical (e : ℝ) (V : Fin p → PairR) : Prop :=
  Feasible V 1 ∧ nu e (rows V) = ⊤
/-- Determinant of two rows at a point. -/
def det (v w : ℂ × ℂ) : ℂ := v.1 * w.2 - v.2 * w.1
/-- Separation (1.3) only on the unit circle. -/
def Separated (V : Fin p → PairR) : Prop :=
  ∀ i j, i ≠ j → ∀ ζ : ℂ, ‖ζ‖ = 1 → det (rows V i ζ) (rows V j ζ) ≠ 0
/-- Euclidean length of a row in two complex coordinates. -/
def length₂ (v : ℂ × ℂ) : ℝ := Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)
/-- Uniform factor distance on the closed disk in (1.2). -/
def factorDist (v w : Row) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ ≤ 1}, length₂ (w z - v z)
/-- Scalar w v* from (1.2a), with the conjugation on v. -/
def pairing (v w : Row) (z : ℂ) : ℂ :=
  (w z).1 * conj (v z).1 + (w z).2 * conj (v z).2
/-- Traverse the circle once counterclockwise. -/
def circle (t : unitInterval) : ℂ := Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)
/-- The nonvanishing and winding test. Winding zero means a continuous logarithm
along the parametrized loop whose terminal and initial values agree. -/
def PassesGapTest (v w : Row) : Prop :=
  (∀ ζ : ℂ, ‖ζ‖ = 1 → pairing v w ζ ≠ 0) ∧
  ∃ L : C(unitInterval, ℂ), (∀ t, Complex.exp (L t) = pairing v w (circle t)) ∧ L 1 = L 0
/-- Scalar ν-gap, including the value one on failure of either test. -/
def gap (v w : Row) : ℝ := by
  classical
  exact if PassesGapTest v w then
    ⨆ ζ : {ζ : ℂ // ‖ζ‖ = 1}, ‖det (v ζ) (w ζ)‖ / (length₂ (v ζ) * length₂ (w ζ))
  else 1
/-- Maximum of the scalar distances on ordered tuples. -/
def maxDist (d : Row → Row → ℝ) (V W : Fin p → Row) : ℝ := ⨆ i, d (V i) (W i)
/-- Relative openness of S in maximum ν-gap balls, including at tuples with repetitions. -/
def OpenStabilizable (e : ℝ) (p : ℕ) : Prop :=
  ∀ V ∈ S e p, ∃ ε : ℝ, 0 < ε ∧
    ∀ W : Fin p → Row, Ambient e W → maxDist gap V W < ε → W ∈ S e p
/-- Both S and its relative complement meet every positive ν-gap ball.
No radius, criticality, or prior openness assertion enters this definition. -/
def Boundary (e : ℝ) (V : Fin p → Row) : Prop :=
  Ambient e V ∧ ∀ ε : ℝ, 0 < ε →
    (∃ W ∈ S e p, maxDist gap V W < ε) ∧
    (∃ W : Fin p → Row, Ambient e W ∧ W ∉ S e p ∧ maxDist gap V W < ε)
/-- Both distances use this same infimum with d = factorDist or gap. Only the
controller order is bounded. The constant rows (1,0) work with the column (1,0). -/
def delta (d : Row → Row → ℝ) (e : ℝ) (V : Fin p → PairR) (n : ℕ) : ℝ :=
  sInf {x | ∃ W : Fin p → Row, Ambient e W ∧ nu e W ≤ (n : ℕ∞) ∧
    x = maxDist d (rows V) W}
/-- First line of (1.4). Common positive constants give both two-sided estimates. -/
def SharpDistances (e : ℝ) (V : Fin p → PairR) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    c / n ≤ delta gap e V n ∧ delta gap e V n ≤ C / n ∧
    c / n ≤ delta factorDist e V n ∧ delta factorDist e V n ≤ C / n
/-- Second line of (1.4) and the integer construction. The minimum must be finite.
The integer witness may differ from the degree minimizer. -/
def SharpRadial (e : ℝ) (V : Fin p → PairR) : Prop :=
  ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ < r → r < 1 →
      (∀ i, (radial V r i e).1 ≠ 0) ∧
      (∃ m : ℕ, nu e (radial V r) = (m : ℕ∞) ∧
        c / (1 - r) ≤ (m : ℝ) ∧ (m : ℝ) ≤ C / (1 - r)) ∧
      ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧ SizeAtMost u (C / (1 - r))
/-- A single common controller for each strict subset of indices, of any cardinality. -/
def AllProperSubfamilies (e : ℝ) (V : Fin p → PairR) : Prop :=
  ∀ I : Set (Fin p), I ⊂ Set.univ →
    ∃ u : PairR, Works e (fun i : I => rows V i.val) u
/-- Theorem 1.2. The infinity point is 0 in discrete time and 1 in continuous time.
Only the sharp bounds, integer construction and subfamily conclusion use (1.3). -/
theorem theorem_1_2 :
    ∀ (p : ℕ), 3 ≤ p → ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      OpenStabilizable e p ∧
      ∀ V : Fin p → PairR, ProperRows e V → DistinctPlants V →
        (Boundary e (rows V) ↔ radius V = 1) ∧
        (radius V = 1 ↔ Critical e V) ∧
        (Boundary e (rows V) → Separated V →
          SharpDistances e V ∧ SharpRadial e V ∧ AllProperSubfamilies e V) := by
  sorry
end Boundary12
end
end

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace Effective13
/-- Ordered pair of real polynomials, used as a plant (d,n) or controller (Y,X). -/
abbrev PairR := Polynomial ℝ × Polynomial ℝ
/-- A row as a function of the disk coordinate. -/
abbrev Row := ℂ → ℂ × ℂ
/-- Real polynomial evaluated at a complex argument. -/
def atC (P : Polynomial ℝ) (z : ℂ) : ℂ := P.eval₂ (algebraMap ℝ ℂ) z
/-- Componentwise evaluation, with the denominator first. -/
def values (v : PairR) : Row := fun z => (atC v.1 z, atC v.2 z)
/-- Row times column, bilinear without any conjugation. -/
def product (v u : ℂ × ℂ) : ℂ := v.1 * u.1 + v.2 * u.2
/-- The rows of V evaluated at r z. The controller will be evaluated at z. -/
def radial {p : ℕ} (V : Fin p → PairR) (r : ℝ) : Fin p → Row :=
  fun i z => values (V i) (r * z)
/-- Coprime polynomial representatives of proper plants, at the original infinity point e. -/
def ProperRows {p : ℕ} (e : ℝ) (V : Fin p → PairR) : Prop :=
  ∀ i, IsCoprime (V i).1 (V i).2 ∧ (V i).1.eval e ≠ 0
/-- Distinct rational functions. A nonzero determinant polynomial may have zeros. -/
def DistinctPlants {p : ℕ} (V : Fin p → PairR) : Prop :=
  ∀ i j, i ≠ j → (V i).1 * (V j).2 - (V i).2 * (V j).1 ≠ 0
/-- Definition 1.1. A holomorphic, conjugation-symmetric column avoiding all kernels on
the open disk. No constraint on its first component at e is imposed here. -/
def Feasible {p : ℕ} (V : Fin p → PairR) (R : ℝ) : Prop :=
  ∃ u : ℂ → ℂ × ℂ, DifferentiableOn ℂ u {z | ‖z‖ < R} ∧
    ∀ z : ℂ, ‖z‖ < R →
      u (conj z) = (conj (u z).1, conj (u z).2) ∧
      ∀ i, product (values (V i) z) (u z) ≠ 0
/-- Equation (1.1) for any finite index type, including an empty subfamily.
This is a column condition and makes no properness assumption on the dilated rows. -/
def Works {ι : Type} (e : ℝ) (W : ι → Row) (u : PairR) : Prop :=
  u.1.eval e ≠ 0 ∧
    ∀ i (z : ℂ), ‖z‖ ≤ 1 → product (W i z) (values u z) ≠ 0
/-- An integer polynomial column (Y,X), with no requirement of reduction. -/
abbrev PairZ := Polynomial ℤ × Polynomial ℤ
/-- Regard both entries of the very same integer column as real polynomials. -/
def toRealPair (u : PairZ) : PairR :=
  (u.1.map (Int.castRingHom ℝ), u.2.map (Int.castRingHom ℝ))
/-- Exact coefficient cost, the ceiling of the binary logarithm of 2 + |a|. -/
def bits (a : ℤ) : ℕ := Nat.clog 2 (2 + a.natAbs)
/-- Simultaneous bound on the unreduced column degree and each individual coefficient
of both entries, in bits. The zero coefficient costs one bit. -/
def SizeAtMost (u : PairZ) (B : ℝ) : Prop :=
  ((max u.1.natDegree u.2.natDegree : ℕ) : ℝ) ≤ B ∧
    ∀ k : ℕ, (bits (u.1.coeff k) : ℝ) ≤ B ∧ (bits (u.2.coeff k) : ℝ) ≤ B
variable {p : ℕ}
/-- Real algebraic coefficients and endpoints. The trial parameters R and δ need
not be algebraic, even in this part of the statement. -/
def AlgebraicData (V : Fin p → PairR) (a b : ℝ) : Prop :=
  IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧
    ∀ i (k : ℕ), IsAlgebraic ℚ ((V i).1.coeff k) ∧ IsAlgebraic ℚ ((V i).2.coeff k)
/-- A rational endpoint encoded as a signed numerator and denominator minus one. -/
def rational (q : ℤ × ℕ) : ℝ := (q.1 : ℝ) / ((q.2 : ℝ) + 1)
/-- Integer polynomial coefficients in ascending order, and two rational bounds. -/
abbrev RootCode := List ℤ × (ℤ × ℕ) × (ℤ × ℕ)
/-- A nonzero integer polynomial with x as its unique real root in an open rational
interval. Multiple roots are allowed. No extra data about the avoidance problem. -/
def NamesRoot (code : RootCode) (x : ℝ) : Prop :=
  let P := Polynomial.ofCoeffList code.1
  let l := rational code.2.1
  let h := rational code.2.2
  P ≠ 0 ∧ l < x ∧ x < h ∧ P.eval₂ (Int.castRingHom ℝ) x = 0 ∧
    ∀ y : ℝ, l < y → y < h → P.eval₂ (Int.castRingHom ℝ) y = 0 → y = x
/-- A list of coefficient names in ascending order, using the empty list for zero. -/
def NamesPoly (code : List RootCode) (P : Polynomial ℝ) : Prop :=
  List.Forall₂ NamesRoot code P.coeffList.reverse
/-- Finite input for the algorithm. The number of ordered rows is the list length. -/
abbrev Input := List (List RootCode × List RootCode) × RootCode × RootCode
/-- Match all denominators and numerators, in order, followed by both endpoints. -/
def NamesData (code : Input) (V : Fin p → PairR) (a b : ℝ) : Prop :=
  List.Forall₂ (fun pair v => NamesPoly pair.1 v.1 ∧ NamesPoly pair.2 v.2)
    code.1 (List.ofFn V) ∧ NamesRoot code.2.1 a ∧ NamesRoot code.2.2 b
/-- Theorem 1.3. A uniform bound for all feasible radii on a positive compact
interval. The same C works for each admissible convention e = 0 or e = 1.
Collisions on every circle and zeros of dᵢ(r e) are allowed.
For algebraic data a single total recursive function computes an integer choice
of the same constant from any valid name. Existence of a name is required too. -/
theorem theorem_1_3 :
    ∃ F : Input → ℕ, Computable F ∧
      ∀ (p : ℕ), 3 ≤ p → ∀ V : Fin p → PairR, DistinctPlants V →
      (∃ e : ℝ, (e = 0 ∨ e = 1) ∧ ProperRows e V) →
      ∀ a b : ℝ, 0 < a → a < b →
      ∃ C : ℝ, 0 < C ∧
        (∀ e : ℝ, (e = 0 ∨ e = 1) → ProperRows e V →
          ∀ R : ℝ, a ≤ R → R ≤ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (↑(2 : ℕ) : ℝ) →
          Feasible V R →
            ∃ u : PairZ, Works e (radial V (R * (1 - δ))) (toRealPair u) ∧
              SizeAtMost u (C * δ⁻¹ * Real.log ((↑(2 : ℕ) : ℝ) / δ))) ∧
        (AlgebraicData V a b →
          (∃ code : Input, NamesData code V a b) ∧
          ∀ code : Input, NamesData code V a b → (F code : ℝ) = C) := by
  sorry
end Effective13
end
end
