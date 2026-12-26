module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Integer columns after loss of radius, Theorem 1.3
Haibo Lu, frozen 33-page version, pp. 1–2 and §3. The algorithm for the constant
takes a finite algebraic description of the rows and endpoints only.
-/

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
