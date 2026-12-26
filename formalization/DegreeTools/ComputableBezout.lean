module

public import DegreeTools.PolynomialArithmetic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Ring

/-! Polynomial reduction by a provably total search. A returned
common divisor need not be monic. Its two quotients are coprime,
and the returned coefficients certify that fact. -/

@[expose] public section
noncomputable section
open Polynomial

namespace NumericCode.Dense

variable {K : Type} [Field K]

abbrev PolyPair (K : Type) [Field K] := K[X] × K[X]
abbrev Reduction (K : Type) [Field K] := K[X] × PolyPair K × PolyPair K

def Reduces (p : PolyPair K) (w : Reduction K) :=
  p.1 = w.1 * w.2.1.1 ∧ p.2 = w.1 * w.2.1.2 ∧
  w.2.2.1 * w.2.1.1 + w.2.2.2 * w.2.1.2 = 1

theorem reduces_exists (p : PolyPair K) : ∃ w, Reduces p w := by
  classical
  let d := EuclideanDomain.gcd p.1 p.2
  by_cases hg : d = 0
  · obtain ⟨h,g⟩ := EuclideanDomain.gcd_eq_zero_iff.mp hg
    exact ⟨(0,(1,0),(1,0)),by simp [Reduces,h,g]⟩
  obtain ⟨u,hu⟩ : d ∣ p.1 := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : d ∣ p.2 := EuclideanDomain.gcd_dvd_right _ _
  let a := EuclideanDomain.gcdA p.1 p.2
  let b := EuclideanDomain.gcdB p.1 p.2
  have he : d = p.1 * a + p.2 * b := EuclideanDomain.gcd_eq_gcd_ab _ _
  rw [hu,hv] at he
  refine ⟨(d,(u,v),(a,b)),hu,hv,mul_left_cancel₀ hg ?_⟩
  change d * (a*u+b*v) = d * 1
  rw [mul_one,show d * (a*u+b*v) = d*u*a + d*v*b by ring,← he]

theorem Reduces.coprime {p : PolyPair K} {w : Reduction K} (h : Reduces p w) :
    IsCoprime w.2.1.1 w.2.1.2 := ⟨_,_,h.2.2⟩

theorem Reduces.unit_iff {p : PolyPair K} {w : Reduction K} (h : Reduces p w) :
    IsUnit w.1 ↔ IsCoprime p.1 p.2 := by
  constructor
  · intro hu
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp hu
    obtain ⟨a,b,he⟩ := h.coprime
    refine ⟨v*a,v*b,?_⟩
    rw [h.1,h.2.1,show v*a*(w.1*w.2.1.1) + v*b*(w.1*w.2.1.2) =
      v*w.1*(a*w.2.1.1+b*w.2.1.2) by ring,hv,he,one_mul]
  · exact fun hp => hp.isUnit_of_dvd' ⟨_,h.1⟩ ⟨_,h.2.1⟩

variable [Primcodable K] [Arithmetic K]

theorem reduction_search :
    ∃ f : PolyPair K → Reduction K, Computable f ∧ ∀ p, Reduces p (f p) :=
  search (P := Reduces) (by unfold Reduces; fun_prop) reduces_exists

def reduction : PolyPair K → Reduction K := reduction_search.choose

theorem reduction_spec (p : PolyPair K) : Reduces p (reduction p) :=
  reduction_search.choose_spec.2 _

variable {α : Type} [Primcodable α]

@[fun_prop] theorem reduction_comp {p : α → PolyPair K} (h : Computable p) :
    Computable fun a => reduction (p a) := reduction_search.choose_spec.1.comp h

omit [Arithmetic K] in
@[fun_prop] theorem unit_comp {p : α → K[X]} (h : Computable p) :
    ComputablePred fun a => IsUnit (p a) := by
  have he : ComputablePred fun a => p a ≠ 0 ∧ (p a).natDegree = 0 := by fun_prop
  apply he.of_eq
  intro a
  by_cases hz : p a = 0
  · simp [hz]
  · simp [isUnit_iff_degree_eq_zero,degree_eq_natDegree hz,hz]

@[fun_prop] theorem coprime_comp {p q : α → K[X]} (h : Computable p) (k : Computable q) :
    ComputablePred fun a => IsCoprime (p a) (q a) :=
  (unit_comp (c_fst (reduction_comp (h.pair k)))).of_eq fun a =>
    (reduction_spec (p a,q a)).unit_iff

theorem bezout_search :
    ∃ f : PolyPair K → PolyPair K, Computable f ∧ ∀ p, IsCoprime p.1 p.2 →
      (f p).1 * p.1 + (f p).2 * p.2 = 1 := by
  apply search (P := fun (p w : PolyPair K) => IsCoprime p.1 p.2 → w.1 * p.1 + w.2 * p.2 = 1)
  · fun_prop
  intro p
  by_cases hp : IsCoprime p.1 p.2
  · obtain ⟨a,b,h⟩ := hp
    exact ⟨(a,b),fun _ => h⟩
  exact ⟨(0,0),fun h => (hp h).elim⟩

def bezout : PolyPair K → PolyPair K := bezout_search.choose

theorem bezout_spec (p : PolyPair K) (hp : IsCoprime p.1 p.2) :
    (bezout p).1*p.1 + (bezout p).2*p.2 = 1 := bezout_search.choose_spec.2 _ hp

@[fun_prop] theorem bezout_comp {p : α → PolyPair K} (h : Computable p) :
    Computable fun a => bezout (p a) := bezout_search.choose_spec.1.comp h

end NumericCode.Dense
