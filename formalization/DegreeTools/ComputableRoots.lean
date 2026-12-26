module

public import DegreeTools.PolynomialArithmetic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Full factorization by search. The certificate is an equality of
polynomials and does not discard repeated roots. -/

@[expose] public section
noncomputable section
open Polynomial

namespace NumericCode.Dense

variable {K : Type} [Field K] [Primcodable K] [Arithmetic K] [IsAlgClosed K]

def factors (p : K[X]) (l : List K) :=
  (p ≠ 0 ∨ l = []) ∧ p = C p.leadingCoeff * (l.map (fun r => X - C r)).prod

omit [Primcodable K] [Arithmetic K] in
theorem factors_exist (p : K[X]) : ∃ l, factors p l := by
  refine ⟨p.roots.toList,?_,?_⟩
  · by_cases hp : p = 0
    · right; simp [hp]
    · left; exact hp
  · rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
    exact (IsAlgClosed.splits p).eq_prod_roots

omit [IsAlgClosed K] in
theorem factors_comp : ComputablePred (fun t : K[X] × List K => factors t.1 t.2) := by
  unfold factors
  fun_prop

theorem splits_search :
    ∃ g : K[X] → List K, Computable g ∧ ∀ p, factors p (g p) :=
  search (P := factors) factors_comp factors_exist

def rootsList : K[X] → List K := splits_search.choose

theorem rootsList_spec (p : K[X]) : factors p (rootsList p) :=
  splits_search.choose_spec.2 _

@[fun_prop] theorem rootsList_comp {α : Type} [Primcodable α] {p : α → K[X]} (h : Computable p) :
    Computable fun a => rootsList (p a) := splits_search.choose_spec.1.comp h

theorem rootsList_eq (p : K[X]) : (rootsList p : Multiset K) = p.roots := by
  obtain ⟨h,he⟩ := rootsList_spec p
  by_cases hp : p = 0
  · rw [h.resolve_left (not_not.mpr hp),hp]
    simp
  · rw [← Multiset.prod_coe,← Multiset.map_coe] at he
    have hh := congrArg Polynomial.roots he
    rwa [roots_C_mul _ (leadingCoeff_ne_zero.mpr hp),roots_multiset_prod_X_sub_C,eq_comm] at hh

theorem rootsList_length (p : K[X]) : (rootsList p).length = p.natDegree := by
  rw [← Multiset.coe_card,rootsList_eq,← (IsAlgClosed.splits _).natDegree_eq_card_roots]

theorem mapped_roots_list {L : Type} [Field L] (i : K →+* L) (p : K[X]) :
    (((rootsList p).map i : List L) : Multiset L) = (p.map i).roots := by
  rw [← Multiset.map_coe,rootsList_eq,(IsAlgClosed.splits p).roots_map]

end NumericCode.Dense
