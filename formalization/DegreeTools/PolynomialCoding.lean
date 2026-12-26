module

public import DegreeTools.ComputableList
public import Mathlib.Algebra.Polynomial.CoeffList

/-! Dense polynomial coding with ascending coefficients, trimming
trailing zeroes. The empty list is the unique representation of zero. -/

@[expose] public section
noncomputable section
open Polynomial

namespace NumericCode.Dense

variable {K : Type} [Semiring K]

def coefficients (P : K[X]) := P.coeffList.reverse

theorem coeff_recover : Function.LeftInverse ofCoeffList (coefficients (K := K)) :=
  ofCoeffList_reverse_coeffList

theorem pad_zero (l : List K) : ofCoeffList (l ++ [0]) = ofCoeffList l := by
  induction l <;> simp [ofCoeffList_cons, *]

theorem recover_nonzero {x : K} (hx : x ≠ 0) (l : List K) :
    coefficients (ofCoeffList (l ++ [x])) = l ++ [x] := by
  let t := l ++ [x]
  have ht : t.length = l.length+1 := by simp [t]
  have hc : (ofCoeffList t).coeff l.length ≠ 0 := by
    simpa [t,List.getD_eq_getElem?_getD] using hx
  have hd : (ofCoeffList t).natDegree = l.length := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_) hc
    rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl
  have hn : ofCoeffList t ≠ 0 := by
    intro he
    exact hc (by rw [he,coeff_zero])
  change coefficients (ofCoeffList t) = t
  rw [coefficients,coeffList_of_ne_zero hn,hd,← List.map_reverse,List.reverse_reverse]
  apply List.ext_getElem (by simp [ht])
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,coeff_ofCoeffList,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

theorem recover_trim [DecidableEq K] (l : List K) :
    coefficients (ofCoeffList l) =
      (l.reverse.dropWhile (fun x => decide (x = 0))).reverse := by
  induction l using List.reverseRecOn with
  | nil => simp [coefficients]
  | append_singleton l x ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons]
    by_cases hx : x = 0
    · subst x
      simp [pad_zero,ih]
    · simp [hx,recover_nonzero hx]

variable [Primcodable K]

theorem prim_normal : Primrec (coefficients ∘ (ofCoeffList (R := K))) := by
  classical
  have hp : PrimrecPred fun a : K => a = 0 := Primrec.eq.comp Primrec.id (Primrec.const _)
  exact (Primrec.list_reverse.comp
    ((Primrec.list_dropWhile hp.decide).comp Primrec.list_reverse)).of_eq
      fun l => (recover_trim l).symm

instance : Primcodable K[X] := retract coefficients ofCoeffList coeff_recover prim_normal

theorem prim_coefficients : Primrec (coefficients (K := K)) :=
  retract_to coefficients ofCoeffList coeff_recover prim_normal

theorem prim_make : Primrec (ofCoeffList (R := K)) :=
  retract_of coefficients ofCoeffList coeff_recover prim_normal

theorem prim_degree : Primrec (natDegree (R := K)) := by
  classical
  apply (Primrec.nat_sub.comp (Primrec.list_length.comp prim_coefficients)
    (Primrec.const 1)).of_eq
  intro P
  rw [coefficients,List.length_reverse,length_coeffList_eq_ite]
  split
  · subst P; simp
  · simp

variable {α : Type} [Primcodable α]

@[fun_prop] theorem make {f : α → List K} (h : Computable f) :
    Computable fun a => ofCoeffList (f a) := prim_make.to_comp.comp h

@[fun_prop] theorem coeffs {f : α → K[X]} (h : Computable f) :
    Computable fun a => coefficients (f a) := prim_coefficients.to_comp.comp h

@[fun_prop] theorem degree {f : α → K[X]} (h : Computable f) :
    Computable fun a => (f a).natDegree := prim_degree.to_comp.comp h

@[fun_prop] theorem coeff {f : α → K[X]} {i : α → ℕ} (h : Computable f)
    (hi : Computable i) : Computable fun a => (f a).coeff (i a) := by
  exact ((Primrec.list_getD (0:K)).to_comp.comp (coeffs h) hi).of_eq fun a => by
    rw [← coeff_ofCoeffList,coeff_recover _]

@[fun_prop] theorem lead {f : α → K[X]} (h : Computable f) :
    Computable fun a => (f a).leadingCoeff := coeff h (degree h)

theorem of_coeff {f : α → K[X]} {d : α → ℕ} (hd : Computable d)
    (hb : ∀ a, (f a).natDegree ≤ d a)
    (hc : Computable fun t : α × ℕ => (f t.1).coeff t.2) : Computable f := by
  apply (make (NumericCode.map (f := fun a j => (f a).coeff j)
    (range (NumericCode.add hd (Computable.const 1))) hc)).of_eq
  intro a
  ext j
  rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD]
  by_cases h : j < d a + 1
  · rw [List.getElem?_eq_getElem (by simpa using h),Option.getD_some,List.getElem_map,
      List.getElem_range]
  · rw [List.getElem?_eq_none (by simpa using le_of_not_gt h),
      coeff_eq_zero_of_natDegree_lt ((hb a).trans_lt (Nat.lt_of_succ_le (le_of_not_gt h)))]
    rfl

end NumericCode.Dense
