module

public import Effective13.RationalArithmetic
public import DegreeTools.RootMesh
import Mathlib.Tactic.Linarith

/-! Horner evaluation on the exact coefficient order of the root names.
Primitive recursion here is total on every list, including trailing zeros. -/

@[expose] public section
open Polynomial RootBounds NumericCode

namespace Effective13

def weightZ (l : List ℤ) : ℕ := (l.map (fun x => 1+x.natAbs)).sum

theorem fits_list (l : List ℤ) : Fits (ofCoeffList l) (weightZ l) := by
  have hl : l.length ≤ weightZ l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,weightZ,List.map_cons,List.sum_cons] at *
      omega
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_eq_none (hl.trans hj.le)]
    rfl
  · intro j
    rw [coeff_ofCoeffList]
    clear hl
    induction l generalizing j with
    | nil => simp [weightZ]
    | cons a l ih =>
      have he : weightZ (a::l) = 1+a.natAbs+weightZ l := rfl
      rw [he]
      cases j with
      | zero => simp; omega
      | succ j => exact (ih j).trans (Nat.le_add_left _ _)

def evalCode (l : List ℤ) (q : Fraction) : Fraction :=
  l.foldr (fun a s => Fraction.add (Fraction.integral a) (Fraction.mul q s)) (Fraction.integral 0)

theorem evalCode_val (l : List ℤ) (q : Fraction) :
    rational (evalCode l q) = realEval (ofCoeffList l) (rational q) := by
  induction l with
  | nil => simp [evalCode,realEval]
  | cons a l ih =>
    change rational (Fraction.add (Fraction.integral a) (Fraction.mul q (evalCode l q))) = _
    rw [Fraction.add_val,Fraction.mul_val,Fraction.integral_val,ih]
    simp only [realEval,ofCoeffList_cons,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]

def weightQ (a : Fraction) : ℕ := a.2+1+1+a.1.natAbs

theorem named_rational (a : Fraction) : Named (weightQ a) (rational a) := by
  simpa only [rational,weightQ,Nat.cast_add_one] using Named.rat a.1 (a.2+1) (Nat.succ_pos _)

def gridQ (a b : Fraction) (N i : ℕ) : Fraction :=
  Fraction.add a (Fraction.mul (Fraction.mul (Fraction.integral i)
    (Fraction.add b (Fraction.neg a))) (Fraction.recip N))

theorem gridQ_val (a b : Fraction) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    rational (gridQ a b N i) = point (rational a) (rational b) N i := by
  simp only [gridQ,Fraction.add_val,Fraction.mul_val,Fraction.integral_val,
    Fraction.neg_val,Fraction.recip_val hN,Int.cast_natCast,point,sub_eq_add_neg,div_eq_mul_inv]

variable {α : Type} [Primcodable α]

@[fun_prop] theorem prim_weightZ {f : α → List ℤ} (h : Primrec f) :
    Primrec fun a => weightZ (f a) := by
  exact Primrec.list_sum (Primrec.list_map (g := fun _ z => 1+z.natAbs)
    h (by unfold Primrec₂; fun_prop))

@[fun_prop] theorem prim_weightQ {f : α → Fraction} (h : Primrec f) :
    Primrec fun a => weightQ (f a) := by unfold weightQ; fun_prop

@[fun_prop] theorem prim_evalCode {f : α → List ℤ} {g : α → Fraction} (h : Primrec f)
    (k : Primrec g) : Primrec fun a => evalCode (f a) (g a) := by
  exact Primrec.list_foldr (h := fun a (p : ℤ × Fraction) =>
    Fraction.add (Fraction.integral p.1) (Fraction.mul (g a) p.2))
    h (Primrec.const (Fraction.integral 0)) (by unfold Primrec₂; fun_prop)

@[fun_prop] theorem prim_gridQ {f g : α → Fraction} {n i : α → ℕ}
    (h : Primrec f) (k : Primrec g) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => gridQ (f a) (g a) (n a) (i a) := by unfold gridQ; fun_prop

@[fun_prop] theorem prim_sep {f : α → ℕ} (h : Primrec f) :
    Primrec fun a => separation (f a) := by unfold separation valueCap; fun_prop

@[fun_prop] theorem prim_gridSize {f : α → ℕ} (h : Primrec f) :
    Primrec fun a => gridSize (f a) := by unfold gridSize valueCap; fun_prop

theorem prim_bounded {n : α → ℕ} {R : ℕ → α → Prop} (h : Primrec n) (k : PrimrecRel R) :
    PrimrecPred fun a => ∃ i ≤ n a, R i a := by
  have he := k.exists_mem_list.comp (Primrec.list_range.comp (NumericCode.nsucc h)) Primrec.id
  exact he.of_eq fun a => by simp

end Effective13
