module

public import Effective13.ListEvaluation
import Mathlib.Tactic.Linarith

/-! An exact primitive recursive common-root test on a closed rational
interval, carried out entirely with signed integer arithmetic. -/

@[expose] public section
open Polynomial RootBounds Set

namespace Effective13

def resCost (l m : List ℤ) :=
  productCap (weightZ l) (weightZ l) + productCap (weightZ m) (weightZ m)

def meshCost (l m : List ℤ) (a b : Fraction) :=
  weightQ a + weightQ b + resCost l m + diffCap (resCost l m)

def sumSquares (u v : Fraction) :=
  Fraction.add (Fraction.mul u u) (Fraction.mul v v)

def sampleSmall (l m : List ℤ) (n : ℕ) (w : Fraction) :=
  Fraction.lt (Fraction.mul (Fraction.integral (separation n))
    (sumSquares (evalCode l w) (evalCode m w))) (Fraction.integral 1)

def closedTest (l m : List ℤ) (a b : Fraction) :=
  let n := meshCost l m a b
  Fraction.le a b ∧ ∃ i ≤ gridSize n, sampleSmall l m n (gridQ a b (gridSize n) i)

theorem small_iff (l m : List ℤ) (n : ℕ) (w : Fraction) :
    sampleSmall l m n w ↔ (separation n:ℝ) *
      realEval (residual (ofCoeffList l) (ofCoeffList m)) (rational w) < 1 := by
  simp only [sampleSmall,Fraction.lt_val,sumSquares,Fraction.mul_val,Fraction.integral_val,
    Fraction.add_val,evalCode_val,residual_eval,Int.cast_natCast,Int.cast_one,sq]

theorem closed_iff (l m : List ℤ) (a b : Fraction) :
    closedTest l m a b ↔ ∃ x ∈ Icc (rational a) (rational b),
      realEval (ofCoeffList l) x = 0 ∧ realEval (ofCoeffList m) x = 0 := by
  let P := residual (ofCoeffList l) (ofCoeffList m)
  let n := meshCost l m a b
  have hp : Fits P (resCost l m) :=
    ((fits_list l).mul (fits_list l)).add ((fits_list m).mul (fits_list m))
  have ha : Named n (rational a) := (named_rational a).mono (by unfold n meshCost; omega)
  have hb : Named n (rational b) := (named_rational b).mono (by unfold n meshCost; omega)
  have hg := grid_criterion ha hb (hp.mono (by unfold n meshCost; omega))
    (hp.diff.mono (by unfold n meshCost; omega)) (by
      intro x
      unfold P
      rw [residual_eval]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [closedTest,Fraction.le_val,small_iff,gridQ_val _ _ (gridSize_pos _)]
  simpa only [P,n,residual_zero] using hg.symm

section Recursion

variable {α : Type} [Primcodable α] {l m : α → List ℤ} {a b : α → Fraction} {n : α → ℕ}

@[fun_prop] theorem prim_resCost (hl : Primrec l) (hm : Primrec m) :
    Primrec fun x => resCost (l x) (m x) := by unfold resCost productCap; fun_prop

@[fun_prop] theorem prim_meshCost (hl : Primrec l) (hm : Primrec m) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => meshCost (l x) (m x) (a x) (b x) := by
  unfold meshCost diffCap
  fun_prop

@[fun_prop] theorem prim_sumSquares (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => sumSquares (a x) (b x) := by unfold sumSquares; fun_prop

theorem prim_sampleSmall (hl : Primrec l) (hm : Primrec m) (hn : Primrec n) (ha : Primrec a) :
    PrimrecPred fun x => sampleSmall (l x) (m x) (n x) (a x) := by
  unfold sampleSmall
  apply Fraction.prim_lt <;> fun_prop

theorem prim_closedTest (hl : Primrec l) (hm : Primrec m) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => closedTest (l x) (m x) (a x) (b x) := by
  let f := fun x => meshCost (l x) (m x) (a x) (b x)
  have hf : Primrec f := prim_meshCost hl hm ha hb
  have hr : PrimrecRel fun (i : ℕ) (x : α) =>
      sampleSmall (l x) (m x) (f x) (gridQ (a x) (b x) (gridSize (f x)) i) := by
    unfold PrimrecRel
    apply prim_sampleSmall <;> fun_prop
  exact (Fraction.prim_le ha hb).and (prim_bounded (prim_gridSize hf) hr)

end Recursion
end Effective13
