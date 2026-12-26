module

public import DegreeTools.PolynomialHeight
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer height bookkeeping and real-variable consequences for
minimization over a rational interval. -/

@[expose] public section
noncomputable section
open Polynomial

namespace RootBounds

variable {P Q : ℤ[X]} {n m : ℕ} {x : ℝ}

theorem Fits.add (h : Fits P n) (g : Fits Q m) : Fits (P+Q) (n+m) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (h.degree.trans (Nat.le_add_right _ _))
    (g.degree.trans (Nat.le_add_left _ _))),fun j => ?_⟩
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h.coeff j) (g.coeff j))

theorem Fits.neg (h : Fits P n) : Fits (-P) n := by
  refine ⟨by rw [natDegree_neg]; exact h.degree,fun j => ?_⟩
  simpa using h.coeff j

def productCap (n m : ℕ) := n+m+(n+m+1)*(n*m)

theorem Fits.mul (h : Fits P n) (g : Fits Q m) : Fits (P*Q) (productCap n m) := by
  have hl : (P*Q).natDegree ≤ n+m := natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree)
  refine ⟨hl.trans (Nat.le_add_right _ _),fun j => ?_⟩
  by_cases hj : n+m < j
  · rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt hj)]
    simp
  rw [coeff_mul]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n*m) ?_).trans ?_)
  · intro ab _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (h.coeff _) (g.coeff _)
  · rw [Finset.Nat.card_antidiagonal,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_of_not_gt hj))).trans
      (Nat.le_add_left _ _)

def diffCap (n : ℕ) := n+n*n

theorem Fits.diff (h : Fits P n) : Fits (derivative P) (diffCap n) := by
  have hl := h.degree
  refine ⟨(natDegree_derivative_le _).trans (by unfold diffCap; omega),fun j => ?_⟩
  rw [coeff_derivative,Int.natAbs_mul,← Nat.cast_add_one,Int.natAbs_natCast]
  by_cases hj : n < j+1
  · rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt hj)]
    simp
  exact (Nat.mul_le_mul (h.coeff _) (le_of_not_gt hj)).trans (Nat.le_add_left _ _)

theorem fits_linear (a b : ℤ) : Fits (C b * X - C a) (b.natAbs+1+a.natAbs) := by
  have h : Fits (C b * X) (b.natAbs+1) := by
    refine ⟨(natDegree_mul_le).trans (by simp),fun j => ?_⟩
    cases j with
    | zero => simp
    | succ j => simp only [coeff_mul_X,coeff_C]; split <;> simp
  have g : Fits (C a) a.natAbs := by
    refine ⟨by simp,fun j => ?_⟩
    simp only [coeff_C]; split <;> simp
  rw [sub_eq_add_neg]
  exact h.add g.neg

def realEval (P : ℤ[X]) : ℝ → ℝ := fun x => P.eval₂ (Int.castRingHom ℝ) x

theorem eval_real (P : ℤ[X]) (x : ℝ) :
    (liftZ P).eval (x:ℂ) = (realEval P x : ℂ) := by
  have he : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [liftZ,eval_map,← he,← eval₂_map,← eval_map]
  rw [realEval,← eval_map]
  exact eval_map_apply (algebraMap ℝ ℂ) x

theorem real_deriv (P : ℤ[X]) (x : ℝ) :
    HasDerivAt (realEval P) (realEval (derivative P) x) x := by
  simpa only [derivative_map,eval_map,realEval] using! (P.map (Int.castRingHom ℝ)).hasDerivAt x

theorem real_cont (P : ℤ[X]) : Continuous (realEval P) :=
  continuous_iff_continuousAt.mpr fun x => (real_deriv P x).continuousAt

theorem Fits.root_bound (h : Fits P n) (hp : P ≠ 0) (hx : realEval P x = 0) :
    |x| ≤ (n:ℝ)+1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.root hp (z := (x:ℂ))
    (by rw [IsRoot.def,eval_real,hx,Complex.ofReal_zero])

theorem Fits.real_floor (h : Fits P n) (g : Fits Q n) (hp : P ≠ 0)
    (hx : realEval P x = 0) (hq : realEval Q x ≠ 0) :
    1 ≤ (separation n : ℝ) * |realEval Q x| := by
  have he := h.floor g hp (z := (x:ℂ)) (by rw [IsRoot.def,eval_real,hx,Complex.ofReal_zero])
    (by rw [eval_real]; exact_mod_cast hq)
  rwa [eval_real,Complex.norm_real,Real.norm_eq_abs] at he

end RootBounds
