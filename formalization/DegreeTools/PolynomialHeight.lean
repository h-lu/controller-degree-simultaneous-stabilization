module

public import DegreeTools.ValueResultant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coarse natural-number height and explicit separation for polynomial
values. All integer coefficients, including the leading one, are counted. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped NNReal

namespace RootBounds

structure Fits (P : ℤ[X]) (n : ℕ) : Prop where
  degree : P.natDegree ≤ n
  coeff : ∀ j, (P.coeff j).natAbs ≤ n

variable {P Q : ℤ[X]} {n m : ℕ} {z : ℂ}

theorem Fits.mono (h : Fits P n) (hle : n ≤ m) : Fits P m :=
  ⟨h.degree.trans hle,fun j => (h.coeff j).trans hle⟩

theorem Fits.coeff_norm (h : Fits P n) (j) : ‖(liftZ P).coeff j‖ ≤ n := by
  rw [lift_coeff,norm_natAbs]
  exact_mod_cast h.coeff j

theorem Fits.lead (h : Fits P n) : ‖(liftZ P).leadingCoeff‖ ≤ n := h.coeff_norm _

theorem Fits.root (h : Fits P n) (hp : P ≠ 0) (hz : (liftZ P).IsRoot z) :
    ‖z‖ ≤ (n:ℝ)+1 := by
  have hl : (1:ℝ) ≤ ‖(liftZ P).leadingCoeff‖ := by
    have hx := leadingCoeff_ne_zero.mpr (lift_ne hp)
    rw [lift_lead] at hx ⊢
    exact one_le_norm hx
  have hs : (Finset.range (liftZ P).natDegree).sup (fun i => ‖(liftZ P).coeff i‖₊) ≤
      (n : ℝ≥0) := by
    refine Finset.sup_le_iff.mpr (fun i _ => NNReal.coe_le_coe.mp ?_)
    rw [NNReal.coe_natCast]
    exact h.coeff_norm i
  have he := NNReal.coe_le_coe.mpr (hz.norm_lt_cauchyBound (lift_ne hp)).le
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one] at he
  refine he.trans (add_le_add_left ?_ _)
  exact (div_le_self (by positivity) hl).trans (by simpa using NNReal.coe_le_coe.mpr hs)

def valueCap (n : ℕ) : ℕ := (n+1)*(n+1)*(n+1)^n

theorem cap_one (n : ℕ) : 1 ≤ valueCap n := Nat.one_le_iff_ne_zero.mpr (by unfold valueCap; positivity)

theorem Fits.eval_bound (h : Fits P n) (hz : ‖z‖ ≤ (n:ℝ)+1) :
    ‖(liftZ P).eval z‖ ≤ (valueCap n : ℝ) := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [lift_degree]
  refine (Finset.sum_le_card_nsmul _ _ (((n:ℝ)+1)*((n:ℝ)+1)^n) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul,Finset.card_range,valueCap]
    push_cast
    rw [mul_assoc ((n:ℝ)+1) ((n:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h.degree) (by positivity)
  · intro i hi
    rw [norm_mul,norm_pow]
    have hi' : i ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h.degree
    exact mul_le_mul ((h.coeff_norm i).trans (by linarith))
      ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ n+1) hi')) (by positivity) (by positivity)

def separation (n : ℕ) : ℕ := (n+1)^n * (valueCap n)^n

theorem separation_pos (n : ℕ) : 0 < separation n := by
  have h := cap_one n
  unfold separation
  positivity

theorem Fits.floor (h : Fits P n) (h' : Fits Q n) (hp : P ≠ 0)
    (hz : (liftZ P).IsRoot z) (hq : (liftZ Q).eval z ≠ 0) :
    1 ≤ (separation n : ℝ) * ‖(liftZ Q).eval z‖ := by
  have hb : (1:ℝ) ≤ valueCap n := by exact_mod_cast cap_one n
  have ha := value_floor hp hz hq hb (fun y hy =>
    h'.eval_bound (h.root hp ((mem_roots (lift_ne hp)).mp hy)))
  have h₁ : ‖(liftZ P).leadingCoeff‖^Q.natDegree ≤ ((n:ℝ)+1)^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (h.lead.trans (by linarith : (n:ℝ) ≤ n+1)) _).trans
      (pow_le_pow_right₀ (by simp) h'.degree)
  rw [mul_right_comm] at ha
  rw [separation]
  push_cast
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (pow_le_pow_right₀ hb h.degree)
    (by positivity) (by positivity)) (norm_nonneg _))

end RootBounds
