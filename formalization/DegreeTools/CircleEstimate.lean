module

public import DegreeTools.CircleControl
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Integer majorants for the Schottky propagation, independent of all
algebraic names. Only a single absolute natural constant is needed. -/

@[expose] public section
noncomputable section
open Metric
open scoped Real

namespace DiskBounds

structure Encloses (M x : ℝ) : Prop where
  pos : 0 < x
  hi : x ≤ M
  lo : x⁻¹ ≤ M

namespace Encloses
variable {M N x y : ℝ}

theorem mk' (hx : 0 ≤ x) (h : x ≤ M) (hl : 1 ≤ M*x) : Encloses M x := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (hx.trans h)
  exact ⟨hp,h,(inv_le_iff_one_le_mul₀ hp).mpr hl⟩

theorem mul (h : Encloses M x) (g : Encloses N y) : Encloses (M*N) (x*y) := by
  refine ⟨mul_pos h.pos g.pos,mul_le_mul h.hi g.hi g.pos.le (h.pos.le.trans h.hi),?_⟩
  rw [mul_inv]
  exact mul_le_mul h.lo g.lo (inv_nonneg.mpr g.pos.le) (h.pos.le.trans h.hi)

theorem inv (h : Encloses M x) : Encloses M x⁻¹ :=
  ⟨inv_pos.mpr h.pos,h.lo,by rw [inv_inv]; exact h.hi⟩

theorem div (h : Encloses M x) (g : Encloses N y) : Encloses (M*N) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem log (h : Encloses M x) : |Real.log x| ≤ M := by
  have h1 := Real.log_le_sub_one_of_pos h.pos
  have h2 := Real.log_le_sub_one_of_pos h.inv.pos
  rw [Real.log_inv] at h2
  exact abs_le.mpr ⟨by linarith [h.lo],by linarith [h.hi]⟩

theorem lower_right (h : Encloses M x) (hy : 0 ≤ y) : y ≤ M * (x*y) := by
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hy ((inv_le_iff_one_le_mul₀ h.pos).mp h.lo)

end Encloses

def absoluteStep : ℕ := ⌈step 1⌉₊ + 1

theorem step_bound {x : ℝ} (hx : 0 ≤ x) : step x + 1 ≤ absoluteStep * (x+1) := by
  have h : step x ≤ step 1 * (x+1) := by
    unfold step
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    nlinarith [mul_nonneg Real.pi_pos.le hx, mul_nonneg (norm_nonneg period) hx]
  unfold absoluteStep
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (step 1))
    (show 0 ≤ x+1 by positivity)]

theorem iterate_bound (b t : ℕ) : step^[t] (b:ℝ) + 1 ≤ (absoluteStep:ℝ)^t * (b+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have ht : 0 ≤ step^[t] (b:ℝ) := by
      clear ih
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply',step]
        positivity
    exact (step_bound ht).trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

theorem exp_le_nat {x : ℝ} {m : ℕ} (hx : x ≤ m) : Real.exp x ≤ (3:ℝ)^m := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [← mul_one (m:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

def circleCost (b t : ℕ) := 3^(absoluteStep^t*(b+1))

theorem circle_bound {ρ d : ℝ} {b t : ℕ} {f : ℂ → ℂ}
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hd : 2*π*ρ ≤ d/2*t)
    (hf : ∀ x ∈ sphere (0:ℂ) ρ, DifferentiableOn ℂ f (ball x d))
    (ho : ∀ x ∈ sphere (0:ℂ) ρ, ∀ z ∈ ball x d, f z ≠ 0 ∧ f z ≠ 1)
    (hp : 0 < d) {x : ℂ} (hx : x ∈ sphere 0 ρ) (hb : Encloses b ‖f x‖)
    (y : ℂ) (hy : y ∈ sphere 0 ρ) : ‖f y‖ ≤ circleCost b t := by
  have h := (le_abs_self _).trans (circle_propagate hρ ht hd hf ho hp hx hb.log y hy)
  refine (Real.log_le_iff_le_exp (norm_pos_iff.mpr (ho y hy y (mem_ball_self hp)).1)).mp h |>.trans ?_
  unfold circleCost
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply exp_le_nat
  push_cast
  linarith [iterate_bound b t]

end DiskBounds
