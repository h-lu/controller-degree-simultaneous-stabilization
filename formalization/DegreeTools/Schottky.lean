module

public import DegreeTools.CoshLattice
public import DegreeTools.Bloch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A coarse, explicit Schottky inequality for functions omitting 0 and 1. -/

@[expose] public section
noncomputable section
open Set Metric Complex
open scoped Real

namespace DiskBounds

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

def K : ℝ := 96 * (4 + 2*π)

theorem K_pos : 0 < K := by unfold K; positivity

theorem lift_dist (hr : 0 < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hn : ∀ z ∈ ball c R, exp (cosh (g z) * period) ≠ 1)
    {z : ℂ} (hz : z ∈ closedBall c (R/2)) : dist (g z) (g c) ≤ K := by
  have hs : closedBall c (R/2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hp : 0 < R/2 := by positivity
  have hd (w : ℂ) (hw : w ∈ closedBall c (R/2)) : ‖deriv g w‖ ≤ K / (R/2) := by
    have ht : ball w (R/2) ⊆ ball c R :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hw])
    rw [le_div_iff₀ hp,mul_comm]
    apply bloch (by positivity) hp (hg.mono ht)
    intro a _
    obtain ⟨u,hu,he⟩ := lattice (g a)
    exact ⟨u,hu,fun y hy h => hn y (ht hy) (by rw [h,he])⟩
  have he := (convex_closedBall c (R/2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hg.differentiableAt (isOpen_ball.mem_nhds (hs hw))) hd (mem_closedBall_self hp.le) hz
  rw [dist_eq_norm]
  refine he.trans ((mul_le_mul_of_nonneg_left (show ‖z - c‖ ≤ R/2 by
    rw [← dist_eq_norm]; exact mem_closedBall.mp hz) (div_nonneg K_pos.le hp.le)).trans ?_)
  exact le_of_eq (div_mul_cancel₀ _ hp.ne')

theorem exp_le_cosh (x : ℂ) : ‖exp x‖ ≤ 2 * ‖cosh x‖ + 1 := by
  rcases le_total x.re 0 with hx|hx
  · rw [norm_exp]
    linarith [Real.exp_le_one_iff.mpr hx,norm_nonneg (cosh x)]
  have hn : ‖exp (-x)‖ ≤ 1 := by rw [norm_exp,neg_re,Real.exp_le_one_iff]; linarith
  have hi := norm_sub_le (2 * cosh x) (exp (-x))
  rw [show 2 * cosh x - exp (-x) = exp x by unfold cosh; ring,norm_mul,norm_ofNat] at hi
  linarith

theorem exp_near {x y : ℂ} (h : dist x y ≤ K) :
    ‖exp x‖ ≤ Real.exp K * (2 * ‖cosh y‖ + 1) := by
  calc
    _ = ‖exp (x-y)‖ * ‖exp y‖ := by rw [← norm_mul,← exp_add,sub_add_cancel]
    _ ≤ _ := mul_le_mul ((norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (by rwa [← dist_eq_norm]))) (exp_le_cosh y)
        (norm_nonneg _) (Real.exp_pos _).le

theorem cosh_near {x y : ℂ} (h : dist x y ≤ K) :
    ‖cosh x‖ ≤ Real.exp K * (2 * ‖cosh y‖ + 1) := by
  have h₁ := exp_near h
  have h₂ := exp_near (show dist (-x) (-y) ≤ K by simpa)
  rw [cosh_neg] at h₂
  rw [cosh,norm_div,norm_ofNat]
  linarith [norm_add_le (exp x) (exp (-x))]

def step (b : ℝ) := Real.exp K * (2 * (b + π) + ‖period‖)

theorem step_mono : Monotone step := by
  intro x y h
  unfold step
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem schottky (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0 ∧ f z ≠ 1) {z : ℂ} (hz : z ∈ closedBall c (R/2)) :
    |Real.log ‖f z‖| ≤ step |Real.log ‖f c‖| := by
  obtain ⟨g,hg,hc,he⟩ := double_lift hr hf hn
  have hd := lift_dist hr hg (fun w hw => by rw [he w hw]; exact (hn w hw).2) hz
  have hl : ‖cosh (g c)‖ * ‖period‖ ≤ |Real.log ‖f c‖| + π := by
    rw [← norm_mul,hc]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re,log_im]
    exact add_le_add le_rfl (abs_arg_le_pi _)
  have hz' := closedBall_subset_ball (by linarith : R/2 < R) hz
  rw [← he z hz',norm_exp,Real.log_exp]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (cosh_near hd) (norm_nonneg _)).trans ?_
  unfold step
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

end DiskBounds
