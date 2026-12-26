module

public import DegreeTools.Schottky
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A quantitative Landau-type estimate deduced from the lifted Bloch bound. -/

@[expose] public section
noncomputable section
open Metric Set Complex Filter
open scoped Topology Real

namespace DiskBounds

theorem sinh_norm (x : ℂ) : ‖sinh x‖ ≤ 2*‖cosh x‖+1 := by
  have h₁ := exp_le_cosh x
  have h₂ := exp_le_cosh (-x)
  rw [cosh_neg] at h₂
  rw [sinh,norm_div,norm_ofNat]
  linarith [norm_sub_le (exp x) (exp (-x))]

theorem x_log (x : ℝ) (hx : 0 < x) : x * |Real.log x| ≤ 1 + x^2 := by
  rcases le_total 0 (Real.log x) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) hx.le]
  · rw [abs_of_nonpos h,← Real.log_inv]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr hx.le)) hx.le).trans
      (by rw [mul_inv_cancel₀ hx.ne']; nlinarith)

def landauK : ℝ := K * (2 + 2*π + ‖period‖)

theorem landauK_pos : 0 < landauK := mul_pos K_pos (by positivity)

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem log_derivative (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0 ∧ f z ≠ 1) :
    R * ‖deriv f c‖ ≤ K * ‖f c‖ * (2 * (|Real.log ‖f c‖| + π) + ‖period‖) := by
  obtain ⟨g,hg,hc,he⟩ := double_lift hr hf hn
  have hbloch : R * ‖deriv g c‖ ≤ K := by
    apply bloch (by positivity) hr hg
    intro a _
    obtain ⟨w,hw,hw'⟩ := lattice (g a)
    exact ⟨w,hw,fun z hz h => (hn z hz).2 (by rw [← he z hz,h,hw'])⟩
  have hd := (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
  have h₁ := (hd.ccosh.mul_const period).cexp
  have h₂ := h₁.congr_of_eventuallyEq (f₁ := f)
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds (mem_ball_self hr))).mono
      fun z hz => (he z hz).symm)
  have hb : ‖cosh (g c)‖ * ‖period‖ ≤ |Real.log ‖f c‖| + π := by
    rw [← norm_mul,hc]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re,log_im]
    exact add_le_add le_rfl (abs_arg_le_pi _)
  have hs : ‖sinh (g c)‖ * ‖period‖ ≤ 2 * (|Real.log ‖f c‖| + π) + ‖period‖ :=
    (mul_le_mul_of_nonneg_right (sinh_norm _) (norm_nonneg _)).trans (by linarith)
  rw [h₂.deriv,he c (mem_ball_self hr),norm_mul,norm_mul,norm_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_right hbloch (norm_nonneg _))
    hs (by positivity) (mul_nonneg K_pos.le (norm_nonneg _)))
  ring

theorem spherical_derivative (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0 ∧ f z ≠ 1) :
    R * ‖deriv f c‖ ≤ landauK * (1 + ‖f c‖^2) := by
  have hx := norm_pos_iff.mpr (hn c (mem_ball_self hr)).1
  have h₁ : ‖f c‖ ≤ 1 + ‖f c‖^2 := by nlinarith [sq_nonneg (‖f c‖-1)]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2*π + ‖period‖)
  refine (log_derivative hr hf hn).trans ?_
  unfold landauK
  rw [mul_assoc K,mul_assoc K]
  exact mul_le_mul_of_nonneg_left (by linarith [x_log _ hx]) K_pos.le

end DiskBounds
