module

public import DegreeTools.LogarithmicShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform bounds on the shift and on the ratio of the old and new
boundary factors. The logarithmic multiplier gives phase control even
when the unshifted factor is smaller than the exponential scale. -/

@[expose] public section
noncomputable section

namespace EdgeShift

variable {t : ℂ} {s a b : ℝ}

theorem log_ratio (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b-a := by
  rw [← Real.log_div hb.ne' ha.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le).trans ?_
  rw [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one]

theorem barrier (hs : 0 < s) (hl : s ≤ 1) (ha : tiny s ≤ a) (hb : 1 ≤ b)
    (hab : a ≤ b) : tiny s / s ≤ a * (1+s*(Real.log b - Real.log a)) := by
  have hu := tiny_pos s
  have hp := hu.trans_le ha
  have h := log_ratio hu hp
  have he : Real.log (tiny s) = -(s^2)⁻¹ := Real.log_exp _
  rw [he,sub_neg_eq_add] at h
  have h₁ := mul_le_mul_of_nonneg_left h hs.le
  have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha)
  have h₃ := mul_le_mul_of_nonneg_right ha
    (mul_nonneg hs.le (sub_nonneg.mpr (Real.log_le_log hp hab)))
  have h₄ := mul_nonneg (mul_nonneg hu.le hs.le) (Real.log_nonneg hb)
  rw [show tiny s / s = s * tiny s * (s^2)⁻¹ by field_simp]
  linarith

theorem tiny_small (hs : 0 < s) (hl : s ≤ 1) : tiny s ≤ s := by
  have h := log_ratio (tiny_pos s) one_pos
  rw [Real.log_one,show Real.log (tiny s) = -(s^2)⁻¹ from Real.log_exp _,
    zero_sub,neg_neg,← div_eq_mul_inv] at h
  have h₁ := (div_le_iff₀ (by positivity : 0 < s^2)).mp h
  nlinarith [mul_nonneg (tiny_pos s).le (sq_nonneg s)]

theorem tiny_relative (hs : 0 < s) (hl : s ≤ 1) (ht : 0 ≤ t.re) :
    ‖(tiny s:ℂ) / lift s t‖ ≤ s := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (tiny_pos _).le,
    div_le_iff₀ (norm_pos_iff.mpr (lift_ne hs ht)),mul_comm,
    ← div_le_iff₀ hs,lift,norm_mul]
  refine (barrier hs hl (lower ht _) (lower_one ht) (upper ht _)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [re_scale,delta,Complex.sub_re,Complex.log_re] using Complex.re_le_norm (scale s t)

theorem delta_bound (s : ℝ) (ht : 0 ≤ t.re) :
    ‖t+(tiny s:ℂ)‖ * ‖delta s t‖ ≤ (1+2*Real.pi)*‖t+1‖ := by
  have ha := (tiny_pos s).trans_le (lower ht _)
  have hb := zero_lt_one.trans_le (lower_one ht)
  have he := Complex.norm_le_abs_re_add_abs_im (delta s t)
  rw [abs_of_nonneg (log_nonneg ht s)] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (add_le_add le_rfl (log_im _ _))) ha.le).trans ?_
  rw [mul_add,delta,Complex.sub_re,Complex.log_re,Complex.log_re]
  linarith [log_ratio ha hb,mul_le_mul_of_nonneg_left (upper ht s) Real.pi_pos.le]

theorem lift_error (hs : 0 < s) (hl : s ≤ 1) (ht : 0 ≤ t.re) :
    ‖lift s t - t‖ ≤ s*(1+(1+2*Real.pi)*‖t+1‖) := by
  rw [show lift s t - t = (tiny s:ℂ) + (s:ℂ) * ((t+(tiny s:ℂ))*delta s t)
    by unfold lift scale; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (tiny_pos _).le,Real.norm_of_nonneg hs.le,mul_add s 1,mul_one]
  exact add_le_add (tiny_small hs hl) (mul_le_mul_of_nonneg_left (delta_bound s ht) hs.le)

theorem ratio_decomp (hs : 0 < s) (ht : 0 ≤ t.re) :
    t / lift s t = (scale s t)⁻¹ - (tiny s:ℂ) / lift s t := by
  have hn : scale s t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (norm_scale hs ht))
  have hp : t + (tiny s:ℂ) ≠ 0 :=
    norm_pos_iff.mp ((tiny_pos s).trans_le (lower ht _))
  unfold lift
  field_simp
  ring

theorem ratio_re (hs : 0 < s) (hl : s ≤ 1) (ht : 0 ≤ t.re) :
    -s ≤ (t / lift s t).re := by
  have hk := (Complex.re_le_norm _).trans (tiny_relative hs hl ht)
  rw [ratio_decomp hs ht,Complex.sub_re,Complex.inv_re]
  exact le_sub_iff_add_le.mpr ((show -s + ((tiny s:ℂ) / lift s t).re ≤ 0 by linarith).trans
    (div_nonneg (zero_le_one.trans (scale_one hs ht)) (Complex.normSq_nonneg _)))

theorem ratio_im (hs : 0 < s) (hl : s ≤ 1) (ht : 0 ≤ t.re) :
    |(t / lift s t).im| ≤ s*(2*Real.pi+1) := by
  have hk := (Complex.abs_im_le_norm _).trans (tiny_relative hs hl ht)
  have hq : 1 ≤ Complex.normSq (scale s t) := by
    rw [← Complex.sq_norm]
    exact one_le_pow₀ (norm_scale hs ht)
  rw [ratio_decomp hs ht,Complex.sub_im,mul_add,mul_one]
  refine (abs_sub _ _).trans (add_le_add ?_ hk)
  rw [Complex.inv_im,abs_div,abs_neg,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact (div_le_self (abs_nonneg _) hq).trans (im_scale hs t)

theorem ratio_norm (hs : 0 < s) (hl : s ≤ 1) (ht : 0 ≤ t.re) :
    ‖t / lift s t‖ ≤ 2 := by
  rw [ratio_decomp hs ht]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_inv]
  linarith [inv_le_one_of_one_le₀ (norm_scale hs ht),tiny_relative hs hl ht]

end EdgeShift
