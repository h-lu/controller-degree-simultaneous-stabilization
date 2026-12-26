module

public import DegreeTools.LogLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Every complex disk of radius larger than 4 + 2π contains a point
whose hyperbolic cosine is a positive integer. -/

@[expose] public section
noncomputable section
open Metric Set Complex
open scoped Real

namespace DiskBounds

theorem real_lattice_pos (x : ℝ) (hx : 0 ≤ x) :
    ∃ y : ℝ, |x - y| ≤ 4 ∧ ∃ n : ℕ, Real.cosh y = n := by
  let t := Real.exp x
  let n := ⌈t⌉₊
  let s := (n : ℝ) + √((n : ℝ)^2-1)
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr hx
  have hnt : t ≤ (n : ℝ) := Nat.le_ceil _
  have hn := ht.trans hnt
  have hns : (n : ℝ) ≤ s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs := hnt.trans hns
  have htp : 0 < t := Real.exp_pos x
  have hsp : 0 < s := htp.trans_le hs
  have hs' : s ≤ 4*t := by
    have hu : √((n : ℝ)^2 - 1) ≤ (n : ℝ) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩)
    have h' : (n : ℝ) < t+1 := Nat.ceil_lt_add_one htp.le
    unfold s
    linarith
  refine ⟨Real.log s,?_,n,?_⟩
  · have hl := Real.log_le_log htp hs
    have hu := Real.log_le_log hsp hs'
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) htp.ne'] at hu
    unfold t at hl hu
    rw [Real.log_exp] at hl hu
    exact abs_le.mpr ⟨by linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)],by linarith⟩
  · have hmul : s * ((n : ℝ) - √((n : ℝ)^2 - 1)) = 1 := by
      unfold s
      rw [← sq_sub_sq,Real.sq_sqrt (by nlinarith : 0 ≤ (n : ℝ)^2 - 1)]
      ring
    rw [Real.cosh_eq,Real.exp_neg,Real.exp_log hsp,inv_eq_of_mul_eq_one_right hmul]
    unfold s
    ring

theorem real_lattice (x : ℝ) :
    ∃ y : ℝ, |x - y| ≤ 4 ∧ ∃ n : ℕ, Real.cosh y = n := by
  rcases le_total 0 x with hx|hx
  · exact real_lattice_pos x hx
  obtain ⟨y,hy,n,hn⟩ := real_lattice_pos (-x) (neg_nonneg.mpr hx)
  refine ⟨-y,?_,n,by rw [Real.cosh_neg,hn]⟩
  rwa [← abs_neg,show -(x - -y) = -x - y by ring]

theorem lattice (z : ℂ) :
    ∃ w : ℂ, dist z w ≤ 4 + 2*π ∧ exp (cosh w * period) = 1 := by
  obtain ⟨y,hy,n,hn⟩ := real_lattice z.re
  let k := ⌊z.im / (2*π)⌋
  have hp : 0 < 2*π := by positivity
  have hl : k * (2*π) ≤ z.im := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : z.im < (k + 1 : ℝ) * (2*π) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  let w : ℂ := y + k * period
  refine ⟨w,?_,?_⟩
  · rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · simpa [w,period] using hy
    · have hi : (z - w).im = z.im - k*(2*π) := by simp [w,period]
      rw [hi,abs_of_nonneg (by linarith)]
      linarith
  · have he : exp w = exp y := by
      rw [show w = _ from rfl,exp_add,period,exp_int_mul_two_pi_mul_I,mul_one]
    have hc : cosh w = n := by
      have hh : cosh w = cosh (y : ℂ) := by
        unfold cosh
        rw [exp_neg,he,exp_neg]
      rw [hh,← ofReal_cosh,hn,ofReal_natCast]
    rw [hc,exp_nat_mul,period,exp_two_pi_mul_I,one_pow]

end DiskBounds
