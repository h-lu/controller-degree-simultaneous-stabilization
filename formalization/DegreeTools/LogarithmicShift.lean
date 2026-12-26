module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A logarithmic displacement of a boundary zero. The lifted factor
has no zero on the closed right half-plane. Its inverse ratio is
uniformly close to the nonnegative real axis. -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace EdgeShift

def tiny (s : ℝ) := Real.exp (-(s^2)⁻¹)

def delta (s : ℝ) (t : ℂ) :=
  Complex.log (t + 1) - Complex.log (t + (tiny s:ℂ))

def scale (s : ℝ) (t : ℂ) := 1 + (s:ℂ) * delta s t

def lift (s : ℝ) (t : ℂ) := (t + (tiny s:ℂ)) * scale s t

theorem tiny_pos (s : ℝ) : 0 < tiny s := Real.exp_pos _

theorem tiny_le (s : ℝ) : tiny s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

variable {s : ℝ} {t : ℂ}

theorem right_add (ht : 0 ≤ t.re) {a : ℝ} (ha : 0 < a) :
    t + (a:ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.add_re,Complex.ofReal_re]; linarith))

theorem lower (ht : 0 ≤ t.re) (a : ℝ) : a ≤ ‖t+(a:ℂ)‖ :=
  le_trans (by rw [Complex.add_re,Complex.ofReal_re]; linarith) (Complex.re_le_norm _)

theorem upper (ht : 0 ≤ t.re) (s : ℝ) : ‖t+(tiny s:ℂ)‖ ≤ ‖t+1‖ := by
  have h := tiny_pos s
  have hh := tiny_le s
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  gcongr

theorem lower_one (ht : 0 ≤ t.re) : 1 ≤ ‖t+1‖ := by simpa using lower ht 1

theorem log_nonneg (ht : 0 ≤ t.re) (s : ℝ) : 0 ≤ (delta s t).re := by
  rw [delta,Complex.sub_re,Complex.log_re,Complex.log_re]
  exact sub_nonneg.mpr (Real.log_le_log ((tiny_pos _).trans_le (lower ht _)) (upper ht _))

theorem log_im (s : ℝ) (t : ℂ) : |(delta s t).im| ≤ 2*Real.pi := by
  rw [delta,Complex.sub_im,Complex.log_im,Complex.log_im,two_mul]
  exact (abs_sub _ _).trans (add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _))

theorem re_scale (s : ℝ) (t : ℂ) : (scale s t).re = 1 + s*(delta s t).re := by
  simp [scale]

theorem scale_one (hs : 0 < s) (ht : 0 ≤ t.re) : 1 ≤ (scale s t).re := by
  rw [re_scale]
  exact le_add_of_nonneg_right (mul_nonneg hs.le (log_nonneg ht _))

theorem im_scale (hs : 0 < s) (t : ℂ) : |(scale s t).im| ≤ s*(2*Real.pi) := by
  simp only [scale,Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,zero_add,add_zero,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (log_im s t) hs.le

theorem norm_scale (hs : 0 < s) (ht : 0 ≤ t.re) : 1 ≤ ‖scale s t‖ :=
  (scale_one hs ht).trans (Complex.re_le_norm _)

theorem norm_lift (hs : 0 < s) (ht : 0 ≤ t.re) : ‖t+(tiny s:ℂ)‖ ≤ ‖lift s t‖ := by
  rw [lift,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (norm_scale hs ht)

theorem lift_ne (hs : 0 < s) (ht : 0 ≤ t.re) : lift s t ≠ 0 :=
  norm_pos_iff.mp ((tiny_pos s).trans_le ((lower ht _).trans (norm_lift hs ht)))

theorem lift_diff (s : ℝ) (ht : 0 ≤ t.re) : DifferentiableAt ℂ (lift s) t := by
  have h₁ : t+1 ∈ Complex.slitPlane := by simpa using right_add ht one_pos
  have h₂ := right_add ht (tiny_pos s)
  unfold lift scale delta
  fun_prop (disch := assumption)

theorem lift_conj (s : ℝ) (ht : 0 ≤ t.re) : lift s (conj t) = conj (lift s t) := by
  have he {w : ℂ} (hw : 0 < w.re) : w.arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inl hw.le)).ne

  have h₁ := Complex.log_conj (t+1) (he (by simp; linarith))
  have h₂ := Complex.log_conj (t+(tiny s:ℂ)) (he (by simp; linarith [tiny_pos s]))
  simp only [map_add,map_one,Complex.conj_ofReal] at h₁ h₂
  simp [lift,scale,delta,h₁,h₂]

theorem lift_zero (hs : 0 < s) : ∃ a : ℝ, 0 < a ∧ lift s 0 = a := by
  have ht : 0 ≤ (0:ℂ).re := le_rfl
  refine ⟨(lift s 0).re,?_,?_⟩
  · have hz : (lift s 0).re = tiny s * (scale s 0).re := by simp [lift]
    rw [hz]
    exact mul_pos (tiny_pos _) (zero_lt_one.trans_le (scale_one hs ht))
  · have he := lift_conj s ht
    rw [map_zero] at he
    exact (Complex.conj_eq_iff_re.mp he.symm).symm

end EdgeShift
