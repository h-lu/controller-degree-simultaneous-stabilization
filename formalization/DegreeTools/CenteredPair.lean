module

public import DegreeTools.Projective
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rotate the target coordinate at a point. The divided difference
turns a derivative estimate at the center into a local inequality. -/

@[expose] public section
noncomputable section
open Set Metric Filter Complex
open scoped Topology ComplexConjugate

namespace DiskBounds

def align (f g : ℂ → ℂ) (c z : ℂ) := f z * conj (f c) + g z * conj (g c)

def offset (f g : ℂ → ℂ) (c z : ℂ) := f c * g z - g c * f z

def kernel (c z : ℂ) := 1 - z * conj c

def depth (z : ℂ) := 1 - ‖z‖^2

variable {f g : ℂ → ℂ} {c z : ℂ}

theorem align_center (f g : ℂ → ℂ) (c : ℂ) : align f g c c = (mass f g c : ℂ) := by
  simp [align,mass,mul_conj,normSq_eq_norm_sq]

theorem kernel_center (c : ℂ) : kernel c c = (depth c : ℂ) := by
  simp [kernel,depth,mul_conj,normSq_eq_norm_sq]

theorem depth_pos (hc : c ∈ ball (0:ℂ) 1) : 0 < depth c := by
  unfold depth
  nlinarith [mem_ball_zero_iff.mp hc,norm_nonneg c]

theorem gram_mass (f g : ℂ → ℂ) (c z : ℂ) :
    mass f g z * mass f g c = ‖align f g c z‖^2 + ‖offset f g c z‖^2 := by
  simp only [mass,align,offset,← normSq_eq_norm_sq,normSq_apply,mul_re,mul_im,conj_re,conj_im,
    sub_re,sub_im,add_re,add_im]
  ring

theorem depth_mul (c z : ℂ) :
    depth z * depth c = ‖kernel c z‖^2 - ‖z-c‖^2 := by
  simp only [depth,kernel,← normSq_eq_norm_sq,normSq_apply,mul_re,mul_im,conj_re,conj_im,
    sub_re,sub_im,one_re,one_im]
  ring

theorem kernel_ne (hc : c ∈ ball (0:ℂ) 1) (hz : z ∈ ball (0:ℂ) 1) : kernel c z ≠ 0 := by
  intro h
  have hh := depth_mul c z
  rw [h,norm_zero] at hh
  nlinarith [mul_pos (depth_pos hz) (depth_pos hc),sq_nonneg ‖z-c‖]

theorem Regular.align_diff (h : Regular f g) (c : ℂ) :
    DifferentiableOn ℂ (align f g c) (ball 0 1) :=
  (h.left.mul_const _).add (h.right.mul_const _)

theorem Regular.align_norm (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1) :
    ‖align f g c c‖ = mass f g c := by
  rw [align_center,norm_real,Real.norm_of_nonneg (h.pos hc).le]

theorem Regular.offset_estimate (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1)
    {A : ℝ} (hb : (1-‖c‖) * ‖wedge f g c‖ ≤ A * mass f g c) :
    ∀ᶠ z in 𝓝 c, ‖offset f g c z‖ * ‖kernel c z‖ ≤
      (2*A+1) * ‖align f g c z‖ * ‖z-c‖ := by
  have hm := h.pos hc
  have ht := isOpen_ball.mem_nhds hc
  have hd : HasDerivAt (offset f g c) (wedge f g c) c :=
    ((h.right.differentiableAt ht).hasDerivAt.const_mul (f c)).fun_sub
      ((h.left.differentiableAt ht).hasDerivAt.const_mul (g c))
  have hl : ContinuousAt (fun z => ‖dslope (offset f g c) c z‖ * ‖kernel c z‖) c :=
    (continuousAt_dslope_same.mpr hd.differentiableAt).norm.mul
      (show Continuous (fun z => ‖kernel c z‖) by unfold kernel; fun_prop).continuousAt
  have hr : ContinuousAt (fun z => (2*A+1) * ‖align f g c z‖) c :=
    continuousAt_const.mul ((h.align_diff c).continuousOn.continuousAt ht).norm
  have hc' : ‖dslope (offset f g c) c c‖ * ‖kernel c c‖ < (2*A+1) * ‖align f g c c‖ := by
    rw [dslope_same,hd.deriv,kernel_center,norm_real,Real.norm_of_nonneg (depth_pos hc).le,
      h.align_norm hc]
    have he : depth c ≤ 2*(1-‖c‖) := by unfold depth; nlinarith [sq_nonneg (1-‖c‖)]
    linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (wedge f g c))]
  filter_upwards [hl.eventually_lt hr hc'] with z hz
  have hid := sub_smul_dslope (offset f g c) c z
  rw [show offset f g c c = 0 by unfold offset; ring,sub_zero,smul_eq_mul] at hid
  rw [← hid,norm_mul,mul_comm ‖z-c‖,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

end DiskBounds
