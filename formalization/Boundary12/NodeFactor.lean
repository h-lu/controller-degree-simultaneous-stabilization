module

public import Boundary12.DenominatorLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One factor on the chosen mesh. Its zero lies strictly between the
approximation disk and the unit circle. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric
open scoped ComplexConjugate

namespace Boundary12

def shell (δ : ℝ) := 1-δ/4

def node (δ : ℝ) (z : ℂ) := (shell δ : ℂ) * z

variable {δ : ℝ} {x z : ℂ}

theorem shell_pos (hδ' : δ ≤ 1/2) : 0 < shell δ := by unfold shell; linarith
theorem shell_lt (hδ : 0 < δ) : shell δ < 1 := by unfold shell; linarith
theorem core_shell (hδ : 0 < δ) : core δ < shell δ := by unfold core shell; linarith

theorem node_norm (hδ' : δ ≤ 1/2) (hz : z ∈ T) : ‖node δ z‖ = shell δ :=
  ray_norm (shell_pos hδ').le (mem_sphere_zero_iff_norm.mp hz)

theorem node_kernel (δ : ℝ) (hz : z ∈ T) (x : ℂ) :
    ‖kernel (node δ z) x‖ = ‖z - (shell δ : ℂ)*x‖ := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  have he : kernel (node δ z) x * z = z - (shell δ : ℂ)*x := by
    rw [kernel,node,map_mul,Complex.conj_ofReal,sub_mul,one_mul,mul_assoc,mul_assoc,
      Complex.conj_mul',hn,Complex.ofReal_one,one_pow,mul_one,mul_comm x]
  rw [← he,norm_mul,hn,mul_one]

theorem node_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hz : z ∈ T) (hx : ‖x‖ ≤ core δ) :
    0 < ‖x-node δ z‖ ∧ 0 < ‖kernel (node δ z) x‖ ∧
    ‖kernel (node δ z) x‖ ≤ 2*‖z-x‖ := by
  have hx' := hx.trans_lt (core_lt hδ)
  have ha := (node_norm hδ' hz).trans_lt (shell_lt hδ)
  have h₁ : 0 < ‖x-node δ z‖ := by
    rw [norm_sub_rev]
    linarith [node_norm hδ' hz,norm_sub_norm_le (node δ z) x,core_shell hδ]
  refine ⟨h₁,norm_pos_iff.mpr (kernel_ne (zero_disk.mpr ha) (zero_disk.mpr hx')),?_⟩
  have he : ‖x-(shell δ : ℂ)*x‖ ≤ δ/4 := by
    rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,shell,sub_sub_cancel,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx'.le
  rw [node_kernel δ hz]
  linarith [core_distance hx hz,norm_sub_le_norm_sub_add_norm_sub z x ((shell δ : ℂ)*x)]

theorem node_log (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hz : z ∈ T) (hx : ‖x‖ ≤ core δ) :
    δ * poissonKernel 0 x z ≤ 32 * (Real.log ‖kernel (node δ z) x‖ - Real.log ‖x-node δ z‖) := by
  have hx' := hx.trans_lt (core_lt hδ)
  obtain ⟨hp,hq,hle⟩ := node_bounds hδ hδ' hz hx
  have hd : δ/4 ≤ depth (node δ z) := by
    rw [depth,node_norm hδ' hz,shell]
    nlinarith
  have h₁ := depth_pos (zero_disk.mpr hx')
  have h₂ : 0 < ‖z-x‖ := by linarith [core_distance hx hz]
  have h₃ : δ * poissonKernel 0 x z ≤ 16*(depth x * depth (node δ z)/‖kernel (node δ z) x‖^2) := by
    rw [poisson_at _ hz,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
      (by positivity) (by positivity)]
    change δ * depth x * _ ≤ _
    have ha := pow_le_pow_left₀ hq.le hle 2
    linarith [mul_le_mul_of_nonneg_left ha (mul_pos hδ h₁).le,
      mul_le_mul_of_nonneg_left hd (mul_nonneg h₁.le (sq_nonneg ‖z-x‖))]
  have he := Real.log_le_sub_one_of_pos
    (by positivity : 0 < ‖x-node δ z‖^2 / ‖kernel (node δ z) x‖^2)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at he
  push_cast at he
  rw [depth_mul,sub_div,div_self (by positivity)] at h₃
  linarith

end Boundary12
