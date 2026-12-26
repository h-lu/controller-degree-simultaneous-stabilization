module

public import Boundary12.NodeWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The derivative of log distance on a ray is given by the Poisson
kernel. This permits a direct bound for the logarithmic denominator
without a second angular subdivision. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric Set OAI.CrouzeixHilbert.Conformal
open scoped ComplexConjugate

namespace Boundary12

variable {t δ : ℝ} {z v : ℂ}

theorem ray_distance_sq (hz : z ∈ T) (v : ℂ) (t : ℝ) :
    ‖z - (t:ℂ)*v‖^2 = 1 + t^2 * ‖v‖^2 - 2*t*(z * conj v).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm z,mem_sphere_zero_iff_norm.mp hz,
    Complex.normSq_mul,Complex.normSq_ofReal,← Complex.sq_norm,map_mul,Complex.conj_ofReal,
    mul_left_comm z,Complex.re_ofReal_mul]
  ring

theorem ray_log_deriv (hz : z ∈ T) (ht : 0 < t) (hv : ‖(t:ℂ)*v‖ < 1) :
    HasDerivAt (fun s : ℝ => Real.log ‖z-(s:ℂ)*v‖)
      ((1 - poissonKernel 0 ((t:ℂ)*v) z)/(2*t)) t := by
  let f := fun s : ℝ => 1 + s^2 * ‖v‖^2 - 2*s*(z * conj v).re
  have hf : HasDerivAt f (2*t*‖v‖^2 - 2*(z * conj v).re) t := by
    simpa [f] using! ((((hasDerivAt_id' t).pow 2).mul_const (‖v‖^2)).const_add 1).sub
      (((hasDerivAt_id' t).const_mul 2).mul_const (z * conj v).re)
  have hx : ‖z-(t:ℂ)*v‖ ≠ 0 := (show 0 < ‖z-(t:ℂ)*v‖ by
    linarith [norm_sub_norm_le z ((t:ℂ)*v),mem_sphere_zero_iff_norm.mp hz]).ne'
  have hn : f t ≠ 0 := by unfold f; rw [← ray_distance_sq hz]; exact pow_ne_zero _ hx
  have he : (fun s : ℝ => Real.log ‖z-(s:ℂ)*v‖) = fun s => Real.log (f s)/2 := by
    funext s
    unfold f
    rw [← ray_distance_sq hz,Real.log_pow]
    push_cast
    ring
  rw [he,poisson_at _ hz,ray_distance_sq hz,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ht.le,mul_pow]
  convert (hf.log hn).div_const 2 using 1
  change (1 - (1-t^2*‖v‖^2)/f t)/(2*t) = (2*t*‖v‖^2 - 2*(z * conj v).re)/f t/2
  field_simp
  unfold f
  ring

theorem segment_bound (ht : t ∈ Icc (1/2 : ℝ) 1) (hv : ‖v‖ ≤ core δ) :
    ‖(t:ℂ)*v‖ ≤ t * core δ ∧ t*core δ ≤ core δ := by
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht₀]
  exact ⟨mul_le_mul_of_nonneg_left hv ht₀,mul_le_of_le_one_left
    ((norm_nonneg _).trans hv) ht.2⟩

def rayLog (n : ℕ) (m : ℕ → ℕ) (v : ℂ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, (m j : ℝ) * Real.log ‖circleNode n j - (t:ℂ)*v‖

theorem rayLog_slope (n : ℕ) (m : ℕ → ℕ) (ht : t ∈ Icc (1/2 : ℝ) 1) (hv : ‖(t:ℂ)*v‖ < 1) :
    ∃ d : ℝ, HasDerivAt (rayLog n m v) d t ∧ -poissonSum n m ((t:ℂ)*v) ≤ d := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  let P := fun j => poissonKernel 0 ((t:ℂ)*v) (circleNode n j)
  let d := fun j => (m j : ℝ)*((1-P j)/(2*t))
  refine ⟨∑ j ∈ Finset.range n, d j,HasDerivAt.fun_sum fun j _ =>
    (ray_log_deriv (circleNode_mem n j) ht₀ hv).const_mul (m j : ℝ),?_⟩
  unfold poissonSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 ≤ P j := poissonKernel_nonneg (zero_disk.mpr hv) (circleNode_mem n j)
  have hh : -P j ≤ (1-P j)/(2*t) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.1 hp])
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem rayLog_half (n : ℕ) (m : ℕ → ℕ) (hv : ‖v‖ ≤ 1) :
    -(↑(∑ j ∈ Finset.range n, m j) : ℝ) ≤ rayLog n m v (1/2) := by
  rw [Nat.cast_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hx : 1/2 ≤ ‖circleNode n j - ((↑(1/2:ℝ) : ℂ)*v)‖ := by
    have h := norm_sub_norm_le (circleNode n j) ((↑(1/2:ℝ) : ℂ)*v)
    rw [mem_sphere_zero_iff_norm.mp (circleNode_mem n j),norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    linarith
  have hl := Real.log_le_log (by norm_num) hx
  rw [Real.log_div one_ne_zero two_ne_zero,Real.log_one] at hl
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  simpa using mul_le_mul_of_nonneg_left (show -1 ≤ ‖circleNode n j - ((↑(1/2:ℝ) : ℂ)*v)‖.log
    by linarith) (Nat.cast_nonneg (m j) : (0:ℝ) ≤ m j)

end Boundary12
