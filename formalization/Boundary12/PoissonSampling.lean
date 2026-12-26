module

public import Boundary12.HarmonicEnvelope
public import DegreeTools.CircleSampling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Poisson sampling on an equally spaced mesh. At points with depth
at least δ/2 the discrete extension of sampled heights is comparable
to the original harmonic function. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric InnerProductSpace OAI.CrouzeixHilbert.Conformal
open scoped Real

namespace Boundary12

variable {δ K : ℝ} {H : ℂ → ℝ} {x z w : ℂ}

def countArcs (δ : ℝ) : ℕ := ⌈128/δ⌉₊

theorem countArcs_pos (hδ : 0 < δ) : 0 < countArcs δ := Nat.ceil_pos.mpr (by positivity)

theorem countArcs_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    128 ≤ δ * countArcs δ ∧ δ * countArcs δ ≤ 129 := by
  have h₁ := (div_le_iff₀ hδ).mp (Nat.le_ceil (128/δ))
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 128/δ)) hδ
  rw [add_mul,div_mul_cancel₀ _ hδ.ne'] at h₂
  unfold countArcs
  constructor <;> linarith

theorem meshWidth_bound (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    meshWidth (countArcs δ) ≤ δ/16 := by
  have hn : 0 < (countArcs δ : ℝ) := by exact_mod_cast countArcs_pos hδ
  exact (div_le_iff₀ hn).mpr (by linarith [Real.pi_lt_four,(countArcs_bounds hδ hδ').1])

theorem Envelope.near (h : Envelope δ K H) (hδ : 0 < δ) (hw : w ∈ T)
    (hd : dist z w ≤ δ/16) : H z ≤ 3*H w := by
  have hl := mem_sphere_zero_iff_norm.mp hw
  have hm : ball w (δ/8) ⊆ ball (0:ℂ) (width δ) :=
    ball_subset_ball' (by rw [dist_zero_right,hl]; unfold width; linarith)
  have hh : HarmonicOnNhd H (ball w (δ/8)) := fun _ hx => h.harmonic _ (hm hx)
  have hp (y) (hy : y ∈ ball w (δ/8)) := zero_lt_one.trans_le (h.lower _ (hm hy))
  obtain ⟨ξ,hξ,he⟩ := polar_direction (z-w)
  rw [dist_eq_norm] at hd
  have ha := harnack_ray hh hp hξ le_rfl (norm_nonneg (z-w)) (by linarith)
  rw [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,add_zero,he,add_sub_cancel] at ha
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (hp w (mem_ball_self (by positivity))).le)
  rw [div_le_iff₀ (mul_pos (by linarith) (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_right hd hδ.le]

theorem core_distance (hx : ‖x‖ ≤ core δ) (hz : z ∈ T) :
    δ/2 ≤ ‖z-x‖ := by
  unfold core at hx
  linarith [norm_sub_norm_le z x,mem_sphere_zero_iff_norm.mp hz]

theorem poisson_at (x : ℂ) (hz : z ∈ T) :
    poissonKernel 0 x z = (1-‖x‖^2)/‖z-x‖^2 := by
  rw [poissonKernel_def,sub_zero,sub_zero,mem_sphere_zero_iff_norm.mp hz,one_pow]

theorem poisson_near (hδ : 0 < δ) (hx : ‖x‖ ≤ core δ) (hz : z ∈ T) (hw : w ∈ T)
    (hd : dist z w ≤ δ/16) : poissonKernel 0 x z ≤ 4*poissonKernel 0 x w := by
  have hx' := hx.trans_lt (core_lt hδ)
  have ht : 0 ≤ 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have h₁ := core_distance hx hz
  have h₂ := core_distance hx hw
  rw [dist_comm,dist_eq_norm] at hd
  have h₃ : ‖w-x‖ ≤ 2*‖z-x‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub w z x]
  have hz' : 0 < ‖z-x‖ := by linarith
  have hw' : 0 < ‖w-x‖ := by linarith
  rw [poisson_at _ hz,poisson_at _ hw,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw'.le h₃ 2) ht]

def sampled (n : ℕ) (H : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∑ j ∈ Finset.range n, poissonKernel 0 x (circleNode n j) * H (circleNode n j)

theorem Envelope.sample (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : ‖x‖ ≤ core δ) :
    let n := countArcs δ
    n * H x ≤ 12 * sampled n H x ∧ sampled n H x ≤ 12 * (n * H x) := by
  have hx' := zero_disk.mpr (hx.trans_lt (core_lt hδ))
  have hh : HarmonicOnNhd H E :=
    fun _ hz => h.harmonic _ (closedBall_subset_ball (width_gt hδ) hz)
  have hc : ContinuousOn (poissonKernel 0 x) T := by
    simpa only [abs_one] using continuousOn_poissonKernel hx'
  have hf : ContinuousOn (poissonKernel 0 x • H) T :=
    hc.mul (hh.continuousOn.mono sphere_subset_closedBall)
  have hb (z) (hz : z ∈ T) (w) (hw : w ∈ T) (hd : dist z w ≤ meshWidth (countArcs δ)) :
      (poissonKernel 0 x • H) z ≤ 12 * (poissonKernel 0 x • H) w := by
    have hd' := hd.trans (meshWidth_bound hδ hδ')
    have hp := poissonKernel_nonneg hx' hw
    have hq := zero_le_one.trans (h.lower z (closedBall_subset_ball (width_gt hδ)
      (sphere_subset_closedBall hz)))
    change poissonKernel 0 x z * H z ≤ 12 * (poissonKernel 0 x w * H w)
    linarith [mul_le_mul (poisson_near hδ hx hz hw hd') (h.near hδ hw hd') hq
      (by positivity : 0 ≤ 4*poissonKernel 0 x w)]
  have he := circle_sample (countArcs_pos hδ) hf hb
  rw [hh.circleAverage_poissonKernel_smul hx'] at he
  exact he

end Boundary12
