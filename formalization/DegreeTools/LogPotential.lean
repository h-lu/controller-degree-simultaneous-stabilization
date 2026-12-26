module

public import DegreeTools.CenteredPair
public import DegreeTools.HarmonicSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The harmonic support inequalities for log squared length and
its negative corrected by the disk barrier. -/

@[expose] public section
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace DiskBounds

variable {f g : ℂ → ℂ} {c z : ℂ}

theorem Regular.logmass (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1)
    (hz : z ∈ ball (0:ℂ) 1) (ha : align f g c z ≠ 0) :
    Real.log (mass f g z) + Real.log (mass f g c) =
    2 * Real.log ‖align f g c z‖ + Real.log (1 + (‖offset f g c z‖ / ‖align f g c z‖)^2) := by
  have hn := norm_pos_iff.mpr ha
  have he : mass f g z * mass f g c = ‖align f g c z‖^2 *
      (1 + (‖offset f g c z‖ / ‖align f g c z‖)^2) := by
    rw [gram_mass,div_pow,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  rw [← Real.log_mul (h.pos hz).ne' (h.pos hc).ne',he,Real.log_mul (by positivity)
    (by positivity),Real.log_pow]
  norm_num

theorem logdepth (hc : c ∈ ball (0:ℂ) 1) (hz : z ∈ ball (0:ℂ) 1) :
    0 < 1 - (‖z-c‖ / ‖kernel c z‖)^2 ∧
    Real.log (depth z) + Real.log (depth c) =
    2 * Real.log ‖kernel c z‖ + Real.log (1 - (‖z-c‖ / ‖kernel c z‖)^2) := by
  have hk := norm_pos_iff.mpr (kernel_ne hc hz)
  have he : depth z * depth c =
      ‖kernel c z‖^2 * (1 - (‖z-c‖ / ‖kernel c z‖)^2) := by
    rw [depth_mul,div_pow,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  have hp := pos_of_mul_pos_right
    ((mul_pos (depth_pos hz) (depth_pos hc)).trans_eq he) (sq_nonneg _)
  refine ⟨hp,?_⟩
  rw [← Real.log_mul (depth_pos hz).ne' (depth_pos hc).ne',he,
    Real.log_mul (by positivity) hp.ne',Real.log_pow]
  norm_num

theorem Regular.align_harmonic (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1) :
    HarmonicAt (fun z => Real.log ‖align f g c z‖) c :=
  ((h.align_diff c).analyticOnNhd isOpen_ball _ hc).harmonicAt_log_norm
    (norm_pos_iff.mp (by rw [h.align_norm hc]; exact h.pos hc))

theorem kernel_harmonic (hc : c ∈ ball (0:ℂ) 1) :
    HarmonicAt (fun z => Real.log ‖kernel c z‖) c :=
  (show AnalyticAt ℂ (kernel c) c by unfold kernel; fun_prop).harmonicAt_log_norm (kernel_ne hc hc)

theorem Regular.near (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1) :
    ∀ᶠ z in 𝓝 c, z ∈ ball (0:ℂ) 1 ∧ align f g c z ≠ 0 := by
  have hs := isOpen_ball.mem_nhds hc
  exact (eventually_mem_set.mpr hs).and
    (((h.align_diff c).continuousOn.continuousAt hs).eventually_ne
      (norm_pos_iff.mp (by rw [h.align_norm hc]; exact h.pos hc)))

theorem Regular.lower_support (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1) :
    Supported (fun z => Real.log (mass f g z)) c := by
  refine ⟨fun z => 2 * Real.log ‖align f g c z‖,(h.align_harmonic hc).const_smul (c := (2:ℝ)),?_⟩
  filter_upwards [h.near hc] with z hz
  rw [h.align_norm hc]
  have he := h.logmass hc hz.1 hz.2
  linarith [Real.log_nonneg (le_add_of_nonneg_right
    (sq_nonneg (‖offset f g c z‖ / ‖align f g c z‖)) : (1:ℝ) ≤ _)]

def barrier (A : ℝ) := (2*A+1)^2

theorem log_error {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 < 1-b^2) (h : a ≤ K*b) :
    Real.log (1+a^2) + K^2 * Real.log (1-b^2) ≤ 0 := by
  have hs := pow_le_pow_left₀ ha h 2
  rw [mul_pow] at hs
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) (sq_nonneg K)]

theorem Regular.upper_support (h : Regular f g) (hc : c ∈ ball (0:ℂ) 1)
    {A : ℝ} (hb : (1-‖c‖) * ‖wedge f g c‖ ≤ A * mass f g c) :
    Supported (fun z => -Real.log (mass f g z) - barrier A * Real.log (depth z)) c := by
  let B := barrier A
  refine ⟨fun z => -2 * Real.log ‖align f g c z‖ - (2*B) * Real.log ‖kernel c z‖,
    ((h.align_harmonic hc).const_smul (c := (-2:ℝ))).sub
      ((kernel_harmonic hc).const_smul (c := 2*B)),?_⟩
  filter_upwards [h.near hc,h.offset_estimate hc hb] with z hz hq
  have he := h.logmass hc hz.1 hz.2
  have hd := logdepth hc hz.1
  have hr : ‖offset f g c z‖ / ‖align f g c z‖ ≤ (2*A+1) * (‖z-c‖ / ‖kernel c z‖) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (norm_pos_iff.mpr hz.2)
      (norm_pos_iff.mpr (kernel_ne hc hz.1))]
    exact hq.trans (le_of_eq (by ring))
  have hi := log_error (by positivity) hd.1 hr
  rw [h.align_norm hc,kernel_center,Complex.norm_real,Real.norm_of_nonneg (depth_pos hc).le]
  unfold B barrier
  linarith only [hi,he,congrArg (fun x => (2*A+1)^2 * x) hd.2]

end DiskBounds
