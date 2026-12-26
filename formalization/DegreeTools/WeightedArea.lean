module

public import DegreeTools.Area
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Change of variables with nonnegative weights, and the mass of the spherical density. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function OAI.Brennan
open scoped Topology ENNReal Real

namespace ControllerArea

/-- On the regular locus we can insert a weight on the target before adding
the branches. No finiteness of the fibers is needed for this equality. -/
theorem weighted_area {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, ContDiffAt ℝ 1 f z)
    (hreg : ∀ z ∈ s, LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in s, ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| * g (f z)) =
      ∫⁻ w, fiberMultiplicity f s w * g w := by
  obtain ⟨p,hpm,hpd,hpu,hpi⟩ := exists_countable_injective_partition hs hf hreg
  have hps (n) : p n ⊆ s := hpu ▸ subset_iUnion p n
  have hder (n) (z) (hz : z ∈ p n) : HasFDerivWithinAt f (fderiv ℝ f z) (p n) z :=
    ((hf z (hps n hz)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have him (n) : MeasurableSet (f '' p n) :=
    measurable_image_of_fderivWithin (hpm n) (hder n) (hpi n)
  have hm (w) : fiberMultiplicity f s w * g w =
      ∑' n, (f '' p n).indicator g w := by
    rw [fiberMultiplicity_partition hpd hpu hpi, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro n
    by_cases hw : w ∈ f '' p n <;> simp [hw]
  simp_rw [hm]
  conv_lhs => rw [← hpu, lintegral_iUnion hpm hpd]
  rw [lintegral_tsum (fun n => (hg.indicator (him n)).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_indicator (him n)]
  exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hpm n) (hder n) (hpi n) g).symm

/-- Area density in the affine chart, with spherical derivative |K'|/(1+|K|²). -/
def weight (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + ‖w‖ ^ 2) ^ 2)

theorem measurable_weight : Measurable weight := by
  unfold weight
  fun_prop

theorem radial_integral :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r / (1 + r ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / 2) := by
  let F := fun x : ℝ => (-1 / 2) / (1 + x ^ 2)
  let g := fun x : ℝ => x / (1 + x ^ 2) ^ 2
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt F (g x) x := by
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    unfold F g
    convert (hasDerivAt_const x (-1/2 : ℝ)).div
        (((hasDerivAt_id' x).pow 2).const_add 1) hx using 1
    simp only [Pi.pow_apply]
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
    exact tendsto_const_nhds.div_atTop ht'
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x :=
    fun _ hx => div_nonneg (le_of_lt hx) (sq_nonneg _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos ht
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
    (ae_restrict_mem measurableSet_Ioi).mono hpos
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht]
  norm_num [F]

theorem integral_weight : (∫⁻ w, weight w) = ENNReal.ofReal π := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have eq (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      ENNReal.ofReal p.1 • weight (Complex.polarCoord.symm p) =
        ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) := by
    have h : 0 < p.1 := hp.1
    rw [weight, Complex.norm_polarCoord_symm, abs_of_pos h, smul_eq_mul,
        ← ENNReal.ofReal_mul h.le, mul_one_div]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet eq,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl,
      Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [setLIntegral_const, Real.volume_Ioo]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, radial_integral,
      ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  · fun_prop

end ControllerArea
