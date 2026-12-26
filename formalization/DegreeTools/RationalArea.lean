module

public import DegreeTools.WeightedArea
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.RingTheory.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-! The spherical area inequality for a polynomial column. Common factors are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Polynomial OAI.Brennan
open scoped Topology ENNReal Real

namespace ControllerArea

/-- The area change of a complex differentiable function in the real plane. -/
theorem real_det {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a z) :
    LinearMap.det (fderiv ℝ f z).toLinearMap = ‖a‖ ^ 2 := by
  have hlin : (fderiv ℝ f z).toLinearMap = Algebra.lmul ℝ ℂ a := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext x
    change x * a = a * x
    exact mul_comm _ _
  rw [hlin, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- Homogeneous evaluation of the spherical derivative, with denominator first. -/
def speed (Q P : ℂ[X]) (z : ℂ) : ℝ :=
  ‖Q.eval z * (derivative P).eval z - P.eval z * (derivative Q).eval z‖ /
    (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2)

/-- Rational map in an affine coordinate. Only used off the zeros of Q. -/
def chart (Q P : ℂ[X]) (z : ℂ) : ℂ := P.eval z / Q.eval z

private def regular (Q P : ℂ[X]) : Set ℂ :=
  {z | Q.eval z ≠ 0 ∧ Q.eval z * (derivative P).eval z - P.eval z * (derivative Q).eval z ≠ 0}

private theorem regular_measurable (Q P : ℂ[X]) : MeasurableSet (regular Q P) := by
  have hc (p : ℂ[X]) : Continuous (fun z => p.eval z) :=
    continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt
  exact (isOpen_ne_fun (hc Q) continuous_const).measurableSet.inter
    (isOpen_ne_fun (((hc Q).mul (hc (derivative P))).sub
      ((hc P).mul (hc (derivative Q)))) continuous_const).measurableSet

private theorem chart_smooth {Q P : ℂ[X]} {z : ℂ} (hz : z ∈ regular Q P) :
    ContDiffAt ℝ 1 (chart Q P) z := by
  have hc (p : ℂ[X]) : ContDiff ℂ 1 (fun w => p.eval w) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simpa only [eval_add] using hf.add hg
    | monomial n a => simpa only [eval_monomial, id_eq] using!
        (contDiff_const (c := a)).mul ((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow n)
  exact ((hc P).contDiffAt.div (hc Q).contDiffAt hz.1).restrict_scalars ℝ

private theorem chart_det {Q P : ℂ[X]} {z : ℂ} (hz : Q.eval z ≠ 0) :
    LinearMap.det (fderiv ℝ (chart Q P) z).toLinearMap =
      ‖Q.eval z * (derivative P).eval z - P.eval z * (derivative Q).eval z‖ ^ 2 /
        (‖Q.eval z‖ ^ 2) ^ 2 := by
  have hd := real_det ((P.hasDerivAt z).div (Q.hasDerivAt z) hz)
  rw [mul_comm _ (Q.eval z), norm_div, norm_pow, div_pow] at hd
  exact hd

private theorem chart_reg {Q P : ℂ[X]} {z : ℂ} (hz : z ∈ regular Q P) :
    LinearMap.det (fderiv ℝ (chart Q P) z).toLinearMap ≠ 0 := by
  rw [chart_det hz.1]
  exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2))
    (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz.1)))

private theorem fiber_bound (Q P : ℂ[X]) (w : ℂ) :
    fiberMultiplicity (chart Q P) (regular Q P) w ≤
      ((max Q.natDegree P.natDegree : ℕ) : ℝ≥0∞) := by
  classical
  let R := P - C w * Q
  have hsub : {z | z ∈ regular Q P ∧ chart Q P z = w} ⊆ (↑R.roots.toFinset : Set ℂ) := by
    rintro z ⟨hz,hw⟩
    have hn : R ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      change P = C w * Q at he
      apply hz.2
      simp only [he, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
      ring
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hn]
    simp only [IsRoot.def, R, eval_sub, eval_mul, eval_C]
    exact sub_eq_zero.mpr ((div_eq_iff hz.1).mp hw)
  refine (measure_mono (μ := Measure.count) hsub).trans ?_
  rw [Measure.count_apply_finset]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' R).trans
    ((natDegree_sub_le P (C w * Q)).trans
      (max_le (le_max_right _ _) ((natDegree_C_mul_le w Q).trans (le_max_left _ _)))))

theorem speed_nonneg (Q P : ℂ[X]) (z : ℂ) : 0 ≤ speed Q P z := by
  unfold speed
  positivity

theorem measurable_speed (Q P : ℂ[X]) : Measurable (speed Q P) := by
  have hm (p : ℂ[X]) : Measurable (fun z => p.eval z) :=
    (continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt).measurable
  exact (((hm Q).mul (hm (derivative P))).sub ((hm P).mul (hm (derivative Q)))).norm.div
    (((hm Q).norm.pow_const 2).add ((hm P).norm.pow_const 2))

private theorem chart_density {Q P : ℂ[X]} {z : ℂ} (hz : Q.eval z ≠ 0) :
    ENNReal.ofReal |LinearMap.det (fderiv ℝ (chart Q P) z).toLinearMap| *
        weight (chart Q P z) = ENNReal.ofReal (speed Q P z ^ 2) := by
  rw [chart_det hz, abs_of_nonneg (by positivity), weight, chart, speed,
    ← ENNReal.ofReal_mul (by positivity), norm_div, div_pow, div_pow]
  congr 1
  have h := norm_ne_zero_iff.mpr hz
  rw [mul_one_div, ← div_mul_eq_div_div, ← mul_pow, mul_add, mul_one,
    mul_div_cancel₀ _ (pow_ne_zero 2 h)]

theorem ae_off_poles {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᵐ z : ℂ, Q.eval z ≠ 0 := by
  classical
  rw [ae_iff]
  apply measure_mono_null (t := (↑Q.roots.toFinset : Set ℂ)) _ (Q.roots.toFinset.finite_toSet.measure_zero _)
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
  exact not_not.mp hz

/-- §7.2. Integrating the squared spherical derivative costs at most π per
degree of the column. The polynomial fiber bound includes constant maps.
At ordinary critical points the density vanishes identically. -/
theorem spherical_area_le (Q P : ℂ[X]) :
    (∫⁻ z, ENNReal.ofReal (speed Q P z ^ 2)) ≤
      (max Q.natDegree P.natDegree : ℕ) * ENNReal.ofReal π := by
  classical
  by_cases hQ : Q = 0
  · simp [hQ, speed]
  let g := fun z => ENNReal.ofReal (speed Q P z ^ 2)
  have he : g =ᵐ[volume] (regular Q P).indicator g := by
    filter_upwards [ae_off_poles hQ] with z hz
    by_cases h : z ∈ regular Q P
    · exact (indicator_of_mem h g).symm
    · have hzero := not_not.mp (fun h' => h ⟨hz,h'⟩)
      simp [indicator_of_notMem h, g, speed, hzero]
  calc
    _ = ∫⁻ z in regular Q P, g z := by
      rw [← lintegral_indicator (regular_measurable Q P)]
      exact lintegral_congr_ae he
    _ = ∫⁻ w, fiberMultiplicity (chart Q P) (regular Q P) w * weight w := by
      rw [← weighted_area (regular_measurable Q P) (fun _ => chart_smooth)
        (fun _ => chart_reg) measurable_weight]
      exact setLIntegral_congr_fun (regular_measurable Q P)
        (fun _ hz => (chart_density hz.1).symm)
    _ ≤ ∫⁻ w, (max Q.natDegree P.natDegree : ℕ) * weight w :=
      lintegral_mono (fun w => mul_le_mul_left (fiber_bound Q P w) _)
    _ = _ := by rw [lintegral_const_mul _ measurable_weight, integral_weight]

end ControllerArea
