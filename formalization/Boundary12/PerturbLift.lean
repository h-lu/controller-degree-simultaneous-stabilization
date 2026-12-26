module

public import Boundary12.CriticalLift
public import Boundary12.CoverTransport
public import DegreeTools.HalfPlane
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quantitative perturbation control for the lift (Proposition 5.3, eq. 5.3)
and the weak-type half-plane bound (eq. 5.5). -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup WienerAlgebra
open MeasureTheory Real
open scoped ComplexConjugate Topology

namespace Boundary12

variable {p : ℕ}

/-! ### 1. Cauchy derivative, Carathéodory, Schwarz–Pick, and eq. (5.5) -/

/-- Simple mean-value helper: `circleAverage g 0 r = g 0` when `g` is holomorphic on `ball 0 R`. -/
private theorem circleAverage_eq_of_differentiableOn {g : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hg_d : DifferentiableOn ℂ g (ball 0 R)) :
    Real.circleAverage g 0 r = g 0 := by
  have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) countable_empty (mem_ball_self hr)
    (hg_d.continuousOn.mono (closedBall_subset_ball hR))
    (fun ξ hξ => hg_d.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hξ.1)))
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Real.circleAverage_def]
  have heq : (∮ ξ in C(0, r), (ξ - 0)⁻¹ • g ξ) =
      Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [sub_zero, deriv_circleMap, smul_eq_mul, circleMap_zero]
    have hne : (r : ℂ) * Complex.exp (↑θ * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    field_simp [hne]; simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [heq] at hc
  rw [Complex.real_smul]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r θ) = (2 * Real.pi : ℂ) * g 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hc, smul_eq_mul]; ring
  rw [hI_eq, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [h2pi]

/-- Simple Cauchy derivative bound on a disk: `‖g‖ ≤ M` on `closedBall c r` gives `‖deriv g c‖ ≤ M / r`. -/
theorem cauchy_deriv_bound {g : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hg_c : ContinuousOn g (closedBall c r))
    (hg_d : DifferentiableOn ℂ g (ball c r))
    (hg_bd : ∀ z ∈ sphere c r, ‖g z‖ ≤ M) :
    ‖deriv g c‖ ≤ M / r := by
  have heq : deriv g c = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ ξ in C(c, r), (ξ - c) ^ (-2 : ℤ) • g ξ := by
    have hci : CircleIntegrable g c r := (hg_c.mono sphere_subset_closedBall).circleIntegrable hr.le
    have hd := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci
      (by rw [abs_of_pos hr, mem_sphere, dist_self]; exact hr.ne)).const_mul
      ((2 * Real.pi * Complex.I)⁻¹)
    have hev : g =ᶠ[𝓝 c] fun x => (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(c, r), (ξ - x)⁻¹ • g ξ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx
      have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hx hg_c (fun ξ hξ => hg_d.differentiableAt (isOpen_ball.mem_nhds hξ.1))
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    simpa only [smul_eq_mul, show (-2 : ℤ) = -(2 : ℤ) by norm_num] using (hd.congr_of_eventuallyEq hev).deriv
  have hci_bd : ‖∮ ξ in C(c, r), (ξ - c) ^ (-2 : ℤ) • g ξ‖ ≤ 2 * Real.pi * r * (r ^ (-2 : ℤ) * M) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ξ hξ => by
      have hxn : ‖ξ - c‖ = r := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hr] using hξ
      rw [norm_smul, norm_zpow, hxn]
      exact mul_le_mul_of_nonneg_left (hg_bd ξ (by simpa [mem_sphere, dist_eq_norm, abs_of_pos hr] using hξ))
        (zpow_nonneg hr.le _)
  rw [heq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc (2 * Real.pi)⁻¹ * ‖∮ ξ in C(c, r), (ξ - c) ^ (-2 : ℤ) • g ξ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r ^ (-2 : ℤ) * M)) :=
        mul_le_mul_of_nonneg_left hci_bd (by positivity)
    _ = M / r := by
        rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
        field_simp [Real.pi_ne_zero, hr.ne']

/-- Carathéodory coefficient and `WienerSeq` norm bound: if `g` is holomorphic on `ball 0 R`
(`1 < R`), `g 0 = 0`, and `Re(g ζ) ≥ -M` on `‖ζ‖ = 1` (`M ≥ 0`), then for every `n ≥ 1`,
`‖laurentCoeff 1 g n‖ ≤ 2 * M`, and for every `0 < r < 1`, `‖laurentSeq r g ...‖ ≤ 2 * M * r / (1 - r)`. -/
theorem caratheodory_coeff_bound {R M : ℝ} {g : ℂ → ℂ} (hR : 1 < R) (hM : 0 ≤ M)
    (hg_d : DifferentiableOn ℂ g (ball 0 R)) (hg_0 : g 0 = 0)
    (hg_re : ∀ ζ : ℂ, ‖ζ‖ = 1 → -M ≤ (g ζ).re) :
    (∀ n : ℕ, 1 ≤ n → ‖laurentCoeff 1 g n‖ ≤ 2 * M) ∧
    ∀ {r : ℝ} (hr : 0 < r) (hr1 : r < 1),
      ‖laurentSeq r g hr ⟨r / 2, R, half_pos hr, half_lt_self hr, hr1.trans hR,
        hg_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩‖ ≤ 2 * M * r / (1 - r) := by
  have hg_c : ContinuousOn g (sphere (0 : ℂ) 1) :=
    hg_d.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hR)
  have havg_eq_coeff : ∀ k : ℤ,
      laurentCoeff 1 g k = Real.circleAverage (fun ζ => g ζ * ζ ^ (-k)) 0 1 := fun k => by
    unfold laurentCoeff
    rw [Real.circleAverage_def, circleIntegral, Complex.ofReal_one, one_zpow, mul_one,
      Complex.real_smul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext θ
    have hexp : Complex.exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show (Complex.exp (↑θ * Complex.I)) ^ (-k - 1) =
        (Complex.exp (↑θ * Complex.I)) ^ (-k) * (Complex.exp (↑θ * Complex.I))⁻¹ by
      rw [zpow_sub₀ hexp, zpow_one, div_eq_mul_inv]]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [h2pi, Complex.I_ne_zero, hexp]
  have hneg_zero : ∀ n : ℕ, 1 ≤ n → laurentCoeff 1 g (-(n : ℤ)) = 0 := fun n hn => by
    unfold laurentCoeff
    have hnn : 0 ≤ (n : ℤ) - 1 := by omega
    have heq : (∮ w in C(0, 1), w ^ (-(-(n : ℤ)) - 1) * g w) =
        ∮ w in C(0, 1), w ^ (n - 1) * g w :=
      circleIntegral.integral_congr zero_le_one fun w _ => by
        rw [neg_neg, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [heq]
    have hd : DifferentiableOn ℂ (fun w => w ^ (n - 1) * g w) (ball 0 R) :=
      (differentiableOn_id.pow _).mul hg_d
    rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      countable_empty (hd.continuousOn.mono (closedBall_subset_ball hR))
      (fun w hw => hd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR (ball_subset_closedBall hw.1))))]
    simp
  have hzero_avg : Real.circleAverage (fun ζ => (g ζ).re) 0 1 = 0 := by
    have h0 := circleAverage_eq_of_differentiableOn one_pos hR hg_d
    rw [hg_0] at h0
    have hc_re : Real.circleAverage (fun ζ => (g ζ).re) 0 1 = (Real.circleAverage g 0 1).re := by
      rw [Real.circleAverage_def, Real.circleAverage_def, Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      have hci : IntervalIntegrable (fun θ : ℝ => g (circleMap 0 1 θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (hg_c.circleIntegrable zero_le_one).1
      exact Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hc_re, h0, Complex.zero_re]
  have hcoeff_bd : ∀ n : ℕ, 1 ≤ n → ‖laurentCoeff 1 g n‖ ≤ 2 * M := fun n hn => by
    have h1 := havg_eq_coeff (n : ℤ)
    have h2 : Real.circleAverage (fun ζ => conj (g ζ) * ζ ^ (-(n : ℤ))) 0 1 = 0 := by
      have hz := hneg_zero n hn
      rw [havg_eq_coeff (-(n : ℤ)), neg_neg] at hz
      have hc := congrArg conj hz
      rw [map_zero] at hc
      rw [Real.circleAverage_def] at hc ⊢
      have heq : (∫ θ in (0 : ℝ)..2 * Real.pi, conj (g (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-(n : ℤ))) =
          conj (∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (n : ℤ)) := by
        have hci : IntervalIntegrable (fun θ : ℝ => g (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (n : ℤ))
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
            (((hg_c.mul (continuousOn_id.zpow₀ _ fun z hz => Or.inl
              (by rw [id_eq]; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))).circleIntegrable zero_le_one).1)
        have hconj := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hci
        calc (∫ θ in (0 : ℝ)..2 * Real.pi, conj (g (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-(n : ℤ)))
            = ∫ θ in (0 : ℝ)..2 * Real.pi, conj (g (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (n : ℤ)) := by
                refine intervalIntegral.integral_congr fun θ _ => ?_
                rw [map_mul, map_zpow₀, zpow_neg]
                congr 1
                have hcn : conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ := by
                  simp only [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
                    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_neg]
                  congr 1; ring
                rw [hcn, inv_zpow]
          _ = conj (∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (n : ℤ)) := hconj
      rw [heq]; simpa [Complex.real_smul, map_mul, Complex.conj_ofReal] using hc
    have hsum_g : laurentCoeff 1 g n =
        Real.circleAverage (fun ζ => (2 * ((g ζ).re + M) : ℂ) * ζ ^ (-(n : ℤ))) 0 1 := by
      have hc_int1 : CircleIntegrable (fun ζ => g ζ * ζ ^ (-(n : ℤ))) 0 1 :=
        (hg_c.mul (continuousOn_id.zpow₀ _ fun z hz => Or.inl
          (by rw [id_eq]; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))).circleIntegrable zero_le_one
      have hc_int2 : CircleIntegrable (fun ζ => conj (g ζ) * ζ ^ (-(n : ℤ))) 0 1 :=
        ((Complex.continuous_conj.comp_continuousOn hg_c).mul (continuousOn_id.zpow₀ _ fun z hz => Or.inl
          (by rw [id_eq]; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))).circleIntegrable zero_le_one
      have hM_zero : Real.circleAverage (fun ζ : ℂ => (2 * M : ℂ) * ζ ^ (-(n : ℤ))) 0 1 = 0 := by
        rw [Real.circleAverage_def]
        have h1' : (∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 1 θ) ^ (-(n : ℤ))) = 0 := by
          let a : ℂ := (-(n : ℤ) : ℂ) * Complex.I
          have ha_ne : a ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)) Complex.I_ne_zero
          have hftc : (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (a * (θ : ℂ))) =
              Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) / a - Complex.exp (a * ((0 : ℝ) : ℂ)) / a :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ => Complex.exp (a * (θ : ℂ)) / a)
              (fun θ _ => by
                have hd0 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a θ := by
                  simpa using (hasDerivAt_id (θ : ℝ)).ofReal_comp.const_mul a
                have hd := (Complex.hasDerivAt_exp (a * (θ : ℂ))).comp θ hd0
                simpa [ha_ne, mul_div_cancel_right₀] using hd.div_const a)
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
          have he2 : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
            dsimp only [a]; rw [show ((-(n : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
              ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I]
          rw [he2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self] at hftc
          calc (∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 1 θ) ^ (-(n : ℤ)))
              = ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (a * (θ : ℂ)) := by
                  refine intervalIntegral.integral_congr fun θ _ => ?_
                  simp only [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul, a]
                  congr 1; push_cast; ring
            _ = 0 := hftc
        have hpull : (∫ θ in (0 : ℝ)..2 * Real.pi, (2 * M : ℂ) * (circleMap 0 1 θ) ^ (-(n : ℤ))) =
            (2 * M : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 1 θ) ^ (-(n : ℤ)) :=
          intervalIntegral.integral_const_mul _ _
        rw [hpull, h1', mul_zero, smul_zero]
      have hre_eq : (fun ζ : ℂ => (2 * (g ζ).re : ℂ) * ζ ^ (-(n : ℤ))) =
          (fun ζ => g ζ * ζ ^ (-(n : ℤ))) + (fun ζ => conj (g ζ) * ζ ^ (-(n : ℤ))) := by
        ext ζ; change (2 * (g ζ).re : ℂ) * ζ ^ (-(n : ℤ)) = g ζ * ζ ^ (-(n : ℤ)) + conj (g ζ) * ζ ^ (-(n : ℤ))
        have hre2 : g ζ + conj (g ζ) = (2 * (g ζ).re : ℂ) := by
          apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]; ring
        rw [← add_mul, hre2]
      have hadd : Real.circleAverage (fun ζ => (2 * (g ζ).re : ℂ) * ζ ^ (-(n : ℤ))) 0 1 = laurentCoeff 1 g n := by
        rw [hre_eq, Real.circleAverage_add hc_int1 hc_int2, ← h1, h2, add_zero]
      have hc_int_re : CircleIntegrable (fun ζ => (2 * (g ζ).re : ℂ) * ζ ^ (-(n : ℤ))) 0 1 := by
        rw [hre_eq]; exact hc_int1.add hc_int2
      have hc_int_M : CircleIntegrable (fun ζ : ℂ => (2 * M : ℂ) * ζ ^ (-(n : ℤ))) 0 1 :=
        (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun z hz => Or.inl
          (by rw [id_eq]; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))).circleIntegrable zero_le_one
      have hsum_eq : (fun ζ : ℂ => (2 * ((g ζ).re + M) : ℂ) * ζ ^ (-(n : ℤ))) =
          (fun ζ => (2 * (g ζ).re : ℂ) * ζ ^ (-(n : ℤ))) + (fun ζ => (2 * M : ℂ) * ζ ^ (-(n : ℤ))) := by
        ext ζ; simp only [Pi.add_apply]; push_cast; ring
      rw [hsum_eq, Real.circleAverage_add hc_int_re hc_int_M, hadd, hM_zero, add_zero]
    rw [hsum_g]
    have hc_dom : CircleIntegrable (fun ζ => 2 * ((g ζ).re + M)) 0 1 :=
      (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hg_c).add continuousOn_const)).circleIntegrable zero_le_one
    have hc_norm : CircleIntegrable (fun ζ => ‖(2 * ((g ζ).re + M) : ℂ) * ζ ^ (-(n : ℤ))‖) 0 1 :=
      ((continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn hg_c)).add continuousOn_const)).mul
        (continuousOn_id.zpow₀ _ fun z hz => Or.inl
          (by rw [id_eq]; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)))).norm.circleIntegrable zero_le_one
    calc ‖Real.circleAverage (fun ζ => (2 * ((g ζ).re + M) : ℂ) * ζ ^ (-(n : ℤ))) 0 1‖
        ≤ Real.circleAverage (fun ζ => ‖(2 * ((g ζ).re + M) : ℂ) * ζ ^ (-(n : ℤ))‖) 0 1 :=
          Real.norm_circleAverage_le_circleAverage_norm
      _ ≤ Real.circleAverage (fun ζ => 2 * ((g ζ).re + M)) 0 1 := by
          refine Real.circleAverage_mono hc_norm hc_dom fun ζ hζ => ?_
          have hζn : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
          rw [norm_mul, norm_zpow, hζn, one_zpow, mul_one]
          have hnn : 0 ≤ 2 * ((g ζ).re + M) := by linarith [hg_re ζ hζn]
          have heq : (2 * ((g ζ).re + M) : ℂ) = ((2 * ((g ζ).re + M) : ℝ) : ℂ) := by push_cast; ring
          rw [heq, Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = 2 * M := by
          have hc_re : CircleIntegrable (fun ζ => (g ζ).re) 0 1 :=
            (Complex.continuous_re.comp_continuousOn hg_c).circleIntegrable zero_le_one
          have hc_c : CircleIntegrable (fun _ : ℂ => M) 0 1 := continuousOn_const.circleIntegrable zero_le_one
          have hsm : (fun ζ => 2 * ((g ζ).re + M)) = (2 : ℝ) • (fun ζ => (g ζ).re + M) := by
            ext ζ; simp [smul_eq_mul]
          rw [hsm, Real.circleAverage_smul,
            show (fun ζ => (g ζ).re + M) = (fun ζ => (g ζ).re) + (fun _ => M) from rfl,
            Real.circleAverage_add hc_re hc_c,
            hzero_avg, Real.circleAverage_const, zero_add, smul_eq_mul]
  refine ⟨hcoeff_bd, fun {r} hr hr1 => ?_⟩
  have hshift : ∀ k : ℤ, laurentCoeff r g k = laurentCoeff 1 g k * (r : ℂ) ^ k := fun k => by
    unfold laurentCoeff
    have hdz : DifferentiableOn ℂ (fun w : ℂ => w ^ (-k - 1)) {w : ℂ | r / 2 < ‖w‖ ∧ ‖w‖ < R} :=
      fun w hw => (hasDerivAt_zpow (-k - 1) w (Or.inl (norm_pos_iff.mp ((half_pos hr).trans hw.1)))).differentiableAt.differentiableWithinAt
    have hd : DifferentiableOn ℂ (fun w => w ^ (-k - 1) * g w) {w : ℂ | r / 2 < ‖w‖ ∧ ‖w‖ < R} :=
      hdz.mul (hg_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2)
    have hieq := circleIntegral_eq_of_annulus (half_pos hr).le (half_lt_self hr) hr1.le hR hd
    rw [hieq, Complex.ofReal_one, one_zpow, mul_one]
  rw [norm_eq_tsum]; simp only [laurentSeq_apply]
  have hsum : Summable (fun k : ℤ => ‖laurentCoeff r g k‖) :=
    summable_norm (laurentSeq r g hr ⟨r / 2, R, half_pos hr, half_lt_self hr, hr1.trans hR,
      hg_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩)
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖laurentCoeff r g k‖)
    (hsum.comp_injective Int.ofNat_injective)
    (hsum.comp_injective fun a b h => by omega)
  rw [hsplit]
  have hneg : ∀ n : ℕ, ‖laurentCoeff r g (-((n : ℤ) + 1))‖ = 0 := fun n => by
    rw [hshift, show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      hneg_zero (n + 1) (by omega), zero_mul, norm_zero]
  simp_rw [hneg, tsum_zero, add_zero]
  have hpos_bd : ∀ n : ℕ, ‖laurentCoeff r g n‖ ≤ (2 * M) * r ^ n := fun n => by
    cases n with
    | zero =>
      rw [Nat.cast_zero, hshift 0, zpow_zero, mul_one, pow_zero, mul_one]
      have h0 : laurentCoeff 1 g 0 = 0 := by
        rw [havg_eq_coeff 0]; simp only [neg_zero, zpow_zero, mul_one]
        exact (circleAverage_eq_of_differentiableOn one_pos hR hg_d).trans hg_0
      rw [h0, norm_zero]; positivity
    | succ k =>
      rw [hshift, zpow_natCast, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_right (hcoeff_bd (k + 1) (by omega)) (pow_nonneg hr.le _)
  have hpos_0 : laurentCoeff r g 0 = 0 := by
    rw [hshift, zpow_zero, mul_one]
    rw [havg_eq_coeff 0]; simp only [neg_zero, zpow_zero, mul_one]
    exact (circleAverage_eq_of_differentiableOn one_pos hR hg_d).trans hg_0
  have hgeom : Summable (fun n : ℕ => (2 * M * r) * r ^ n) :=
    (summable_geometric_of_lt_one hr.le hr1).mul_left _
  calc (∑' n : ℕ, ‖laurentCoeff r g n‖)
      = ∑' n : ℕ, ‖laurentCoeff r g (n + 1 : ℕ)‖ := by
        rw [Summable.tsum_eq_zero_add (f := fun n : ℕ => ‖laurentCoeff r g n‖)
          (hsum.comp_injective Int.ofNat_injective)]; simp [hpos_0]
    _ ≤ ∑' n : ℕ, (2 * M * r) * r ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          ((hsum.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective) hgeom
        have := hpos_bd (n + 1)
        rwa [pow_succ', ← mul_assoc] at this
    _ = 2 * M * r / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr1]; ring

/-- Half-plane Schwarz–Pick inequality: if `H` is holomorphic on `ball 0 1` with `0 < (H z).re`,
then `‖deriv H z‖ ≤ 2 * (H z).re / (1 - ‖z‖ ^ 2)` for every `z ∈ ball 0 1`. -/
theorem half_plane_schwarz_pick {H : ℂ → ℂ} (hH_d : DifferentiableOn ℂ H (ball 0 1))
    (hH_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < (H z).re) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ‖deriv H z₀‖ ≤ 2 * (H z₀).re / (1 - ‖z₀‖ ^ 2) := by
  have hz0_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1m_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hre_pos : 0 < (H z₀).re := hH_re z₀ hz₀
  let φ : ℂ → ℂ := fun w => (w + z₀) / (1 + conj z₀ * w)
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, 1 + conj z₀ * w ≠ 0 := fun w hw => by
    intro h0
    have : ‖conj z₀ * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖z₀‖ * ‖w‖ ≤ ‖z₀‖ * 1 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (norm_nonneg z₀)
        _ = ‖z₀‖ := mul_one _
        _ < 1 := hz0_lt
    have h1 : ‖conj z₀ * w‖ = 1 := by
      rw [show conj z₀ * w = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  have hφ_maps : ∀ w ∈ ball (0 : ℂ) 1, φ w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne w hw))]
    have hsq : ‖1 + conj z₀ * w‖ ^ 2 - ‖w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hpos : 0 < (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
      mul_pos h1m_pos (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w])
    nlinarith [norm_nonneg (w + z₀), norm_nonneg (1 + conj z₀ * w)]
  have hφ_d : DifferentiableOn ℂ φ (ball 0 1) :=
    (differentiableOn_id.add (differentiableOn_const _)).div
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      hden_ne
  have hφ_0 : φ 0 = z₀ := by simp [φ]
  have hφ_der : HasDerivAt φ ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => w + z₀) 1 0 := (hasDerivAt_id 0).add_const z₀
    have h2 : HasDerivAt (fun w : ℂ => 1 + conj z₀ * w) (conj z₀) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (conj z₀)).const_add 1
    have h3 := h1.div h2 (by simp)
    convert h3 using 1
    simp only [zero_add, mul_zero, add_zero, one_mul, div_one, pow_two]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  let K : ℂ → ℂ := fun w => (H (φ w) - Complex.I * ((H z₀).im : ℂ)) / ((H z₀).re : ℂ)
  have hK_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < (K w).re := fun w hw => by
    dsimp only [K]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, one_mul, sub_zero, sub_zero]
    exact div_pos (hH_re (φ w) (hφ_maps w hw)) hre_pos
  have hK_0 : K 0 = 1 := by
    dsimp only [K]; rw [hφ_0]
    have hdecomp : H z₀ - Complex.I * ((H z₀).im : ℂ) = ((H z₀).re : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdecomp, div_self (Complex.ofReal_ne_zero.mpr hre_pos.ne')]
  have hK_d : DifferentiableOn ℂ K (ball 0 1) :=
    ((hH_d.comp hφ_d hφ_maps).sub (differentiableOn_const _)).div_const _
  let F : ℂ → ℂ := fun w => Excitation.toDisk (K w)
  have hF_d : DifferentiableOn ℂ F (ball 0 1) := fun w hw =>
    (((hK_d.differentiableAt (isOpen_ball.mem_nhds hw)).sub (differentiableAt_const 1)).div
      ((hK_d.differentiableAt (isOpen_ball.mem_nhds hw)).add (differentiableAt_const 1))
      (Excitation.plus_one_ne (hK_re w hw).le)).differentiableWithinAt
  have hF_maps : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw =>
    mem_closedBall_zero_iff.mp (Excitation.toDisk_mem (hK_re w hw).le)
  have hF_0 : F 0 = 0 := by simp [F, Excitation.toDisk, hK_0]
  have hF_der_le : ‖deriv F 0‖ ≤ 1 := by
    have hlim : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv F 0‖ ≤ 1 / s := fun s ⟨hs0, hs1⟩ =>
      cauchy_deriv_bound hs0 zero_le_one
        (hF_d.continuousOn.mono (closedBall_subset_ball hs1))
        (hF_d.mono (ball_subset_ball hs1.le))
        (fun z hz => hF_maps z (mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hs1)))
    have ht : Tendsto (fun s : ℝ => 1 / s) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h : ContinuousAt (fun s : ℝ => 1 / s) 1 := continuousAt_const.div continuousAt_id one_ne_zero
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hlim)
  have hK_der : HasDerivAt K (deriv H z₀ * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((H z₀).re : ℂ)) 0 := by
    have hH_at : HasDerivAt H (deriv H z₀) z₀ :=
      (hH_d.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have hcomp := (hφ_0 ▸ hH_at).comp 0 hφ_der
    have hcomp' : HasDerivAt (fun w => H (φ w)) (deriv H z₀ * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) 0 := by
      simpa only [Function.comp_def, hφ_0] using hcomp
    exact (hcomp'.sub_const _).div_const _
  have hF_der : HasDerivAt F ((deriv H z₀ * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((H z₀).re : ℂ)) / 2) 0 := by
    have hF_eq : F = fun w => (K w - 1) / (K w + 1) := by ext w; simp [F, Excitation.toDisk]
    rw [hF_eq]
    have hd := ((hK_der.sub_const 1).div (hK_der.add_const 1) (by rw [hK_0]; norm_num))
    convert hd using 1
    rw [hK_0]; norm_num; ring
  rw [hF_der.deriv, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le,
    Complex.norm_real, Real.norm_of_nonneg hre_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num] at hF_der_le
  rw [le_div_iff₀ h1m_pos]
  rw [div_le_one (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hre_pos] at hF_der_le
  linarith

/-- Weak-type half-plane bound (eq. 5.5): if `H` is holomorphic on `ball 0 1` with `Re H > 0`
and `H 0 = 1`, then for any `0 < s < 1` and `B > 0`, the normalized measure of
`{θ ∈ Ioc 0 (2π) | B < ‖H (s * exp (I * θ))‖}` is at most `√(2 / B)`. -/
theorem weak_half_bound_of_re_pos {H : ℂ → ℂ} (hH_d : DifferentiableOn ℂ H (ball 0 1))
    (hH_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < (H z).re) (hH_0 : H 0 = 1)
    {s B : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hB : 0 < B) :
    (MeasureTheory.volume.real {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
        B < ‖H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖}) / (2 * Real.pi) ≤
      Real.sqrt (2 / B) := by
  let S : ℂ → ℂ := fun z => Complex.exp ((1 / 2 : ℂ) * Complex.log (H z))
  have hS_d : DifferentiableOn ℂ S (ball 0 1) := fun z hz => by
    have hsp : H z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hH_re z hz))
    exact (Complex.differentiableAt_exp.comp z
      ((differentiableAt_const _).mul
        ((Complex.differentiableAt_log hsp).comp z
          (hH_d.differentiableAt (isOpen_ball.mem_nhds hz))))).differentiableWithinAt
  have hS_0 : S 0 = 1 := by simp [S, hH_0]
  have hS_re_lb : ∀ z ∈ ball (0 : ℂ) 1, Real.sqrt (‖H z‖ / 2) ≤ (S z).re := fun z hz => by
    have hre_p : 0 < (H z).re := hH_re z hz
    have hH_ne : H z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_p; exact lt_irrefl _ hre_p
    have hS_sq : S z ^ 2 = H z := by
      dsimp only [S]; rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (H z) +
        (1 / 2 : ℂ) * Complex.log (H z) = Complex.log (H z) by ring, Complex.exp_log hH_ne]
    have hS_norm_sq : (S z).re ^ 2 + (S z).im ^ 2 = ‖H z‖ := by
      have : ‖S z‖ ^ 2 = ‖H z‖ := by rw [← norm_pow, hS_sq]
      rw [Complex.sq_norm, Complex.normSq_apply] at this; simpa [sq] using this
    have hS_re_sq : (S z).re ^ 2 - (S z).im ^ 2 = (H z).re := by
      have := congrArg Complex.re hS_sq
      simpa [sq, Complex.mul_re] using this
    have hS_re_pos : 0 < (S z).re := by
      dsimp only [S]
      rw [Complex.exp_re]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      have harg : |Complex.arg (H z)| < Real.pi / 2 :=
        (Complex.abs_arg_lt_pi_div_two_iff).mpr (Or.inl hre_p)
      have him : ((1 / 2 : ℂ) * Complex.log (H z)).im = Complex.arg (H z) / 2 := by
        simp [Complex.log_im]; ring
      rw [him]; rw [abs_lt] at harg; constructor <;> linarith [Real.pi_pos]
    have h2sq : ‖H z‖ / 2 ≤ (S z).re ^ 2 := by linarith
    exact (Real.sqrt_le_iff).mpr ⟨hS_re_pos.le, h2sq⟩
  have hS_re_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (S z).re :=
    fun z hz => (Real.sqrt_nonneg _).trans (hS_re_lb z hz)
  have havg : Real.circleAverage (fun ζ => (S ζ).re) 0 s = 1 := by
    have h0 := circleAverage_eq_of_differentiableOn hs0 hs1 hS_d
    rw [hS_0] at h0
    have hS_c : ContinuousOn S (sphere (0 : ℂ) s) :=
      hS_d.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hs1)
    have hc_re : Real.circleAverage (fun ζ => (S ζ).re) 0 s = (Real.circleAverage S 0 s).re := by
      rw [Real.circleAverage_def, Real.circleAverage_def, Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      have hci : IntervalIntegrable (fun θ : ℝ => S (circleMap 0 s θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (hS_c.circleIntegrable hs0.le).1
      exact Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hc_re, h0, Complex.one_re]
  let A : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
    B < ‖H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖}
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (Ioc (0 : ℝ) (2 * Real.pi) ∩
      {θ : ℝ | B < ‖H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖})
    refine measurableSet_Ioc.inter ?_
    have hc : Continuous (fun θ : ℝ => ‖H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
      (hH_d.continuousOn.comp_continuous (by fun_prop) fun θ => mem_ball_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs1)).norm
    exact isOpen_lt continuous_const hc |>.measurableSet
  let f : ℝ → ℝ := fun θ => (S ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (hS_d.continuousOn.comp_continuous (by fun_prop) fun θ =>
      mem_ball_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs1))
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    hf_cont.integrableOn_Ioc
  have hf_nn : ∀ θ, 0 ≤ f θ := fun θ => hS_re_nn _ (mem_ball_zero_iff.mpr (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs1))
  have hsub_int : Real.sqrt (B / 2) * volume.real A ≤ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ := by
    calc Real.sqrt (B / 2) * volume.real A
        = ∫ _θ in A, Real.sqrt (B / 2) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in A, f θ := by
          refine setIntegral_mono_on (integrableOn_const (by
            have hle : volume A ≤ volume (Ioc (0 : ℝ) (2 * Real.pi)) := measure_mono (fun _ h => h.1)
            exact (hle.trans_lt (by
              rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
              exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)).ne))
            (hf_int.mono_set (fun _ h => h.1)) hA_meas fun θ hθ => ?_
          have hmem : (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
            mem_ball_zero_iff.mpr (by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs1)
          exact (Real.sqrt_le_sqrt (by linarith [hθ.2])).trans (hS_re_lb _ hmem)
      _ ≤ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ :=
          setIntegral_mono_set hf_int (Eventually.of_forall hf_nn)
            (Eventually.of_forall fun _ h => h.1)
  have hint_eq : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ = 2 * Real.pi := by
    have h1 := intervalIntegral.integral_of_le (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (f := f)
    have h2 : Real.circleAverage (fun ζ => (S ζ).re) 0 s =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
      simp [Real.circleAverage_def, circleMap_zero, f, smul_eq_mul]
    rw [havg] at h2
    rw [← h1]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi] at h2; linarith
  have hsqB : 0 < Real.sqrt (B / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
  calc volume.real A ≤ (2 * Real.pi) / Real.sqrt (B / 2) := by
        rw [le_div_iff₀ hsqB, mul_comm]; exact hsub_int.trans_eq hint_eq
    _ = Real.sqrt (2 / B) * (2 * Real.pi) := by
        rw [div_eq_mul_inv, mul_comm, show (Real.sqrt (B / 2))⁻¹ = Real.sqrt (2 / B) by
          rw [← Real.sqrt_inv, inv_div]]

/-! ### 2. Holomorphic chart map `tzOfE` and perturbation bound for `C.π` -/

/-- Holomorphic parameter vector representing `(z, E)` in the chart centered at `ζ ∈ T`. -/
def tzOfE (ζ z : ℂ) (E : Fin p → ℂ × ℂ) : Param p :=
  fun k =>
    if hk : k.val = 0 then -Complex.I * Complex.log (z / ζ)
    else
      let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
      if (k.val - 1) % 2 = 0 then (E i).1 else (E i).2

theorem tzOfE_zero (ζ z : ℂ) (E : Fin p → ℂ × ℂ) :
    tzOfE ζ z E 0 = -Complex.I * Complex.log (z / ζ) := by
  simp [tzOfE]

theorem paramZ_tzOfE {ζ z : ℂ} (hζ : ζ ≠ 0) (hz : z ≠ 0) (E : Fin p → ℂ × ℂ) :
    paramZ ζ (tzOfE ζ z E) = z := by
  unfold paramZ
  rw [tzOfE_zero, show Complex.I * (-Complex.I * Complex.log (z / ζ)) = Complex.log (z / ζ) by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul],
    Complex.exp_log (div_ne_zero hz hζ), mul_div_cancel₀ _ hζ]

theorem paramE_tzOfE (ζ z : ℂ) (E : Fin p → ℂ × ℂ) :
    paramE (tzOfE ζ z E) = E := by
  ext i
  · unfold paramE tzOfE; simp
  · unfold paramE tzOfE
    have h1 : (2 + 2 * i.val) ≠ 0 := by omega
    have h3 : (2 + 2 * i.val - 1) % 2 ≠ 0 := by omega
    have h2 : (2 + 2 * i.val - 1) / 2 = i.val := by omega
    simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
    exact congrArg (fun j : Fin p => (E j).2) (Fin.ext h2)

theorem tzOfE_diff_at {ζ z₀ : ℂ} {E : ℂ → Fin p → ℂ × ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω)
    (hζ : ζ ≠ 0) (harg : z₀ / ζ ∈ Complex.slitPlane)
    (hE : DifferentiableOn ℂ E Ω) :
    DifferentiableAt ℂ (fun z => tzOfE ζ z (E z)) z₀ := by
  have hd_log : DifferentiableAt ℂ (fun z : ℂ => -Complex.I * Complex.log (z / ζ)) z₀ :=
    (differentiableAt_const (-Complex.I)).mul ((differentiableAt_id.div_const ζ).clog harg)
  have hd_E : DifferentiableAt ℂ E z₀ := hE.differentiableAt (hΩ.mem_nhds hz₀)
  refine differentiableAt_pi.mpr fun k => ?_
  unfold tzOfE
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]; exact hd_log
  · simp only [hk, ↓reduceDIte]
    let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
    have hEi : DifferentiableAt ℂ (fun z => E z i) z₀ := (differentiableAt_pi.mp hd_E) i
    split_ifs
    · exact hEi.fst
    · exact hEi.snd

theorem tzOfE_norm_lt {ζ z : ℂ} {E : Fin p → ℂ × ℂ} {r s : ℝ}
    (hlog : ‖Complex.log (z / ζ)‖ < r) (hE : ∀ i, ‖E i‖ < s) :
    ‖tzOfE ζ z E‖ < max r s := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hlog
  rw [pi_norm_lt_iff (lt_of_lt_of_le hr (le_max_left _ _))]
  intro k; unfold tzOfE
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hlog.trans_le (le_max_left _ _)
  · simp only [hk, ↓reduceDIte]
    split_ifs
    · exact ((norm_fst_le _).trans_lt (hE _)).trans_le (le_max_right _ _)
    · exact ((norm_snd_le _).trans_lt (hE _)).trans_le (le_max_right _ _)

theorem exists_holo_chart_at {z₀ : ℂ} {s : ℝ} (hz₀ : z₀ ≠ 0) (hl : |Real.log ‖z₀‖| < s) :
    ∃ ζ ∈ T, z₀ / ζ ∈ Complex.slitPlane ∧ ‖Complex.log (z₀ / ζ)‖ < s := by
  have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  let ζ : ℂ := ((‖z₀‖ : ℂ)⁻¹) * z₀
  have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne'])
  have hdiv : z₀ / ζ = (‖z₀‖ : ℂ) := by
    dsimp only [ζ]; field_simp [hz₀, Complex.ofReal_ne_zero.mpr hpos.ne']
  refine ⟨ζ, hζ_T, ?_, ?_⟩
  · rw [hdiv, Complex.mem_slitPlane_iff]; left; simp [hpos]
  · rw [hdiv, ← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs]; exact hl

/-- Joint holomorphicity of `(z, w) ↦ C.π z (E z) w` when `E` is holomorphic and small. -/
theorem CoverFamily.pi_comp_diffOn {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {E : ℂ → Fin p → ℂ × ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hE_d : DifferentiableOn ℂ E Ω)
    (hE_bd : ∀ z ∈ Ω, ∀ i, ‖E z i‖ < C.s₀)
    (hz_dom : ∀ z ∈ Ω, z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀) :
    IsOpen {q : ℂ × ℂ | q.1 ∈ Ω ∧ q.2 ∈ C.G q.1 (E q.1)} ∧
    DifferentiableOn ℂ (fun q : ℂ × ℂ => C.π q.1 (E q.1) q.2)
      {q : ℂ × ℂ | q.1 ∈ Ω ∧ q.2 ∈ C.G q.1 (E q.1)} := by
  have hopen_pair : ∀ q : ℂ × ℂ, q.1 ∈ Ω → q.2 ∈ C.G q.1 (E q.1) →
      ∃ S ∈ 𝓝 q, S ⊆ {q' : ℂ × ℂ | q'.1 ∈ Ω ∧ q'.2 ∈ C.G q'.1 (E q'.1)} ∧
        DifferentiableAt ℂ (fun q' : ℂ × ℂ => C.π q'.1 (E q'.1) q'.2) q := by
    rintro ⟨z₀, w₀⟩ hz₀ hw₀
    obtain ⟨hz₀_ne, hl₀⟩ := hz_dom z₀ hz₀
    obtain ⟨ζ, hζ_T, hsp, hlog_lt⟩ := exists_holo_chart_at hz₀_ne hl₀
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ_T]; norm_num)
    let τ : ℂ → Param p := fun z => tzOfE ζ z (E z)
    have hτ_d : DifferentiableAt ℂ τ z₀ := tzOfE_diff_at hΩ hz₀ hζ_ne hsp hE_d
    have hτ₀_mem : τ z₀ ∈ ball (0 : Param p) C.s₀ :=
      mem_ball_zero_iff.mpr ((tzOfE_norm_lt hlog_lt (hE_bd z₀ hz₀)).trans_le (max_le le_rfl le_rfl))
    have h4 : 4 * C.s₀ / 4 = C.s₀ := by ring
    have hopen_m : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
      simpa [h4] using (C.hF ζ hζ_T).isOpen_motionDomain
    have hw₀_img : w₀ ∈ C.F ζ (τ z₀) '' U := by
      have hG := C.hG_eq ζ hζ_T (τ z₀) (ball_subset_ball (by linarith [C.hs₀]) hτ₀_mem)
      rw [paramZ_tzOfE hζ_ne hz₀_ne, paramE_tzOfE] at hG
      exact hG ▸ hw₀
    have hpair_d : DifferentiableAt ℂ (fun q : ℂ × ℂ => (τ q.1, q.2)) (z₀, w₀) := by
      have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => τ q.1) (z₀, w₀) :=
        DifferentiableAt.comp (g := τ) (z₀, w₀) hτ_d differentiableAt_fst
      exact h1.prodMk differentiableAt_snd
    have hpre_mem : (fun q : ℂ × ℂ => (τ q.1, q.2)) ⁻¹' motionDomain C.s₀ (C.F ζ) ∈ 𝓝 (z₀, w₀) :=
      hpair_d.continuousAt.preimage_mem_nhds (hopen_m.mem_nhds ⟨hτ₀_mem, hw₀_img⟩)
    let S := (Ω ×ˢ univ) ∩ ((fun q : ℂ × ℂ => (τ q.1, q.2)) ⁻¹' motionDomain C.s₀ (C.F ζ))
    have hS_nhds : S ∈ 𝓝 (z₀, w₀) :=
      Filter.inter_mem ((hΩ.prod isOpen_univ).mem_nhds ⟨hz₀, mem_univ _⟩) hpre_mem
    have hS_sub : S ⊆ {q' : ℂ × ℂ | q'.1 ∈ Ω ∧ q'.2 ∈ C.G q'.1 (E q'.1)} := by
      rintro ⟨z, w⟩ ⟨⟨hz, _⟩, ⟨htz, hwz⟩⟩
      refine ⟨hz, ?_⟩
      have hG := C.hG_eq ζ hζ_T (τ z) (ball_subset_ball (by linarith [C.hs₀]) htz)
      rw [paramZ_tzOfE hζ_ne (hz_dom z hz).1, paramE_tzOfE] at hG
      exact hG.symm ▸ hwz
    have hπ_at : DifferentiableAt ℂ
        (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (τ z₀, w₀) :=
      (C.hπ_diff ζ hζ_T).differentiableAt (hopen_m.mem_nhds ⟨hτ₀_mem, hw₀_img⟩)
    have hcomp_d : DifferentiableAt ℂ
        (fun q : ℂ × ℂ => C.π (paramZ ζ (τ q.1)) (paramE (τ q.1)) q.2) (z₀, w₀) :=
      DifferentiableAt.comp (g := fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2)
        (z₀, w₀) hπ_at hpair_d
    have hev : (fun q : ℂ × ℂ => C.π q.1 (E q.1) q.2) =ᶠ[𝓝 (z₀, w₀)]
        fun q : ℂ × ℂ => C.π (paramZ ζ (τ q.1)) (paramE (τ q.1)) q.2 := by
      filter_upwards [(hΩ.prod isOpen_univ).mem_nhds ⟨hz₀, mem_univ _⟩] with q ⟨hz, _⟩
      rw [paramZ_tzOfE hζ_ne (hz_dom q.1 hz).1, paramE_tzOfE]
    exact ⟨S, hS_nhds, hS_sub, hcomp_d.congr_of_eventuallyEq hev⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun q ⟨h1, h2⟩ => ?_, fun q ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨S, hS, hsub, _⟩ := hopen_pair q h1 h2
    exact Filter.mem_of_superset hS hsub
  · exact (hopen_pair q h1 h2).choose_spec.2.2.differentiableWithinAt

/-- Local perturbation bound for `C.π z E w` near a single point `(z₀, C.w z₀)`. -/
private theorem CoverFamily.pi_perturb_local {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {z₀ : ℂ} (hz₀_lo : C.r₀ < ‖z₀‖) (hz₀_hi : ‖z₀‖ < 1) :
    ∃ ρ > 0, ∃ M ≥ 0,
      ρ ≤ C.s₀ / 4 ∧
      (∀ z : ℂ, ‖z - z₀‖ < ρ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ < ρ) →
        ∀ w : ℂ, ‖w - C.w z₀‖ < ρ →
          z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w ∈ C.G z E ∧ ‖C.π z E w‖ ≤ M) ∧
      (∀ z : ℂ, ‖z - z₀‖ < ρ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ < ρ / 2) →
        ∀ w w' : ℂ, ‖w - C.w z₀‖ < ρ / 4 → ‖w' - C.w z₀‖ < ρ / 4 →
          ‖C.π z E w - C.π z 0 w‖ ≤ (4 * M / ρ) * (⨆ i : Fin p, ‖E i‖) ∧
          ‖deriv (C.π z E) w - deriv (C.π z 0) w‖ ≤ (16 * M / ρ ^ 2) * (⨆ i : Fin p, ‖E i‖) ∧
          ‖deriv (C.π z 0) w - deriv (C.π z 0) w'‖ ≤ (32 * M / ρ ^ 2) * ‖w - w'‖) := by
  obtain ⟨hz₀_ne, hl₀⟩ := C.hr₀_log z₀ hz₀_lo hz₀_hi
  obtain ⟨ζ, hζ_T, hsp, hlog_lt⟩ := exists_holo_chart_at hz₀_ne hl₀
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ_T]; norm_num)
  let t₀ : Param p := tzOfE ζ z₀ 0
  have ht₀_mem : t₀ ∈ ball (0 : Param p) C.s₀ :=
    mem_ball_zero_iff.mpr ((tzOfE_norm_lt hlog_lt (fun _ => by simp [C.hs₀])).trans_le (max_le le_rfl le_rfl))
  have h4 : 4 * C.s₀ / 4 = C.s₀ := by ring
  have hopen_m : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
    simpa [h4] using (C.hF ζ hζ_T).isOpen_motionDomain
  have hw₀_img : C.w z₀ ∈ C.F ζ t₀ '' U := by
    have hG := C.hG_eq ζ hζ_T t₀ (ball_subset_ball (by linarith [C.hs₀]) ht₀_mem)
    rw [paramZ_tzOfE hζ_ne hz₀_ne, paramE_tzOfE] at hG
    exact hG ▸ C.hw_mem z₀ hz₀_lo hz₀_hi
  have hcont_P : ContinuousAt (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (t₀, C.w z₀) :=
    (C.hπ_diff ζ hζ_T).continuousOn.continuousAt (hopen_m.mem_nhds ⟨ht₀_mem, hw₀_img⟩)
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.isOpen_iff.mp hopen_m (t₀, C.w z₀) ⟨ht₀_mem, hw₀_img⟩
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.continuousAt_iff.mp hcont_P 1 one_pos
  let M : ℝ := ‖C.π z₀ 0 (C.w z₀)‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  let r_t := min r₁ r₂
  have hr_t : 0 < r_t := lt_min hr₁ hr₂
  have ht_cont : ContinuousAt (fun z : ℂ => tzOfE ζ z (0 : Fin p → ℂ × ℂ)) z₀ :=
    (tzOfE_diff_at isOpen_univ (mem_univ _) hζ_ne hsp (differentiableOn_const 0)).continuousAt
  obtain ⟨r_z, hr_z, hr_z'⟩ := Metric.continuousAt_iff.mp ht_cont (r_t / 2) (half_pos hr_t)
  let ρ := min (min r_z (r_t / 2)) (min (C.s₀ / 4) (‖z₀‖ / 2))
  have hρ : 0 < ρ := lt_min (lt_min hr_z (half_pos hr_t)) (lt_min (by linarith [C.hs₀]) (half_pos (norm_pos_iff.mpr hz₀_ne)))
  have hdist_t : ∀ z E, ‖z - z₀‖ < ρ → (∀ i, ‖E i‖ < ρ) → dist (tzOfE ζ z E) t₀ < r_t := fun z E hz hE => by
    have h1 : dist (tzOfE ζ z 0) t₀ < r_t / 2 :=
      hr_z' (by simpa [dist_eq_norm] using hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ‖tzOfE ζ z E - tzOfE ζ z 0‖ < r_t / 2 := by
      rw [pi_norm_lt_iff (half_pos hr_t)]
      intro k; rw [Pi.sub_apply]; unfold tzOfE
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, sub_self, norm_zero, half_pos hr_t]
      · simp only [hk, ↓reduceDIte]
        split_ifs
        · simp only [Pi.zero_apply, Prod.fst_zero, sub_zero]
          exact ((norm_fst_le _).trans_lt (hE _)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        · simp only [Pi.zero_apply, Prod.snd_zero, sub_zero]
          exact ((norm_snd_le _).trans_lt (hE _)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc dist (tzOfE ζ z E) t₀ ≤ dist (tzOfE ζ z E) (tzOfE ζ z 0) + dist (tzOfE ζ z 0) t₀ :=
          dist_triangle _ _ _
      _ < r_t / 2 + r_t / 2 := add_lt_add (by simpa [dist_eq_norm] using h2) h1
      _ = r_t := add_halves r_t
  have hmem_all : ∀ z E w, ‖z - z₀‖ < ρ → (∀ i, ‖E i‖ < ρ) → ‖w - C.w z₀‖ < ρ →
      z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w ∈ C.G z E ∧ ‖C.π z E w‖ ≤ M := fun z E w hz hE hw => by
    have hz_ne : z ≠ 0 := by
      intro h0; subst h0; simp only [zero_sub, norm_neg] at hz
      have hle : ρ ≤ ‖z₀‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hp : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
      linarith
    have hdt := hdist_t z E hz hE
    have hdw : dist w (C.w z₀) < r_t := by
      simpa [dist_eq_norm] using hw.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))
    have hdq : dist (tzOfE ζ z E, w) (t₀, C.w z₀) < r_t := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdt, hdw⟩
    have hm := hr₁' (hdq.trans_le (min_le_left _ _))
    have hG := C.hG_eq ζ hζ_T (tzOfE ζ z E) (ball_subset_ball (by linarith [C.hs₀]) hm.1)
    rw [paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE] at hG
    have hbd : dist (C.π z E w) (C.π z₀ 0 (C.w z₀)) < 1 := by
      have := hr₂' (hdq.trans_le (min_le_right _ _))
      rwa [paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE, paramZ_tzOfE hζ_ne hz₀_ne, paramE_tzOfE] at this
    have hMn : ‖C.π z E w‖ ≤ M := by
      have htri := norm_add_le (C.π z E w - C.π z₀ 0 (C.w z₀)) (C.π z₀ 0 (C.w z₀))
      rw [sub_add_cancel] at htri
      rw [dist_eq_norm] at hbd; dsimp only [M]; linarith
    have hl : |Real.log ‖z‖| < C.s₀ := by
      have := paramZ_log_lt (mem_sphere_zero_iff_norm.mp hζ_T) hm.1
      rwa [paramZ_tzOfE hζ_ne hz_ne] at this
    exact ⟨hz_ne, hl, hG.symm ▸ hm.2, hMn⟩
  have hpi_diff_w : ∀ z sE, ‖z - z₀‖ < ρ → (∀ i, ‖sE i‖ < ρ) →
      DifferentiableOn ℂ (C.π z sE) (ball (C.w z₀) ρ) := fun z sE hz hsE x hx => by
    have hx' : ‖x - C.w z₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hx
    obtain ⟨hzn, _, _, _⟩ := hmem_all z sE x hz hsE hx'
    have hdt := hdist_t z sE hz hsE
    have hdq : dist (tzOfE ζ z sE, x) (t₀, C.w z₀) < r_t := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hdt, by simpa [dist_eq_norm] using hx'.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))⟩
    have hm := hr₁' (hdq.trans_le (min_le_left _ _))
    have hd : DifferentiableAt ℂ (fun x' => C.π (paramZ ζ (tzOfE ζ z sE)) (paramE (tzOfE ζ z sE)) x') x :=
      ((C.hπ_diff ζ hζ_T).differentiableAt (hopen_m.mem_nhds hm)).comp x
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have heq : (fun x' => C.π (paramZ ζ (tzOfE ζ z sE)) (paramE (tzOfE ζ z sE)) x') = C.π z sE := by
      ext x'; rw [paramZ_tzOfE hζ_ne hzn, paramE_tzOfE]
    exact (heq ▸ hd).differentiableWithinAt
  have hdiff_E_any : ∀ z E y, ‖z - z₀‖ < ρ → (∀ i, ‖E i‖ < ρ / 2) → ‖y - C.w z₀‖ < ρ →
      ‖C.π z E y - C.π z 0 y‖ ≤ (4 * M / ρ) * (⨆ i : Fin p, ‖E i‖) := fun z E y hz hE hy => by
    let ε : ℝ := ⨆ i : Fin p, ‖E i‖
    have hε_nn : 0 ≤ ε := Real.iSup_nonneg fun _ => norm_nonneg _
    have hE_le : ∀ i, ‖E i‖ ≤ ε := fun i => le_ciSup (f := fun j : Fin p => ‖E j‖) (Set.finite_range _).bddAbove i
    by_cases hε0 : ε = 0
    · have hE0 : E = 0 := by
        ext i
        · have := (norm_fst_le (E i)).trans (hE_le i); rw [hε0] at this; exact norm_le_zero_iff.mp this
        · have := (norm_snd_le (E i)).trans (hE_le i); rw [hε0] at this; exact norm_le_zero_iff.mp this
      simp [hE0, hε0]
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      let R_s : ℝ := ρ / (2 * ε)
      have hRs_gt1 : 1 < R_s := by
        have hε_lt : ε < ρ / 2 := by
          have hne : (Finset.univ : Finset (Fin p)).Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            haveI : IsEmpty (Fin p) := ⟨fun i => (Finset.eq_empty_iff_forall_notMem.mp he i) (Finset.mem_univ i)⟩
            exact hε0 (by simp [ε])
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j => ‖E j‖)
          haveI : Nonempty (Fin p) := ⟨i⟩
          have heq : ε = ‖E i‖ := le_antisymm
            (ciSup_le fun j => (Finset.le_sup' (fun j => ‖E j‖) (Finset.mem_univ j)).trans_eq hi)
            (hE_le i)
          rw [heq]; exact hE i
        dsimp only [R_s]; rw [one_lt_div (by positivity)]; linarith
      let sE : ℂ → Fin p → ℂ × ℂ := fun s i => (s * (E i).1, s * (E i).2)
      have hsE_lt : ∀ s : ℂ, ‖s‖ < 3 * R_s / 2 → ∀ i, ‖sE s i‖ < ρ := fun s hs i => by
        dsimp only [sE]; rw [Prod.norm_def, max_lt_iff, norm_mul, norm_mul]
        have h1' : ‖(E i).1‖ ≤ ε := (norm_fst_le _).trans (hE_le i)
        have h2' : ‖(E i).2‖ ≤ ε := (norm_snd_le _).trans (hE_le i)
        constructor <;>
          calc _ ≤ ‖s‖ * ε := mul_le_mul_of_nonneg_left (by assumption) (norm_nonneg _)
            _ < (3 * R_s / 2) * ε := mul_lt_mul_of_pos_right hs hε_pos
            _ = 3 * ρ / 4 := by dsimp only [R_s]; field_simp [hε_pos.ne']; ring
            _ < ρ := by linarith
      let h_s : ℂ → ℂ := fun s => C.π z (sE s) y
      have hhs_d : DifferentiableOn ℂ h_s (ball 0 (3 * R_s / 2)) := fun s hs => by
        have hlt := hsE_lt s (mem_ball_zero_iff.mp hs)
        obtain ⟨hzn, _, _, _⟩ := hmem_all z (sE s) y hz hlt hy
        have hdt := hdist_t z (sE s) hz hlt
        have hdq : dist (tzOfE ζ z (sE s), y) (t₀, C.w z₀) < r_t := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hdt, by simpa [dist_eq_norm] using hy.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))⟩
        have hm := hr₁' (hdq.trans_le (min_le_left _ _))
        have hτ_s : DifferentiableAt ℂ (fun s' : ℂ => (tzOfE ζ z (sE s'), y)) s := by
          refine (differentiableAt_pi.mpr fun k => ?_).prodMk (differentiableAt_const y)
          unfold tzOfE sE; by_cases hk : k.val = 0
          · simp only [hk, ↓reduceDIte]; exact differentiableAt_const _
          · simp only [hk, ↓reduceDIte]; split_ifs <;> exact differentiableAt_id.mul_const _
        have hd : DifferentiableAt ℂ (fun s' => C.π (paramZ ζ (tzOfE ζ z (sE s'))) (paramE (tzOfE ζ z (sE s'))) y) s :=
          DifferentiableAt.comp (g := fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2)
            s ((C.hπ_diff ζ hζ_T).differentiableAt (hopen_m.mem_nhds hm)) hτ_s
        have heq : (fun s' => C.π (paramZ ζ (tzOfE ζ z (sE s'))) (paramE (tzOfE ζ z (sE s'))) y) = h_s := by
          ext s'; rw [paramZ_tzOfE hζ_ne hzn, paramE_tzOfE]
        exact (heq ▸ hd).differentiableWithinAt
      have hhs_bd : ∀ s ∈ closedBall (0 : ℂ) R_s, ‖h_s s‖ ≤ M := fun s hs =>
        (hmem_all z (sE s) y hz (hsE_lt s (by linarith [mem_closedBall_zero_iff.mp hs])) hy).2.2.2
      have hmaps : MapsTo (fun s => h_s s - h_s 0) (ball 0 R_s) (closedBall (0 : ℂ) (2 * M)) := fun s hs => by
        rw [mem_closedBall_zero_iff]
        exact (norm_sub_le _ _).trans (by
          linarith [hhs_bd s (ball_subset_closedBall hs), hhs_bd 0 (mem_closedBall_self (by positivity))])
      have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (f := fun s => h_s s - h_s 0)
        ((hhs_d.sub (differentiableOn_const _)).mono (ball_subset_ball (by linarith)))
        (by simpa [sub_self] using hmaps)
        (show (1 : ℂ) ∈ ball (0 : ℂ) R_s by rw [mem_ball_zero_iff, norm_one]; exact hRs_gt1)
      have hsE1 : sE 1 = E := by ext i <;> simp [sE]
      have hsE0 : sE 0 = 0 := by ext i <;> simp [sE]
      have hd' : ‖C.π z E y - C.π z 0 y‖ ≤ 2 * M / R_s := by
        simpa [h_s, hsE1, hsE0, dist_eq_norm] using hd
      calc ‖C.π z E y - C.π z 0 y‖ ≤ 2 * M / R_s := hd'
        _ = (4 * M / ρ) * ε := by dsimp only [R_s]; field_simp [hρ.ne', hε_pos.ne']; ring
  refine ⟨ρ, hρ, M, hM_nn, (min_le_right _ _).trans (min_le_left _ _),
    fun z hz E hE w hw => hmem_all z E w hz hE hw,
    fun z hz E hE w w' hw hw' => ?_⟩
  have h1 := hdiff_E_any z E w hz hE (by linarith)
  have hE0_lt : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < ρ := fun _ => by simp [hρ]
  have hE_lt : ∀ i : Fin p, ‖E i‖ < ρ := fun i => (hE i).trans (half_lt_self hρ)
  have h2 : ‖deriv (C.π z E) w - deriv (C.π z 0) w‖ ≤ (16 * M / ρ ^ 2) * (⨆ i : Fin p, ‖E i‖) := by
    let g : ℂ → ℂ := fun x => C.π z E x - C.π z 0 x
    have hsub : closedBall w (ρ / 4) ⊆ ball (C.w z₀) ρ := fun x hx => by
      rw [mem_ball, dist_eq_norm]
      have hd : ‖x - w‖ ≤ ρ / 4 := by simpa [mem_closedBall, dist_eq_norm] using hx
      have := norm_add_le (x - w) (w - C.w z₀); rw [sub_add_sub_cancel] at this; linarith
    have hg_d : DifferentiableOn ℂ g (ball (C.w z₀) ρ) :=
      (hpi_diff_w z E hz hE_lt).sub (hpi_diff_w z 0 hz hE0_lt)
    have hder_eq : deriv g w = deriv (C.π z E) w - deriv (C.π z 0) w :=
      ((hpi_diff_w z E hz hE_lt).differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr (by rw [dist_eq_norm]; linarith)))).hasDerivAt.sub
      ((hpi_diff_w z 0 hz hE0_lt).differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr (by rw [dist_eq_norm]; linarith)))).hasDerivAt
      |>.deriv
    have hcb := cauchy_deriv_bound (r := ρ / 4) (M := (4 * M / ρ) * (⨆ i : Fin p, ‖E i‖))
      (by linarith) (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
      (hg_d.continuousOn.mono hsub)
      (hg_d.mono (ball_subset_closedBall.trans hsub))
      (fun x hx => hdiff_E_any z E x hz hE (by simpa [mem_ball, dist_eq_norm] using hsub (sphere_subset_closedBall hx)))
    rw [hder_eq] at hcb
    calc ‖deriv (C.π z E) w - deriv (C.π z 0) w‖
        ≤ (4 * M / ρ * (⨆ i : Fin p, ‖E i‖)) / (ρ / 4) := hcb
      _ = (16 * M / ρ ^ 2) * (⨆ i : Fin p, ‖E i‖) := by field_simp [hρ.ne']; ring
  have h3 : ‖deriv (C.π z 0) w - deriv (C.π z 0) w'‖ ≤ (32 * M / ρ ^ 2) * ‖w - w'‖ := by
    have hd0 := hpi_diff_w z 0 hz hE0_lt
    have hbd_d : ∀ y ∈ ball (C.w z₀) (ρ / 2), ‖deriv (C.π z 0) y‖ ≤ 2 * M / ρ := fun y hy => by
      have hsub : closedBall y (ρ / 2) ⊆ ball (C.w z₀) ρ := fun x hx => by
        rw [mem_ball, dist_eq_norm]
        have hd1 : ‖x - y‖ ≤ ρ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
        have hd2 : ‖y - C.w z₀‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hy
        have := norm_add_le (x - y) (y - C.w z₀); rw [sub_add_sub_cancel] at this; linarith
      have hcb := cauchy_deriv_bound (r := ρ / 2) (M := M) (by linarith) hM_nn
        (hd0.continuousOn.mono hsub) (hd0.mono (ball_subset_closedBall.trans hsub))
        (fun x hx => (hmem_all z 0 x hz hE0_lt (by simpa [mem_ball, dist_eq_norm] using hsub (sphere_subset_closedBall hx))).2.2.2)
      calc ‖deriv (C.π z 0) y‖ ≤ M / (ρ / 2) := hcb
        _ = 2 * M / ρ := by field_simp [hρ.ne']
    have hdd : DifferentiableOn ℂ (deriv (C.π z 0)) (ball (C.w z₀) (ρ / 2)) :=
      ((hd0.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono (ball_subset_ball (by linarith))
    have hseg_maps : MapsTo (fun y => deriv (C.π z 0) y - deriv (C.π z 0) w')
        (ball w' (ρ / 4)) (closedBall (0 : ℂ) (4 * M / ρ)) := fun y hy => by
      have hy_b : y ∈ ball (C.w z₀) (ρ / 2) := by
        rw [mem_ball, dist_eq_norm]
        have hd1 : ‖y - w'‖ < ρ / 4 := by simpa [mem_ball, dist_eq_norm] using hy
        have := norm_add_le (y - w') (w' - C.w z₀); rw [sub_add_sub_cancel] at this; linarith
      rw [mem_closedBall_zero_iff]
      have hby := hbd_d y hy_b
      have hbw := hbd_d w' (mem_ball.mpr (by rw [dist_eq_norm]; linarith))
      exact (norm_sub_le _ _).trans (by
        calc ‖deriv (C.π z 0) y‖ + ‖deriv (C.π z 0) w'‖
            ≤ 2 * M / ρ + 2 * M / ρ := add_le_add hby hbw
          _ = 4 * M / ρ := by ring)
    by_cases hww : ‖w - w'‖ < ρ / 4
    · have hsub_b : ball w' (ρ / 4) ⊆ ball (C.w z₀) (ρ / 2) := fun x hx => by
        rw [mem_ball, dist_eq_norm]
        have hd1 : ‖x - w'‖ < ρ / 4 := by simpa [mem_ball, dist_eq_norm] using hx
        have := norm_add_le (x - w') (w' - C.w z₀); rw [sub_add_sub_cancel] at this; linarith
      have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (f := fun y => deriv (C.π z 0) y - deriv (C.π z 0) w')
        ((hdd.sub (differentiableOn_const _)).mono hsub_b)
        (by simpa [sub_self] using hseg_maps)
        (mem_ball.mpr (by rw [dist_eq_norm]; exact hww))
      calc ‖deriv (C.π z 0) w - deriv (C.π z 0) w'‖
          ≤ (4 * M / ρ) / (ρ / 4) * ‖w - w'‖ := by simpa [dist_eq_norm] using hsch
        _ = (16 * M / ρ ^ 2) * ‖w - w'‖ := by field_simp [hρ.ne']; ring
        _ ≤ (32 * M / ρ ^ 2) * ‖w - w'‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [mul_div_assoc, mul_div_assoc]; have : 0 ≤ M / ρ ^ 2 := by positivity
            linarith
    · push Not at hww
      have h1' := hbd_d w (mem_ball.mpr (by rw [dist_eq_norm]; linarith))
      have h2' := hbd_d w' (mem_ball.mpr (by rw [dist_eq_norm]; linarith))
      calc ‖deriv (C.π z 0) w - deriv (C.π z 0) w'‖
          ≤ ‖deriv (C.π z 0) w‖ + ‖deriv (C.π z 0) w'‖ := norm_sub_le _ _
        _ ≤ 4 * M / ρ := by
            calc ‖deriv (C.π z 0) w‖ + ‖deriv (C.π z 0) w'‖
                ≤ 2 * M / ρ + 2 * M / ρ := add_le_add h1' h2'
              _ = 4 * M / ρ := by ring
        _ = (16 * M / ρ ^ 2) * (ρ / 4) := by field_simp [hρ.ne']; ring
        _ ≤ (16 * M / ρ ^ 2) * ‖w - w'‖ := mul_le_mul_of_nonneg_left hww (by positivity)
        _ ≤ (32 * M / ρ ^ 2) * ‖w - w'‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [mul_div_assoc, mul_div_assoc]; have : 0 ≤ M / ρ ^ 2 := by positivity
            linarith
  exact ⟨h1, h2, h3⟩

/-- Uniform perturbation and `w`-derivative bounds for `C.π z E w` on a compact annulus. -/
theorem CoverFamily.pi_perturb_bounds {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {r_lo r_hi : ℝ} (hlo : C.r₀ < r_lo) (hlh : r_lo < r_hi) (hhi : r_hi < 1) :
    ∃ (δ_w δ_E C_E C_w : ℝ), 0 < δ_w ∧ 0 < δ_E ∧ 0 ≤ C_E ∧ 0 ≤ C_w ∧
      δ_E ≤ C.s₀ / 4 ∧
      (∀ z : ℂ, r_lo ≤ ‖z‖ → ‖z‖ ≤ r_hi → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ_E) →
        ∀ w : ℂ, ‖w - C.w z‖ ≤ δ_w → w ∈ C.G z E) ∧
      (∀ z : ℂ, r_lo ≤ ‖z‖ → ‖z‖ ≤ r_hi → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ_E) →
        ∀ w : ℂ, ‖w - C.w z‖ ≤ δ_w →
          ‖C.π z E w - C.π z 0 w‖ ≤ C_E * (⨆ i : Fin p, ‖E i‖) ∧
          ‖deriv (C.π z E) w - deriv (C.π z 0) (C.w z)‖ ≤
            C_w * (‖w - C.w z‖ + ⨆ i : Fin p, ‖E i‖)) := by
  let K_z : Set ℂ := {z : ℂ | r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi}
  have hKz_comp : IsCompact K_z :=
    (isCompact_closedBall (0 : ℂ) r_hi).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hKz_sub : K_z ⊆ {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    fun z hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩
  have hloc : ∀ z₀ : K_z, ∃ ρ > 0, ∃ M ≥ 0,
      ρ ≤ C.s₀ / 4 ∧
      (∀ z : ℂ, ‖z - z₀.1‖ < ρ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ < ρ) →
        ∀ w : ℂ, ‖w - C.w z₀.1‖ < ρ →
          z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w ∈ C.G z E ∧ ‖C.π z E w‖ ≤ M) ∧
      (∀ z : ℂ, ‖z - z₀.1‖ < ρ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ < ρ / 2) →
        ∀ w w' : ℂ, ‖w - C.w z₀.1‖ < ρ / 4 → ‖w' - C.w z₀.1‖ < ρ / 4 →
          ‖C.π z E w - C.π z 0 w‖ ≤ (4 * M / ρ) * (⨆ i : Fin p, ‖E i‖) ∧
          ‖deriv (C.π z E) w - deriv (C.π z 0) w‖ ≤ (16 * M / ρ ^ 2) * (⨆ i : Fin p, ‖E i‖) ∧
          ‖deriv (C.π z 0) w - deriv (C.π z 0) w'‖ ≤ (32 * M / ρ ^ 2) * ‖w - w'‖) :=
    fun z₀ => CoverFamily.pi_perturb_local C (hKz_sub z₀.2).1 (hKz_sub z₀.2).2
  choose ρ hρ M hM hρ_s hmem hdiff using hloc
  have hw_cont : ContinuousOn C.w K_z := C.hw_diff.continuousOn.mono hKz_sub
  have hopen_cov : ∀ z₀ : K_z, ∃ r_z > 0, r_z ≤ ρ z₀ ∧
      ∀ z ∈ K_z, ‖z - z₀.1‖ < r_z → ‖C.w z - C.w z₀.1‖ < ρ z₀ / 8 := fun z₀ => by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.mp hw_cont z₀.1 z₀.2 (ρ z₀ / 8) (by linarith [hρ z₀])
    exact ⟨min δ (ρ z₀), lt_min hδ (hρ z₀), min_le_right _ _,
      fun z hz hdz => by simpa [dist_eq_norm] using hδ' z hz (by simpa [dist_eq_norm] using hdz.trans_le (min_le_left _ _))⟩
  choose r_z hr_z hr_z_le hwc_z using hopen_cov
  obtain ⟨S_fin, hS_cov⟩ := hKz_comp.elim_finite_subcover (fun z₀ : K_z => ball z₀.1 (r_z z₀))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_z ⟨z, hz⟩)⟩)
  have hKne : K_z.Nonempty := ⟨(r_lo : ℂ), by simp [K_z, abs_of_pos (C.hr₀.trans hlo), hlh.le]⟩
  have hSne : S_fin.Nonempty := by
    obtain ⟨z, hz⟩ := hKne
    obtain ⟨z₀, hz₀, _⟩ := mem_iUnion₂.mp (hS_cov hz)
    exact ⟨z₀, hz₀⟩
  let S_w : Finset ℝ := S_fin.image fun z₀ => ρ z₀ / 8
  let S_E : Finset ℝ := S_fin.image fun z₀ => ρ z₀ / 4
  let S_CE : Finset ℝ := S_fin.image fun z₀ => 4 * M z₀ / ρ z₀
  let S_Cw : Finset ℝ := S_fin.image fun z₀ => 32 * M z₀ / (ρ z₀) ^ 2
  let δ_w := S_w.min' (hSne.image _)
  let δ_E := S_E.min' (hSne.image _)
  let C_E := S_CE.max' (hSne.image _)
  let C_w := S_Cw.max' (hSne.image _)
  have hδ_w : 0 < δ_w := by
    change 0 < S_w.min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hx; linarith [hρ z₀]
  have hδ_E : 0 < δ_E := by
    change 0 < S_E.min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hx; linarith [hρ z₀]
  have hδ_E_s : δ_E ≤ C.s₀ / 4 := by
    obtain ⟨z₀, hz₀⟩ := hSne
    exact (Finset.min'_le S_E _ (Finset.mem_image_of_mem _ hz₀)).trans (by linarith [hρ_s z₀, hρ z₀])
  have hC_E : 0 ≤ C_E := by
    obtain ⟨z₀, hz₀⟩ := hSne
    exact (show 0 ≤ 4 * M z₀ / ρ z₀ by have := hM z₀; have := hρ z₀; positivity).trans
      (Finset.le_max' S_CE (4 * M z₀ / ρ z₀) (Finset.mem_image_of_mem _ hz₀))
  have hC_w : 0 ≤ C_w := by
    obtain ⟨z₀, hz₀⟩ := hSne
    exact (show 0 ≤ 32 * M z₀ / (ρ z₀) ^ 2 by have := hM z₀; have := hρ z₀; positivity).trans
      (Finset.le_max' S_Cw (32 * M z₀ / (ρ z₀) ^ 2) (Finset.mem_image_of_mem _ hz₀))
  refine ⟨δ_w, δ_E, C_E, C_w, hδ_w, hδ_E, hC_E, hC_w, hδ_E_s, ?_, ?_⟩
  · intro z h1 h2 E hE w hw
    obtain ⟨z₀, hz₀, hz_in⟩ := mem_iUnion₂.mp (hS_cov ⟨h1, h2⟩)
    have hdz : ‖z - z₀.1‖ < r_z z₀ := by simpa [mem_ball, dist_eq_norm] using hz_in
    have hdw_le : δ_w ≤ ρ z₀ / 8 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz₀)
    have hdE_le : δ_E ≤ ρ z₀ / 4 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz₀)
    have hww0 : ‖w - C.w z₀.1‖ < ρ z₀ / 4 := by
      have := norm_add_le (w - C.w z) (C.w z - C.w z₀.1); rw [sub_add_sub_cancel] at this
      linarith [hwc_z z₀ z ⟨h1, h2⟩ hdz]
    exact (hmem z₀ z (hdz.trans_le (hr_z_le z₀)) E
      (fun i => (hE i).trans_lt (hdE_le.trans_lt (by linarith [hρ z₀])))
      w (by linarith [hρ z₀])).2.2.1
  · intro z h1 h2 E hE w hw
    obtain ⟨z₀, hz₀, hz_in⟩ := mem_iUnion₂.mp (hS_cov ⟨h1, h2⟩)
    have hdz : ‖z - z₀.1‖ < r_z z₀ := by simpa [mem_ball, dist_eq_norm] using hz_in
    have hdw_le : δ_w ≤ ρ z₀ / 8 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz₀)
    have hdE_le : δ_E ≤ ρ z₀ / 4 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz₀)
    have hE_lt : ∀ i, ‖E i‖ < ρ z₀ / 2 := fun i => (hE i).trans_lt (hdE_le.trans_lt (by linarith [hρ z₀]))
    have hww0 : ‖w - C.w z₀.1‖ < ρ z₀ / 4 := by
      have := norm_add_le (w - C.w z) (C.w z - C.w z₀.1); rw [sub_add_sub_cancel] at this
      linarith [hwc_z z₀ z ⟨h1, h2⟩ hdz]
    have hcw0 : ‖C.w z - C.w z₀.1‖ < ρ z₀ / 4 :=
      (hwc_z z₀ z ⟨h1, h2⟩ hdz).trans (by linarith [hρ z₀])
    obtain ⟨hd1, hd2, hd3⟩ := hdiff z₀ z (hdz.trans_le (hr_z_le z₀)) E hE_lt w (C.w z) hww0 hcw0
    have hCE_le : 4 * M z₀ / ρ z₀ ≤ C_E := Finset.le_max' S_CE (4 * M z₀ / ρ z₀) (Finset.mem_image_of_mem _ hz₀)
    have hCw_le : 32 * M z₀ / (ρ z₀) ^ 2 ≤ C_w := Finset.le_max' S_Cw (32 * M z₀ / (ρ z₀) ^ 2) (Finset.mem_image_of_mem _ hz₀)
    have hε_nn : 0 ≤ ⨆ i : Fin p, ‖E i‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    refine ⟨hd1.trans (mul_le_mul_of_nonneg_right hCE_le hε_nn), ?_⟩
    have htri : ‖deriv (C.π z E) w - deriv (C.π z 0) (C.w z)‖ ≤
        ‖deriv (C.π z E) w - deriv (C.π z 0) w‖ +
        ‖deriv (C.π z 0) w - deriv (C.π z 0) (C.w z)‖ := by
      have := norm_add_le (deriv (C.π z E) w - deriv (C.π z 0) w)
        (deriv (C.π z 0) w - deriv (C.π z 0) (C.w z))
      rwa [sub_add_sub_cancel] at this
    calc ‖deriv (C.π z E) w - deriv (C.π z 0) (C.w z)‖
        ≤ (16 * M z₀ / (ρ z₀) ^ 2) * (⨆ i : Fin p, ‖E i‖) + (32 * M z₀ / (ρ z₀) ^ 2) * ‖w - C.w z‖ := by
          linarith
      _ ≤ (32 * M z₀ / (ρ z₀) ^ 2) * (‖w - C.w z‖ + ⨆ i : Fin p, ‖E i‖) := by
          have hnn : 0 ≤ M z₀ / (ρ z₀) ^ 2 := by have := hM z₀; have := hρ z₀; positivity
          have : (16 * M z₀ / (ρ z₀) ^ 2) ≤ (32 * M z₀ / (ρ z₀) ^ 2) := by
            rw [mul_div_assoc, mul_div_assoc]; linarith
          nlinarith
      _ ≤ C_w * (‖w - C.w z‖ + ⨆ i : Fin p, ‖E i‖) :=
          mul_le_mul_of_nonneg_right hCw_le (add_nonneg (norm_nonneg _) hε_nn)

/-! ### 3. Inner perturbed lift via contraction mapping -/

/-- On a compact inner annulus `r_lo ≤ ‖z‖ ≤ r_hi`, for small `E` and `f'` close to `f`,
there exists a unique `w'` near `C.w` solving `C.π z (E z) (w' z) = f' z`, holomorphic,
conjugation-symmetric, and within `L_E * ε` of `W_0(z, f' z)`. -/
theorem CoverFamily.perturbed_lift_inner {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (hu : Normalized (rows V) u i₀)
    {r_lo r_hi : ℝ} (hlo : C.r₀ < r_lo) (hlh : r_lo < r_hi) (hhi : r_hi < 1) :
    let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
    ∃ (r₁' r₂' ρ_W B_W ε_E ε_f L_E δ_loc : ℝ) (W : ℂ × ℂ → ℂ),
      C.r₀ < r₁' ∧ r₁' < r_lo ∧ r_hi < r₂' ∧ r₂' < 1 ∧ 0 < ρ_W ∧ 0 ≤ B_W ∧
      0 < ε_E ∧ ε_E ≤ C.s₀ / 4 ∧ 0 < ε_f ∧ 0 ≤ L_E ∧ 0 < δ_loc ∧
      DifferentiableOn ℂ f {z : ℂ | r₁' < ‖z‖ ∧ ‖z‖ < r₂'} ∧
      DifferentiableOn ℂ W {q : ℂ × ℂ | (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') ∧ ‖q.2 - f q.1‖ < ρ_W} ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ ≤ ρ_W / 2 → ‖W q‖ ≤ B_W) ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ_W →
        W q ∈ C.G q.1 0 ∧ C.π q.1 0 (W q) = q.2) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' → W (z, f z) = C.w z) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' →
        deriv (fun y => W (z, y)) (f z) = (deriv (C.π z 0) (C.w z))⁻¹) ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ_W →
        W (conj q.1, conj q.2) = conj (W q)) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' → f (conj z) = conj (f z)) ∧
      (∀ {ε : ℝ} (E : ℂ → Fin p → ℂ × ℂ) (f' : ℂ → ℂ),
        0 ≤ ε → ε ≤ ε_E →
        DifferentiableOn ℂ E {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} →
        DifferentiableOn ℂ f' {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} →
        (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → ∀ i, ‖E z i‖ ≤ ε) →
        (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → ‖f' z - f z‖ ≤ ε_f) →
        (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi →
          E (conj z) = fun i => (conj (E z i).1, conj (E z i).2)) →
        (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → f' (conj z) = conj (f' z)) →
        ∃ w' : ℂ → ℂ,
          DifferentiableOn ℂ w' {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} ∧
          (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → w' z ∈ C.G z (E z)) ∧
          (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → C.π z (E z) (w' z) = f' z) ∧
          (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → ‖w' z - C.w z‖ ≤ δ_loc) ∧
          (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → ‖w' z - W (z, f' z)‖ ≤ L_E * ε) ∧
          (∀ z : ℂ, r_lo < ‖z‖ → ‖z‖ < r_hi → w' (conj z) = conj (w' z))) := by
  intro f
  obtain ⟨r₁', r₂', ρ_W, B_W, W, hr₁'_gt, hr₁'_lt, hr₂'_gt, hr₂'_lt, hρ_W, hBW_nn,
    hf_d, hW_d, hW_bd, hW_mem, hW_base, hW_der, hW_real, hf_real⟩ :=
    CoverFamily.global_inverse_branch C hu hlo hlh hhi
  obtain ⟨δ_w, δ_E, C_E, C_w, hδ_w, hδ_E, hC_E, hC_w, hδ_E_s, hG_mem, hpi_bd⟩ :=
    CoverFamily.pi_perturb_bounds C hlo hlh hhi
  let K_z : Set ℂ := {z : ℂ | r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi}
  have hKz_comp : IsCompact K_z :=
    (isCompact_closedBall (0 : ℂ) r_hi).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hKz_sub : K_z ⊆ {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    fun z hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩
  have hKz_sub' : K_z ⊆ {z : ℂ | r₁' < ‖z‖ ∧ ‖z‖ < r₂'} :=
    fun z hz => ⟨hr₁'_lt.trans_le hz.1, hz.2.trans_lt hr₂'_gt⟩
  -- Lower bound `m₀ ≤ ‖deriv (C.π z 0) (C.w z)‖` on `K_z`.
  have hder_cont : ContinuousOn (fun z => ‖deriv (C.π z 0) (C.w z)‖) K_z := by
    have hM_d := (CoverFamily.deriv_pi_w_props C).1
    have hM_ne := (CoverFamily.deriv_pi_w_props C).2.1
    refine ((hM_d.continuousOn.mono hKz_sub).inv₀ (fun z hz => hM_ne z (hKz_sub hz).1 (hKz_sub hz).2)
      |>.congr fun z _ => by simp).norm
  have hder_pos : ∀ z ∈ K_z, 0 < ‖deriv (C.π z 0) (C.w z)‖ := fun z hz => by
    obtain ⟨hzn, hl⟩ := C.hr₀_log z (hKz_sub hz).1 (hKz_sub hz).2
    exact norm_pos_iff.mpr (C.hπ_deriv z 0 hzn hl (fun _ => by simp [C.hs₀]) _ (C.hw_mem z (hKz_sub hz).1 (hKz_sub hz).2))
  obtain ⟨z_min, hz_min, hz_min_le⟩ := hKz_comp.exists_isMinOn
    ⟨(r_lo : ℂ), by simp [K_z, abs_of_pos (C.hr₀.trans hlo), hlh.le]⟩ hder_cont
  let m₀ : ℝ := ‖deriv (C.π z_min 0) (C.w z_min)‖
  have hm₀ : 0 < m₀ := hder_pos z_min hz_min
  -- Upper bound `L_W` on `‖W (z, y) - C.w z‖ ≤ L_W * ‖y - f z‖` on `K_z` and `‖y - f z‖ ≤ ρ_W / 2`.
  let L_W : ℝ := 2 * B_W / (ρ_W / 2) + 1
  have hL_W : 0 < L_W := by positivity
  have hW_lip : ∀ z ∈ K_z, ∀ y : ℂ, ‖y - f z‖ ≤ ρ_W / 2 → ‖W (z, y) - C.w z‖ ≤ L_W * ‖y - f z‖ := by
    intro z hz y hy
    have hdiff_y : DifferentiableOn ℂ (fun x => W (z, x) - C.w z) (ball (f z) (3 * ρ_W / 4)) := fun x hx =>
      ((hW_d.differentiableAt (by
        have hopen : IsOpen {q : ℂ × ℂ | (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') ∧ ‖q.2 - f q.1‖ < ρ_W} :=
          isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
            have ho := ((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)).mem_nhds hq1
            have hc : ContinuousAt (fun q' : ℂ × ℂ => ‖q'.2 - f q'.1‖) q :=
              (continuousAt_snd.sub ((hf_d.continuousOn.continuousAt ho).comp continuousAt_fst)).norm
            exact Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds ho)
              (hc.eventually (gt_mem_nhds hq2))
        exact hopen.mem_nhds ⟨hKz_sub' hz, by
          have hx' : ‖x - f z‖ < 3 * ρ_W / 4 := by simpa [mem_ball, dist_eq_norm] using hx
          change ‖x - f z‖ < ρ_W; linarith⟩)).comp x ((differentiableAt_const z).prodMk differentiableAt_id) |>.sub
        (differentiableAt_const _)).differentiableWithinAt
    by_cases hlt : ‖y - f z‖ < ρ_W / 2
    · have hmaps : MapsTo (fun x => W (z, x) - C.w z) (ball (f z) (ρ_W / 2)) (closedBall (0 : ℂ) (2 * B_W)) := fun x hx => by
        rw [mem_closedBall_zero_iff]
        have hx' : ‖x - f z‖ ≤ ρ_W / 2 := (by simpa [mem_ball, dist_eq_norm] using hx : ‖x - f z‖ < ρ_W / 2).le
        have h1 := hW_bd (z, x) (hKz_sub' hz) hx'
        have h2 : ‖C.w z‖ ≤ B_W := by
          have hb0 : W (z, f z) = C.w z := hW_base z (hKz_sub' hz).1 (hKz_sub' hz).2
          rw [← hb0]
          exact hW_bd (z, f z) (hKz_sub' hz) (by change ‖f z - f z‖ ≤ _; rw [sub_self, norm_zero]; exact (half_pos hρ_W).le)
        exact (norm_sub_le _ _).trans (by linarith)
      have hmaps' : MapsTo (fun x => W (z, x) - C.w z) (ball (f z) (ρ_W / 2))
          (closedBall (W (z, f z) - C.w z) (2 * B_W)) := by
        have hb0 : W (z, f z) = C.w z := hW_base z (hKz_sub' hz).1 (hKz_sub' hz).2
        rw [hb0, sub_self]; exact hmaps
      have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (f := fun x => W (z, x) - C.w z)
        (hdiff_y.mono (ball_subset_ball (by linarith)))
        hmaps'
        (mem_ball.mpr (by rw [dist_eq_norm]; exact hlt))
      have hsch' : ‖W (z, y) - C.w z‖ ≤ (2 * B_W / (ρ_W / 2)) * ‖y - f z‖ := by
        have hb0 : W (z, f z) = C.w z := hW_base z (hKz_sub' hz).1 (hKz_sub' hz).2
        rw [dist_eq_norm, dist_eq_norm, hb0, sub_self, sub_zero] at hsch; exact hsch
      exact hsch'.trans (mul_le_mul_of_nonneg_right (by dsimp only [L_W]; linarith) (norm_nonneg _))
    · have heq : ‖y - f z‖ = ρ_W / 2 := le_antisymm hy (not_lt.mp hlt)
      have h1 := hW_bd (z, y) (hKz_sub' hz) hy
      have h2 : ‖C.w z‖ ≤ B_W := by
        have hb0 : W (z, f z) = C.w z := hW_base z (hKz_sub' hz).1 (hKz_sub' hz).2
        rw [← hb0]
        exact hW_bd (z, f z) (hKz_sub' hz) (by change ‖f z - f z‖ ≤ _; rw [sub_self, norm_zero]; exact (half_pos hρ_W).le)
      calc ‖W (z, y) - C.w z‖ ≤ 2 * B_W := (norm_sub_le _ _).trans (by linarith)
        _ = (2 * B_W / (ρ_W / 2)) * ‖y - f z‖ := by rw [heq]; field_simp [(half_pos hρ_W).ne']
        _ ≤ L_W * ‖y - f z‖ := mul_le_mul_of_nonneg_right (by dsimp only [L_W]; linarith) (norm_nonneg _)
  -- Choose `δ_loc`, `ε_E`, `ε_f`, `L_E` for contraction mapping.
  let δ_loc : ℝ := min δ_w (m₀ / (4 * (C_w + 1)))
  have hδ_loc : 0 < δ_loc := lt_min hδ_w (by positivity)
  let L_E : ℝ := 2 * C_E / m₀
  have hL_E : 0 ≤ L_E := by positivity
  let ε_E : ℝ := min δ_E (min (m₀ / (4 * (C_w + 1))) (δ_loc / (2 * (L_E + 1))))
  have hε_E : 0 < ε_E := lt_min hδ_E (lt_min (by positivity) (by positivity))
  have hε_E_s : ε_E ≤ C.s₀ / 4 := (min_le_left _ _).trans hδ_E_s
  let ε_f : ℝ := min (ρ_W / 2) (δ_loc / (2 * (L_W + 1)))
  have hε_f : 0 < ε_f := lt_min (half_pos hρ_W) (by positivity)
  refine ⟨r₁', r₂', ρ_W, B_W, ε_E, ε_f, L_E, δ_loc, W,
    hr₁'_gt, hr₁'_lt, hr₂'_gt, hr₂'_lt, hρ_W, hBW_nn, hε_E, hε_E_s, hε_f, hL_E, hδ_loc,
    hf_d, hW_d, hW_bd, hW_mem, hW_base, hW_der, hW_real, hf_real, ?_⟩
  intro ε E f' hε_nn hε_le hE_d hf'_d hE_bd hf'_bd hE_sym hf'_sym
  let A_in : Set ℂ := {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi}
  have hA_open : IsOpen A_in :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hE_lt_s : ∀ z ∈ A_in, ∀ i, ‖E z i‖ < C.s₀ := fun z hz i =>
    ((hE_bd z hz.1 hz.2 i).trans hε_le).trans_lt (hε_E_s.trans_lt (by linarith [C.hs₀]))
  have hz_dom : ∀ z ∈ A_in, z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ :=
    fun z hz => C.hr₀_log z (hlo.trans hz.1) (hz.2.trans hhi)
  have hpi_E := CoverFamily.pi_comp_diffOn C hA_open hE_d hE_lt_s hz_dom
  -- Contraction map `T_z(w) := w - (deriv (C.π z 0) (C.w z))⁻¹ * (C.π z (E z) w - f' z)` on `closedBall (C.w z) δ_loc`.
  have hfix : ∀ z ∈ A_in, ∃ w : ℂ, w ∈ closedBall (C.w z) δ_loc ∧
      C.π z (E z) w = f' z ∧ ‖w - W (z, f' z)‖ ≤ L_E * ε ∧
      (∀ w₂ ∈ closedBall (C.w z) δ_loc, C.π z (E z) w₂ = f' z → w₂ = w) := by
    intro z hz
    have hzK : z ∈ K_z := ⟨hz.1.le, hz.2.le⟩
    have hm₀_z : m₀ ≤ ‖deriv (C.π z 0) (C.w z)‖ := hz_min_le hzK
    have ha_ne : deriv (C.π z 0) (C.w z) ≠ 0 := norm_pos_iff.mp (hm₀.trans_le hm₀_z)
    let a : ℂ := deriv (C.π z 0) (C.w z)
    let T_z : ℂ → ℂ := fun w => w - a⁻¹ * (C.π z (E z) w - f' z)
    have hE_δ : ∀ i, ‖E z i‖ ≤ δ_E := fun i =>
      ((hE_bd z hz.1 hz.2 i).trans hε_le).trans (min_le_left _ _)
    have hsup_le : (⨆ i : Fin p, ‖E z i‖) ≤ ε := Real.iSup_le (fun i => hE_bd z hz.1 hz.2 i) hε_nn
    have hT_diff : ∀ w ∈ closedBall (C.w z) δ_loc, DifferentiableAt ℂ T_z w := fun w hw => by
      have hw_d : ‖w - C.w z‖ ≤ δ_loc := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hw_G : w ∈ C.G z (E z) :=
        hG_mem z hz.1.le hz.2.le (E z) hE_δ w (hw_d.trans (min_le_left _ _))
      have hd := (hpi_E.2.differentiableAt (hpi_E.1.mem_nhds ⟨hz, hw_G⟩)).comp w
        ((differentiableAt_const z).prodMk differentiableAt_id)
      exact differentiableAt_id.sub ((hd.sub (differentiableAt_const _)).const_mul a⁻¹)
    have hT_der_le : ∀ w ∈ closedBall (C.w z) δ_loc, ‖deriv T_z w‖ ≤ 1 / 2 := fun w hw => by
      have hw_δ : ‖w - C.w z‖ ≤ δ_loc := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hw_G : w ∈ C.G z (E z) := hG_mem z hz.1.le hz.2.le (E z) hE_δ w (hw_δ.trans (min_le_left _ _))
      have hd_π : HasDerivAt (C.π z (E z)) (deriv (C.π z (E z)) w) w :=
        ((hpi_E.2.differentiableAt (hpi_E.1.mem_nhds ⟨hz, hw_G⟩)).comp w
          ((differentiableAt_const z).prodMk differentiableAt_id)).hasDerivAt
      have hd_T : HasDerivAt T_z (1 - a⁻¹ * deriv (C.π z (E z)) w) w :=
        (hasDerivAt_id w).sub ((hd_π.sub_const _).const_mul a⁻¹)
      have hsub_eq : 1 - a⁻¹ * deriv (C.π z (E z)) w = -a⁻¹ * (deriv (C.π z (E z)) w - a) := by
        rw [neg_mul, mul_sub, mul_inv_cancel₀ ha_ne |> fun _ => inv_mul_cancel₀ ha_ne]; ring
      rw [hd_T.deriv, hsub_eq, norm_mul, norm_neg, norm_inv]
      have hbd2 := (hpi_bd z hz.1.le hz.2.le (E z) hE_δ w (hw_δ.trans (min_le_left _ _))).2
      have hcw_le : ‖w - C.w z‖ + ⨆ i : Fin p, ‖E z i‖ ≤ m₀ / (2 * (C_w + 1)) := by
        have h1 : ‖w - C.w z‖ ≤ m₀ / (4 * (C_w + 1)) := hw_δ.trans (min_le_right _ _)
        have h2 : (⨆ i : Fin p, ‖E z i‖) ≤ m₀ / (4 * (C_w + 1)) :=
          (hsup_le.trans hε_le).trans ((min_le_right _ _).trans (min_le_left _ _))
        have heq : m₀ / (4 * (C_w + 1)) + m₀ / (4 * (C_w + 1)) = m₀ / (2 * (C_w + 1)) := by
          have hcw_ne : (C_w + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hcw_ne]; ring
        linarith
      have hdiff_le : ‖deriv (C.π z (E z)) w - a‖ ≤ m₀ / 2 :=
        hbd2.trans ((mul_le_mul_of_nonneg_left hcw_le hC_w).trans (by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          calc C_w * m₀ * 2 = 2 * C_w * m₀ := by ring
            _ ≤ 2 * (C_w + 1) * m₀ := mul_le_mul_of_nonneg_right (by linarith) hm₀.le
            _ = m₀ * (2 * (C_w + 1)) := by ring))
      calc ‖a‖⁻¹ * ‖deriv (C.π z (E z)) w - a‖ ≤ m₀⁻¹ * (m₀ / 2) :=
            mul_le_mul (inv_anti₀ hm₀ hm₀_z) hdiff_le (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hm₀.ne']
    have hT_lip : ∀ w₁ ∈ closedBall (C.w z) δ_loc, ∀ w₂ ∈ closedBall (C.w z) δ_loc,
        ‖T_z w₁ - T_z w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ =>
      (convex_closedBall (C.w z) δ_loc).norm_image_sub_le_of_norm_deriv_le hT_diff hT_der_le hw₂ hw₁
    -- Estimate `‖T_z (W (z, f' z)) - W (z, f' z)‖ ≤ (C_E / m₀) * ε`.
    let w_ref := W (z, f' z)
    have hf'_dist : ‖f' z - f z‖ ≤ ρ_W / 2 := (hf'_bd z hz.1 hz.2).trans (min_le_left _ _)
    have hw_ref_dist : ‖w_ref - C.w z‖ ≤ δ_loc / 2 := by
      have h1 := hW_lip z hzK (f' z) hf'_dist
      have h2 : ‖f' z - f z‖ ≤ δ_loc / (2 * (L_W + 1)) := (hf'_bd z hz.1 hz.2).trans (min_le_right _ _)
      calc ‖w_ref - C.w z‖ ≤ L_W * ‖f' z - f z‖ := h1
        _ ≤ L_W * (δ_loc / (2 * (L_W + 1))) := mul_le_mul_of_nonneg_left h2 hL_W.le
        _ ≤ δ_loc / 2 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hδ_loc, hL_W]
    have hw_ref_mem : w_ref ∈ closedBall (C.w z) δ_loc :=
      mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
    have hbase_err : ‖T_z w_ref - w_ref‖ ≤ (C_E / m₀) * ε := by
      have hπ0 : C.π z 0 w_ref = f' z := (hW_mem (z, f' z) (hKz_sub' hzK) (by linarith)).2
      dsimp only [T_z]; rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_inv, ← hπ0]
      have hbd1 := (hpi_bd z hz.1.le hz.2.le (E z) hE_δ w_ref (hw_ref_dist.trans ((by linarith : δ_loc / 2 ≤ δ_loc).trans (min_le_left _ _)))).1
      calc ‖a‖⁻¹ * ‖C.π z (E z) w_ref - C.π z 0 w_ref‖
          ≤ m₀⁻¹ * (C_E * ε) := mul_le_mul (inv_anti₀ hm₀ hm₀_z)
              (hbd1.trans (mul_le_mul_of_nonneg_left hsup_le hC_E)) (norm_nonneg _) (by positivity)
        _ = (C_E / m₀) * ε := by ring
    have hbase_half : ‖T_z w_ref - w_ref‖ ≤ δ_loc / 2 := by
      have h1 : (C_E / m₀) * ε ≤ L_E * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε_nn
        dsimp only [L_E]; rw [mul_div_assoc]; have : 0 ≤ C_E / m₀ := by positivity
        linarith
      have h2 : ε ≤ δ_loc / (2 * (L_E + 1)) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖T_z w_ref - w_ref‖ ≤ L_E * ε := hbase_err.trans h1
        _ ≤ L_E * (δ_loc / (2 * (L_E + 1))) := mul_le_mul_of_nonneg_left h2 hL_E
        _ ≤ δ_loc / 2 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hδ_loc, hL_E]
    -- Apply Banach fixed point theorem on `closedBall w_ref (L_E * ε) ⊆ closedBall (C.w z) δ_loc`:
    let B_set : Set ℂ := closedBall (C.w z) δ_loc
    let B_ref : Set ℂ := closedBall w_ref (L_E * ε)
    have hBref_sub : B_ref ⊆ B_set := fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖w - w_ref‖ ≤ L_E * ε := by simpa [B_ref, mem_closedBall, dist_eq_norm] using hw
      have h2 : L_E * ε ≤ δ_loc / 2 := by
        have hε' : ε ≤ δ_loc / (2 * (L_E + 1)) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        calc L_E * ε ≤ L_E * (δ_loc / (2 * (L_E + 1))) := mul_le_mul_of_nonneg_left hε' hL_E
          _ ≤ δ_loc / 2 := by
              rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hδ_loc, hL_E]
      have := norm_add_le (w - w_ref) (w_ref - C.w z); rw [sub_add_sub_cancel] at this; linarith
    have hmaps_ref : MapsTo T_z B_ref B_ref := fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hT_lip w (hBref_sub hw) w_ref hw_ref_mem
      have h2 : ‖w - w_ref‖ ≤ L_E * ε := by simpa [B_ref, mem_closedBall, dist_eq_norm] using hw
      have h3 := norm_add_le (T_z w - T_z w_ref) (T_z w_ref - w_ref); rw [sub_add_sub_cancel] at h3
      have heq : (C_E / m₀) * ε = (1 / 2 : ℝ) * (L_E * ε) := by dsimp only [L_E]; ring
      linarith
    haveI : CompleteSpace B_ref := (isClosed_closedBall.completeSpace_coe)
    let f_c : B_ref → B_ref := fun w => ⟨T_z w.1, hmaps_ref w.2⟩
    have hcontr : ContractingWith (1 / 2 : NNReal) f_c :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ => by
        simpa [Subtype.dist_eq, dist_eq_norm] using hT_lip w₁.1 (hBref_sub w₁.2) w₂.1 (hBref_sub w₂.2)⟩
    obtain ⟨w_fp, hw_fp_eq, _, _⟩ := hcontr.exists_fixedPoint ⟨w_ref, mem_closedBall_self (by positivity)⟩
      (by simp [edist_ne_top])
    have hw_eq : C.π z (E z) w_fp.1 = f' z := by
      have : T_z w_fp.1 = w_fp.1 := congrArg Subtype.val hw_fp_eq
      dsimp only [T_z] at this
      have : a⁻¹ * (C.π z (E z) w_fp.1 - f' z) = 0 := by linear_combination -this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (inv_ne_zero ha_ne))
    have hw_fp_err : ‖w_fp.1 - W (z, f' z)‖ ≤ L_E * ε := by
      have hm : w_fp.1 ∈ closedBall w_ref (L_E * ε) := w_fp.2
      rw [mem_closedBall, dist_eq_norm] at hm
      exact hm
    refine ⟨w_fp.1, hBref_sub w_fp.2, hw_eq, hw_fp_err,
      fun w₂ hw₂ hπ₂ => ?_⟩
    have hT2 : T_z w₂ = w₂ := by dsimp only [T_z]; rw [hπ₂, sub_self, mul_zero, sub_zero]
    have hT1 : T_z w_fp.1 = w_fp.1 := congrArg Subtype.val hw_fp_eq
    have hl := hT_lip w₂ hw₂ w_fp.1 (hBref_sub w_fp.2)
    rw [hT2, hT1] at hl
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w₂ - w_fp.1)]))
  choose w' hw'_mem hw'_proj hw'_err hw'_uniq using fun z : A_in => hfix z.1 z.2
  let w_fn : ℂ → ℂ := fun z => if h : z ∈ A_in then w' ⟨z, h⟩ else 0
  have hw_fn_mem : ∀ z, r_lo < ‖z‖ → ‖z‖ < r_hi → w_fn z ∈ C.G z (E z) := fun z h1 h2 => by
    have hz : z ∈ A_in := ⟨h1, h2⟩
    dsimp only [w_fn]; rw [dite_eq_left hz]
    have hwd : ‖w' ⟨z, hz⟩ - C.w z‖ ≤ δ_loc := by
      simpa [mem_closedBall, dist_eq_norm] using hw'_mem ⟨z, hz⟩
    exact hG_mem z h1.le h2.le (E z) (fun i => ((hE_bd z h1 h2 i).trans hε_le).trans (min_le_left _ _))
      (w' ⟨z, hz⟩) (hwd.trans (min_le_left _ _))
  have hw_fn_proj : ∀ z, r_lo < ‖z‖ → ‖z‖ < r_hi → C.π z (E z) (w_fn z) = f' z := fun z h1 h2 => by
    dsimp only [w_fn]; rw [dite_eq_left ⟨h1, h2⟩]; exact hw'_proj ⟨z, ⟨h1, h2⟩⟩
  have hw_fn_dist : ∀ z, r_lo < ‖z‖ → ‖z‖ < r_hi → ‖w_fn z - C.w z‖ ≤ δ_loc := fun z h1 h2 => by
    dsimp only [w_fn]; rw [dite_eq_left ⟨h1, h2⟩]
    simpa [mem_closedBall, dist_eq_norm] using hw'_mem ⟨z, ⟨h1, h2⟩⟩
  have hw_fn_err : ∀ z, r_lo < ‖z‖ → ‖z‖ < r_hi → ‖w_fn z - W (z, f' z)‖ ≤ L_E * ε := fun z h1 h2 => by
    dsimp only [w_fn]; rw [dite_eq_left ⟨h1, h2⟩]; exact hw'_err ⟨z, ⟨h1, h2⟩⟩
  have hw_fn_sym : ∀ z, r_lo < ‖z‖ → ‖z‖ < r_hi → w_fn (conj z) = conj (w_fn z) := fun z h1 h2 => by
    have hcz : conj z ∈ A_in := ⟨by rwa [Complex.norm_conj], by rwa [Complex.norm_conj]⟩
    have hz : z ∈ A_in := ⟨h1, h2⟩
    have hw_c_mem : conj (w' ⟨z, hz⟩) ∈ closedBall (C.w (conj z)) δ_loc := by
      rw [mem_closedBall, dist_eq_norm, C.hw_sym z (hlo.trans h1) (h2.trans hhi), ← map_sub, Complex.norm_conj]
      exact mem_closedBall.mp (hw'_mem ⟨z, hz⟩) |> fun h => by rwa [dist_eq_norm] at h
    have hw_c_proj : C.π (conj z) (E (conj z)) (conj (w' ⟨z, hz⟩)) = f' (conj z) := by
      rw [hE_sym z h1 h2, C.hπ_conj z (E z) (hz_dom z hz).1 (hz_dom z hz).2 (hE_lt_s z hz)
        (w' ⟨z, hz⟩) (by have := hw_fn_mem z h1 h2; dsimp only [w_fn] at this; rwa [dite_eq_left hz] at this),
        hw'_proj ⟨z, hz⟩, hf'_sym z h1 h2]
    dsimp only [w_fn]; rw [dite_eq_left hcz, dite_eq_left hz]
    exact (hw'_uniq ⟨conj z, hcz⟩ _ hw_c_mem hw_c_proj).symm
  -- Holomorphicity via `exists_holo_inverse_branch` on `(z, w) ↦ C.π z (E z) w` + local uniqueness!
  have hw_fn_diff : DifferentiableOn ℂ w_fn A_in := fun z₀ hz₀ => by
    have hder₀ : deriv (fun w => C.π z₀ (E z₀) w) (w_fn z₀) ≠ 0 :=
      C.hπ_deriv z₀ (E z₀) (hz_dom z₀ hz₀).1 (hz_dom z₀ hz₀).2 (hE_lt_s z₀ hz₀) (w_fn z₀) (hw_fn_mem z₀ hz₀.1 hz₀.2)
    obtain ⟨W_j, δ_j, hδ_j, hWj_d, hWj_0, hWj_r, _⟩ :=
      exists_holo_inverse_branch hpi_E.1 ⟨hz₀, hw_fn_mem z₀ hz₀.1 hz₀.2⟩ hpi_E.2 hder₀
    have hproj₀ : C.π z₀ (E z₀) (w_fn z₀) = f' z₀ := hw_fn_proj z₀ hz₀.1 hz₀.2
    change DifferentiableOn ℂ W_j (ball (z₀, C.π z₀ (E z₀) (w_fn z₀)) δ_j) at hWj_d
    change W_j (z₀, C.π z₀ (E z₀) (w_fn z₀)) = w_fn z₀ at hWj_0
    change ∀ q ∈ ball (z₀, C.π z₀ (E z₀) (w_fn z₀)) δ_j,
      (q.1 ∈ A_in ∧ W_j q ∈ C.G q.1 (E q.1)) ∧ C.π q.1 (E q.1) (W_j q) = q.2 at hWj_r
    rw [hproj₀] at hWj_d hWj_0 hWj_r
    have hf'_at : DifferentiableAt ℂ f' z₀ := hf'_d.differentiableAt (hA_open.mem_nhds hz₀)
    have hg_at : DifferentiableAt ℂ (fun z => W_j (z, f' z)) z₀ :=
      (hWj_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ_j))).comp z₀
        (differentiableAt_id.prodMk hf'_at)
    have hsub_ev : ∀ᶠ z in 𝓝 z₀, (z, f' z) ∈ ball (z₀, f' z₀) δ_j :=
      (continuousAt_id.prodMk hf'_at.continuousAt).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ_j))
    have hdist_ev : ∀ᶠ z in 𝓝 z₀, ‖W_j (z, f' z) - C.w z‖ ≤ δ_loc := by
      have hcw_at : ContinuousAt C.w z₀ :=
        C.hw_diff.continuousOn.continuousAt
          (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨hlo.trans hz₀.1, hz₀.2.trans hhi⟩)
      -- Since `‖w_fn z₀ - C.w z₀‖ < δ_loc` (strict inequality!), `W_j (z, f' z)` stays in `closedBall (C.w z) δ_loc`!
      have hstrict : ‖w_fn z₀ - C.w z₀‖ < δ_loc := by
        have hzK : z₀ ∈ K_z := ⟨hz₀.1.le, hz₀.2.le⟩
        have hf'_dist : ‖f' z₀ - f z₀‖ ≤ ρ_W / 2 := (hf'_bd z₀ hz₀.1 hz₀.2).trans (min_le_left _ _)
        have h1 := hW_lip z₀ hzK (f' z₀) hf'_dist
        have h2 : ‖f' z₀ - f z₀‖ ≤ δ_loc / (2 * (L_W + 1)) := (hf'_bd z₀ hz₀.1 hz₀.2).trans (min_le_right _ _)
        have href : ‖W (z₀, f' z₀) - C.w z₀‖ < δ_loc / 2 := by
          calc ‖W (z₀, f' z₀) - C.w z₀‖ ≤ L_W * ‖f' z₀ - f z₀‖ := h1
            _ ≤ L_W * (δ_loc / (2 * (L_W + 1))) := mul_le_mul_of_nonneg_left h2 hL_W.le
            _ < δ_loc / 2 := by
                rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hδ_loc, hL_W]
        have herr : ‖w_fn z₀ - W (z₀, f' z₀)‖ < δ_loc / 2 := by
          have hε' : ε ≤ δ_loc / (2 * (L_E + 1)) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
          calc ‖w_fn z₀ - W (z₀, f' z₀)‖ ≤ L_E * ε := hw_fn_err z₀ hz₀.1 hz₀.2
            _ ≤ L_E * (δ_loc / (2 * (L_E + 1))) := mul_le_mul_of_nonneg_left hε' hL_E
            _ < δ_loc / 2 := by
                rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hδ_loc, hL_E]
        have := norm_add_le (w_fn z₀ - W (z₀, f' z₀)) (W (z₀, f' z₀) - C.w z₀)
        rw [sub_add_sub_cancel] at this; linarith
      have hc := (hg_at.continuousAt.sub hcw_at).norm
      have h0 : ‖W_j (z₀, f' z₀) - C.w z₀‖ < δ_loc := by rwa [hWj_0]
      exact (hc.eventually (gt_mem_nhds h0)).mono fun _ h => h.le
    have hev : w_fn =ᶠ[𝓝 z₀] fun z => W_j (z, f' z) := by
      filter_upwards [hA_open.mem_nhds hz₀, hsub_ev, hdist_ev] with z hz hball hd
      have huniq := hw'_uniq ⟨z, hz⟩ (W_j (z, f' z)) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hd)) (hWj_r _ hball).2
      dsimp only [w_fn]; rw [dite_eq_left hz]; exact huniq.symm
    exact (hg_at.congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨w_fn, hw_fn_diff, hw_fn_mem, hw_fn_proj, hw_fn_dist, hw_fn_err, hw_fn_sym⟩

/-! ### 4. Radial continuation across `T` using `CoverTransport.radial_lift` -/

/-- Continue a perturbed inner lift `w_in` radially across `T` to an annulus
`{z | r_lo < ‖z‖ ∧ ‖z‖ < R'}` with `1 < R'`. -/
theorem CoverFamily.perturbed_lift_continue {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (T_cov : CoverTransport C)
    {r_lo r_init R : ℝ} (hr_lo : 0 < r_lo) (h1 : r_lo < r_init) (h2 : r_init < 1) (h3 : 1 < R)
    (hlog_lo : |Real.log r_lo| < T_cov.s₁ / 2)
    (hlog_init : |Real.log r_init| < T_cov.s₁ / 2)
    {E : ℂ → Fin p → ℂ × ℂ} {f' w_in : ℂ → ℂ}
    (hE_d : DifferentiableOn ℂ E {z | r_lo < ‖z‖ ∧ ‖z‖ < R})
    (hE_bd : ∀ z, r_lo < ‖z‖ → ‖z‖ < R → ∀ i, ‖E z i‖ < T_cov.s₁ / 2)
    (hE_sym : ∀ z, r_lo < ‖z‖ → ‖z‖ < R →
      E (conj z) = fun i => (conj (E z i).1, conj (E z i).2))
    (hf'_d : DifferentiableOn ℂ f' {z | r_lo < ‖z‖ ∧ ‖z‖ < R})
    (hf'_sym : ∀ z, r_lo < ‖z‖ → ‖z‖ < R → f' (conj z) = conj (f' z))
    (hf'_av : ∀ z, r_lo < ‖z‖ → ‖z‖ < R → f' z ∉ punctureSet V c₀ i₀ z (E z))
    (hw_d : DifferentiableOn ℂ w_in {z | r_lo < ‖z‖ ∧ ‖z‖ < (r_init + 1) / 2})
    (hw_mem : ∀ z, r_lo < ‖z‖ → ‖z‖ < (r_init + 1) / 2 → w_in z ∈ C.G z (E z))
    (hw_proj : ∀ z, r_lo < ‖z‖ → ‖z‖ < (r_init + 1) / 2 → C.π z (E z) (w_in z) = f' z)
    (hw_sym : ∀ z, r_lo < ‖z‖ → ‖z‖ < (r_init + 1) / 2 → w_in (conj z) = conj (w_in z)) :
    ∃ R' : ℝ, 1 < R' ∧ R' ≤ R ∧
      ∃ w_out : ℂ → ℂ,
        DifferentiableOn ℂ w_out {z | r_lo < ‖z‖ ∧ ‖z‖ < R'} ∧
        (∀ z, r_lo < ‖z‖ → ‖z‖ < (r_init + 1) / 2 → w_out z = w_in z) ∧
        (∀ z, r_lo < ‖z‖ → ‖z‖ < R' → w_out z ∈ C.G z (E z)) ∧
        (∀ z, r_lo < ‖z‖ → ‖z‖ < R' → C.π z (E z) (w_out z) = f' z) ∧
        (∀ z, r_lo < ‖z‖ → ‖z‖ < R' → w_out (conj z) = conj (w_out z)) := by
  let R' := min R (Real.exp (T_cov.s₁ / 2))
  have hR'_gt : 1 < R' := lt_min h3 (Real.one_lt_exp_iff.mpr (by linarith [T_cov.hs₁]))
  have hR'_le : R' ≤ R := min_le_left _ _
  let A_out : Set ℂ := {z | r_lo < ‖z‖ ∧ ‖z‖ < R'}
  have hA_open : IsOpen A_out :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hr_init_pos : 0 < r_init := hr_lo.trans h1
  have hlog_rad : ∀ z : ℂ, r_init ≤ ‖z‖ → ‖z‖ < R' → |Real.log ‖z‖| < T_cov.s₁ / 2 := fun z hlo hhi => by
    rw [abs_lt]; constructor
    · exact (abs_lt.mp hlog_init).1.trans_le (Real.log_le_log hr_init_pos hlo)
    · have hlt : ‖z‖ < Real.exp (T_cov.s₁ / 2) := hhi.trans_le (min_le_right _ _)
      have := Real.log_lt_log (hr_init_pos.trans_le hlo) hlt
      rwa [Real.log_exp] at this
  have hlog_A : ∀ z ∈ A_out, z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ := fun z hz => by
    have hlt : |Real.log ‖z‖| < T_cov.s₁ / 2 := by
      rw [abs_lt]; constructor
      · exact (abs_lt.mp hlog_lo).1.trans_le (Real.log_le_log hr_lo hz.1.le)
      · have h1' : ‖z‖ < Real.exp (T_cov.s₁ / 2) := hz.2.trans_le (min_le_right _ _)
        have := Real.log_lt_log (hr_lo.trans hz.1) h1'; rwa [Real.log_exp] at this
    exact ⟨norm_pos_iff.mp (hr_lo.trans hz.1), hlt.trans_le (by linarith [T_cov.hs₁_le, T_cov.hs₁])⟩
  -- For every `z` with `r_init ≤ ‖z‖ < R'`, lift the radial segment from `r_init * (z / ‖z‖)` to `z`.
  let ζOf : ℂ → ℂ := fun z => ((‖z‖ : ℂ)⁻¹) * z
  have hζ_T : ∀ z : ℂ, z ≠ 0 → ζOf z ∈ T := fun z hz => mem_sphere_zero_iff_norm.mpr (by
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    dsimp only [ζOf]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_cancel₀ hp.ne'])
  let radPt : ℂ → unitInterval → ℂ := fun z s =>
    (((1 - (s : ℝ)) * r_init + (s : ℝ) * ‖z‖ : ℝ) : ℂ) * ζOf z
  have hrad_norm : ∀ z : ℂ, r_init ≤ ‖z‖ → ∀ s : unitInterval,
      ‖radPt z s‖ = (1 - (s : ℝ)) * r_init + (s : ℝ) * ‖z‖ := fun z hlo s => by
    have hzn : z ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans_le hlo)
    have hnn : 0 ≤ (1 - (s : ℝ)) * r_init + (s : ℝ) * ‖z‖ := by
      have := s.2.1; have := s.2.2; nlinarith
    dsimp only [radPt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
      mem_sphere_zero_iff_norm.mp (hζ_T z hzn), mul_one]
  have hrad_mem_t : ∀ z : ℂ, r_init ≤ ‖z‖ → ‖z‖ < R' → ∀ s : unitInterval,
      mkParam 0 (radPt z s) (E (radPt z s)) ∈ ball (0 : Param p) T_cov.s₁ := fun z hlo hhi s => by
    have h1s : r_init ≤ ‖radPt z s‖ := by
      rw [hrad_norm z hlo s]; have := s.2.1; have := s.2.2; nlinarith
    have h2s : ‖radPt z s‖ < R' := by
      rw [hrad_norm z hlo s]; have := s.2.1; have := s.2.2; nlinarith
    have hl := hlog_rad (radPt z s) h1s h2s
    have hE := hE_bd (radPt z s) (h1.trans_le h1s) (h2s.trans_le hR'_le)
    rw [mem_ball_zero_iff]
    exact (mkParam_norm_le (a := T_cov.s₁ / 4) (b := T_cov.s₁ / 2) (c := T_cov.s₁ / 2)
      (by simp [T_cov.hs₁]) hl hE).trans_le (max_le (by linarith [T_cov.hs₁]) (by linarith [T_cov.hs₁]))
  have hlift_ex : ∀ z : ℂ, r_init ≤ ‖z‖ → ‖z‖ < R' →
      ∃! w_path : unitInterval → ℂ,
        Continuous w_path ∧
        w_path 0 = w_in (radPt z 0) ∧
        (∀ s : unitInterval, w_path s ∈ C.G (radPt z s) (E (radPt z s))) ∧
        (∀ s : unitInterval, C.π (radPt z s) (E (radPt z s)) (w_path s) = f' (radPt z s)) := by
    intro z hlo hhi
    have hzn : z ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans_le hlo)
    have hζ := hζ_T z hzn
    let t_p : unitInterval → Param p := fun s => mkParam 0 (radPt z s) (E (radPt z s))
    have hrad_ne : ∀ s : unitInterval, radPt z s ≠ 0 := fun s => by
      have hn := hrad_norm z hlo s
      have hs0 := s.2.1; have hs1 := s.2.2
      exact norm_pos_iff.mp (by rw [hn]; nlinarith)
    have hrad_ann : ∀ s : unitInterval, r_lo < ‖radPt z s‖ ∧ ‖radPt z s‖ < R := fun s => by
      rw [hrad_norm z hlo s]; have hs0 := s.2.1; have hs1 := s.2.2
      exact ⟨by nlinarith, by nlinarith [hR'_le]⟩
    have hrad_z : ∀ s : unitInterval, paramZ (ζOf z) (t_p s) = radPt z s := fun s =>
      paramZ_mkParam (hrad_ne s) (by
        have hpos : 0 < (1 - (s : ℝ)) * r_init + (s : ℝ) * ‖z‖ := by
          have hs0 := s.2.1; have hs1 := s.2.2; nlinarith
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        dsimp only [radPt]; rw [hrad_norm z hlo s]
        have hpos_ne : (((1 - (s : ℝ)) * r_init + (s : ℝ) * ‖z‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        have hz_ne' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hzn).ne'
        field_simp [hpos_ne, hz_ne']) _
    have hrad_E : ∀ s : unitInterval, paramE (t_p s) = E (radPt z s) := fun s => paramE_mkParam _ _ _
    have hrad_cont : Continuous (radPt z) := by
      dsimp only [radPt]; fun_prop
    have ht_cont : Continuous t_p := by
      refine continuous_pi fun k => ?_
      dsimp only [t_p, mkParam]; by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, Complex.ofReal_zero, zero_sub]
        have hlog_c : Continuous (fun s : unitInterval => Real.log ‖radPt z s‖) :=
          Real.continuousOn_log.comp_continuous (continuous_norm.comp hrad_cont) fun s =>
            norm_ne_zero_iff.mpr (hrad_ne s)
        exact (continuous_const.mul (Complex.continuous_ofReal.comp hlog_c)).neg
      · simp only [hk, ↓reduceDIte]
        have hEc : Continuous (fun s => E (radPt z s)) :=
          hE_d.continuousOn.comp_continuous hrad_cont hrad_ann
        split_ifs
        · exact continuous_fst.comp ((continuous_apply _).comp hEc)
        · exact continuous_snd.comp ((continuous_apply _).comp hEc)
    have h0_eq : radPt z 0 = (r_init : ℂ) * ζOf z := by simp [radPt]
    have h0_lo : r_lo < ‖radPt z 0‖ := by rw [hrad_norm z hlo 0]; simpa using h1
    have h0_hi : ‖radPt z 0‖ < (r_init + 1) / 2 := by rw [hrad_norm z hlo 0]; simp; linarith
    have hres := T_cov.radial_lift hζ ht_cont (hrad_mem_t z hlo hhi)
      (hf'_d.continuousOn.comp_continuous hrad_cont hrad_ann)
      (fun s => by rw [hrad_z s, hrad_E s]; exact hf'_av _ (hrad_ann s).1 (hrad_ann s).2)
      (by rw [hrad_z 0, hrad_E 0]; exact hw_mem _ h0_lo h0_hi)
      (by rw [hrad_z 0, hrad_E 0]; exact hw_proj _ h0_lo h0_hi)
    simpa only [hrad_z, hrad_E, Function.comp_apply] using hres
  let w_out : ℂ → ℂ := fun z =>
    if h : r_init ≤ ‖z‖ ∧ ‖z‖ < R' then Classical.choose (hlift_ex z h.1 h.2) 1 else w_in z
  have hrad_1 : ∀ z : ℂ, z ≠ 0 → radPt z 1 = z := fun z hzn => by
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hzn
    dsimp only [radPt, ζOf]
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
    simp only [sub_self, zero_mul, zero_add, one_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
  have hrad_ann_all : ∀ z : ℂ, r_init ≤ ‖z‖ → ‖z‖ < R' → ∀ s : unitInterval,
      r_lo < ‖radPt z s‖ ∧ ‖radPt z s‖ < R := fun z hlo hhi s => by
    rw [hrad_norm z hlo s]; have := s.2.1; have := s.2.2
    exact ⟨by nlinarith, by nlinarith [hR'_le]⟩
  have hw_out_eq_in : ∀ z, r_lo < ‖z‖ → ‖z‖ < (r_init + 1) / 2 → w_out z = w_in z := fun z hlo hhi => by
    dsimp only [w_out]; split_ifs with h
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hr_lo.trans hlo)
      have hrad_sub : ∀ s : unitInterval, r_lo < ‖radPt z s‖ ∧ ‖radPt z s‖ < (r_init + 1) / 2 := fun s => by
        rw [hrad_norm z h.1 s]; have := s.2.1; have := s.2.2; exact ⟨by nlinarith, by nlinarith⟩
      have huniq := (Classical.choose_spec (hlift_ex z h.1 h.2)).2 (fun s => w_in (radPt z s))
        ⟨hw_d.continuousOn.comp_continuous (by dsimp only [radPt]; fun_prop) hrad_sub,
         rfl, fun s => hw_mem _ (hrad_sub s).1 (hrad_sub s).2,
         fun s => hw_proj _ (hrad_sub s).1 (hrad_sub s).2⟩
      have := congrFun huniq 1
      dsimp only at this; rw [hrad_1 z hzn] at this; exact this.symm
    · rfl
  have hw_out_mem : ∀ z, r_lo < ‖z‖ → ‖z‖ < R' → w_out z ∈ C.G z (E z) := fun z hlo hhi => by
    dsimp only [w_out]; split_ifs with h
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hr_lo.trans hlo)
      have := (Classical.choose_spec (hlift_ex z h.1 h.2)).1.2.2.1 1
      rwa [hrad_1 z hzn] at this
    · have hlt : ‖z‖ < r_init := by by_contra hge; push Not at hge; exact h ⟨hge, hhi⟩
      exact hw_mem z hlo (by linarith)
  have hw_out_proj : ∀ z, r_lo < ‖z‖ → ‖z‖ < R' → C.π z (E z) (w_out z) = f' z := fun z hlo hhi => by
    dsimp only [w_out]; split_ifs with h
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hr_lo.trans hlo)
      have := (Classical.choose_spec (hlift_ex z h.1 h.2)).1.2.2.2 1
      rwa [hrad_1 z hzn] at this
    · have hlt : ‖z‖ < r_init := by by_contra hge; push Not at hge; exact h ⟨hge, hhi⟩
      exact hw_proj z hlo (by linarith)
  have hE_lt_s : ∀ z ∈ A_out, ∀ i, ‖E z i‖ < C.s₀ := fun z hz i =>
    (hE_bd z hz.1 (hz.2.trans_le hR'_le) i).trans_le (by linarith [T_cov.hs₁_le, T_cov.hs₁])
  have hw_out_sym : ∀ z, r_lo < ‖z‖ → ‖z‖ < R' → w_out (conj z) = conj (w_out z) := fun z hlo hhi => by
    dsimp only [w_out]
    by_cases h : r_init ≤ ‖z‖ ∧ ‖z‖ < R'
    · have hc : r_init ≤ ‖conj z‖ ∧ ‖conj z‖ < R' := by simpa [Complex.norm_conj] using h
      rw [dite_eq_left hc, dite_eq_left h]
      have hzn : z ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans_le h.1)
      have hrad_conj : ∀ s : unitInterval, radPt (conj z) s = conj (radPt z s) := fun s => by
        dsimp only [radPt, ζOf]
        simp only [Complex.norm_conj, map_mul, map_inv₀, Complex.conj_ofReal]
      let γ : unitInterval → ℂ := Classical.choose (hlift_ex z h.1 h.2)
      have hspec := (Classical.choose_spec (hlift_ex z h.1 h.2)).1
      have huniq := (Classical.choose_spec (hlift_ex (conj z) hc.1 hc.2)).2
        (fun s => conj (γ s))
        ⟨Complex.continuous_conj.comp hspec.1,
         by change conj (γ 0) = w_in (radPt (conj z) 0)
            rw [hrad_conj 0, show γ 0 = w_in (radPt z 0) from hspec.2.1]
            have h0 := hrad_ann_all z h.1 h.2 0
            exact (hw_sym _ h0.1 (by rw [hrad_norm z h.1 0]; simp; linarith)).symm,
         fun s => by
           have ha := hrad_ann_all z h.1 h.2 s
           have hz_a : radPt z s ∈ A_out := ⟨ha.1, by rw [hrad_norm z h.1 s]; have := s.2.1; have := s.2.2; nlinarith⟩
           rw [hrad_conj s, hE_sym _ ha.1 ha.2,
             C.hG_conj _ _ (hlog_A _ hz_a).1 (hlog_A _ hz_a).2 (hE_lt_s _ hz_a)]
           exact ⟨_, hspec.2.2.1 s, rfl⟩,
         fun s => by
           have ha := hrad_ann_all z h.1 h.2 s
           have hz_a : radPt z s ∈ A_out := ⟨ha.1, by rw [hrad_norm z h.1 s]; have := s.2.1; have := s.2.2; nlinarith⟩
           rw [hrad_conj s, hE_sym _ ha.1 ha.2,
             C.hπ_conj _ _ (hlog_A _ hz_a).1 (hlog_A _ hz_a).2 (hE_lt_s _ hz_a) _ (hspec.2.2.1 s),
             hspec.2.2.2 s, hf'_sym _ ha.1 ha.2]⟩
      exact congrFun huniq 1 |>.symm
    · have hc : ¬(r_init ≤ ‖conj z‖ ∧ ‖conj z‖ < R') := by simpa [Complex.norm_conj] using h
      rw [dite_eq_right hc, dite_eq_right h]
      have hlt : ‖z‖ < r_init := not_le.mp fun hge => h ⟨hge, hhi⟩
      exact hw_sym z hlo (by linarith)
  have hpi_E := CoverFamily.pi_comp_diffOn C hA_open
    (hE_d.mono fun z hz => ⟨hz.1, hz.2.trans_le hR'_le⟩) hE_lt_s hlog_A
  -- Continuity of `w_out` on `A_out` via clopen-interval propagation along `radPt`.
  have hw_out_cont : ∀ z₀ ∈ A_out, ContinuousAt w_out z₀ := by
    intro z₀ hz₀
    by_cases hlt : ‖z₀‖ < (r_init + 1) / 2
    · have hopen_sub : IsOpen {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < (r_init + 1) / 2} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : w_out =ᶠ[𝓝 z₀] w_in :=
        Filter.mem_of_superset (hopen_sub.mem_nhds ⟨hz₀.1, hlt⟩) fun z hz => hw_out_eq_in z hz.1 hz.2
      exact (hw_d.continuousOn.continuousAt (hopen_sub.mem_nhds ⟨hz₀.1, hlt⟩)).congr hev.symm
    · push Not at hlt
      have hge : r_init ≤ ‖z₀‖ := by linarith
      obtain ⟨L₀, hL₀, hL₀_uniq⟩ := hlift_ex z₀ hge hz₀.2
      let liftVal : unitInterval → ℂ → ℂ := fun s z =>
        if h : r_init ≤ ‖z‖ ∧ ‖z‖ < R' then Classical.choose (hlift_ex z h.1 h.2) s else w_in z
      have hlift_eq_z₀ : ∀ s : unitInterval, liftVal s z₀ = L₀ s := fun s => by
        dsimp only [liftVal]; rw [dite_eq_left ⟨hge, hz₀.2⟩]
        exact congrFun (hL₀_uniq _ (Classical.choose_spec (hlift_ex z₀ hge hz₀.2)).1) s
      let S : Set unitInterval := {s | Tendsto (liftVal s) (𝓝 z₀) (𝓝 (L₀ s))}
      have hrad_open : IsOpen {z : ℂ | r_init < ‖z‖ ∧ ‖z‖ < R'} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hz₀_gt : r_init < ‖z₀‖ := by linarith
      have h0_S : (0 : unitInterval) ∈ S := by
        change Tendsto (liftVal 0) (𝓝 z₀) (𝓝 (L₀ 0))
        rw [hL₀.2.1]
        have hrad0_cont : ContinuousAt (fun z : ℂ => radPt z 0) z₀ := by
          have hz0_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans hz₀_gt)
          have hζ_c : ContinuousAt ζOf z₀ := by
            have h1 : ContinuousAt (fun z : ℂ => ((‖z‖⁻¹ : ℝ) : ℂ)) z₀ :=
              Complex.continuous_ofReal.continuousAt.comp
                (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz0_ne))
            exact (h1.mul continuousAt_id).congr (Filter.Eventually.of_forall fun z => by
              simp [ζOf, Complex.ofReal_inv])
          have hrad0 : (fun z : ℂ => radPt z 0) = fun z => (r_init : ℂ) * ζOf z := by
            ext z; simp [radPt]
          rw [hrad0]
          exact continuousAt_const.mul hζ_c
        have hwin_0 : ContinuousAt w_in (radPt z₀ 0) :=
          hw_d.continuousOn.continuousAt (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨by change r_lo < ‖radPt z₀ 0‖; rw [hrad_norm z₀ hge 0]; simpa using h1,
             by change ‖radPt z₀ 0‖ < (r_init + 1) / 2; rw [hrad_norm z₀ hge 0]; simp; linarith⟩)
        refine (ContinuousAt.comp (g := w_in) (f := fun z : ℂ => radPt z 0) hwin_0 hrad0_cont).tendsto.congr' ?_
        filter_upwards [hrad_open.mem_nhds ⟨hz₀_gt, hz₀.2⟩] with z hz
        have hl : liftVal 0 z = Classical.choose (hlift_ex z hz.1.le hz.2) 0 := by
          dsimp only [liftVal]; exact dite_eq_left ⟨hz.1.le, hz.2⟩
        rw [hl]
        exact (Classical.choose_spec (hlift_ex z hz.1.le hz.2)).1.2.1.symm
      have hprop : ∀ t₀ : unitInterval, ∃ α > 0,
          (∃ t₁ : unitInterval, |t₁.1 - t₀.1| < α ∧ t₁ ∈ S) →
          ∀ t : unitInterval, |t.1 - t₀.1| < α → t ∈ S := by
        intro t₀
        have hpt_a := hrad_ann_all z₀ hge hz₀.2 t₀
        have hpt_A : radPt z₀ t₀ ∈ A_out := ⟨hpt_a.1, by
          rw [hrad_norm z₀ hge t₀]; have hs0 := t₀.2.1; have hs1 := t₀.2.2; nlinarith [hz₀.2]⟩
        have hder₀ : deriv (fun w => C.π (radPt z₀ t₀) (E (radPt z₀ t₀)) w) (L₀ t₀) ≠ 0 :=
          C.hπ_deriv _ _ (hlog_A _ hpt_A).1 (hlog_A _ hpt_A).2 (hE_lt_s _ hpt_A) _ (hL₀.2.2.1 t₀)
        obtain ⟨W, δ, hδ, hW_d, _, hW_r, hW_l⟩ :=
          exists_holo_inverse_branch hpi_E.1 ⟨hpt_A, hL₀.2.2.1 t₀⟩ hpi_E.2 hder₀
        have hpt_proj : C.π (radPt z₀ t₀) (E (radPt z₀ t₀)) (L₀ t₀) = f' (radPt z₀ t₀) := hL₀.2.2.2 t₀
        change DifferentiableOn ℂ W (ball (radPt z₀ t₀, C.π (radPt z₀ t₀) (E (radPt z₀ t₀)) (L₀ t₀)) δ) at hW_d
        change ∀ q ∈ ball (radPt z₀ t₀, C.π (radPt z₀ t₀) (E (radPt z₀ t₀)) (L₀ t₀)) δ,
          (q.1 ∈ A_out ∧ W q ∈ C.G q.1 (E q.1)) ∧ C.π q.1 (E q.1) (W q) = q.2 at hW_r
        rw [hpt_proj] at hW_d hW_r
        obtain ⟨ε₀, hε₀, hε₀_l⟩ := Metric.eventually_nhds_iff.mp hW_l
        have hrad_j_cont : ContinuousAt (fun q : unitInterval × ℂ => radPt q.2 q.1) (t₀, z₀) := by
          have hz0_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans hz₀_gt)
          have hζ_c : ContinuousAt (fun q : unitInterval × ℂ => ζOf q.2) (t₀, z₀) := by
            have h1 : ContinuousAt (fun q : unitInterval × ℂ => ((‖q.2‖⁻¹ : ℝ) : ℂ)) (t₀, z₀) :=
              Complex.continuous_ofReal.continuousAt.comp
                (ContinuousAt.inv₀ (f := fun q : unitInterval × ℂ => ‖q.2‖)
                  (continuous_norm.comp continuous_snd).continuousAt
                  (norm_ne_zero_iff.mpr hz0_ne))
            exact (h1.mul continuousAt_snd).congr (Filter.Eventually.of_forall fun q => by
              simp [ζOf, Complex.ofReal_inv])
          exact (Complex.continuous_ofReal.continuousAt.comp
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
              ((continuous_subtype_val.comp continuous_fst).mul (continuous_norm.comp continuous_snd))).continuousAt)).mul hζ_c
        have hfq_cont : ContinuousAt (fun q : unitInterval × ℂ => (radPt q.2 q.1, f' (radPt q.2 q.1))) (t₀, z₀) :=
          hrad_j_cont.prodMk (ContinuousAt.comp (g := f') (f := fun q : unitInterval × ℂ => radPt q.2 q.1)
            (hf'_d.continuousOn.continuousAt
              (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds hpt_a))
            hrad_j_cont)
        obtain ⟨γ₁, hγ₁, hγ₁'⟩ := Metric.continuousAt_iff.mp hfq_cont δ hδ
        obtain ⟨γ₂, hγ₂, hγ₂'⟩ := Metric.continuousAt_iff.mp hL₀.1.continuousAt (ε₀ / 2) (half_pos hε₀)
        obtain ⟨γ₃, hγ₃, hγ₃'⟩ := Metric.isOpen_iff.mp hrad_open z₀ ⟨hz₀_gt, hz₀.2⟩
        obtain ⟨γ₄, hγ₄, hγ₄'⟩ := Metric.continuousAt_iff.mp hrad_j_cont ε₀ hε₀
        let α := min (min γ₁ γ₂) γ₄
        let ρ' := min (min γ₁ γ₃) γ₄
        have hα : 0 < α := lt_min (lt_min hγ₁ hγ₂) hγ₄
        have hρ' : 0 < ρ' := lt_min (lt_min hγ₁ hγ₃) hγ₄
        refine ⟨α, hα, fun ⟨t₁, ht₁_α, ht₁_S⟩ t ht_α => ?_⟩
        let α' := max |t₁.1 - t₀.1| |t.1 - t₀.1|
        have hα'_lt : α' < α := max_lt ht₁_α ht_α
        let J : Set ℝ := Set.Icc (max 0 (t₀.1 - α')) (min 1 (t₀.1 + α'))
        let toU : J → unitInterval := fun x =>
          ⟨x.1, (le_max_left _ _).trans x.2.1, x.2.2.trans (min_le_left _ _)⟩
        have hJ_le : ∀ x : J, |(toU x).1 - t₀.1| ≤ α' := fun x => by
          rw [abs_le]; constructor <;> linarith [(le_max_right 0 (t₀.1 - α')).trans x.2.1, x.2.2.trans (min_le_right 1 (t₀.1 + α'))]
        have ht₁_J : t₁.1 ∈ J :=
          ⟨max_le t₁.2.1 (by linarith [(abs_le.mp (le_max_left |t₁.1 - t₀.1| |t.1 - t₀.1|)).1]),
           le_min t₁.2.2 (by linarith [(abs_le.mp (le_max_left |t₁.1 - t₀.1| |t.1 - t₀.1|)).2])⟩
        have ht_J : t.1 ∈ J :=
          ⟨max_le t.2.1 (by linarith [(abs_le.mp (le_max_right |t₁.1 - t₀.1| |t.1 - t₀.1|)).1]),
           le_min t.2.2 (by linarith [(abs_le.mp (le_max_right |t₁.1 - t₀.1| |t.1 - t₀.1|)).2])⟩
        have hW_mem_J : ∀ {z : ℂ}, z ∈ ball z₀ ρ' → ∀ x : J,
            (radPt z (toU x), f' (radPt z (toU x))) ∈ ball (radPt z₀ t₀, f' (radPt z₀ t₀)) δ := fun {z} hz x => by
          exact hγ₁' (x := (toU x, z)) (by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by
                have := (hJ_le x).trans_lt (hα'_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
                simpa [Subtype.dist_eq, Real.dist_eq] using this,
              (mem_ball.mp hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
        have hev_eq : ∀ᶠ z in 𝓝 z₀, liftVal t z = W (radPt z t, f' (radPt z t)) := by
          have hdist_t₁ : dist (L₀ t₁) (L₀ t₀) < ε₀ / 2 :=
            hγ₂' (by simpa [Subtype.dist_eq, Real.dist_eq] using
              ht₁_α.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          have hopen_t₁ : ∀ᶠ z in 𝓝 z₀, dist (liftVal t₁ z) (L₀ t₀) < ε₀ := by
            filter_upwards [ht₁_S.eventually (Metric.ball_mem_nhds (L₀ t₁) (half_pos hε₀))] with z hz
            calc dist (liftVal t₁ z) (L₀ t₀) ≤ dist (liftVal t₁ z) (L₀ t₁) + dist (L₀ t₁) (L₀ t₀) := dist_triangle _ _ _
              _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (mem_ball.mp hz) hdist_t₁
              _ = ε₀ := add_halves ε₀
          filter_upwards [Metric.ball_mem_nhds z₀ hρ', hopen_t₁] with z hz_r hcl
          have hzA : r_init < ‖z‖ ∧ ‖z‖ < R' := hγ₃' ((mem_ball.mp hz_r).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          have hJ_conn : IsPreconnected J := isPreconnected_Icc
          have hcl_S : ∀ x : J, (radPt z (toU x), f' (radPt z (toU x))) ∈ ball (radPt z₀ t₀, f' (radPt z₀ t₀)) δ :=
            fun x => hW_mem_J hz_r x
          obtain ⟨L_z, hL_z_spec, hL_z_uniq⟩ := hlift_ex z hzA.1.le hzA.2
          have hlift_eq_Lz : ∀ s : unitInterval, liftVal s z = L_z s := fun s => by
            dsimp only [liftVal]; rw [dite_eq_left ⟨hzA.1.le, hzA.2⟩]
            have := hL_z_uniq (Classical.choose (hlift_ex z hzA.1.le hzA.2))
              (Classical.choose_spec (hlift_ex z hzA.1.le hzA.2)).1
            exact congrFun this s
          let g₁ : J → ℂ := fun x => L_z (toU x)
          let g₂ : J → ℂ := fun x => W (radPt z (toU x), f' (radPt z (toU x)))
          have hg1_c : Continuous g₁ :=
            hL_z_spec.1.comp (continuous_induced_rng.mpr continuous_subtype_val)
          have hg2_c : Continuous g₂ := by
            have htoU_c : Continuous toU := continuous_induced_rng.mpr continuous_subtype_val
            have hrad_c : Continuous (fun x : J => radPt z (toU x)) := by dsimp only [radPt]; fun_prop
            refine hW_d.continuousOn.comp_continuous (hrad_c.prodMk
              (hf'_d.continuousOn.comp_continuous hrad_c fun x =>
                hrad_ann_all z hzA.1.le hzA.2 (toU x))) hcl_S
          have hg_eq_t₁ : g₁ ⟨t₁.1, ht₁_J⟩ = g₂ ⟨t₁.1, ht₁_J⟩ := by
            have h1' : dist (radPt z t₁) (radPt z₀ t₀) < ε₀ :=
              hγ₄' (x := (t₁, z)) (by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁_α.trans_le (min_le_right _ _),
                  (mem_ball.mp hz_r).trans_le (min_le_right _ _)⟩)
            have hcl' : dist (g₁ ⟨t₁.1, ht₁_J⟩) (L₀ t₀) < ε₀ := by
              dsimp only [g₁]; rw [show toU ⟨t₁.1, ht₁_J⟩ = t₁ from Subtype.ext rfl, ← hlift_eq_Lz t₁]
              exact hcl
            have hp_d : dist (radPt z t₁, g₁ ⟨t₁.1, ht₁_J⟩) (radPt z₀ t₀, L₀ t₀) < ε₀ := by
              rw [Prod.dist_eq, max_lt_iff]; exact ⟨h1', hcl'⟩
            have hinv := hε₀_l hp_d
            dsimp only at hinv
            have hpr : C.π (radPt z t₁) (E (radPt z t₁)) (g₁ ⟨t₁.1, ht₁_J⟩) = f' (radPt z t₁) := by
              dsimp only [g₁]; rw [show toU ⟨t₁.1, ht₁_J⟩ = t₁ from Subtype.ext rfl]
              exact hL_z_spec.2.2.2 t₁
            rw [hpr] at hinv
            dsimp only [g₂]; rw [show toU ⟨t₁.1, ht₁_J⟩ = t₁ from Subtype.ext rfl, ← hinv]
          have hE_closed : IsClosed {x : J | g₁ x = g₂ x} := isClosed_eq hg1_c hg2_c
          have hE_open : IsOpen {x : J | g₁ x = g₂ x} := isOpen_iff_mem_nhds.mpr fun x hx => by
            have hpt_x : radPt z (toU x) ∈ A_out :=
              ⟨(hrad_ann_all z hzA.1.le hzA.2 (toU x)).1,
               by rw [hrad_norm z hzA.1.le (toU x)]; have := (toU x).2.1; have := (toU x).2.2; nlinarith⟩
            have hg1_mem : g₁ x ∈ C.G (radPt z (toU x)) (E (radPt z (toU x))) :=
              hL_z_spec.2.2.1 (toU x)
            have hder_x : deriv (fun w => C.π (radPt z (toU x)) (E (radPt z (toU x))) w) (g₁ x) ≠ 0 :=
              C.hπ_deriv _ _ (hlog_A _ hpt_x).1 (hlog_A _ hpt_x).2 (hE_lt_s _ hpt_x) _ hg1_mem
            obtain ⟨Wx, _, _, _, _, _, hWx_l⟩ := exists_holo_inverse_branch hpi_E.1 ⟨hpt_x, hg1_mem⟩ hpi_E.2 hder_x
            have hrad_c : Continuous (fun y : J => radPt z (toU y)) := by dsimp only [radPt]; fun_prop
            have h1_ev : ∀ᶠ y in 𝓝 x, Wx (radPt z (toU y), C.π (radPt z (toU y)) (E (radPt z (toU y))) (g₁ y)) = g₁ y :=
              (hrad_c.prodMk hg1_c).continuousAt.eventually hWx_l
            have h2_ev : ∀ᶠ y in 𝓝 x, Wx (radPt z (toU y), C.π (radPt z (toU y)) (E (radPt z (toU y))) (g₂ y)) = g₂ y := by
              have h2_at : ContinuousAt (fun y : J => (radPt z (toU y), g₂ y)) x := (hrad_c.prodMk hg2_c).continuousAt
              have hxeq : (radPt z (toU x), g₂ x) = (radPt z (toU x), g₁ x) := Prod.ext rfl hx.symm
              exact h2_at.eventually (hxeq.symm ▸ hWx_l)
            filter_upwards [h1_ev, h2_ev] with y hy1 hy2
            have hp1 : C.π (radPt z (toU y)) (E (radPt z (toU y))) (g₁ y) = f' (radPt z (toU y)) :=
              hL_z_spec.2.2.2 (toU y)
            have hp2 : C.π (radPt z (toU y)) (E (radPt z (toU y))) (g₂ y) = f' (radPt z (toU y)) :=
              (hW_r _ (hcl_S y)).2
            rw [hp1] at hy1; rw [hp2] at hy2; exact hy1.symm.trans hy2
          have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ_conn
          have hclopen : IsClopen {x : J | g₁ x = g₂ x} := ⟨hE_closed, hE_open⟩
          have huniv : {x : J | g₁ x = g₂ x} = univ := hclopen.eq_univ ⟨⟨t₁.1, ht₁_J⟩, hg_eq_t₁⟩
          have hmem_t : (⟨t.1, ht_J⟩ : J) ∈ {x : J | g₁ x = g₂ x} := huniv ▸ mem_univ _
          change g₁ ⟨t.1, ht_J⟩ = g₂ ⟨t.1, ht_J⟩ at hmem_t
          rw [hlift_eq_Lz t]
          simpa only [g₁, g₂, show toU ⟨t.1, ht_J⟩ = t from Subtype.ext rfl] using hmem_t
        -- Evaluate `hev_eq` at `z₀` to identify `L₀ t = W (radPt z₀ t, f' (radPt z₀ t))`!
        have hL₀_t : L₀ t = W (radPt z₀ t, f' (radPt z₀ t)) := by
          have := hev_eq.self_of_nhds
          rwa [hlift_eq_z₀ t] at this
        change Tendsto (liftVal t) (𝓝 z₀) (𝓝 (L₀ t))
        rw [hL₀_t]
        have hrad_t_c : ContinuousAt (fun z : ℂ => radPt z t) z₀ := by
          have hz0_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr_init_pos.trans hz₀_gt)
          have hζ_c : ContinuousAt ζOf z₀ := by
            have h1 : ContinuousAt (fun z : ℂ => ((‖z‖⁻¹ : ℝ) : ℂ)) z₀ :=
              Complex.continuous_ofReal.continuousAt.comp
                (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz0_ne))
            exact (h1.mul continuousAt_id).congr (Filter.Eventually.of_forall fun z => by
              simp [ζOf, Complex.ofReal_inv])
          exact (Complex.continuous_ofReal.continuousAt.comp
            (continuous_const.add (continuous_const.mul continuous_norm)).continuousAt).mul hζ_c
        have hf_t_c : ContinuousAt (fun z : ℂ => (radPt z t, f' (radPt z t))) z₀ :=
          hrad_t_c.prodMk (ContinuousAt.comp (g := f') (f := fun z : ℂ => radPt z t)
            (hf'_d.continuousOn.continuousAt
              (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
                (hrad_ann_all z₀ hge hz₀.2 t)))
            hrad_t_c)
        have hW_at : ContinuousAt W (radPt z₀ t, f' (radPt z₀ t)) :=
          hW_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (hW_mem_J (mem_ball_self hρ') ⟨t.1, ht_J⟩))
        exact (ContinuousAt.comp (g := W) (f := fun z : ℂ => (radPt z t, f' (radPt z t))) hW_at hf_t_c).tendsto.congr'
          (hev_eq.mono fun z hz => hz.symm)
      have hclopen : IsClopen S := by
        refine ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun t₀ ht₀ => ?_),
                Metric.isOpen_iff.mpr fun t₀ ht₀ => ?_⟩
        · obtain ⟨α, hα, hp'⟩ := hprop t₀
          refine ⟨α, hα, fun t ht htS => ht₀ (hp' ⟨t, by simpa [Subtype.dist_eq, Real.dist_eq] using ht, htS⟩ t₀ (by simp [hα]))⟩
        · obtain ⟨α, hα, hp'⟩ := hprop t₀
          exact ⟨α, hα, fun t ht => hp' ⟨t₀, by simp [hα], ht₀⟩ t (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)⟩
      have h1_S : (1 : unitInterval) ∈ S := (hclopen.eq_univ ⟨0, h0_S⟩) ▸ mem_univ 1
      change Tendsto w_out (𝓝 z₀) (𝓝 (w_out z₀))
      have heq_w : w_out =ᶠ[𝓝 z₀] liftVal 1 := by
        filter_upwards [hrad_open.mem_nhds ⟨hz₀_gt, hz₀.2⟩] with z hz
        dsimp only [w_out, liftVal]
      have hw0_eq : w_out z₀ = L₀ 1 := by
        dsimp only [w_out]; rw [dite_eq_left ⟨hge, hz₀.2⟩]
        exact congrFun (hL₀_uniq _ (Classical.choose_spec (hlift_ex z₀ hge hz₀.2)).1) 1
      rw [hw0_eq]; exact h1_S.congr' (heq_w.mono fun z hz => hz.symm)
  have hw_out_diff : DifferentiableOn ℂ w_out A_out := fun z₀ hz₀ => by
    have hder₀ : deriv (fun w => C.π z₀ (E z₀) w) (w_out z₀) ≠ 0 :=
      C.hπ_deriv z₀ (E z₀) (hlog_A z₀ hz₀).1 (hlog_A z₀ hz₀).2 (hE_lt_s z₀ hz₀) _ (hw_out_mem z₀ hz₀.1 hz₀.2)
    obtain ⟨W, δ, hδ, hW_d, _, _, hW_l⟩ :=
      exists_holo_inverse_branch hpi_E.1 ⟨hz₀, hw_out_mem z₀ hz₀.1 hz₀.2⟩ hpi_E.2 hder₀
    have hproj_out : C.π z₀ (E z₀) (w_out z₀) = f' z₀ := hw_out_proj z₀ hz₀.1 hz₀.2
    change DifferentiableOn ℂ W (ball (z₀, C.π z₀ (E z₀) (w_out z₀)) δ) at hW_d
    rw [hproj_out] at hW_d
    have hf'_at : DifferentiableAt ℂ f' z₀ :=
      hf'_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz₀.1, hz₀.2.trans_le hR'_le⟩)
    have hev : w_out =ᶠ[𝓝 z₀] fun z => W (z, f' z) := by
      filter_upwards [(continuousAt_id.prodMk (hw_out_cont z₀ hz₀)).eventually hW_l, hA_open.mem_nhds hz₀] with z hz hzA
      change W (z, C.π z (E z) (w_out z)) = w_out z at hz
      rw [hw_out_proj z hzA.1 hzA.2] at hz; exact hz.symm
    exact (((hW_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).comp z₀
      (differentiableAt_id.prodMk hf'_at)).congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨R', hR'_gt, hR'_le, w_out, hw_out_diff, hw_out_eq_in, hw_out_mem, hw_out_proj, hw_out_sym⟩

/-! ### 5. Proposition 5.3 (`eq:perturb`): Quantitative control under perturbation -/

/-- For a function holomorphic on `ball 0 1` vanishing at `0`, all Laurent coefficients
of index `k ≤ 0` on any circle `C(0, r)` (`0 < r < 1`) vanish. -/
private theorem projLe0_laurentSeq_of_ball_zero {r : ℝ} {h : ℂ → ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hh0 : h 0 = 0) :
    projSet {k : ℤ | k ≤ 0} (laurentSeq r h hr ⟨r / 2, 1, half_pos hr, half_lt_self hr, hr1,
      hh.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩) = 0 := by
  ext k; simp only [projSet_apply, lp.coeFn_zero, Pi.zero_apply, Set.mem_setOf_eq]
  split_ifs with hk
  · change laurentCoeff r h k = 0; unfold laurentCoeff
    by_cases hk0 : k = 0
    · subst hk0
      have havg : (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, r), w ^ (-(0 : ℤ) - 1) * h w = h 0 := by
        have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (s := ∅) countable_empty (mem_ball_self hr)
          (hh.continuousOn.mono (closedBall_subset_ball hr1))
          (fun w hw => hh.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 (ball_subset_closedBall hw.1))))
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq : (∮ w in C(0, r), w ^ (-(0 : ℤ) - 1) * h w) = ∮ w in C(0, r), (w - 0)⁻¹ • h w :=
          circleIntegral.integral_congr hr.le fun w _ => by simp [zpow_neg_one, smul_eq_mul]
        rw [heq, hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
      rw [havg, hh0, zero_mul]
    · have hnn : 0 ≤ -k - 1 := by omega
      have heq : (∮ w in C(0, r), w ^ (-k - 1) * h w) = ∮ w in C(0, r), w ^ (-k - 1).toNat * h w :=
        circleIntegral.integral_congr hr.le fun w _ => by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [heq]
      have hd : DifferentiableOn ℂ (fun w => w ^ (-k - 1).toNat * h w) (ball 0 1) :=
        (differentiableOn_id.pow _).mul hh
      rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
        (hd.continuousOn.mono (closedBall_subset_ball hr1))
        (fun w hw => hd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 (ball_subset_closedBall hw.1))))]
      simp
  · rfl

private lemma evalA_laurentSeq_on_circle {r₁ r r₂ : ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) (hz : ‖z‖ = r) :
    evalA r (laurentSeq r g (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hg⟩) z = g z := by
  let s₁ := (r₁ + r) / 2; let s₂ := (r + r₂) / 2
  have hs₁_gt : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < r := by dsimp only [s₁]; linarith
  have hs₂_gt : r < s₂ := by dsimp only [s₂]; linarith
  have hs₂_lt : s₂ < r₂ := by dsimp only [s₂]; linarith
  have hKc : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun w hw => mem_closedBall_zero_iff.mpr hw.2
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
    (hg.continuousOn.mono fun w hw => ⟨hs₁_gt.trans_le hw.1, hw.2.trans_lt hs₂_lt⟩)
  exact evalA_laurentSeq hr₁ hs₁_gt hs₁_lt hs₂_gt hs₂_lt (le_max_right B 0) hg
    (fun w w1 w2 => (hB w ⟨w1, w2⟩).trans (le_max_left _ _))
    (by rw [hz]; exact hs₁_lt) (by rw [hz]; exact hs₂_gt)

private theorem perturb_wiener_eq53
    {r_a r r₁ R_a R_j R_m : ℝ} {w_ext J w_j T_j T_le_fn T_pos_fn : ℂ → ℂ}
    {ε C_le C_H d_r B_WJ B_WJ' C_53 : ℝ}
    (h1 : r_a < r) (hr₁_lo : r < r₁) (hr₁_hi : r₁ < 1)
    (hR_m_gt : 1 < R_m) (hR_m_lt : R_m < min R_a R_j)
    (hε : 0 < ε) (hC_le_nn : 0 ≤ C_le) (hC_H : 0 < C_H) (hd_r_eq : d_r = (r₁ - r) / 2)
    (hB_WJ : 0 ≤ B_WJ) (hB_WJ' : 0 ≤ B_WJ')
    (hwe_d : DifferentiableOn ℂ w_ext {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_a})
    (hwe_ne : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < R_a → w_ext z ≠ 0)
    (hJ_d : DifferentiableOn ℂ J {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_a})
    (hJ_ne : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < R_a → J z ≠ 0)
    (hw_j_d : DifferentiableOn ℂ w_j {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_j})
    (hTj_def : ∀ w, T_j w = J w * (1 - w_j w / w_ext w))
    (hTle_bd_all : ∀ w : ℂ, r ≤ ‖w‖ → ‖T_le_fn w‖ ≤ C_le * ε)
    (hTle_cont : ContinuousOn T_le_fn {z : ℂ | r ≤ ‖z‖})
    (hTle_diff : DifferentiableOn ℂ T_le_fn {z : ℂ | r < ‖z‖})
    (hTpos_diff : DifferentiableOn ℂ T_pos_fn (ball 0 R_m))
    (hTpos_0 : T_pos_fn 0 = 0)
    (hTpos_out : ∀ w : ℂ, r < ‖w‖ → T_pos_fn w = T_j w - T_le_fn w)
    (hTpos_re_lb : ∀ ζ : ℂ, ‖ζ‖ = 1 → -(C_H * ε / 2) ≤ (T_pos_fn ζ).re)
    (hB_WJ_bd : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖w_ext z / J z‖ ≤ B_WJ)
    (hB_WJ'_bd : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖deriv (fun w => w_ext w / J w) z‖ ≤ B_WJ')
    (hC53_le : B_WJ * (C_le + C_H) + (B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H)) ≤ C_53) :
    ∃ H_j : ℂ → ℂ,
      DifferentiableOn ℂ H_j (ball 0 1) ∧
      H_j 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < (H_j z).re) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 →
        ‖w_j z - w_ext z‖ + (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖ ≤
          C_53 * ε * (1 + ‖H_j z‖)) := by
  have hd_r : 0 < d_r := by rw [hd_r_eq]; exact half_pos (sub_pos.mpr hr₁_lo)
  have hR_a : 1 < R_a := (hR_m_gt.trans hR_m_lt).trans_le (min_le_left _ _)
  have hWJ_d : DifferentiableOn ℂ (fun z => w_ext z / J z) {z | r_a < ‖z‖ ∧ ‖z‖ < R_a} :=
    hwe_d.div hJ_d (fun z hz => hJ_ne z hz.1 hz.2)
  let H_j : ℂ → ℂ := fun z => 1 + T_pos_fn z / ((C_H * ε : ℝ) : ℂ)
  have hHj_d : DifferentiableOn ℂ H_j (ball 0 R_m) :=
    (differentiableOn_const 1).add (hTpos_diff.div_const _)
  have hHj_0 : H_j 0 = 1 := by simp [H_j, hTpos_0]
  have hHj_re_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → (1 / 2 : ℝ) ≤ (H_j ζ).re := fun ζ hζ => by
    dsimp only [H_j]; rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    have hpos_d : 0 < C_H * ε := mul_pos hC_H hε
    have := div_le_div_of_nonneg_right (hTpos_re_lb ζ hζ) hpos_d.le
    have hsimp : -(C_H * ε / 2) / (C_H * ε) = -(1 / 2 : ℝ) := by field_simp [hpos_d.ne']
    linarith
  have hHj_re_ball : ∀ z ∈ ball (0 : ℂ) 1, 0 < (H_j z).re := fun z hz => by
    have hexp_d : DifferentiableOn ℂ (fun w => Complex.exp (-H_j w)) (ball 0 R_m) :=
      hHj_d.neg.cexp
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      (f := fun w => Complex.exp (-H_j w)) (C := Real.exp (-(1 / 2 : ℝ))) isBounded_ball
      ⟨hexp_d.mono (ball_subset_ball hR_m_gt.le),
       hexp_d.continuousOn.mono (by rw [closure_ball 0 one_ne_zero]; exact closedBall_subset_ball hR_m_gt)⟩
      (by
        intro ζ hζ
        have hζn : ‖ζ‖ = 1 := by simpa [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] using hζ
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_exp.mpr (by linarith [hHj_re_T ζ hζn]))
      (by rw [closure_ball 0 one_ne_zero]; exact ball_subset_closedBall hz)
    rw [Complex.norm_exp, Complex.neg_re] at hmax
    have hle_neg : -(H_j z).re ≤ -(1 / 2 : ℝ) := Real.exp_le_exp.mp hmax
    linarith
  refine ⟨H_j, hHj_d.mono (ball_subset_ball hR_m_gt.le), hHj_0, hHj_re_ball, fun z hzr1 hzr2 => ?_⟩
  have hz_ann : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < min R_a R_j} :=
    ⟨(h1.trans hr₁_lo).trans hzr1, hzr2.trans (hR_m_gt.trans hR_m_lt)⟩
  have hz_wj : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < R_a} :=
    ⟨(h1.trans hr₁_lo).trans hzr1, hzr2.trans hR_a⟩
  have hTle_bd : ‖T_le_fn z‖ ≤ C_le * ε := hTle_bd_all z (hr₁_lo.trans hzr1).le
  have hTle_d_bd : ‖deriv T_le_fn z‖ ≤ (C_le / d_r) * ε := by
    have hsub : closedBall z d_r ⊆ {w : ℂ | r < ‖w‖} := fun w hw => by
      have hd : ‖w - z‖ ≤ d_r := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
        have := norm_add_le (z - w) w; rwa [sub_add_cancel, norm_sub_rev] at this
      have hlt : r + d_r < ‖z‖ := by linarith [hd_r_eq, hzr1, hd_r]
      exact lt_of_lt_of_le (by linarith [hlt, hd] : r < ‖z‖ - ‖w - z‖) (by linarith [htri])
    have hcb := cauchy_deriv_bound hd_r (by positivity : 0 ≤ C_le * ε)
      (hTle_cont.mono fun w hw => show r ≤ ‖w‖ from (hsub hw).le)
      (hTle_diff.mono (ball_subset_closedBall.trans hsub))
      (fun w hw => hTle_bd_all w (hsub (sphere_subset_closedBall hw)).le)
    exact hcb.trans_eq (by ring)
  have hTpos_eq : ∀ w ∈ ball (0 : ℂ) R_m, T_pos_fn w = ((C_H * ε : ℝ) : ℂ) * (H_j w - 1) := fun w _ => by
    have hne : ((C_H * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hC_H hε).ne'
    dsimp only [H_j]; rw [add_sub_cancel_left]; field_simp [hne]
  have hTpos_bd : ‖T_pos_fn z‖ ≤ C_H * ε * (1 + ‖H_j z‖) := by
    rw [hTpos_eq z (mem_ball_zero_iff.mpr (hzr2.trans hR_m_gt)), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos hC_H hε).le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_one, add_comm])) (mul_pos hC_H hε).le
  have hTpos_d_bd : (1 - ‖z‖) * ‖deriv T_pos_fn z‖ ≤ 2 * C_H * ε * ‖H_j z‖ := by
    have hder_eq : deriv T_pos_fn z = ((C_H * ε : ℝ) : ℂ) * deriv H_j z := by
      have hd := (((hHj_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hzr2.trans hR_m_gt)))).hasDerivAt).sub_const 1).const_mul ((C_H * ε : ℝ) : ℂ)
      exact (hd.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hzr2.trans hR_m_gt))) fun w hw => hTpos_eq w hw)).deriv
    have hsp := half_plane_schwarz_pick (hHj_d.mono (ball_subset_ball hR_m_gt.le)) hHj_re_ball (mem_ball_zero_iff.mpr hzr2)
    rw [hder_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hC_H hε).le]
    have h1m_pos : 0 < 1 - ‖z‖ := by linarith
    have h1p_ge : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hre_le : (H_j z).re ≤ ‖H_j z‖ := Complex.re_le_norm _
    have hmul : (1 - ‖z‖) * ‖deriv H_j z‖ ≤ 2 * ‖H_j z‖ := by
      calc (1 - ‖z‖) * ‖deriv H_j z‖ ≤ (1 - ‖z‖) * (2 * (H_j z).re / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsp h1m_pos.le
        _ = 2 * (H_j z).re / (1 + ‖z‖) := by
            have : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
            rw [this]; field_simp [h1m_pos.ne', (by linarith : (0 : ℝ) < 1 + ‖z‖).ne']
        _ ≤ 2 * (H_j z).re := div_le_self (by linarith [hHj_re_ball z (mem_ball_zero_iff.mpr hzr2)]) h1p_ge
        _ ≤ 2 * ‖H_j z‖ := by linarith
    calc (1 - ‖z‖) * (C_H * ε * ‖deriv H_j z‖)
        = (C_H * ε) * ((1 - ‖z‖) * ‖deriv H_j z‖) := by ring
      _ ≤ (C_H * ε) * (2 * ‖H_j z‖) := mul_le_mul_of_nonneg_left hmul (mul_pos hC_H hε).le
      _ = 2 * C_H * ε * ‖H_j z‖ := by ring
  have hw_diff_eq : ∀ w ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R_m},
      w_j w - w_ext w = -(w_ext w / J w) * (T_le_fn w + T_pos_fn w) := fun w hw => by
    rw [hTpos_out w hw.1, add_sub_cancel, hTj_def w]
    have hJ0 := hJ_ne w (h1.trans hw.1) ((hw.2.trans hR_m_lt).trans_le (min_le_left _ _))
    have hwe0 := hwe_ne w (h1.trans hw.1) ((hw.2.trans hR_m_lt).trans_le (min_le_left _ _))
    field_simp [hJ0, hwe0]; ring
  have hopen_m : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R_m} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz_m : z ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R_m} := ⟨hr₁_lo.trans hzr1, hzr2.trans hR_m_gt⟩
  have hWJ_bd : ‖w_ext z / J z‖ ≤ B_WJ := hB_WJ_bd z hzr1.le hzr2.le
  have hWJ'_bd : ‖deriv (fun w => w_ext w / J w) z‖ ≤ B_WJ' := hB_WJ'_bd z hzr1.le hzr2.le
  have hsum_T : ‖T_le_fn z + T_pos_fn z‖ ≤ (C_le + C_H) * ε * (1 + ‖H_j z‖) := by
    calc ‖T_le_fn z + T_pos_fn z‖ ≤ ‖T_le_fn z‖ + ‖T_pos_fn z‖ := norm_add_le _ _
      _ ≤ C_le * ε + C_H * ε * (1 + ‖H_j z‖) := add_le_add hTle_bd hTpos_bd
      _ ≤ C_le * ε * (1 + ‖H_j z‖) + C_H * ε * (1 + ‖H_j z‖) :=
          add_le_add (le_mul_of_one_le_right (mul_nonneg hC_le_nn hε.le)
            (le_add_of_nonneg_right (norm_nonneg (H_j z)))) le_rfl
      _ = (C_le + C_H) * ε * (1 + ‖H_j z‖) := by ring
  have hdiff_bd : ‖w_j z - w_ext z‖ ≤ B_WJ * (C_le + C_H) * ε * (1 + ‖H_j z‖) := by
    rw [hw_diff_eq z hz_m, norm_mul, norm_neg]
    calc ‖w_ext z / J z‖ * ‖T_le_fn z + T_pos_fn z‖
        ≤ B_WJ * ((C_le + C_H) * ε * (1 + ‖H_j z‖)) := mul_le_mul hWJ_bd hsum_T (norm_nonneg _) hB_WJ
      _ = B_WJ * (C_le + C_H) * ε * (1 + ‖H_j z‖) := by ring
  have hd_eq : deriv w_j z - deriv w_ext z =
      -(deriv (fun w => w_ext w / J w) z * (T_le_fn z + T_pos_fn z) +
        (w_ext z / J z) * (deriv T_le_fn z + deriv T_pos_fn z)) := by
    have hd1 := ((hWJ_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds hz_wj)).hasDerivAt).neg
    have hd2 := ((hTle_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_m.1)).hasDerivAt).add
      ((hTpos_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_m.2))).hasDerivAt)
    have hprod := hd1.mul hd2
    have hsub_d := ((hw_j_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz_ann.1, hz_ann.2.trans_le (min_le_right _ _)⟩)).hasDerivAt).sub
      ((hwe_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds hz_wj)).hasDerivAt)
    have heq := (hprod.congr_of_eventuallyEq (Filter.mem_of_superset (hopen_m.mem_nhds hz_m) fun w hw => hw_diff_eq w hw)).unique hsub_d
    dsimp only [Pi.neg_apply, Pi.add_apply] at heq
    linear_combination -heq
  have hder_bd : (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖ ≤
      (B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H)) * ε * (1 + ‖H_j z‖) := by
    rw [hd_eq, norm_neg]
    have h1m_le : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    have h1m_nn : 0 ≤ 1 - ‖z‖ := by linarith
    have ht1 : (1 - ‖z‖) * (‖deriv (fun w => w_ext w / J w) z‖ * ‖T_le_fn z + T_pos_fn z‖) ≤
        B_WJ' * (C_le + C_H) * ε * (1 + ‖H_j z‖) := by
      have ha : ‖deriv (fun w => w_ext w / J w) z‖ * ‖T_le_fn z + T_pos_fn z‖ ≤
          B_WJ' * ((C_le + C_H) * ε * (1 + ‖H_j z‖)) := mul_le_mul hWJ'_bd hsum_T (norm_nonneg _) hB_WJ'
      calc _ ≤ 1 * (B_WJ' * ((C_le + C_H) * ε * (1 + ‖H_j z‖))) :=
            mul_le_mul h1m_le ha (by positivity) zero_le_one
        _ = B_WJ' * (C_le + C_H) * ε * (1 + ‖H_j z‖) := by ring
    have ht2 : (1 - ‖z‖) * (‖w_ext z / J z‖ * ‖deriv T_le_fn z + deriv T_pos_fn z‖) ≤
        B_WJ * (C_le / d_r + 2 * C_H) * ε * (1 + ‖H_j z‖) := by
      have hdsum : (1 - ‖z‖) * ‖deriv T_le_fn z + deriv T_pos_fn z‖ ≤
          (C_le / d_r + 2 * C_H) * ε * (1 + ‖H_j z‖) := by
        have htri := norm_add_le (deriv T_le_fn z) (deriv T_pos_fn z)
        have ha : (1 - ‖z‖) * ‖deriv T_le_fn z‖ ≤ (C_le / d_r) * ε := by
          calc _ ≤ 1 * ((C_le / d_r) * ε) := mul_le_mul h1m_le hTle_d_bd (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have h1_le_H : 1 ≤ 1 + ‖H_j z‖ := by linarith [norm_nonneg (H_j z)]
        have hH_le_H : ‖H_j z‖ ≤ 1 + ‖H_j z‖ := by linarith
        have ha' : (1 - ‖z‖) * ‖deriv T_le_fn z‖ ≤ (C_le / d_r) * ε * (1 + ‖H_j z‖) :=
          ha.trans (le_mul_of_one_le_right (by positivity) h1_le_H)
        have hb' : (1 - ‖z‖) * ‖deriv T_pos_fn z‖ ≤ 2 * C_H * ε * (1 + ‖H_j z‖) :=
          hTpos_d_bd.trans (mul_le_mul_of_nonneg_left hH_le_H (by positivity))
        calc (1 - ‖z‖) * ‖deriv T_le_fn z + deriv T_pos_fn z‖
            ≤ (1 - ‖z‖) * (‖deriv T_le_fn z‖ + ‖deriv T_pos_fn z‖) :=
              mul_le_mul_of_nonneg_left htri h1m_nn
          _ = (1 - ‖z‖) * ‖deriv T_le_fn z‖ + (1 - ‖z‖) * ‖deriv T_pos_fn z‖ := by ring
          _ ≤ (C_le / d_r) * ε * (1 + ‖H_j z‖) + 2 * C_H * ε * (1 + ‖H_j z‖) := add_le_add ha' hb'
          _ = (C_le / d_r + 2 * C_H) * ε * (1 + ‖H_j z‖) := by ring
      calc (1 - ‖z‖) * (‖w_ext z / J z‖ * ‖deriv T_le_fn z + deriv T_pos_fn z‖)
          = ‖w_ext z / J z‖ * ((1 - ‖z‖) * ‖deriv T_le_fn z + deriv T_pos_fn z‖) := by ring
        _ ≤ B_WJ * ((C_le / d_r + 2 * C_H) * ε * (1 + ‖H_j z‖)) := mul_le_mul hWJ_bd hdsum (by positivity) hB_WJ
        _ = B_WJ * (C_le / d_r + 2 * C_H) * ε * (1 + ‖H_j z‖) := by ring
    have htri := norm_add_le (deriv (fun w => w_ext w / J w) z * (T_le_fn z + T_pos_fn z))
      ((w_ext z / J z) * (deriv T_le_fn z + deriv T_pos_fn z))
    rw [norm_mul, norm_mul] at htri
    linarith [mul_le_mul_of_nonneg_left htri h1m_nn]
  calc ‖w_j z - w_ext z‖ + (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖
      ≤ B_WJ * (C_le + C_H) * ε * (1 + ‖H_j z‖) +
        (B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H)) * ε * (1 + ‖H_j z‖) :=
        add_le_add hdiff_bd hder_bd
    _ = (B_WJ * (C_le + C_H) + (B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H))) * (ε * (1 + ‖H_j z‖)) := by ring
    _ ≤ C_53 * (ε * (1 + ‖H_j z‖)) := mul_le_mul_of_nonneg_right hC53_le (by positivity)
    _ = C_53 * ε * (1 + ‖H_j z‖) := by ring

/-- Core `WienerSeq` + Carathéodory + Schwarz–Pick step of Proposition 5.3. -/
private theorem perturb_wiener_step
    {r_a r r_b r₁ R_a ρ_W B_W L_E C_F : ℝ} {W : ℂ × ℂ → ℂ} {f w_ext J Q : ℂ → ℂ}
    (hr_a : 0 < r_a) (h1 : r_a < r) (h2 : r < r_b) (h3 : r_b < 1) (hR_a : 1 < R_a)
    (hr₁_lo : r < r₁) (hr₁_hi : r₁ < 1)
    (hρ_W : 0 < ρ_W) (hB_W : 0 ≤ B_W) (hL_E : 0 ≤ L_E) (hC_F : 0 ≤ C_F)
    (hf_ball : DifferentiableOn ℂ f (ball 0 1))
    (hW_d : DifferentiableOn ℂ W {q : ℂ × ℂ | (r_a < ‖q.1‖ ∧ ‖q.1‖ < r_b) ∧ ‖q.2 - f q.1‖ < ρ_W})
    (hW_bd : ∀ q : ℂ × ℂ, (r_a < ‖q.1‖ ∧ ‖q.1‖ < r_b) → ‖q.2 - f q.1‖ ≤ ρ_W / 2 → ‖W q‖ ≤ B_W)
    (hw_base : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < r_b → W (z, f z) = w_ext z)
    (hwe_d : DifferentiableOn ℂ w_ext {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_a})
    (hwe_ne : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < R_a → w_ext z ≠ 0)
    (hwe_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_ext ζ‖ = 1)
    (hJ_d : DifferentiableOn ℂ J {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_a})
    (hJ_ne : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < R_a → J z ≠ 0)
    (hJ_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → (J ζ).im = 0 ∧ 0 < (J ζ).re)
    (hQ_d : DifferentiableOn ℂ Q (ball 0 1)) (hQ_0 : Q 0 = 0)
    (hQ_ne : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < 1 → Q z ≠ 0)
    (hQ_eq : ∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < r_b → J z * (deriv (fun y => W (z, y)) (f z) / w_ext z) = Q z) :
    ∃ α_max C_53 : ℝ, 0 < α_max ∧ 0 < C_53 ∧
      ∀ {ε R_j : ℝ} {f_j w_j : ℂ → ℂ},
        0 < ε → ε ≤ 1 → 1 < R_j →
        (hf_j_d : DifferentiableOn ℂ f_j (ball 0 1)) →
        DifferentiableOn ℂ w_j {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < R_j} →
        (let α := ‖laurentSeq r (fun z => f_j z - f z) (hr_a.trans h1)
          ⟨r / 2, 1, half_pos (hr_a.trans h1), half_lt_self (hr_a.trans h1), h2.trans h3,
            (hf_j_d.sub hf_ball).mono fun z (hz : r / 2 < ‖z‖ ∧ ‖z‖ < 1) => mem_ball_zero_iff.mpr hz.2⟩‖
         α ≤ α_max) →
        (∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < r_b → ‖f_j z - f z‖ < ρ_W / 4) →
        (∀ z : ℂ, r_a < ‖z‖ → ‖z‖ < r_b → ‖w_j z - W (z, f_j z)‖ ≤ L_E * ε) →
        (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_j ζ‖ ≤ 1 + C_F * ε) →
        ∃ H_j : ℂ → ℂ,
          DifferentiableOn ℂ H_j (ball 0 1) ∧
          H_j 0 = 1 ∧
          (∀ z ∈ ball (0 : ℂ) 1, 0 < (H_j z).re) ∧
          (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 →
            ‖w_j z - w_ext z‖ + (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖ ≤
              C_53 * ε * (1 + ‖H_j z‖)) := by
  have hr_pos : 0 < r := hr_a.trans h1
  have hr_lt_1 : r < 1 := h2.trans h3
  have hf_d_ann : DifferentiableOn ℂ f {z : ℂ | r_a < ‖z‖ ∧ ‖z‖ < r_b} :=
    hf_ball.mono fun z hz => mem_ball_zero_iff.mpr (hz.2.trans h3)
  obtain ⟨MSeq, R_op, C_R, hC_R_nn, hM_d, hMSeq_ev, hR_eval, _, _⟩ :=
    wiener_taylor_expand hr_a h1 h2 hρ_W hB_W hf_d_ann hW_d hW_bd hw_base
  let fSeq := laurentSeq r f hr_pos ⟨r_a, r_b, hr_a, h1, h2, hf_d_ann⟩
  let wSeq := laurentSeq r w_ext hr_pos ⟨r_a, r_b, hr_a, h1, h2,
    (hW_d.comp (differentiableOn_id.prodMk hf_d_ann) fun z hz => ⟨hz, by simp [hρ_W]⟩).congr
      fun z hz => (hw_base z hz.1 hz.2).symm⟩
  let s₁_a := (r_a + r) / 2; let s₂_a := (r + r_b) / 2
  have hs₁_gt : r_a < s₁_a := by dsimp only [s₁_a]; linarith
  have hs₁_lt : s₁_a < r := by dsimp only [s₁_a]; linarith
  have hs₂_gt : r < s₂_a := by dsimp only [s₂_a]; linarith
  have hs₂_lt : s₂_a < r_b := by dsimp only [s₂_a]; linarith
  let C_ann : ℝ := s₂_a / (s₂_a - r) + s₁_a / (r - s₁_a)
  have hC_ann : 0 < C_ann := by
    dsimp only [C_ann]
    have h1' : 0 < s₂_a - r := sub_pos.mpr hs₂_gt
    have h2' : 0 < r - s₁_a := sub_pos.mpr hs₁_lt
    have hs1_p : 0 < s₁_a := hr_a.trans hs₁_gt
    have hs2_p : 0 < s₂_a := hr_pos.trans hs₂_gt
    positivity
  -- Fixed `WienerSeq` objects on `C(0, r)`: `JWInv = J / w_ext`, `QSeq = J * M / w_ext`, `QInv = Q⁻¹`.
  have hJW_d : DifferentiableOn ℂ (fun z => J z / w_ext z) {z | r_a < ‖z‖ ∧ ‖z‖ < R_a} :=
    hJ_d.div hwe_d (fun z hz => hwe_ne z hz.1 hz.2)
  let JWSeq := laurentSeq r (fun z => J z / w_ext z) hr_pos
    ⟨r_a, R_a, hr_a, h1, hr_lt_1.trans hR_a, hJW_d⟩
  let QSeq := laurentSeq r Q hr_pos
    ⟨r_a, 1, hr_a, h1, hr_lt_1, hQ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2⟩
  let QInv := laurentSeq r (fun z => (Q z)⁻¹) hr_pos
    ⟨r_a, 1, hr_a, h1, hr_lt_1,
      (hQ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2).inv
        fun z hz => hQ_ne z hz.1 hz.2⟩
  have hQ_inv_eq : conv QSeq QInv = oneSeq := by
    have heq_conv := laurentSeq_conv hr_a h1 hr_lt_1
      (hQ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2)
      ((hQ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2).inv
        fun z hz => hQ_ne z hz.1 hz.2)
    have hQ_conv_eq : conv QSeq QInv = laurentSeq r (fun w => Q w * (Q w)⁻¹) hr_pos
        ⟨r_a, 1, hr_a, h1, hr_lt_1,
          (hQ_d.mono fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2).mul
            ((hQ_d.mono fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2).inv
              fun w hw => hQ_ne w hw.1 hw.2)⟩ := heq_conv.symm
    rw [hQ_conv_eq]
    apply eq_of_evalA_eq hr_pos
    intro z hz
    rw [evalA_oneSeq r z]
    have hmul_d : DifferentiableOn ℂ (fun w => Q w * (Q w)⁻¹) {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1} :=
      (hQ_d.mono fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2).mul
        ((hQ_d.mono fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2).inv
          fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => hQ_ne w hw.1 hw.2)
    rw [evalA_laurentSeq_on_circle hr_a h1 hr_lt_1 hmul_d hz,
      mul_inv_cancel₀ (hQ_ne z (by rw [hz]; exact h1) (by rw [hz]; exact hr_lt_1))]
  have hQ_ev : ∀ z : ℂ, ‖z‖ = r → evalA r QSeq z = Q z := fun z hz =>
    evalA_laurentSeq_on_circle hr_a h1 hr_lt_1
      (hQ_d.mono fun w (hw : w ∈ {u : ℂ | r_a < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2) hz
  have hJW_ev : ∀ z : ℂ, ‖z‖ = r → evalA r JWSeq z = J z / w_ext z := fun z hz =>
    evalA_laurentSeq_on_circle hr_a h1 (hr_lt_1.trans hR_a) hJW_d hz
  -- Uniform bounds on `J`, `w_ext / J`, and `deriv (w_ext / J)` on `T` and `r₁ ≤ ‖z‖ ≤ 1`.
  obtain ⟨J_max0, hJ_max0⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (hJ_d.continuousOn.mono fun ζ hζ => by
      have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨by linarith, by linarith⟩)
  let J_max : ℝ := max J_max0 1
  have hJ_max : 0 < J_max := lt_of_lt_of_le one_pos (le_max_right _ _)
  let K_out : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hKout_comp : IsCompact K_out :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hWJ_d : DifferentiableOn ℂ (fun z => w_ext z / J z) {z | r_a < ‖z‖ ∧ ‖z‖ < R_a} :=
    hwe_d.div hJ_d (fun z hz => hJ_ne z hz.1 hz.2)
  have hWJ_ann : K_out ⊆ {z | r_a < ‖z‖ ∧ ‖z‖ < R_a} :=
    fun z hz => ⟨(h1.trans hr₁_lo).trans_le hz.1, hz.2.trans_lt hR_a⟩
  obtain ⟨B_WJ0, hB_WJ0⟩ := hKout_comp.exists_bound_of_continuousOn (hWJ_d.continuousOn.mono hWJ_ann)
  obtain ⟨B_WJ'0, hB_WJ'0⟩ := hKout_comp.exists_bound_of_continuousOn
    (((hWJ_d.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))).deriv.continuousOn).mono hWJ_ann)
  let B_WJ : ℝ := max B_WJ0 0
  let B_WJ' : ℝ := max B_WJ'0 0
  have hB_WJ : 0 ≤ B_WJ := le_max_right _ _
  have hB_WJ' : 0 ≤ B_WJ' := le_max_right _ _
  -- Explicit constants for `perturb_wiener_step`.
  let C_rem : ℝ := ‖JWSeq‖ * (C_ann * L_E + C_R) + 1
  have hC_rem : 0 < C_rem := by positivity
  let C_pos : ℝ := 2 * (J_max * C_F + C_rem) * r / (1 - r) + 1
  have hC_pos : 0 < C_pos := by positivity
  let C_abs : ℝ := ‖QInv‖ * (2 * C_rem + C_pos) + 1
  have hC_abs : 0 < C_abs := by positivity
  let α_max : ℝ := min (ρ_W / 4) (min (1 / (2 * C_abs)) (1 / (2 * C_abs + 1)))
  have hα_max : 0 < α_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let C_ω : ℝ := 1 + (2 * C_abs) ^ 2
  let C_H : ℝ := 2 * (J_max * C_F + C_rem) * C_ω + 1
  have hC_H : 0 < C_H := by positivity
  let C_le : ℝ := C_rem * C_ω
  let d_r : ℝ := (r₁ - r) / 2
  have hd_r : 0 < d_r := half_pos (sub_pos.mpr hr₁_lo)
  let C_53 : ℝ := (B_WJ + B_WJ') * (C_le + C_le / d_r + 3 * C_H) + 1
  have hC_53 : 0 < C_53 := by positivity
  refine ⟨α_max, C_53, hα_max, hC_53, ?_⟩
  intro ε R_j f_j w_j hε hε_le_1 hR_j hf_j_d hw_j_d hα_le hf_j_bd hw_j_err hw_j_T
  let uSeq := laurentSeq r (fun z => f_j z - f z) hr_pos
    ⟨r / 2, 1, half_pos hr_pos, half_lt_self hr_pos, hr_lt_1,
      (hf_j_d.sub hf_ball).mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩
  let α : ℝ := ‖uSeq‖
  have hα_nn : 0 ≤ α := norm_nonneg _
  have hα_ρ : α ≤ ρ_W / 4 := hα_le.trans (min_le_left _ _)
  let ω : ℝ := ε + α ^ 2
  have hω_pos : 0 < ω := by positivity
  -- Taylor expansion + matching error at `r`: `T_jSeq = -conv QSeq uSeq + remSeq`.
  obtain ⟨hR_ev, hR_bd⟩ := hR_eval uSeq (by simpa [show ρ_W / 2 / 2 = ρ_W / 4 by ring] using hα_ρ)
  let T_j : ℂ → ℂ := fun z => J z * (1 - w_j z / w_ext z)
  have hTj_d : DifferentiableOn ℂ T_j {z | r_a < ‖z‖ ∧ ‖z‖ < min R_a R_j} :=
    (hJ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < min R_a R_j}) => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).mul
      ((differentiableOn_const 1).sub
        ((hw_j_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < min R_a R_j}) => ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).div
          (hwe_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < min R_a R_j}) => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩)
          (fun z hz => hwe_ne z hz.1 (hz.2.trans_le (min_le_left _ _)))))
  let T_jSeq := laurentSeq r T_j hr_pos
    ⟨r_a, min R_a R_j, hr_a, h1, hr_lt_1.trans (lt_min hR_a hR_j), hTj_d⟩
  let err_j : ℂ → ℂ := fun z => w_j z - W (z, f_j z)
  have herr_d : DifferentiableOn ℂ err_j {z | r_a < ‖z‖ ∧ ‖z‖ < r_b} :=
    (hw_j_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < r_b}) => ⟨hz.1, hz.2.trans (h3.trans hR_j)⟩).sub
      (hW_d.comp (differentiableOn_id.prodMk (hf_j_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < r_b}) => mem_ball_zero_iff.mpr (hz.2.trans h3)))
        fun z hz => ⟨hz, (hf_j_bd z hz.1 hz.2).trans (by linarith)⟩)
  let errSeq := laurentSeq r err_j hr_pos ⟨r_a, r_b, hr_a, h1, h2, herr_d⟩
  have herr_norm : ‖errSeq‖ ≤ C_ann * (L_E * ε) :=
    norm_laurentSeq_le hr_a hs₁_gt hs₁_lt hs₂_gt hs₂_lt (mul_nonneg hL_E hε.le) herr_d
      (fun z z1 z2 => hw_j_err z (hs₁_gt.trans_le z1) (z2.trans_lt hs₂_lt)) |>.trans_eq (by ring)
  let remSeq : WienerSeq := -conv JWSeq (R_op uSeq + errSeq)
  have hrem_norm : ‖remSeq‖ ≤ C_rem * ω := by
    calc ‖remSeq‖ = ‖conv JWSeq (R_op uSeq + errSeq)‖ := norm_neg _
      _ ≤ ‖JWSeq‖ * ‖R_op uSeq + errSeq‖ := norm_conv_le _ _
      _ ≤ ‖JWSeq‖ * (‖R_op uSeq‖ + ‖errSeq‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖JWSeq‖ * (C_R * α ^ 2 + C_ann * L_E * ε) :=
          mul_le_mul_of_nonneg_left (add_le_add hR_bd (by linarith [herr_norm])) (norm_nonneg _)
      _ ≤ (‖JWSeq‖ * (C_ann * L_E + C_R)) * ω := by
          have h1' : C_R * α ^ 2 + C_ann * L_E * ε ≤ (C_ann * L_E + C_R) * ω := by
            have hA : 0 ≤ C_R * ε := mul_nonneg hC_R_nn hε.le
            have hB : 0 ≤ C_ann * L_E * α ^ 2 := by positivity
            dsimp only [ω]; linarith
          calc ‖JWSeq‖ * (C_R * α ^ 2 + C_ann * L_E * ε)
              ≤ ‖JWSeq‖ * ((C_ann * L_E + C_R) * ω) := mul_le_mul_of_nonneg_left h1' (norm_nonneg JWSeq)
            _ = (‖JWSeq‖ * (C_ann * L_E + C_R)) * ω := by ring
      _ ≤ C_rem * ω := mul_le_mul_of_nonneg_right (by dsimp only [C_rem]; linarith) hω_pos.le
  have hTj_eq : T_jSeq = -conv QSeq uSeq + remSeq := by
    apply eq_of_evalA_eq hr_pos; intro z hz
    have hzr1 : r_a < ‖z‖ := by rw [hz]; exact h1
    have hzr2 : ‖z‖ < r_b := by rw [hz]; exact h2
    have hzr_min : ‖z‖ < min R_a R_j := hzr2.trans (h3.trans (lt_min hR_a hR_j))
    have hwe0 : w_ext z ≠ 0 := hwe_ne z hzr1 (hzr2.trans (h3.trans hR_a))
    have hTj_ev : evalA r T_jSeq z = T_j z :=
      evalA_laurentSeq_on_circle hr_a h1 (hr_lt_1.trans (lt_min hR_a hR_j)) hTj_d hz
    have herr_ev : evalA r errSeq z = err_j z :=
      evalA_laurentSeq_on_circle hr_a h1 h2 herr_d hz
    have hu_ev : evalA r (fSeq + uSeq) z = f_j z := by
      have hf_ev : evalA r fSeq z = f z := evalA_laurentSeq_on_circle hr_a h1 h2 hf_d_ann hz
      have hfu_ev : evalA r uSeq z = f_j z - f z :=
        evalA_laurentSeq_on_circle (half_pos hr_pos) (half_lt_self hr_pos) hr_lt_1
          ((hf_j_d.sub hf_ball).mono fun w (hw : w ∈ {u : ℂ | r / 2 < ‖u‖ ∧ ‖u‖ < 1}) => mem_ball_zero_iff.mpr hw.2) hz
      rw [evalA_add r _ _ hz hr_pos, hf_ev, hfu_ev]; ring
    have hw_ev : evalA r wSeq z = w_ext z :=
      evalA_laurentSeq_on_circle hr_a h1 h2
        ((hW_d.comp (differentiableOn_id.prodMk hf_d_ann) fun w hw => ⟨hw, by simp [hρ_W]⟩).congr
          fun w hw => (hw_base w hw.1 hw.2).symm) hz
    have hR_z := hR_ev z hz
    rw [hu_ev, evalA_add r _ _ hz hr_pos, evalA_add r _ _ hz hr_pos, hw_ev,
      evalA_conv hr_pos MSeq uSeq hz, hMSeq_ev z hz] at hR_z
    rw [hTj_ev, evalA_add r _ _ hz hr_pos,
      show evalA r (-conv QSeq uSeq) z = -evalA r (conv QSeq uSeq) z by
        have := evalA_smul r (-1 : ℂ) (conv QSeq uSeq) z
        simpa only [neg_one_smul, neg_one_mul] using this,
      evalA_conv hr_pos QSeq uSeq hz, hQ_ev z hz,
      show evalA r remSeq z = -evalA r (conv JWSeq (R_op uSeq + errSeq)) z by
        dsimp only [remSeq]
        have := evalA_smul r (-1 : ℂ) (conv JWSeq (R_op uSeq + errSeq)) z
        simpa only [neg_one_smul, neg_one_mul] using this,
      evalA_conv hr_pos JWSeq _ hz, hJW_ev z hz, evalA_add r _ _ hz hr_pos, herr_ev]
    have hQ_z := hQ_eq z hzr1 hzr2
    have hwj_eq : w_j z = w_ext z + deriv (fun y => W (z, y)) (f z) * evalA r uSeq z +
        evalA r (R_op uSeq) z + err_j z := by
      dsimp only at hR_z; dsimp only [err_j]; linear_combination -hR_z
    have hQ_M : J z * deriv (fun y => W (z, y)) (f z) = Q z * w_ext z := by
      have := congrArg (· * w_ext z) hQ_z
      rwa [mul_assoc, div_mul_cancel₀ _ hwe0] at this
    have hT_simp : J z * (1 - (w_ext z + deriv (fun y => W (z, y)) (f z) * evalA r uSeq z +
        evalA r (R_op uSeq) z + err_j z) / w_ext z) =
        -(Q z * evalA r uSeq z) + -(J z / w_ext z * (evalA r (R_op uSeq) z + err_j z)) := by
      have hdiv : 1 - (w_ext z + deriv (fun y => W (z, y)) (f z) * evalA r uSeq z +
          evalA r (R_op uSeq) z + err_j z) / w_ext z =
          -((deriv (fun y => W (z, y)) (f z) * evalA r uSeq z) +
            (evalA r (R_op uSeq) z + err_j z)) / w_ext z := by
        rw [one_sub_div hwe0]; congr 1; ring
      rw [hdiv, mul_div_assoc', mul_neg, mul_add, ← mul_assoc, hQ_M,
        show Q z * w_ext z * evalA r uSeq z = (Q z * evalA r uSeq z) * w_ext z by ring,
        neg_add, add_div, neg_div, mul_div_cancel_right₀ _ hwe0, neg_div, mul_div_right_comm]
    rw [show T_j z = J z * (1 - w_j z / w_ext z) from rfl, hwj_eq]
    exact hT_simp
  -- Split `T_jSeq = T_le + T_pos`; since `Q * (f_j - f)` vanishes at `0`, `T_le = projSet {k ≤ 0} remSeq`.
  let S_le : Set ℤ := {k : ℤ | k ≤ 0}
  let S_pos : Set ℤ := {k : ℤ | 0 < k}
  let T_le : WienerSeq := projSet S_le T_jSeq
  let T_pos : WienerSeq := projSet S_pos T_jSeq
  have hT_split : T_jSeq = T_le + T_pos := by
    ext k; simp only [T_le, T_pos, projSet_apply, lp.coeFn_add, Pi.add_apply, S_le, S_pos, Set.mem_setOf_eq]
    by_cases hk : k ≤ 0
    · simp [hk, show ¬(0 < k) by omega]
    · simp [hk, show 0 < k by omega]
  have hQu_le0 : projSet S_le (conv QSeq uSeq) = 0 := by
    have hconv_eq := laurentSeq_conv hr_a h1 hr_lt_1
      (hQ_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2)
      ((hf_j_d.sub hf_ball).mono fun z hz => mem_ball_zero_iff.mpr hz.2)
    have hQSeq_eq : conv QSeq uSeq = laurentSeq r (fun z => Q z * (f_j z - f z)) hr_pos
        ⟨r_a, 1, hr_a, h1, hr_lt_1, (hQ_d.mul (hf_j_d.sub hf_ball)).mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2⟩ :=
      hconv_eq.symm
    have hQu_ball : projSet S_le (laurentSeq r (fun z => Q z * (f_j z - f z)) hr_pos
        ⟨r / 2, 1, half_pos hr_pos, half_lt_self hr_pos, hr_lt_1,
          (hQ_d.mul (hf_j_d.sub hf_ball)).mono fun z (hz : z ∈ {w : ℂ | r / 2 < ‖w‖ ∧ ‖w‖ < 1}) => mem_ball_zero_iff.mpr hz.2⟩) = 0 :=
      projLe0_laurentSeq_of_ball_zero hr_pos hr_lt_1 (hQ_d.mul (hf_j_d.sub hf_ball)) (by simp [hQ_0])
    rw [hQSeq_eq]; exact hQu_ball
  have hT_le_eq : T_le = projSet S_le remSeq := by
    rw [show T_le = projSet S_le (-conv QSeq uSeq + remSeq) by dsimp only [T_le]; rw [hTj_eq],
      projSet_add, show -conv QSeq uSeq = (-1 : ℂ) • conv QSeq uSeq by simp, projSet_smul, hQu_le0,
      smul_zero, zero_add]
  have hT_le_norm : ‖T_le‖ ≤ C_rem * ω := by
    rw [hT_le_eq]; exact (norm_projSet_le S_le remSeq).trans hrem_norm
  -- Construct `T_le_fn` on `{r ≤ ‖z‖}` and glue `T_pos_fn` across `C(0, r)` to `ball 0 (min R_a R_j)`.
  let T_le_fn : ℂ → ℂ := fun z => T_le 0 + ∑' n : ℕ, T_le (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1)
  have hTle_split : ∀ z : ℂ, r ≤ ‖z‖ → ‖T_le_fn z‖ ≤ ‖T_le‖ := fun z hz => by
    let idx : ℕ → ℤ := fun n => -(n : ℤ) - 1
    have hidx_inj : Function.Injective idx := fun a b hab => by dsimp only [idx] at hab; omega
    have hsum_c : Summable (fun n : ℕ => ‖T_le (idx n)‖) := (summable_norm T_le).comp_injective hidx_inj
    have hterm_le : ∀ n : ℕ, ‖T_le (idx n) * (z / (r : ℂ)) ^ (idx n)‖ ≤ ‖T_le (idx n)‖ := fun n => by
      rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show idx n = -((n + 1 : ℕ) : ℤ) by dsimp only [idx]; push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, inv_div]
      have hle : r / ‖z‖ ≤ 1 := (div_le_one (hr_pos.trans_le hz)).mpr hz
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (div_nonneg hr_pos.le (hr_pos.trans_le hz).le) hle)
    have hs_t : Summable (fun n : ℕ => ‖T_le (idx n) * (z / (r : ℂ)) ^ (idx n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_c
    have hsum_neg_le : ‖T_le 0‖ + ∑' n : ℕ, ‖T_le (idx n)‖ ≤ ‖T_le‖ := by
      rw [norm_eq_tsum]
      have hsp := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖T_le k‖)
        ((summable_norm T_le).comp_injective Int.ofNat_injective)
        ((summable_norm T_le).comp_injective fun a b h => by omega)
      rw [hsp]
      have h0 : ‖T_le 0‖ ≤ ∑' n : ℕ, ‖T_le n‖ :=
        Summable.le_tsum (f := fun n : ℕ => ‖T_le n‖)
          ((summable_norm T_le).comp_injective Int.ofNat_injective) 0 (fun _ _ => norm_nonneg _)
      have hn : (∑' n : ℕ, ‖T_le (idx n)‖) = ∑' n : ℕ, ‖T_le (-((n : ℤ) + 1))‖ :=
        tsum_congr fun n => by congr 2; dsimp only [idx]; ring
      linarith
    exact (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_tsum_le_tsum_norm hs_t).trans (hs_t.tsum_le_tsum hterm_le hsum_c))).trans hsum_neg_le)
  have hTle_cont : ContinuousOn T_le_fn {z : ℂ | r ≤ ‖z‖} := by
    let idx : ℕ → ℤ := fun n => -(n : ℤ) - 1
    have hsum_c : Summable (fun n : ℕ => ‖T_le (idx n)‖) := (summable_norm T_le).comp_injective fun a b h => by dsimp only [idx] at h; omega
    have hneg_pow : ∀ (n : ℕ) (z : ℂ), r ≤ ‖z‖ → ‖(z / (r : ℂ)) ^ (idx n)‖ ≤ 1 := fun n z hz => by
      rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show idx n = -((n + 1 : ℕ) : ℤ) by dsimp only [idx]; push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      exact pow_le_one₀ (div_nonneg hr_pos.le (hr_pos.trans_le hz).le) ((div_le_one (hr_pos.trans_le hz)).mpr hz)
    refine continuousOn_const.add (continuousOn_tsum (fun n => by
      refine continuousOn_const.mul ((continuousOn_id.div_const _).zpow₀ _ fun z hz => Or.inl
        (div_ne_zero (norm_pos_iff.mp (hr_pos.trans_le hz)) (Complex.ofReal_ne_zero.mpr hr_pos.ne'))))
      hsum_c fun n z hz => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hneg_pow n z hz))
  have hTle_diff : DifferentiableOn ℂ T_le_fn {z : ℂ | r < ‖z‖} := by
    let idx : ℕ → ℤ := fun n => -(n : ℤ) - 1
    have hsum_c : Summable (fun n : ℕ => ‖T_le (idx n)‖) := (summable_norm T_le).comp_injective fun a b h => by dsimp only [idx] at h; omega
    refine (differentiableOn_const _).add (Complex.differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul (fun z hz => by
        have hne : z / (r : ℂ) ≠ 0 := div_ne_zero (norm_pos_iff.mp (hr_pos.trans hz))
          (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        have h1' : DifferentiableAt ℂ (fun w : ℂ => w ^ idx n) (z / (r : ℂ)) :=
          (hasDerivAt_zpow (idx n) (z / (r : ℂ)) (Or.inl hne)).differentiableAt
        have h2' : DifferentiableAt ℂ (fun w : ℂ => w / (r : ℂ)) z :=
          differentiableAt_id.div_const _
        exact (h1'.comp z h2').differentiableWithinAt))
      (isOpen_lt continuous_const continuous_norm) fun n z hz => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    exact pow_le_one₀ (div_nonneg hr_pos.le (hr_pos.trans hz).le)
      ((div_le_one (hr_pos.trans hz)).mpr hz.le)
  let T_pos_in : ℂ → ℂ := fun z => ∑' n : ℕ, T_pos ((n : ℤ) + 1) * (z / (r : ℂ)) ^ (n + 1)
  have hTpos_in_cont : ContinuousOn T_pos_in (closedBall 0 r) := by
    have hsum_c : Summable (fun n : ℕ => ‖T_pos ((n : ℤ) + 1)‖) :=
      (summable_norm T_pos).comp_injective fun a b h => by omega
    refine continuousOn_tsum (fun n => by fun_prop) hsum_c fun n z hz => ?_
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (div_nonneg (norm_nonneg _) hr_pos.le)
      ((div_le_one hr_pos).mpr (mem_closedBall_zero_iff.mp hz)))
  have hTpos_in_diff : DifferentiableOn ℂ T_pos_in (ball 0 r) := by
    have hsum_c : Summable (fun n : ℕ => ‖T_pos ((n : ℤ) + 1)‖) :=
      (summable_norm T_pos).comp_injective fun a b h => by omega
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul ((differentiableOn_id.div_const _).pow _)) isOpen_ball
      fun n z hz => ?_
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (div_nonneg (norm_nonneg _) hr_pos.le)
      ((div_le_one hr_pos).mpr (mem_ball_zero_iff.mp hz).le))
  have hTpos_agree : ∀ z : ℂ, ‖z‖ = r → T_pos_in z = T_j z - T_le_fn z := fun z hz => by
    have hpos_ev : T_pos_in z = evalA r T_pos z := by
      have hsum_z : Summable (fun k : ℤ => T_pos k * (z / (r : ℂ)) ^ k) :=
        Summable.of_norm ((summable_norm T_pos).congr fun k => by
          rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_self hr_pos.ne', one_zpow, mul_one])
      have hneg0 : ∀ n : ℕ, T_pos (-((n : ℤ) + 1)) = 0 := fun n => by
        simp [T_pos, projSet_apply, S_pos]
      have h0 : T_pos 0 = 0 := by simp [T_pos, projSet_apply, S_pos]
      dsimp only [evalA, T_pos_in]
      rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => T_pos k * (z / (r : ℂ)) ^ k)
        (hsum_z.comp_injective Int.ofNat_injective)
        (by simp_rw [hneg0, zero_mul]; exact summable_zero)]
      simp_rw [hneg0, zero_mul, tsum_zero, add_zero]
      rw [show (fun n : ℕ => T_pos (n : ℤ) * (z / (r : ℂ)) ^ (n : ℤ)) =
          fun n : ℕ => T_pos n * (z / (r : ℂ)) ^ n by ext n; simp [zpow_natCast]]
      have hs_nat : Summable (fun n : ℕ => T_pos n * (z / (r : ℂ)) ^ n) :=
        (hsum_z.comp_injective Int.ofNat_injective).congr fun n => by simp [zpow_natCast]
      rw [hs_nat.tsum_eq_zero_add]
      simp [h0]
    have hle_ev : T_le_fn z = evalA r T_le z := by
      have hsum_z : Summable (fun k : ℤ => T_le k * (z / (r : ℂ)) ^ k) :=
        Summable.of_norm ((summable_norm T_le).congr fun k => by
          rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_self hr_pos.ne', one_zpow, mul_one])
      have hpos0 : ∀ n : ℕ, T_le ((n + 1 : ℕ) : ℤ) = 0 := fun n => by
        change projSet S_le T_jSeq ((n + 1 : ℕ) : ℤ) = 0
        rw [projSet_apply, ite_eq_right (show ¬(((n + 1 : ℕ) : ℤ) ∈ S_le) by dsimp only [S_le]; change ¬(((n + 1 : ℕ) : ℤ) ≤ 0); omega)]
      dsimp only [evalA, T_le_fn]
      rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => T_le k * (z / (r : ℂ)) ^ k)
        (hsum_z.comp_injective Int.ofNat_injective)
        (hsum_z.comp_injective fun a b h => by omega)]
      have hs_nat : Summable (fun n : ℕ => T_le (n : ℤ) * (z / (r : ℂ)) ^ (n : ℤ)) :=
        hsum_z.comp_injective Int.ofNat_injective
      rw [hs_nat.tsum_eq_zero_add]
      have htail0 : (∑' n : ℕ, T_le ((n + 1 : ℕ) : ℤ) * (z / (r : ℂ)) ^ ((n + 1 : ℕ) : ℤ)) = 0 := by
        calc (∑' n : ℕ, T_le ((n + 1 : ℕ) : ℤ) * (z / (r : ℂ)) ^ ((n + 1 : ℕ) : ℤ))
            = ∑' _n : ℕ, (0 : ℂ) := tsum_congr fun n => by rw [hpos0 n, zero_mul]
          _ = 0 := tsum_zero
      rw [htail0, add_zero]; simp only [Int.ofNat_zero, zpow_zero, mul_one]
      congr 1; exact tsum_congr fun n => by
        have hk : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by ring
        rw [hk]
    have hTj_ev : evalA r T_jSeq z = T_j z :=
      evalA_laurentSeq_on_circle hr_a h1 (hr_lt_1.trans (lt_min hR_a hR_j)) hTj_d hz
    rw [hpos_ev, hle_ev, ← hTj_ev, hT_split, evalA_add r _ _ hz hr_pos]; ring
  let R_m : ℝ := (1 + min R_a R_j) / 2
  have hR_m_gt : 1 < R_m := by dsimp only [R_m]; linarith [lt_min hR_a hR_j]
  have hR_m_lt : R_m < min R_a R_j := by dsimp only [R_m]; linarith [lt_min hR_a hR_j]
  let T_pos_fn : ℂ → ℂ := fun z => if ‖z‖ ≤ r then T_pos_in z else T_j z - T_le_fn z
  have hTpos_diff : DifferentiableOn ℂ T_pos_fn (ball 0 R_m) :=
    glue_across_circle hr_pos (hr_lt_1.trans hR_m_gt) hTpos_in_cont hTpos_in_diff
      ((hTj_d.continuousOn.mono fun z (hz : z ∈ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R_m}) => ⟨h1.trans_le hz.1, hz.2.trans_lt hR_m_lt⟩).sub
        (hTle_cont.mono fun z (hz : z ∈ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R_m}) => hz.1))
      ((hTj_d.mono fun z (hz : z ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R_m}) => ⟨h1.trans hz.1, hz.2.trans hR_m_lt⟩).sub
        (hTle_diff.mono fun z (hz : z ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R_m}) => hz.1))
      hTpos_agree
  have hTpos_0 : T_pos_fn 0 = 0 := by simp [T_pos_fn, hr_pos.le, T_pos_in]
  -- Lower bound on `Re(T_pos_fn ζ)` on `T`, then Carathéodory!
  let M_re : ℝ := (J_max * C_F + C_rem) * ω
  have hM_re_nn : 0 ≤ M_re := by positivity
  have hTpos_re : ∀ ζ : ℂ, ‖ζ‖ = 1 → -M_re ≤ (T_pos_fn ζ).re := fun ζ hζ => by
    have hnot : ¬(‖ζ‖ ≤ r) := by rw [hζ]; linarith
    dsimp only [T_pos_fn]; rw [ite_eq_right hnot, Complex.sub_re]
    have hJ_re := (hJ_T ζ hζ).2
    have hJ_im := (hJ_T ζ hζ).1
    have hJ_le : (J ζ).re ≤ J_max := by
      have h1' := hJ_max0 ζ (mem_sphere_zero_iff_norm.mpr hζ)
      have h2' : ‖J ζ‖ = (J ζ).re := by
        rw [Complex.norm_def, Complex.normSq_apply, hJ_im, mul_zero, add_zero, ← sq, Real.sqrt_sq hJ_re.le]
      exact (h2' ▸ h1').trans (le_max_left _ _)
    have hTj_re : -(J_max * C_F * ε) ≤ (T_j ζ).re := by
      dsimp only [T_j]
      rw [Complex.mul_re, hJ_im, zero_mul, sub_zero]
      have hrat_le : ‖w_j ζ / w_ext ζ‖ ≤ 1 + C_F * ε := by
        rw [norm_div, hwe_T ζ hζ, div_one]; exact hw_j_T ζ hζ
      have hre_ge : -(C_F * ε) ≤ (1 - w_j ζ / w_ext ζ).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith [(Complex.re_le_norm (w_j ζ / w_ext ζ)).trans hrat_le]
      calc -(J_max * C_F * ε) = -(J_max * (C_F * ε)) := by ring
        _ ≤ -((J ζ).re * (C_F * ε)) := neg_le_neg (mul_le_mul_of_nonneg_right hJ_le (mul_nonneg hC_F hε.le))
        _ = (J ζ).re * (-(C_F * ε)) := by ring
        _ ≤ (J ζ).re * (1 - w_j ζ / w_ext ζ).re :=
            mul_le_mul_of_nonneg_left hre_ge hJ_re.le
    have hTle_re : (T_le_fn ζ).re ≤ C_rem * ω :=
      ((Complex.re_le_norm _).trans (hTle_split ζ (by rw [hζ]; exact hr_lt_1.le))).trans hT_le_norm
    have h1' : J_max * C_F * ε ≤ J_max * C_F * ω :=
      mul_le_mul_of_nonneg_left (by dsimp only [ω]; linarith [sq_nonneg α]) (mul_nonneg hJ_max.le hC_F)
    dsimp only [M_re]
    calc -((J_max * C_F + C_rem) * ω) = -(J_max * C_F * ω) - C_rem * ω := by ring
      _ ≤ -(J_max * C_F * ε) - C_rem * ω := by linarith
      _ ≤ (T_j ζ).re - (T_le_fn ζ).re := sub_le_sub hTj_re hTle_re
  have hTpos_norm : ‖T_pos‖ ≤ C_pos * ω := by
    have hcar := (caratheodory_coeff_bound hR_m_gt hM_re_nn hTpos_diff hTpos_0 hTpos_re).2 hr_pos hr_lt_1
    have hseq_eq : T_pos = laurentSeq r T_pos_fn hr_pos
        ⟨r / 2, R_m, half_pos hr_pos, half_lt_self hr_pos, hr_lt_1.trans hR_m_gt,
          hTpos_diff.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩ := by
      apply eq_of_evalA_eq hr_pos; intro z hz
      have hev := evalA_laurentSeq_on_circle (half_pos hr_pos) (half_lt_self hr_pos) (hr_lt_1.trans hR_m_gt)
        (hTpos_diff.mono fun w (hw : w ∈ {u : ℂ | r / 2 < ‖u‖ ∧ ‖u‖ < R_m}) => mem_ball_zero_iff.mpr hw.2) hz
      rw [hev]; dsimp only [T_pos_fn]; rw [ite_eq_left hz.le]
      have hsum_z : Summable (fun k : ℤ => T_pos k * (z / (r : ℂ)) ^ k) :=
        Summable.of_norm ((summable_norm T_pos).congr fun k => by
          rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_self hr_pos.ne', one_zpow, mul_one])
      have hneg0 : ∀ n : ℕ, T_pos (-((n : ℤ) + 1)) = 0 := fun n => by
        simp [T_pos, projSet_apply, S_pos]
      have h0 : T_pos 0 = 0 := by simp [T_pos, projSet_apply, S_pos]
      dsimp only [evalA, T_pos_in]
      rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => T_pos k * (z / (r : ℂ)) ^ k)
        (hsum_z.comp_injective Int.ofNat_injective)
        (by simp_rw [hneg0, zero_mul]; exact summable_zero)]
      simp_rw [hneg0, zero_mul, tsum_zero, add_zero]
      have hs_nat : Summable (fun n : ℕ => T_pos (n : ℤ) * (z / (r : ℂ)) ^ (n : ℤ)) :=
        hsum_z.comp_injective Int.ofNat_injective
      rw [hs_nat.tsum_eq_zero_add]
      rw [Int.ofNat_zero, h0, zero_mul, zero_add]
      exact tsum_congr fun b => by
        rw [zpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [hseq_eq]
    calc ‖laurentSeq r T_pos_fn hr_pos _‖ ≤ 2 * M_re * r / (1 - r) := hcar
      _ = (2 * (J_max * C_F + C_rem) * r / (1 - r)) * ω := by dsimp only [M_re]; ring
      _ ≤ C_pos * ω := mul_le_mul_of_nonneg_right (by dsimp only [C_pos]; linarith) hω_pos.le
  -- Absorb `α ^ 2` to obtain `α ≤ 2 * C_abs * ε` and `ω ≤ C_ω * ε`!
  have hα_bd1 : α ≤ C_abs * ω := by
    have hQu_eq : uSeq = conv QInv (remSeq - T_jSeq) := by
      have h1' : conv QSeq uSeq = remSeq - T_jSeq := by
        rw [hTj_eq]; abel
      rw [← delta_zero_conv uSeq, ← hQ_inv_eq, conv_comm QSeq QInv, conv_assoc, h1']
    rw [show α = ‖uSeq‖ from rfl, hQu_eq]
    have hTj_n : ‖T_jSeq‖ ≤ (C_rem + C_pos) * ω := by
      rw [hT_split]; exact (norm_add_le _ _).trans (by linarith [hT_le_norm, hTpos_norm])
    calc ‖conv QInv (remSeq - T_jSeq)‖ ≤ ‖QInv‖ * ‖remSeq - T_jSeq‖ := norm_conv_le _ _
      _ ≤ ‖QInv‖ * (‖remSeq‖ + ‖T_jSeq‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖QInv‖ * (C_rem * ω + (C_rem + C_pos) * ω) :=
          mul_le_mul_of_nonneg_left (add_le_add hrem_norm hTj_n) (norm_nonneg _)
      _ ≤ C_abs * ω := by
          have hadd : C_rem * ω + (C_rem + C_pos) * ω = (2 * C_rem + C_pos) * ω := by ring
          rw [hadd, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C_abs]; linarith) hω_pos.le
  have hα_lin : α ≤ 2 * C_abs * ε := by
    have hsmall : C_abs * α ≤ 1 / 2 := by
      have hle : α ≤ 1 / (2 * C_abs) := hα_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc C_abs * α ≤ C_abs * (1 / (2 * C_abs)) := mul_le_mul_of_nonneg_left hle hC_abs.le
        _ = 1 / 2 := by field_simp [hC_abs.ne']
    have hα_mul : α ≤ C_abs * ε + (1 / 2 : ℝ) * α := by
      have hω_eq : C_abs * ω = C_abs * ε + (C_abs * α) * α := by dsimp only [ω]; ring
      rw [hω_eq] at hα_bd1
      exact hα_bd1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hα_nn))
    linarith
  have hω_lin : ω ≤ C_ω * ε := by
    dsimp only [ω, C_ω]
    have hsq : α ^ 2 ≤ (2 * C_abs) ^ 2 * ε ^ 2 := by
      have := pow_le_pow_left₀ hα_nn hα_lin 2; rwa [mul_pow] at this
    have hε2 : ε ^ 2 ≤ ε := by
      calc ε ^ 2 = ε * ε := sq ε
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε_le_1 hε.le
        _ = ε := mul_one ε
    calc ε + α ^ 2 ≤ ε + (2 * C_abs) ^ 2 * ε ^ 2 := add_le_add le_rfl hsq
      _ ≤ ε + (2 * C_abs) ^ 2 * ε := add_le_add le_rfl (mul_le_mul_of_nonneg_left hε2 (sq_nonneg _))
      _ = (1 + (2 * C_abs) ^ 2) * ε := by ring
  -- Delegate `H_j`, positivity, and eq. (5.3) assembly to `perturb_wiener_eq53`.
  have hM_le : M_re ≤ C_H * ε / 2 := by
    have hCH_half : C_H * ε / 2 = (J_max * C_F + C_rem) * (C_ω * ε) + ε / 2 := by
      dsimp only [C_H]; ring
    have hmul : (J_max * C_F + C_rem) * ω ≤ (J_max * C_F + C_rem) * (C_ω * ε) :=
      mul_le_mul_of_nonneg_left hω_lin (by positivity)
    dsimp only [M_re]; linarith
  have hC53_le : B_WJ * (C_le + C_H) + (B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H)) ≤ C_53 := by
    have hC_le_nn : 0 ≤ C_le := by positivity
    have hC_dr_nn : 0 ≤ C_le / d_r := by positivity
    dsimp only [C_53]
    have hexp : (B_WJ + B_WJ') * (C_le + C_le / d_r + 3 * C_H) =
        B_WJ * (C_le + C_H) + B_WJ' * (C_le + C_H) + B_WJ * (C_le / d_r + 2 * C_H) + B_WJ' * (C_le / d_r + 2 * C_H) := by ring
    rw [hexp]
    have : 0 ≤ B_WJ' * (C_le / d_r + 2 * C_H) := by positivity
    linarith
  exact perturb_wiener_eq53 h1 hr₁_lo hr₁_hi hR_m_gt hR_m_lt hε (by positivity : 0 ≤ C_le) hC_H rfl
    hB_WJ hB_WJ' hwe_d hwe_ne hJ_d hJ_ne hw_j_d (fun _ => rfl)
    (fun w hw => (hTle_split w hw).trans
      (hT_le_norm.trans ((mul_le_mul_of_nonneg_left hω_lin hC_rem.le).trans_eq (by dsimp only [C_le]; ring))))
    hTle_cont hTle_diff hTpos_diff hTpos_0
    (fun w hw => by dsimp only [T_pos_fn]; rw [ite_eq_right (not_le.mpr hw)])
    (fun ζ hζ => (by linarith [hM_le] : -(C_H * ε / 2) ≤ -M_re).trans (hTpos_re ζ hζ))
    (fun z z1 z2 => (hB_WJ0 z ⟨z1, z2⟩).trans (le_max_left _ _))
    (fun z z1 z2 => (hB_WJ'0 z ⟨z1, z2⟩).trans (le_max_left _ _))
    hC53_le

/-- **Proposition 5.3 (`eq:perturb`)**: Quantitative control of the perturbed lift
under small real holomorphic perturbations `E j` with `‖E j‖ ≤ ε j → 0`. -/
theorem perturbed_lift_estimate {e : ℝ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (hp : 3 ≤ p) (hcrit : Critical e V) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (hu : Normalized (rows V) u i₀)
    (C : CoverFamily V c₀ i₀ u) (T_cov : CoverTransport C)
    {E : ℕ → ℂ → Fin p → ℂ × ℂ} {f_j : ℕ → ℂ → ℂ} {R_seq ε : ℕ → ℝ}
    (hR_gt : ∀ j, 1 < R_seq j) (hε_pos : ∀ j, 0 < ε j) (hε_t : Tendsto ε atTop (𝓝 0))
    (hE_d : ∀ j, DifferentiableOn ℂ (E j) (ball 0 (R_seq j)))
    (hE_bd : ∀ j z, ‖z‖ ≤ 1 → ∀ i, ‖E j z i‖ ≤ ε j)
    (hE_sym : ∀ j z, ‖z‖ < R_seq j → E j (conj z) = fun i => (conj (E j z i).1, conj (E j z i).2))
    (hf_d : ∀ j, DifferentiableOn ℂ (f_j j) (ball 0 (R_seq j)))
    (hf_sym : ∀ j z, ‖z‖ < R_seq j → f_j j (conj z) = conj (f_j j z))
    (hf_lim : TendstoLocallyUniformlyOn f_j (fun z => det (values c₀ z) (u z)) atTop D)
    (hf_av : ∃ r_av : ℝ, r_av < 1 ∧ ∀ᶠ j in atTop, ∀ z, r_av < ‖z‖ → ‖z‖ < R_seq j →
      f_j j z ∉ punctureSet V c₀ i₀ z (E j z)) :
    ∃ (r₁ C_53 : ℝ) (w_ext : ℂ → ℂ),
      C.r₀ < r₁ ∧ r₁ < 1 ∧ 0 < C_53 ∧
      (∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z) ∧
      (∃ R_e : ℝ, 1 < R_e ∧ DifferentiableOn ℂ w_ext {z | r₁ < ‖z‖ ∧ ‖z‖ < R_e} ∧
        (∀ z, r₁ < ‖z‖ → ‖z‖ < R_e → w_ext (conj z) = conj (w_ext z)) ∧
        (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_ext ζ‖ = 1)) ∧
      ∀ᶠ j in atTop, ∃ R_j' : ℝ, 1 < R_j' ∧ R_j' ≤ R_seq j ∧
        ∃ w_j H_j : ℂ → ℂ,
          DifferentiableOn ℂ w_j {z | r₁ < ‖z‖ ∧ ‖z‖ < R_j'} ∧
          (∀ z, r₁ < ‖z‖ → ‖z‖ < R_j' → w_j z ∈ C.G z (E j z) ∧ C.π z (E j z) (w_j z) = f_j j z) ∧
          (∀ z, r₁ < ‖z‖ → ‖z‖ < R_j' → w_j (conj z) = conj (w_j z)) ∧
          DifferentiableOn ℂ H_j (ball 0 1) ∧
          H_j 0 = 1 ∧
          (∀ z ∈ ball (0 : ℂ) 1, 0 < (H_j z).re) ∧
          (∀ z, r₁ < ‖z‖ → ‖z‖ < 1 →
            ‖w_j z - w_ext z‖ + (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖ ≤
              C_53 * ε j * (1 + ‖H_j z‖)) := by
  let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
  obtain ⟨r_av, hr_av_lt, hfav⟩ := hf_av
  let r_w : ℝ := (max C.r₀ (max r_av (Real.exp (-T_cov.s₁ / 2))) + 1) / 2
  have hm_lt : max C.r₀ (max r_av (Real.exp (-T_cov.s₁ / 2))) < 1 :=
    max_lt C.hr₀_lt (max_lt hr_av_lt (Real.exp_lt_one_iff.mpr (by linarith [T_cov.hs₁])))
  have hr_w_gt : C.r₀ < r_w := by
    have hle : C.r₀ ≤ max C.r₀ (max r_av (Real.exp (-T_cov.s₁ / 2))) := le_max_left _ _
    dsimp only [r_w]; linarith
  have hr_w_lt : r_w < 1 := by
    dsimp only [r_w]; linarith
  have hr_w_av : r_av < r_w := by
    have hle : r_av ≤ max C.r₀ (max r_av (Real.exp (-T_cov.s₁ / 2))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [r_w]; linarith
  have hr_w_log : Real.exp (-T_cov.s₁ / 2) < r_w := by
    have hle : Real.exp (-T_cov.s₁ / 2) ≤ max C.r₀ (max r_av (Real.exp (-T_cov.s₁ / 2))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [r_w]; linarith
  -- Proposition 5.2 gives `w_ext` with `n_w < k` and `M / w_ext` winding `d = k - n_w ≥ 1`.
  obtain ⟨w_ext, r₁_e, R_e, k, n_w, _, _, hr₁e_gt, hr₁e_lt, hR_e_gt, hnw_lt,
    _, _, _, _, _, _, _, _, hwe_d, hwe_eq, hwe_sym, hwe_ne, hwe_T, hwe_wind, hwind_M⟩ :=
    critical_lift_reflection hp hcrit hsep hc hu C hr_w_gt hr_w_lt
  have hr₁e_pos : 0 < r₁_e := (C.hr₀.trans hr_w_gt).trans hr₁e_gt
  have hM_props := CoverFamily.deriv_pi_w_props C
  let M : ℂ → ℂ := fun z => (deriv (C.π z 0) (C.w z))⁻¹
  let M_rat : ℂ → ℂ := fun z => M z / w_ext z
  have hMr_d : DifferentiableOn ℂ M_rat {z | r₁_e < ‖z‖ ∧ ‖z‖ < 1} :=
    (hM_props.1.mono fun z (hz : z ∈ {w : ℂ | r₁_e < ‖w‖ ∧ ‖w‖ < 1}) => ⟨(hr_w_gt.trans hr₁e_gt).trans hz.1, hz.2⟩).div
      (hwe_d.mono fun z (hz : z ∈ {w : ℂ | r₁_e < ‖w‖ ∧ ‖w‖ < 1}) => ⟨hz.1, hz.2.trans hR_e_gt⟩)
      (fun z hz => hwe_ne z hz.1 (hz.2.trans hR_e_gt))
  have hMr_ne : ∀ z, r₁_e < ‖z‖ → ‖z‖ < 1 → M_rat z ≠ 0 := fun z h1 h2 =>
    div_ne_zero (hM_props.2.1 z ((hr_w_gt.trans hr₁e_gt).trans h1) h2) (hwe_ne z h1 (h2.trans hR_e_gt))
  have hMr_sym : ∀ z, r₁_e < ‖z‖ → ‖z‖ < 1 → M_rat (conj z) = conj (M_rat z) := fun z h1 h2 => by
    change M (conj z) / w_ext (conj z) = conj (M z / w_ext z)
    rw [map_div₀]
    have hMs : M (conj z) = conj (M z) := hM_props.2.2 z ((hr_w_gt.trans hr₁e_gt).trans h1) h2
    rw [hMs, hwe_sym z h1 (h2.trans hR_e_gt)]
  let r_f : ℝ := (r₁_e + 1) / 2
  have hrf_1 : r₁_e < r_f := by dsimp only [r_f]; linarith
  have hrf_2 : r_f < 1 := by dsimp only [r_f]; linarith
  obtain ⟨d, L_neg, L_pos, hd_wind, hLp_d, hLp_ne, hLn_d, hLn_ne, hLn_lim, hL_fac, hL_real⟩ :=
    wiener_hopf_factor hr₁e_pos hrf_1 hrf_2 hMr_d hMr_ne
  obtain ⟨hLp_sym, hLn_sym⟩ := hL_real hMr_sym
  -- Prove `d = k - n_w ≥ 1` by computing the winding of `M / w_ext` on `C(0, r_f)`.
  have hd_ge_1 : 1 ≤ d := by
    have hwe_w_rf : (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r_f), deriv w_ext ζ / w_ext ζ) = (n_w : ℂ) := by
      have hld : DifferentiableOn ℂ (fun ζ => deriv w_ext ζ / w_ext ζ) {z | r₁_e < ‖z‖ ∧ ‖z‖ < R_e} :=
        ((hwe_d.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))).deriv.differentiableOn).div hwe_d (fun z hz => hwe_ne z hz.1 hz.2)
      rw [← hwe_wind]; congr 1
      exact circleIntegral_eq_of_annulus hr₁e_pos.le hrf_1 hrf_2.le hR_e_gt hld
    have hM_w_rf := hwind_M r_f ⟨(hr_w_gt.trans hr₁e_gt).trans hrf_1, hrf_2⟩
    have hdiff_w : (d : ℂ) = (k : ℂ) - (n_w : ℂ) := by
      rw [← hd_wind, ← hM_w_rf, ← hwe_w_rf, ← mul_sub]; congr 1
      have hpt : ∀ ζ ∈ sphere (0 : ℂ) r_f,
          deriv M_rat ζ / M_rat ζ = deriv M ζ / M ζ - deriv w_ext ζ / w_ext ζ := fun ζ hζ => by
        have hζn : ‖ζ‖ = r_f := mem_sphere_zero_iff_norm.mp hζ
        have h1' : r₁_e < ‖ζ‖ := hζn.symm ▸ hrf_1
        have h2' : ‖ζ‖ < 1 := hζn.symm ▸ hrf_2
        have hdM := (hM_props.1.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨(hr_w_gt.trans hr₁e_gt).trans h1', h2'⟩)).hasDerivAt
        have hdw := (hwe_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h1', h2'.trans hR_e_gt⟩)).hasDerivAt
        have hM0 := hM_props.2.1 ζ ((hr_w_gt.trans hr₁e_gt).trans h1') h2'
        have hw0 := hwe_ne ζ h1' (h2'.trans hR_e_gt)
        have hdmr : deriv M_rat ζ = (deriv M ζ * w_ext ζ - M ζ * deriv w_ext ζ) / w_ext ζ ^ 2 :=
          (hdM.div hdw hw0).deriv
        dsimp only [M_rat]; rw [hdmr]
        have hM0' : M ζ ≠ 0 := hM0
        field_simp [hM0', hw0]
      have hci1 : CircleIntegrable (fun ζ => deriv M ζ / M ζ) 0 r_f :=
        ((((hM_props.1.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))).deriv.continuousOn).div hM_props.1.continuousOn
          fun z hz => hM_props.2.1 z hz.1 hz.2).mono fun z hz =>
            ⟨(hr_w_gt.trans hr₁e_gt).trans (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hrf_1),
             by rw [mem_sphere_zero_iff_norm.mp hz]; exact hrf_2⟩).circleIntegrable (hr₁e_pos.trans hrf_1).le
      have hci2 : CircleIntegrable (fun ζ => deriv w_ext ζ / w_ext ζ) 0 r_f :=
        ((((hwe_d.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))).deriv.continuousOn).div hwe_d.continuousOn
          fun z hz => hwe_ne z hz.1 hz.2).mono fun z hz => by
            have hzn : ‖z‖ = r_f := mem_sphere_zero_iff_norm.mp hz
            exact ⟨hzn.symm ▸ hrf_1, (hzn.symm ▸ hrf_2).trans hR_e_gt⟩).circleIntegrable (hr₁e_pos.trans hrf_1).le
      rw [circleIntegral.integral_congr (hr₁e_pos.trans hrf_1).le hpt, circleIntegral.integral_sub hci1 hci2]
    have hd_int : d = k - n_w := by exact_mod_cast hdiff_w
    omega
  -- Define `J(z) = (L_neg z * L_neg_inv z)⁻¹` and `Q(z) = z^d * L_pos z / L_neg_inv z`.
  let Lp_n : ℂ → ℂ := fun z => if z = 0 then 1 else L_neg z⁻¹
  have hr₁e_inv : 1 < r₁_e⁻¹ := (one_lt_inv₀ hr₁e_pos).mpr hr₁e_lt
  have hLpn_d : DifferentiableOn ℂ Lp_n (ball 0 r₁_e⁻¹) :=
    differentiableOn_inv_at_zero hr₁e_pos hLn_d hLn_lim
  have hLpn_ne : ∀ z ∈ ball (0 : ℂ) r₁_e⁻¹, Lp_n z ≠ 0 := fun z hz => by
    dsimp only [Lp_n]; split_ifs with h0
    · exact one_ne_zero
    · exact hLn_ne z⁻¹ (by
        rw [norm_inv]
        have hzl : ‖z‖ < r₁_e⁻¹ := mem_ball_zero_iff.mp hz
        exact (lt_inv_comm₀ hr₁e_pos (norm_pos_iff.mpr h0)).mpr hzl)
  let J : ℂ → ℂ := fun z => (L_neg z * Lp_n z)⁻¹
  let Q : ℂ → ℂ := fun z => z ^ d * (L_pos z / Lp_n z)
  let R_a : ℝ := min R_e r₁_e⁻¹
  have hR_a_gt : 1 < R_a := lt_min hR_e_gt hr₁e_inv
  have hJ_d : DifferentiableOn ℂ J {z | r₁_e < ‖z‖ ∧ ‖z‖ < R_a} :=
    ((hLn_d.mono fun z (hz : z ∈ {z : ℂ | r₁_e < ‖z‖ ∧ ‖z‖ < R_a}) => hz.1).mul
      (hLpn_d.mono fun z (hz : z ∈ {z : ℂ | r₁_e < ‖z‖ ∧ ‖z‖ < R_a}) => mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_right _ _)))).inv
      fun z hz => mul_ne_zero (hLn_ne z hz.1) (hLpn_ne z (mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_right _ _))))
  have hJ_ne : ∀ z, r₁_e < ‖z‖ → ‖z‖ < R_a → J z ≠ 0 := fun z h1 h2 =>
    inv_ne_zero (mul_ne_zero (hLn_ne z h1) (hLpn_ne z (mem_ball_zero_iff.mpr (h2.trans_le (min_le_right _ _)))))
  have hJ_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → (J ζ).im = 0 ∧ 0 < (J ζ).re := fun ζ hζ => by
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; norm_num)
    have hinv_c : ζ⁻¹ = conj ζ := by
      have : ζ * conj ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
      exact (eq_inv_of_mul_eq_one_right this).symm
    have heq : L_neg ζ * Lp_n ζ = ((‖L_neg ζ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [Lp_n]; rw [ite_eq_right hζ0, hinv_c, hLn_sym ζ (by rw [hζ]; exact hr₁e_lt),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpos : 0 < ‖L_neg ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hLn_ne ζ (by rw [hζ]; exact hr₁e_lt)))
    dsimp only [J]; rw [heq, ← Complex.ofReal_inv]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact inv_pos.mpr hpos⟩
  have hQ_d : DifferentiableOn ℂ Q (ball 0 1) := by
    have hd_zd : DifferentiableOn ℂ (fun z : ℂ => z ^ d) (ball 0 1) := by
      have heq : (fun z : ℂ => z ^ d) = fun z => z ^ d.toNat := by
        ext z; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [heq]; exact differentiableOn_id.pow d.toNat
    exact hd_zd.mul
      (hLp_d.div (hLpn_d.mono (ball_subset_ball hr₁e_inv.le)) fun z hz => hLpn_ne z (ball_subset_ball hr₁e_inv.le hz))
  have hQ_0 : Q 0 = 0 := by
    dsimp only [Q]; rw [zero_zpow d (by omega), zero_mul]
  have hQ_ne : ∀ z, r₁_e < ‖z‖ → ‖z‖ < 1 → Q z ≠ 0 := fun z h1 h2 =>
    mul_ne_zero (zpow_ne_zero d (norm_pos_iff.mp (hr₁e_pos.trans h1)))
      (div_ne_zero (hLp_ne z (mem_ball_zero_iff.mpr h2)) (hLpn_ne z (mem_ball_zero_iff.mpr (h2.trans hr₁e_inv))))
  -- Fix matching radii `r_a < r < r_b < r₁ < 1`.
  let r_a : ℝ := (r₁_e + 1) / 2
  let r : ℝ := (r_a + 1) / 2
  let r_b : ℝ := (r + 1) / 2
  let r₁ : ℝ := (r_b + 1) / 2
  have hr_a_gt : r₁_e < r_a := by dsimp only [r_a]; linarith
  have h1 : r_a < r := by dsimp only [r, r_a]; linarith
  have h2 : r < r_b := by dsimp only [r_b, r, r_a]; linarith
  have h3 : r_b < 1 := by dsimp only [r_b, r, r_a]; linarith
  have hr₁_lo : r < r₁ := by dsimp only [r₁, r_b, r, r_a]; linarith
  have hr₁_hi : r₁ < 1 := by dsimp only [r₁, r_b, r, r_a]; linarith
  have hr_a_pos : 0 < r_a := hr₁e_pos.trans hr_a_gt
  have hlog_ra : |Real.log r_a| < T_cov.s₁ / 2 := by
    rw [abs_of_neg (Real.log_neg hr_a_pos (by linarith))]
    have := Real.log_lt_log (Real.exp_pos _) (hr_w_log.trans (hr₁e_gt.trans hr_a_gt))
    rw [Real.log_exp] at this; linarith
  -- Apply `perturbed_lift_inner` on `(r_a, r_b)` and `perturb_wiener_step`.
  obtain ⟨r₁', r₂', ρ_W, B_W, ε_E, ε_f, L_E, δ_loc, W,
    hr₁'_gt, hr₁'_lt, hr₂'_gt, hr₂'_lt, hρ_W, hBW_nn, hε_E, _, hε_f, hL_E, _,
    _, hW_d, hW_bd, _, hW_base, hW_der, _, _, hinner⟩ :=
    CoverFamily.perturbed_lift_inner C hu ((hr_w_gt.trans hr₁e_gt).trans hr_a_gt) (h1.trans h2) h3
  have hQ_eq : ∀ z, r_a < ‖z‖ → ‖z‖ < r_b → J z * (deriv (fun y => W (z, y)) (f z) / w_ext z) = Q z := fun z hz1 hz2 => by
    have h1' : r₁_e < ‖z‖ := hr_a_gt.trans hz1
    have h2' : ‖z‖ < 1 := hz2.trans h3
    rw [hW_der z (hr₁'_lt.trans hz1) (hz2.trans hr₂'_gt)]
    change J z * M_rat z = Q z
    rw [hL_fac z h1' h2']; dsimp only [J, Q]
    have hln0 := hLn_ne z h1'
    have hlpn0 := hLpn_ne z (mem_ball_zero_iff.mpr (h2'.trans hr₁e_inv))
    field_simp [hln0, hlpn0]
  let C_F : ℝ := T_cov.K₁ / (2 * T_cov.s₁)
  have hC_F : 0 ≤ C_F := by have := T_cov.hK₁; have := T_cov.hs₁; positivity
  have hf_ball : DifferentiableOn ℂ f (ball 0 1) :=
    ((values_diff c₀).differentiableOn.fst.mul hu.diff.snd).sub
      ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
  obtain ⟨α_max, C_53, hα_max, hC_53, hstep⟩ := perturb_wiener_step
    hr_a_pos h1 h2 h3 hR_a_gt hr₁_lo hr₁_hi hρ_W hBW_nn hL_E hC_F
    hf_ball
    (hW_d.mono fun q hq => ⟨⟨hr₁'_lt.trans hq.1.1, hq.1.2.trans hr₂'_gt⟩, hq.2⟩)
    (fun q hq1 hq2 => hW_bd q ⟨hr₁'_lt.trans hq1.1, hq1.2.trans hr₂'_gt⟩ hq2)
    (fun z z1 z2 => (hW_base z (hr₁'_lt.trans z1) (z2.trans hr₂'_gt)).trans (hwe_eq z (hr_a_gt.trans z1) (z2.trans h3)).symm)
    (hwe_d.mono fun z hz => ⟨hr_a_gt.trans hz.1, hz.2.trans_le (min_le_left _ _)⟩)
    (fun z z1 z2 => hwe_ne z (hr_a_gt.trans z1) (z2.trans_le (min_le_left _ _)))
    hwe_T (hJ_d.mono fun z (hz : z ∈ {w : ℂ | r_a < ‖w‖ ∧ ‖w‖ < R_a}) => ⟨hr_a_gt.trans hz.1, hz.2⟩) (fun z z1 z2 => hJ_ne z (hr_a_gt.trans z1) z2) hJ_T
    hQ_d hQ_0 (fun z z1 z2 => hQ_ne z (hr_a_gt.trans z1) z2) hQ_eq
  -- Eventual smallness of `ε j` and `sup_{closedBall 0 r_b} ‖f_j j - f‖`.
  have hKc_b : IsCompact (closedBall (0 : ℂ) r_b) := isCompact_closedBall 0 r_b
  have hsub_D : closedBall (0 : ℂ) r_b ⊆ D := closedBall_subset_ball h3
  let s₁_a := (r_a + r) / 2; let s₂_a := (r + r_b) / 2
  let C_ann : ℝ := s₂_a / (s₂_a - r) + s₁_a / (r - s₁_a)
  have hC_ann : 0 < C_ann := by
    dsimp only [C_ann]
    have h1' : 0 < s₂_a - r := by dsimp only [s₂_a]; linarith
    have h2' : 0 < r - s₁_a := by dsimp only [s₁_a]; linarith
    have h3' : 0 < s₁_a := by dsimp only [s₁_a]; linarith
    have h4' : 0 < s₂_a := by dsimp only [s₂_a]; linarith
    positivity
  let δ_f_unif : ℝ := min (min ε_f (ρ_W / 4)) (α_max / (2 * C_ann))
  have hδ_f_unif : 0 < δ_f_unif := lt_min (lt_min hε_f (by positivity)) (by positivity)
  have hev_f : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) r_b, ‖f_j j z - f z‖ < δ_f_unif :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc_b |>.mp (hf_lim.mono hsub_D) |>
      Metric.tendstoUniformlyOn_iff.mp) δ_f_unif hδ_f_unif |>.mono fun j hj z hz => by
        simpa [dist_eq_norm, norm_sub_rev] using hj z hz
  have hev_ε : ∀ᶠ j in atTop, ε j ≤ min ε_E (min (T_cov.s₁ / 4) 1) :=
    hε_t.eventually (Iic_mem_nhds (lt_min hε_E (lt_min (by linarith [T_cov.hs₁]) one_pos)))
  refine ⟨r₁, C_53, w_ext, ((hr_w_gt.trans hr₁e_gt).trans hr_a_gt).trans (h1.trans hr₁_lo), hr₁_hi, hC_53,
    fun z z1 z2 => hwe_eq z (hr_a_gt.trans ((h1.trans hr₁_lo).trans z1)) z2,
    ⟨R_e, hR_e_gt, hwe_d.mono fun z hz => ⟨hr_a_gt.trans ((h1.trans hr₁_lo).trans hz.1), hz.2⟩,
      fun z z1 z2 => hwe_sym z (hr_a_gt.trans ((h1.trans hr₁_lo).trans z1)) z2, hwe_T⟩, ?_⟩
  filter_upwards [hfav, hev_f, hev_ε] with j hfav_j hf_j_u hε_j
  have hε_E_j : ε j ≤ ε_E := hε_j.trans (min_le_left _ _)
  have hε_s_j : ε j ≤ T_cov.s₁ / 4 := hε_j.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_1_j : ε j ≤ 1 := hε_j.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨w_in, hwin_d, hwin_mem, hwin_proj, _, hwin_err, hwin_sym⟩ :=
    hinner (E j) (f_j j) (hε_pos j).le hε_E_j
      ((hE_d j).mono fun z hz => mem_ball_zero_iff.mpr (hz.2.trans (h3.trans (hR_gt j))))
      ((hf_d j).mono fun z hz => mem_ball_zero_iff.mpr (hz.2.trans (h3.trans (hR_gt j))))
      (fun z _ z2 i => hE_bd j z (z2.trans h3).le i)
      (fun z _ z2 => (hf_j_u z (mem_closedBall_zero_iff.mpr z2.le)).le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (fun z _ z2 => hE_sym j z (z2.trans (h3.trans (hR_gt j))))
      (fun z _ z2 => hf_sym j z (z2.trans (h3.trans (hR_gt j))))
  -- Continue `w_in` across `T` using `CoverFamily.perturbed_lift_continue`.
  -- Apply `perturbed_lift_continue` with `r_init := r`!
  have hlog_r : |Real.log r| < T_cov.s₁ / 2 := by
    rw [abs_of_neg (Real.log_neg (hr_a_pos.trans h1) (h2.trans h3))]
    have := Real.log_lt_log (Real.exp_pos _) (hr_w_log.trans ((hr₁e_gt.trans hr_a_gt).trans h1))
    rw [Real.log_exp] at this; linarith
  -- Notice `E j` is bounded by `ε j ≤ T_cov.s₁ / 4` on `‖z‖ ≤ 1`, so by continuity it stays `< T_cov.s₁ / 2` on `‖z‖ < R_e_j` (`1 < R_e_j ≤ R_seq j`).
  have hE_ext : ∃ R_e_j : ℝ, 1 < R_e_j ∧ R_e_j ≤ R_seq j ∧
      ∀ z : ℂ, ‖z‖ < R_e_j → ∀ i, ‖E j z i‖ < T_cov.s₁ / 2 := by
    let S_E : Set ℂ := {z : ℂ | ‖z‖ < R_seq j ∧ ∀ i, ‖E j z i‖ < T_cov.s₁ / 2}
    have hSE_open : IsOpen S_E :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz1, hz2⟩ => by
        have ho := (isOpen_lt continuous_norm continuous_const).mem_nhds hz1
        have hEc := (hE_d j).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz1))
        have hfor : ∀ᶠ x in 𝓝 z, ∀ i, ‖E j x i‖ < T_cov.s₁ / 2 :=
          Filter.eventually_all.mpr fun i =>
            (((continuous_apply i).continuousAt.comp hEc).norm).eventually (gt_mem_nhds (hz2 i))
        exact Filter.inter_mem ho hfor
    obtain ⟨δ_e, hδ_e, hδ_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hSE_open
      (fun ζ hζ => by
        have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
        exact ⟨by rw [hζn]; exact hR_gt j, fun i => (hE_bd j ζ hζn.le i).trans_lt (hε_s_j.trans_lt (by linarith [T_cov.hs₁]))⟩)
    let R_ej := min (R_seq j) (1 + δ_e / 2)
    refine ⟨R_ej, lt_min (hR_gt j) (by linarith), min_le_left _ _, fun z hz i => ?_⟩
    by_cases h1' : ‖z‖ ≤ 1
    · exact (hE_bd j z h1' i).trans_lt (hε_s_j.trans_lt (by linarith [T_cov.hs₁]))
    · push Not at h1'
      have hzp : 0 < ‖z‖ := by linarith
      let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
      have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
        dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzp.le,
          inv_mul_cancel₀ hzp.ne'])
      have hd : dist z ζ < δ_e := by
        rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
          dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hzp.ne'],
          norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith [hz.trans_le (min_le_right _ _)]
      exact (hδ_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hd⟩)).2 i
  obtain ⟨R_ej, hR_ej_gt, hR_ej_le, hE_ej_bd⟩ := hE_ext
  obtain ⟨R_j', hR_j'_gt, hR_j'_le, w_j, hwj_d, hwj_eq_in, hwj_mem, hwj_proj, hwj_sym⟩ :=
    CoverFamily.perturbed_lift_continue C T_cov hr_a_pos h1 (h2.trans h3) hR_ej_gt hlog_ra hlog_r
      ((hE_d j).mono fun z hz => mem_ball_zero_iff.mpr (hz.2.trans_le hR_ej_le))
      (fun z _ z2 i => hE_ej_bd z z2 i)
      (fun z _ z2 => hE_sym j z (z2.trans_le hR_ej_le))
      ((hf_d j).mono fun z hz => mem_ball_zero_iff.mpr (hz.2.trans_le hR_ej_le))
      (fun z _ z2 => hf_sym j z (z2.trans_le hR_ej_le))
      (fun z z1 z2 => hfav_j z (hr_w_av.trans ((hr₁e_gt.trans hr_a_gt).trans z1)) (z2.trans_le hR_ej_le))
      hwin_d hwin_mem hwin_proj hwin_sym
  -- Boundary bound `‖w_j ζ‖ ≤ 1 + C_F * ε j` on `T` via `Bounded.lipschitz`!
  have hwj_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_j ζ‖ ≤ 1 + C_F * ε j := fun ζ hζ => by
    have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr hζ
    let tζ : Param p := mkParam 0 ζ (E j ζ)
    have htζ_norm : ‖tζ‖ ≤ ε j := by
      rw [pi_norm_le_iff_of_nonneg (hε_pos j).le]; intro k; unfold tζ mkParam
      by_cases hk : k.val = 0
      · simp [hk, hζ, (hε_pos j).le]
      · simp only [hk, ↓reduceDIte]; split_ifs
        · exact (norm_fst_le _).trans (hE_bd j ζ hζ.le _)
        · exact (norm_snd_le _).trans (hE_bd j ζ hζ.le _)
    have htζ_2s : tζ ∈ ball (0 : Param p) (4 * T_cov.s₁ / 2) :=
      mem_ball_zero_iff.mpr (htζ_norm.trans_lt (hε_s_j.trans_lt (by linarith [T_cov.hs₁])))
    have hG := T_cov.hG_eq ζ hζ_T tζ (ball_subset_ball (by linarith [T_cov.hs₁]) htζ_2s)
    dsimp only [tζ] at hG
    rw [paramZ_mkParam (norm_ne_zero_iff.mp (by rw [hζ]; norm_num)) (by simp [hζ]) (E j ζ), paramE_mkParam] at hG
    obtain ⟨x, hxU, hx_eq⟩ := hG ▸ hwj_mem ζ (by rw [hζ]; exact h1.trans h2 |>.trans h3) (by rw [hζ]; exact hR_j'_gt)
    have hlip := (T_cov.hF ζ hζ_T).lipschitz (ball_subset_closedBall hxU)
      (mem_ball_self (by linarith [T_cov.hs₁])) htζ_2s
      (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp htζ_2s)
    rw [(T_cov.hF ζ hζ_T).base x (ball_subset_closedBall hxU), dist_zero_right, dist_eq_norm] at hlip
    rw [← hx_eq]
    have htri := norm_add_le (T_cov.F ζ tζ x - x) x; rw [sub_add_cancel] at htri
    have hsimp : T_cov.K₁ / (4 * T_cov.s₁ / 2) = C_F := by dsimp only [C_F]; ring
    rw [hsimp] at hlip
    calc ‖T_cov.F ζ tζ x‖ ≤ ‖T_cov.F ζ tζ x - x‖ + ‖x‖ := htri
      _ ≤ C_F * ‖tζ‖ + 1 := add_le_add hlip (mem_ball_zero_iff.mp hxU).le
      _ ≤ C_F * ε j + 1 := add_le_add (mul_le_mul_of_nonneg_left htζ_norm hC_F) le_rfl
      _ = 1 + C_F * ε j := add_comm _ _
  -- Check `α ≤ α_max` and call `perturb_wiener_step`.
  have hα_j : ‖laurentSeq r (fun z => f_j j z - f z) (hr_a_pos.trans h1)
      ⟨r / 2, 1, half_pos (hr_a_pos.trans h1), half_lt_self (hr_a_pos.trans h1), h2.trans h3,
        (((hf_d j).mono (ball_subset_ball (hR_gt j).le)).sub hf_ball).mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩‖ ≤ α_max := by
    have hbd := norm_laurentSeq_le (r₁ := r / 2) (r₂ := 1) (s₁ := s₁_a) (s₂ := s₂_a) (r := r) (B := δ_f_unif)
      (half_pos (hr_a_pos.trans h1)) (by dsimp only [s₁_a]; linarith) (by dsimp only [s₁_a]; linarith)
      (by dsimp only [s₂_a]; linarith) (by dsimp only [s₂_a]; linarith) hδ_f_unif.le
      ((((hf_d j).mono (ball_subset_ball (hR_gt j).le)).sub hf_ball).mono fun z hz => mem_ball_zero_iff.mpr hz.2)
      (fun z _ z2 => (hf_j_u z (mem_closedBall_zero_iff.mpr (z2.trans (by dsimp only [s₂_a]; linarith)))).le)
    refine hbd.trans ?_
    have hle : δ_f_unif ≤ α_max / (2 * C_ann) := min_le_right _ _
    calc δ_f_unif * C_ann ≤ (α_max / (2 * C_ann)) * C_ann := mul_le_mul_of_nonneg_right hle hC_ann.le
      _ = α_max / 2 := by field_simp [hC_ann.ne']
      _ ≤ α_max := by linarith
  obtain ⟨H_j, hHj_d, hHj_0, hHj_re, h53⟩ := hstep (hε_pos j) hε_1_j hR_j'_gt
    ((hf_d j).mono (ball_subset_ball (hR_gt j).le)) hwj_d hα_j
    (fun z _ z2 => (hf_j_u z (mem_closedBall_zero_iff.mpr z2.le)).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (fun z z1 z2 => by rw [hwj_eq_in z z1 z2]; exact hwin_err z z1 z2)
    hwj_T
  exact ⟨R_j', hR_j'_gt, hR_j'_le.trans hR_ej_le, w_j, H_j,
    hwj_d.mono fun z hz => ⟨(h1.trans hr₁_lo).trans hz.1, hz.2⟩,
    fun z z1 z2 => ⟨hwj_mem z ((h1.trans hr₁_lo).trans z1) z2, hwj_proj z ((h1.trans hr₁_lo).trans z1) z2⟩,
    fun z z1 z2 => hwj_sym z ((h1.trans hr₁_lo).trans z1) z2,
    hHj_d, hHj_0, hHj_re, h53⟩

end Boundary12

