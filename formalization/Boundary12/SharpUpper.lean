module

public import Boundary12.RationalWeight
public import Boundary12.ColumnCost
public import Boundary12.Closure
public import Boundary12.Normalize
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 9.3: smooth starlike Cauchy formula, Fejér-kernel rational approximation
with real coefficients, uniform relative-error bound on `T` and `E`, integer rounding
via `ColumnCost.integer_exponential`, and assembly of `Boundary12.critical_sharp_upper`. -/

@[expose] public section

open Metric Set Filter MeasureTheory Polynomial DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

noncomputable section

namespace Boundary12

/-! ### 1. Smooth starlike Cauchy integral formula (`cauchy_starlike_C2`) -/

private theorem hasDerivAt_exp_I_mul_su (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) (Complex.I * ((1 : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  exact h1.cexp.congr_deriv (by simp [mul_comm])

/-- For a `C²` `2π`-periodic positive radial perturbation `Δ`, a holomorphic function `F`
on an open set containing `{s e^{it} | 0 ≤ s ≤ 1 + Δ t}` satisfies Cauchy's integral
formula along `γ₁(t) = (1 + Δ(t)) e^{it}` for every `x ∈ closedBall 0 1`. -/
theorem cauchy_starlike_C2 {Δ : ℝ → ℝ} {Ω_F : Set ℂ} {F : ℂ → ℂ}
    (hΔ_sm : ContDiff ℝ 2 Δ) (hΔ_per : Function.Periodic Δ (2 * Real.pi))
    (hΔ_pos : ∀ t : ℝ, 0 < Δ t)
    (hΩ_open : IsOpen Ω_F)
    (hΩ_sub : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + Δ t),
      (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Ω_F)
    (hF_diff : DifferentiableOn ℂ F Ω_F)
    {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) :
    let γ₁ : ℝ → ℂ := fun t => ((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let γ₁' : ℝ → ℂ := fun t => ((deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
      ((1 + Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    F x = (2 * Real.pi * Complex.I)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x)) * γ₁' t := by
  intro γ₁ γ₁'
  have hΔ_d1 : Differentiable ℝ Δ := hΔ_sm.differentiable (by norm_num)
  have hΔ'_cont : Continuous (deriv Δ) := hΔ_sm.continuous_deriv (by norm_num)
  have hΔ'_d : Differentiable ℝ (deriv Δ) := by
    simpa only [iteratedDeriv_one] using hΔ_sm.differentiable_iteratedDeriv 1 (by norm_num)
  have hΔ'_per : Function.Periodic (deriv Δ) (2 * Real.pi) := fun t => by
    have h1 : HasDerivAt (fun r => Δ (r + 2 * Real.pi)) (deriv Δ (t + 2 * Real.pi)) t := by
      have hcomp := (hΔ_d1 (t + 2 * Real.pi)).hasDerivAt.comp t
        ((hasDerivAt_id t).add_const (2 * Real.pi))
      exact hcomp.congr_deriv (mul_one _)
    have h2 : (fun r => Δ (r + 2 * Real.pi)) = Δ := funext hΔ_per
    rw [h2] at h1
    exact h1.unique (hΔ_d1 t).hasDerivAt
  -- First prove for `x ∈ ball 0 1` by homotopy `s ↦ I(s)`, then pass to `closedBall 0 1` by continuity.
  have hball : ∀ y ∈ ball (0 : ℂ) 1,
      F y = (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - y)) * γ₁' t := fun y hy => by
    let γ : ℝ → ℝ → ℂ := fun s t => ((1 + s * Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let γ_s : ℝ → ℝ → ℂ := fun s t => ((Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let γ_t : ℝ → ℝ → ℂ := fun s t =>
      ((s * deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
      ((1 + s * Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    let γ_st : ℝ → ℝ → ℂ := fun _ t =>
      ((deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
      ((Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    let h : ℂ → ℂ := fun z => F z / (z - y)
    have hγ_s_d : ∀ s t : ℝ, HasDerivAt (fun r => γ r t) (γ_s s t) s := fun s t => by
      have h1 : HasDerivAt (fun r : ℝ => 1 + r * Δ t) (Δ t) s :=
        (((hasDerivAt_id s).mul_const (Δ t)).const_add (1 : ℝ)).congr_deriv (one_mul _)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const _).congr_deriv (by simp [γ_s])
    have hγ_t_d : ∀ s t : ℝ, HasDerivAt (fun r => γ s r) (γ_t s t) t := fun s t => by
      have h1 : HasDerivAt (fun r : ℝ => 1 + s * Δ r) (s * deriv Δ t) t :=
        ((hΔ_d1 t).hasDerivAt.const_mul s).const_add (1 : ℝ)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul (hasDerivAt_exp_I_mul_su t)).congr_deriv
        (by simp [γ_t])
    have hγt_s_d : ∀ s t : ℝ, HasDerivAt (fun r => γ_t r t) (γ_st s t) s := fun s t => by
      have h1 : HasDerivAt (fun r : ℝ => r * deriv Δ t) (deriv Δ t) s :=
        ((hasDerivAt_id s).mul_const (deriv Δ t)).congr_deriv (one_mul _)
      have h2 : HasDerivAt (fun r : ℝ => 1 + r * Δ t) (Δ t) s :=
        (((hasDerivAt_id s).mul_const (Δ t)).const_add (1 : ℝ)).congr_deriv (one_mul _)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const _).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h2).mul_const _) |>.congr_deriv (by simp [γ_st])
    have hγs_t_d : ∀ s t : ℝ, HasDerivAt (fun r => γ_s s r) (γ_st s t) t := fun s t => by
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hΔ_d1 t).hasDerivAt).mul
        (hasDerivAt_exp_I_mul_su t)).congr_deriv (by simp [γ_st])
    let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2) :=
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.mul (hΔ_d1.continuous.comp continuous_snd)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
    have hΩy_open : IsOpen (Ω_F \ {y}) := hΩ_open.sdiff isClosed_singleton
    have hK_sub : K ⊆ (fun q : ℝ × ℝ => γ q.1 q.2) ⁻¹' (Ω_F \ {y}) := fun q hq => by
      have hmem : γ q.1 q.2 ∈ Ω_F := hΩ_sub q.2 (1 + q.1 * Δ q.2)
        ⟨by linarith [mul_nonneg hq.1.1 (hΔ_pos q.2).le],
         by nlinarith [hq.1.2, hΔ_pos q.2]⟩
      have hne : γ q.1 q.2 ≠ y := fun heq => by
        have h1 : 1 ≤ ‖γ q.1 q.2‖ := by
          dsimp only [γ]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [mul_nonneg hq.1.1 (hΔ_pos q.2).le]),
            norm_exp_I_mul, mul_one]
          linarith [mul_nonneg hq.1.1 (hΔ_pos q.2).le]
        have h2 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
        rw [heq] at h1; linarith
      exact ⟨hmem, hne⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := hK_comp.exists_thickening_subset_open (hΩy_open.preimage hγ_cont) hK_sub
    have hmem_δ : ∀ s ∈ Ioo (-δ / 2) (1 + δ / 2), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        γ s t ∈ Ω_F \ {y} := fun s hs t ht => by
      let s0 : ℝ := max 0 (min 1 s)
      have hs0_mem : (s0, t) ∈ K := ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ht⟩
      have hd : dist (s, t) (s0, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa [dist_self] using hδ⟩
        rw [Real.dist_eq, abs_lt]
        by_cases h0 : s ≤ 0
        · have : s0 = 0 := by dsimp only [s0]; rw [min_eq_right (by linarith), max_eq_left h0]
          rw [this]; constructor <;> linarith [hs.1]
        · by_cases h1 : 1 ≤ s
          · have : s0 = 1 := by dsimp only [s0]; rw [min_eq_left h1, max_eq_right (by norm_num)]
            rw [this]; constructor <;> linarith [hs.2]
          · have : s0 = s := by dsimp only [s0]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [this, sub_self]; exact ⟨by linarith, by linarith⟩
      exact hδ_sub (mem_thickening_iff.mpr ⟨(s0, t), hs0_mem, hd⟩)
    let K_big : Set (ℝ × ℝ) := Icc (-δ / 2) (1 + δ / 2) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hKbig_sub : ∀ q ∈ K_big, q ∈ (fun q : ℝ × ℝ => γ q.1 q.2) ⁻¹' (Ω_F \ {y}) := fun q hq => by
      let s0 : ℝ := max 0 (min 1 q.1)
      have hs0_mem : (s0, q.2) ∈ K := ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, hq.2⟩
      have hd : dist q (s0, q.2) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa [dist_self] using hδ⟩
        rw [Real.dist_eq, abs_lt]
        by_cases h0 : q.1 ≤ 0
        · have : s0 = 0 := by dsimp only [s0]; rw [min_eq_right (by linarith), max_eq_left h0]
          rw [this]; constructor <;> linarith [hq.1.1]
        · by_cases h1 : 1 ≤ q.1
          · have : s0 = 1 := by dsimp only [s0]; rw [min_eq_left h1, max_eq_right (by norm_num)]
            rw [this]; constructor <;> linarith [hq.1.2]
          · have : s0 = q.1 := by dsimp only [s0]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [this, sub_self]; exact ⟨by linarith, by linarith⟩
      exact hδ_sub (mem_thickening_iff.mpr ⟨(s0, q.2), hs0_mem, hd⟩)
    have hh_an : AnalyticOnNhd ℂ h (Ω_F \ {y}) :=
      ((hF_diff.analyticOnNhd hΩ_open).mono diff_subset).div
        (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz => sub_ne_zero.mpr hz.2
    let G : ℝ × ℝ → ℂ := fun q =>
      deriv h (γ q.1 q.2) * γ_s q.1 q.2 * γ_t q.1 q.2 + h (γ q.1 q.2) * γ_st q.1 q.2
    have hderiv_cont : ContinuousOn G K_big := by
      have h1 := (hh_an.deriv.differentiableOn.continuousOn).comp hγ_cont.continuousOn hKbig_sub
      have h2 := (hh_an.differentiableOn.continuousOn).comp hγ_cont.continuousOn hKbig_sub
      have hgs : Continuous (fun q : ℝ × ℝ => γ_s q.1 q.2) :=
        (Complex.continuous_ofReal.comp (hΔ_d1.continuous.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
      have hgt : Continuous (fun q : ℝ × ℝ => γ_t q.1 q.2) :=
        ((Complex.continuous_ofReal.comp (continuous_fst.mul (hΔ'_cont.comp continuous_snd))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).add
        ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.mul (hΔ_d1.continuous.comp continuous_snd)))).mul
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
      have hgst : Continuous (fun q : ℝ × ℝ => γ_st q.1 q.2) :=
        ((Complex.continuous_ofReal.comp (hΔ'_cont.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).add
        ((Complex.continuous_ofReal.comp (hΔ_d1.continuous.comp continuous_snd)).mul
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
      exact ((h1.mul hgs.continuousOn).mul hgt.continuousOn).add (h2.mul hgst.continuousOn)
    obtain ⟨M_d, hM_d⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K_big).exists_bound_of_continuousOn hderiv_cont
    let I_fn : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), h (γ s t) * γ_t s t
    have hI_deriv0 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt I_fn 0 s := fun s hs => by
      let F_int : ℝ → ℝ → ℂ := fun r t => h (γ r t) * γ_t r t
      let F'_int : ℝ → ℝ → ℂ := fun r t => G (r, t)
      have hmem_s : Ioo (-δ / 2) (1 + δ / 2) ∈ 𝓝 s :=
        isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1, hδ], by linarith only [hs.2, hδ]⟩
      have hsub_uIoc : uIoc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; exact Ioc_subset_Icc_self
      have hcont_F : ∀ r ∈ Ioo (-δ / 2) (1 + δ / 2), ContinuousOn (F_int r) (Icc 0 (2 * Real.pi)) := fun r hr => by
        have hcr : Continuous (fun t => γ r t) := hγ_cont.comp (continuous_const.prodMk continuous_id)
        have hct : Continuous (fun t => γ_t r t) :=
          ((Complex.continuous_ofReal.comp (continuous_const.mul hΔ'_cont)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add
          ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul hΔ_d1.continuous))).mul
            (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
        exact (hh_an.differentiableOn.continuousOn.comp hcr.continuousOn fun t ht => hmem_δ r hr t ht).mul hct.continuousOn
      have hcont_F' : ContinuousOn (F'_int s) (Icc 0 (2 * Real.pi)) :=
        hderiv_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht => ⟨⟨by linarith only [hs.1, hδ], by linarith only [hs.2, hδ]⟩, ht⟩
      have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F_int r) (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) :=
        Filter.eventually_of_mem hmem_s fun r hr =>
          ((hcont_F r hr).mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc
      have hF_int : IntervalIntegrable (F_int s) volume 0 (2 * Real.pi) :=
        (hcont_F s ⟨by linarith only [hs.1, hδ], by linarith only [hs.2, hδ]⟩).intervalIntegrable_of_Icc (by positivity)
      have hF'_meas : AEStronglyMeasurable (F'_int s) (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) :=
        (hcont_F'.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc
      have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (2 * Real.pi) → ∀ r ∈ Ioo (-δ / 2) (1 + δ / 2),
          ‖F'_int r t‖ ≤ max M_d 0 :=
        Eventually.of_forall fun t ht r hr =>
          (hM_d (r, t) ⟨⟨hr.1.le, hr.2.le⟩, hsub_uIoc ht⟩).trans (le_max_left _ _)
      have h_bound_int : IntervalIntegrable (fun _ : ℝ => max M_d 0) volume 0 (2 * Real.pi) :=
        intervalIntegrable_const
      have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (2 * Real.pi) → ∀ r ∈ Ioo (-δ / 2) (1 + δ / 2),
          HasDerivAt (fun x => F_int x t) (F'_int r t) r :=
        Eventually.of_forall fun t ht r hr => by
          have hh_d := (hh_an (γ r t) (hmem_δ r hr t (hsub_uIoc ht))).differentiableAt.hasDerivAt
          have h1 := hh_d.scomp (𝕜 := ℝ) r (hγ_s_d r t)
          have h2 := h1.mul (hγt_s_d r t)
          exact h2.congr_deriv (by dsimp only [F'_int, G, Function.comp_apply]; simp only [smul_eq_mul]; ring)
      have hstep := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        hmem_s hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
      have hzero_int : ∫ t in (0 : ℝ)..(2 * Real.pi), F'_int s t = 0 := by
        have hftc : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun r => h (γ s r) * γ_s s r) (F'_int s t) t := fun t ht => by
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
          have hh_d := (hh_an (γ s t) (hmem_δ s ⟨by linarith only [hs.1, hδ], by linarith only [hs.2, hδ]⟩ t ht)).differentiableAt.hasDerivAt
          have h1 := hh_d.scomp (𝕜 := ℝ) t (hγ_t_d s t)
          exact (h1.mul (hγs_t_d s t)).congr_deriv (by dsimp only [F'_int, G, Function.comp_apply]; simp only [smul_eq_mul]; ring)
        have hcont' : ContinuousOn (F'_int s) (uIcc (0 : ℝ) (2 * Real.pi)) := by
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          exact hcont_F'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont'.intervalIntegrable]
        have hper_γ : γ s (2 * Real.pi) = γ s 0 := by
          dsimp only [γ]; rw [show Δ (2 * Real.pi) = Δ 0 by simpa using hΔ_per 0]
          rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I]; simp
        have hper_γs : γ_s s (2 * Real.pi) = γ_s s 0 := by
          dsimp only [γ_s]; rw [show Δ (2 * Real.pi) = Δ 0 by simpa using hΔ_per 0]
          rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I]; simp
        rw [hper_γ, hper_γs, sub_self]
      rwa [hzero_int] at hstep
    have hconst : I_fn 1 = I_fn 0 := by
      have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := I_fn) (f' := fun _ => (0 : ℂ)) (C := 0)
        (fun s hs => (hI_deriv0 s hs).hasDerivWithinAt)
        (fun _ _ => by simp)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    have hI0 : (2 * Real.pi * Complex.I)⁻¹ * I_fn 0 = F y := by
      have hci : I_fn 0 = ∮ ζ in C(0, 1), (ζ - y)⁻¹ • F ζ := by
        rw [circleIntegral]
        dsimp only [I_fn]
        congr 1; funext t
        have hγ0 : γ 0 t = circleMap 0 1 t := by simp [γ, circleMap, mul_comm]
        have hγt0 : γ_t 0 t = deriv (circleMap 0 1) t := by
          simp [γ_t, deriv_circleMap, circleMap, mul_comm]
        rw [hγ0, hγt0]; dsimp only [h]; simp [smul_eq_mul, div_eq_mul_inv]; ring
      rw [hci]
      have h0_mem : (0 : ℂ) ∈ Ω_F := by simpa using hΩ_sub 0 0 ⟨le_rfl, by linarith only [hΔ_pos 0]⟩
      have hclosed_sub : closedBall (0 : ℂ) 1 ⊆ Ω_F := fun z hz => by
        by_cases hz0 : z = 0
        · rw [hz0]; exact h0_mem
        · have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
          have h2 := hΩ_sub z.arg ‖z‖ ⟨norm_nonneg z, by linarith only [h1, hΔ_pos z.arg]⟩
          have hze : ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
            simpa only [mul_comm (z.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I z
          rwa [hze] at h2
      have hF_ci := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (c := (0 : ℂ)) (R := 1) (s := ∅) countable_empty (w := y) hy
        (hF_diff.continuousOn.mono hclosed_sub)
        (fun z ⟨hz, _⟩ => hF_diff.differentiableAt (hΩ_open.mem_nhds (hclosed_sub (ball_subset_closedBall hz))))
      rw [hF_ci, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero),
        one_mul]
    rw [← hI0, ← hconst]
    dsimp only [I_fn]
    exact congrArg (fun f : ℝ → ℂ => (2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t)
      (_root_.funext fun t => by simp only [γ, γ_t, γ₁, γ₁', h, one_mul])
  -- Extend from `ball 0 1` to `closedBall 0 1` by continuity!
  by_cases hlt : ‖x‖ < 1
  · exact hball x (mem_ball_zero_iff.mpr hlt)
  · have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hx) (le_of_not_gt hlt)
    let x_n : ℕ → ℂ := fun n => (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * x
    have hxn_lim : Tendsto x_n atTop (𝓝 x) := by
      have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at h1
        exact h1.congr fun n => by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const x
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using h2
    have hxn_ball : ∀ n : ℕ, x_n n ∈ ball (0 : ℂ) 1 := fun n => by
      rw [mem_ball_zero_iff]; dsimp only [x_n]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hx1, mul_one,
        div_lt_one (by positivity)]; linarith
    have hF_lim : Tendsto (fun n => F (x_n n)) atTop (𝓝 (F x)) :=
      ((hF_diff.continuousOn.continuousAt (hΩ_open.mem_nhds (by
        have h := hΩ_sub x.arg 1 ⟨by norm_num, by linarith [hΔ_pos x.arg]⟩
        have hxe : ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (x.arg : ℂ)) = x := by
          simpa only [hx1, Complex.ofReal_one, one_mul, mul_comm (x.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I x
        rwa [hxe] at h))).tendsto.comp hxn_lim)
    have hRHS_lim : Tendsto (fun n => (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x_n n)) * γ₁' t) atTop
        (𝓝 ((2 * Real.pi * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x)) * γ₁' t)) := by
      refine Tendsto.const_mul _ ?_
      have hγ1_cont : Continuous γ₁ :=
        (Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hγ1'_cont : Continuous γ₁' :=
        ((Complex.continuous_ofReal.comp hΔ'_cont).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add
        ((Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      obtain ⟨t_m, _, ht_min⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) (2 * Real.pi))
        ⟨0, le_rfl, by positivity⟩ hΔ_d1.continuous.continuousOn
      have hΔ_min : 0 < Δ t_m := hΔ_pos t_m
      have hden_ge : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ closedBall (0 : ℂ) 1, Δ t_m ≤ ‖γ₁ t - z‖ := fun t ht z hz => by
        have htri := norm_sub_norm_le (γ₁ t) z
        have hγn : ‖γ₁ t‖ = 1 + Δ t := by
          dsimp only [γ₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hΔ_pos t]),
            norm_exp_I_mul, mul_one]
        have hmin : Δ t_m ≤ Δ t := ht_min ht
        linarith only [htri, hγn, hmin, mem_closedBall_zero_iff.mp hz]
      obtain ⟨M_fg, hM_fg⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * Real.pi))
        (((hF_diff.continuousOn.comp hγ1_cont.continuousOn fun t _ =>
          hΩ_sub t (1 + Δ t) ⟨by linarith only [hΔ_pos t], le_rfl⟩)).mul hγ1'_cont.continuousOn)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max M_fg 0 / Δ t_m)
        (Eventually.of_forall fun n => by
          have hc : ContinuousOn (fun t => (F (γ₁ t) / (γ₁ t - x_n n)) * γ₁' t) (Icc 0 (2 * Real.pi)) :=
            (((hF_diff.continuousOn.comp hγ1_cont.continuousOn fun t _ =>
              hΩ_sub t (1 + Δ t) ⟨by linarith only [hΔ_pos t], le_rfl⟩)).div
              (hγ1_cont.continuousOn.sub continuousOn_const) fun t ht =>
                norm_ne_zero_iff.mp (by
                  have hge := hden_ge t ht (x_n n) (ball_subset_closedBall (hxn_ball n))
                  change ‖γ₁ t - x_n n‖ ≠ 0
                  linarith only [hge, hΔ_min])).mul
              hγ1'_cont.continuousOn
          exact (hc.mono (by rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
            measurableSet_uIoc)
        (Eventually.of_forall fun n => Eventually.of_forall fun t ht => by
          rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
          have h1 := hden_ge t (Ioc_subset_Icc_self ht) (x_n n) (ball_subset_closedBall (hxn_ball n))
          have h2 : ‖F (γ₁ t) * γ₁' t‖ ≤ max M_fg 0 := (hM_fg t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
          rw [show (F (γ₁ t) / (γ₁ t - x_n n)) * γ₁' t = (F (γ₁ t) * γ₁' t) / (γ₁ t - x_n n) by ring, norm_div]
          exact div_le_div₀ (le_max_right M_fg 0) h2 hΔ_min h1)
        intervalIntegrable_const
        (Eventually.of_forall fun t ht => by
          rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
          have hne : γ₁ t - x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hden_ge t (Ioc_subset_Icc_self ht) x hx])
          exact (tendsto_const_nhds.div (tendsto_const_nhds.sub hxn_lim) hne).mul tendsto_const_nhds)
    have heq_n : (fun n => F (x_n n)) = fun n => (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x_n n)) * γ₁' t :=
      funext fun n => hball (x_n n) (hxn_ball n)
    rw [heq_n] at hF_lim
    exact tendsto_nhds_unique hF_lim hRHS_lim

/-! ### 2. Fejér polynomial kernel `J_m^0` and integral bound -/

/-- The Fejér-squared polynomial `J_m^0(v) = m⁻² (1 + v + ⋯ + v^{m-1})²`. -/
def fejerPoly (m : ℕ) : Polynomial ℝ :=
  C (((m : ℝ) ^ 2)⁻¹) * (∑ j ∈ Finset.range m, X ^ j) ^ 2

private theorem eval₂_sum_aux {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    eval₂ f x (∑ i ∈ s, g i) = ∑ i ∈ s, eval₂ f x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval₂_add, ih]

private theorem sum_coeff_aux {ι R : Type*} [Semiring R] (s : Finset ι) (g : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private theorem cont_sum_aux {ι α : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem int_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hfn : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t :=
        funext fun t => Finset.sum_insert hi
      have hsum_c : Continuous (fun t => ∑ j ∈ s, f j t) :=
        cont_sum_aux s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
      rw [hfn, Finset.sum_insert hi,
        intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
          (hsum_c.intervalIntegrable a b),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem fejerPoly_natDegree_le (m : ℕ) : (fejerPoly m).natDegree ≤ 2 * m := by
  dsimp only [fejerPoly]
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have hs : (∑ j ∈ Finset.range m, (X : Polynomial ℝ) ^ j).natDegree ≤ m := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    exact (natDegree_X_pow_le j).trans (Finset.mem_range.mp hj).le
  omega

theorem atC_fejerPoly_one {m : ℕ} (hm : 1 ≤ m) : atC (fejerPoly m) 1 = 1 := by
  dsimp only [atC, fejerPoly]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sum_aux, eval₂_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.coe_algebraMap]
  push_cast; field_simp [hm0]

theorem norm_atC_fejerPoly_le {m : ℕ} (hm : 1 ≤ m) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖atC (fejerPoly m) v‖ ≤ 1 ∧
    (v ≠ 1 → ‖atC (fejerPoly m) v‖ ≤ 4 / ((m : ℝ) ^ 2 * ‖1 - v‖ ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hev : atC (fejerPoly m) v = (((m : ℝ) ^ 2)⁻¹ : ℂ) * (∑ j ∈ Finset.range m, v ^ j) ^ 2 := by
    dsimp only [atC, fejerPoly]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sum_aux, eval₂_X, Complex.coe_algebraMap]
    push_cast; rfl
  have hnorm_c : ‖(((m : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((m : ℝ) ^ 2)⁻¹ := by
    simp [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hev, norm_mul, norm_pow, hnorm_c]
  constructor
  · have hs : ‖∑ j ∈ Finset.range m, v ^ j‖ ≤ (m : ℝ) := by
      calc _ ≤ ∑ j ∈ Finset.range m, ‖v ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) hv
        _ = (m : ℝ) := by simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hm_pos)]; linarith
  · intro hne
    have hgeom : (∑ j ∈ Finset.range m, v ^ j) * (v - 1) = v ^ m - 1 := geom_sum_mul v m
    have h1mv : ‖1 - v‖ = ‖v - 1‖ := norm_sub_rev 1 v
    have hs : ‖∑ j ∈ Finset.range m, v ^ j‖ ≤ 2 / ‖1 - v‖ := by
      have hpos : 0 < ‖1 - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      rw [le_div_iff₀ hpos, h1mv, ← norm_mul, hgeom]
      calc ‖v ^ m - 1‖ ≤ ‖v ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) hv) norm_one.le
        _ = 2 := by norm_num
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    calc ((m : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range m, v ^ j‖ ^ 2
        ≤ ((m : ℝ) ^ 2)⁻¹ * (2 / ‖1 - v‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 / ((m : ℝ) ^ 2 * ‖1 - v‖ ^ 2) := by
          have hp : ‖1 - v‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)).ne'
          field_simp [hm_pos.ne', hp]; ring

/-- Elementary integral bound `∫₀^{2π} η² / (η + circDist s t)³ ds ≤ 2π`. -/
theorem integral_eta_sq_div_eta_add_dist_cube {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), η ^ 2 / (η + circDist s t) ^ 3 ≤ Real.pi := by
  have hcont : Continuous (fun s => η ^ 2 / (η + circDist s t) ^ 3) :=
    continuous_const.div ((continuous_const.add (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm)).pow 3)
      fun s => pow_ne_zero 3 (by linarith [circDist_nonneg s t])
  have hdom : Continuous (fun s => η / (η + circDist s t) ^ 2) :=
    continuous_const.div ((continuous_const.add (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm)).pow 2)
      fun s => pow_ne_zero 2 (by linarith [circDist_nonneg s t])
  have hpt : ∀ s : ℝ, η ^ 2 / (η + circDist s t) ^ 3 ≤ η / (η + circDist s t) ^ 2 := fun s => by
    have hp : 0 < η + circDist s t := by linarith only [hη, circDist_nonneg s t]
    have hη_le_d : η ≤ η + circDist s t := by linarith only [circDist_nonneg s t]
    rw [div_le_div_iff₀ (pow_pos hp 3) (pow_pos hp 2)]
    calc η ^ 2 * (η + circDist s t) ^ 2
        = η * (η * (η + circDist s t) ^ 2) := by ring
      _ ≤ η * ((η + circDist s t) * (η + circDist s t) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le_d (sq_nonneg _)) hη.le
      _ = η * (η + circDist s t) ^ 3 := by ring
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hcont.intervalIntegrable _ _) (hdom.intervalIntegrable _ _) fun s _ => hpt s
  have heq : (fun s => η / (η + circDist s t) ^ 2) = fun s => η * (1 / (η + circDist s t) ^ 2) := by
    funext s; ring
  rw [heq, intervalIntegral.integral_const_mul] at hm
  calc ∫ s in (0 : ℝ)..(2 * Real.pi), η ^ 2 / (η + circDist s t) ^ 3
      ≤ η * (Real.pi / η) := hm.trans (mul_le_mul_of_nonneg_left (integral_inv_circDist_shift_sq_le hη t) hη.le)
    _ = Real.pi := by field_simp [hη.ne']

/-! ### 3. Real polynomial numerator `P_R` via algebraic division by `(X - C ξ)` -/

/-- For a polynomial `Φ : ℂ[X]` of degree `≤ d` vanishing at `ξ`,
`Φ(x) / (ξ - x) = ∑_{r < d} q_r(Φ, ξ) x^r`. -/
private theorem poly_div_sub_eq {Φ : Polynomial ℂ} {d : ℕ} {ξ : ℂ}
    (hdeg : Φ.natDegree ≤ d) (hzero : Φ.eval ξ = 0) (x : ℂ) :
    Φ.eval x = (ξ - x) * ∑ r ∈ Finset.range d,
      (-(∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r))) * x ^ r := by
  have hev : ∀ y : ℂ, Φ.eval y = ∑ k ∈ Finset.range (d + 1), Φ.coeff k * y ^ k := fun y =>
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) y
  have hsub : Φ.eval x = ∑ k ∈ Finset.range (d + 1), Φ.coeff k * (x ^ k - ξ ^ k) := by
    rw [show Φ.eval x = Φ.eval x - Φ.eval ξ by rw [hzero, sub_zero], hev x, hev ξ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hgeom : ∀ k : ℕ, x ^ k - ξ ^ k = (x - ξ) * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hshift : ∑ r ∈ Finset.range k, ξ ^ (k - r) * x ^ r =
          ξ * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r < k := Finset.mem_range.mp hr
        rw [show k - r = (k - 1 - r) + 1 by omega, pow_succ]; ring
      rw [hshift]
      calc x ^ (k + 1) - ξ ^ (k + 1)
          = ξ * (x ^ k - ξ ^ k) + (x - ξ) * x ^ k := by ring
        _ = ξ * ((x - ξ) * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r) + (x - ξ) * x ^ k := by rw [ih]
        _ = (x - ξ) * (ξ * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r + x ^ k) := by ring
  rw [hsub]; simp_rw [hgeom]
  have hswap : ∑ k ∈ Finset.range (d + 1), Φ.coeff k * ((x - ξ) * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r) =
      (x - ξ) * ∑ r ∈ Finset.range d, (∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r)) * x ^ r := by
    simp_rw [← mul_assoc, mul_comm (Φ.coeff _) (x - ξ), mul_assoc, ← Finset.mul_sum]
    congr 1
    calc ∑ k ∈ Finset.range (d + 1), Φ.coeff k * ∑ r ∈ Finset.range k, ξ ^ (k - 1 - r) * x ^ r
        = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range d,
            if r < k then Φ.coeff k * ξ ^ (k - 1 - r) * x ^ r else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hsub_f : (Finset.range d).filter (· < k) = Finset.range k := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]
            have := Finset.mem_range.mp hk; omega
          rw [hsub_f]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1),
            if r < k then Φ.coeff k * ξ ^ (k - 1 - r) * x ^ r else 0 := Finset.sum_comm
      _ = ∑ r ∈ Finset.range d, (∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r)) * x ^ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          have hsub_f : (Finset.range (d + 1)).filter (r < ·) = Finset.Icc (r + 1) d := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hsub_f]
  rw [hswap]
  have hneg : -(∑ r ∈ Finset.range d, (∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r)) * x ^ r) =
      ∑ r ∈ Finset.range d, (-(∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r))) * x ^ r := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  calc (x - ξ) * ∑ r ∈ Finset.range d, (∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r)) * x ^ r
      = (ξ - x) * (-(∑ r ∈ Finset.range d, (∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r)) * x ^ r)) := by ring
    _ = (ξ - x) * ∑ r ∈ Finset.range d, (-(∑ k ∈ Finset.Icc (r + 1) d, Φ.coeff k * ξ ^ (k - 1 - r))) * x ^ r := by
        rw [hneg]

/-- Construct the real polynomial numerator `P_R : ℝ[X]` of degree `≤ max deg Q_* (deg P_* + 2 m)`
representing the rational approximant `R(x) = P_R(x) / Q_*(x)` from §9.3 Step 1. -/
theorem exists_real_approximant {Δ : ℝ → ℝ} {Ω_F : Set ℂ} {F : ℂ → ℂ}
    {P_star Q_star : Polynomial ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hΔ_sm : ContDiff ℝ 2 Δ) (hΔ_per : Function.Periodic Δ (2 * Real.pi))
    (hΔ_even : ∀ t : ℝ, Δ (-t) = Δ t)
    (hΔ_pos : ∀ t : ℝ, 0 < Δ t)
    (hΩ_open : IsOpen Ω_F)
    (hΩ_sub : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + Δ t),
      (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Ω_F)
    (hF_diff : DifferentiableOn ℂ F Ω_F)
    (hF_real : ∀ t : ℝ, F (conj (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
      conj (F (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))))
    (hP_ne : ∀ t : ℝ, atC P_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0) :
    let γ₁ : ℝ → ℂ := fun t => ((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let γ₁' : ℝ → ℂ := fun t => ((deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
      ((1 + Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    let d := max Q_star.natDegree (P_star.natDegree + 2 * m)
    ∃ P_R : Polynomial ℝ, P_R.natDegree ≤ d ∧
      ∀ x ∈ closedBall (0 : ℂ) 1,
        atC P_R x - F x * atC Q_star x =
          -(2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (F (γ₁ t) / (γ₁ t - x)) *
            ((atC Q_star (γ₁ t) / atC P_star (γ₁ t)) * atC P_star x * atC (fejerPoly m) (x / γ₁ t)) * γ₁' t := by
  intro γ₁ γ₁' d
  have hΔ_d1 : Differentiable ℝ Δ := hΔ_sm.differentiable (by norm_num)
  have hΔ'_cont : Continuous (deriv Δ) := hΔ_sm.continuous_deriv (by norm_num)
  have hγ1_cont : Continuous γ₁ :=
    (Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hγ1'_cont : Continuous γ₁' :=
    ((Complex.continuous_ofReal.comp hΔ'_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add
    ((Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
  have hγ1_ne : ∀ t : ℝ, γ₁ t ≠ 0 := fun t =>
    norm_ne_zero_iff.mp (by
      dsimp only [γ₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hΔ_pos t]),
        norm_exp_I_mul, mul_one]; linarith [hΔ_pos t])
  -- The polynomial `Φ ξ` in `ℂ[X]`.
  let Pℂ : Polynomial ℂ := P_star.map (algebraMap ℝ ℂ)
  let Qℂ : Polynomial ℂ := Q_star.map (algebraMap ℝ ℂ)
  let Jℂ : Polynomial ℂ := (fejerPoly m).map (algebraMap ℝ ℂ)
  let Φ : ℂ → Polynomial ℂ := fun ξ =>
    Polynomial.C (atC P_star ξ) * Qℂ - Polynomial.C (atC Q_star ξ) * Pℂ * Jℂ.comp (Polynomial.C ξ⁻¹ * Polynomial.X)
  have hΦ_deg : ∀ ξ : ℂ, (Φ ξ).natDegree ≤ d := fun ξ => by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_max_left _ _))
    · refine natDegree_mul_le.trans ?_
      have h1 : (Polynomial.C (atC Q_star ξ) * Pℂ).natDegree ≤ P_star.natDegree :=
        (natDegree_C_mul_le _ _).trans natDegree_map_le
      have h2 : (Jℂ.comp (Polynomial.C ξ⁻¹ * Polynomial.X)).natDegree ≤ 2 * m := by
        refine natDegree_comp_le.trans ?_
        have hJ : Jℂ.natDegree ≤ 2 * m := natDegree_map_le.trans (fejerPoly_natDegree_le m)
        have hl : (Polynomial.C ξ⁻¹ * Polynomial.X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
        exact (Nat.mul_le_mul hJ hl).trans_eq (mul_one _)
      exact (Nat.add_le_add h1 h2).trans (le_max_right _ _)
  have hΦ_zero : ∀ ξ : ℂ, ξ ≠ 0 → (Φ ξ).eval ξ = 0 := fun ξ hξ => by
    dsimp only [Φ]
    simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_X, Pℂ, Qℂ, Jℂ, eval_map,
      inv_mul_cancel₀ hξ]
    change atC P_star ξ * atC Q_star ξ - atC Q_star ξ * atC P_star ξ * atC (fejerPoly m) 1 = 0
    rw [atC_fejerPoly_one hm]; ring
  have hΦ_ev : ∀ ξ x : ℂ, ξ ≠ 0 →
      (Φ ξ).eval x = atC P_star ξ * atC Q_star x - atC Q_star ξ * atC P_star x * atC (fejerPoly m) (x / ξ) :=
    fun ξ x _ => by
      dsimp only [Φ]
      simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_X, Pℂ, Qℂ, Jℂ, eval_map, div_eq_inv_mul]
      rfl
  let q_r : ℕ → ℂ → ℂ := fun r ξ =>
    -(∑ k ∈ Finset.Icc (r + 1) d, (Φ ξ).coeff k * ξ ^ (k - 1 - r))
  -- Conjugation symmetry of `Φ` coefficients and `q_r`.
  have hΦ_coeff_conj : ∀ ξ : ℂ, ∀ k : ℕ, (Φ (conj ξ)).coeff k = conj ((Φ ξ).coeff k) := fun ξ k => by
    have hcoeff_real : ∀ (p : Polynomial ℝ) (j : ℕ), ((p.map (algebraMap ℝ ℂ)).coeff j) = ((p.coeff j : ℝ) : ℂ) :=
      fun p j => by simp [coeff_map]
    have hJ_comp : ∀ z : ℂ, Jℂ.comp (Polynomial.C z⁻¹ * Polynomial.X) =
        ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C ((((fejerPoly m).coeff j : ℝ) : ℂ) * z⁻¹ ^ j) * Polynomial.X ^ j :=
      fun z => by
        rw [as_sum_range' Jℂ (2 * m + 1) (Nat.lt_succ_of_le (natDegree_map_le.trans (fejerPoly_natDegree_le m)))]
        simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow,
          ← Polynomial.C_pow]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [Jℂ]; rw [hcoeff_real, Polynomial.C_mul]; ring
    have h1 : ∀ z : ℂ, (Φ z).coeff k =
        atC P_star z * ((Q_star.coeff k : ℝ) : ℂ) -
        atC Q_star z * ∑ i ∈ Finset.range (k + 1),
          ((P_star.coeff i : ℝ) : ℂ) * (((fejerPoly m).coeff (k - i) : ℝ) : ℂ) * z⁻¹ ^ (k - i) := fun z => by
      dsimp only [Φ]
      rw [coeff_sub, coeff_C_mul, hcoeff_real Q_star k]
      congr 1
      rw [mul_assoc, coeff_C_mul]
      congr 1
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff_real P_star i, hJ_comp z, sum_coeff_aux]
      have hterm : ∑ j ∈ Finset.range (2 * m + 1),
          (Polynomial.C ((((fejerPoly m).coeff j : ℝ) : ℂ) * z⁻¹ ^ j) * Polynomial.X ^ j).coeff (k - i) =
          (((fejerPoly m).coeff (k - i) : ℝ) : ℂ) * z⁻¹ ^ (k - i) := by
        simp_rw [coeff_C_mul_X_pow]
        by_cases hle : k - i < 2 * m + 1
        · rw [Finset.sum_ite_eq (Finset.range (2 * m + 1)) (k - i), if_pos (Finset.mem_range.mpr hle)]
        · rw [Finset.sum_ite_eq (Finset.range (2 * m + 1)) (k - i), if_neg (fun h => hle (Finset.mem_range.mp h))]
          have h0 : (fejerPoly m).coeff (k - i) = 0 :=
            coeff_eq_zero_of_natDegree_lt ((fejerPoly_natDegree_le m).trans_lt (by omega))
          simp [h0]
      rw [hterm, mul_assoc]
    rw [h1 (conj ξ), h1 ξ]
    have hatC_c : ∀ p : Polynomial ℝ, atC p (conj ξ) = conj (atC p ξ) := fun p => by
      dsimp only [atC]; simp [eval₂_eq_sum_range, Complex.coe_algebraMap]
    rw [hatC_c P_star, hatC_c Q_star]
    simp only [map_sub, map_mul, map_sum, map_pow, map_inv₀, Complex.conj_ofReal]
  have hqr_conj : ∀ r : ℕ, ∀ ξ : ℂ, q_r r (conj ξ) = conj (q_r r ξ) := fun r ξ => by
    dsimp only [q_r]
    simp only [map_neg, map_sum, map_mul, map_pow, hΦ_coeff_conj]
  have hqr_cont : ∀ r : ℕ, Continuous (fun t : ℝ => q_r r (γ₁ t)) := fun r => by
    have hΦ_cont : ∀ k : ℕ, Continuous (fun t : ℝ => (Φ (γ₁ t)).coeff k) := fun k => by
      have hcoeff_real : ∀ (p : Polynomial ℝ) (j : ℕ), ((p.map (algebraMap ℝ ℂ)).coeff j) = ((p.coeff j : ℝ) : ℂ) :=
        fun p j => by simp [coeff_map]
      have hJ_comp : ∀ z : ℂ, Jℂ.comp (Polynomial.C z⁻¹ * Polynomial.X) =
          ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C ((((fejerPoly m).coeff j : ℝ) : ℂ) * z⁻¹ ^ j) * Polynomial.X ^ j :=
        fun z => by
          rw [as_sum_range' Jℂ (2 * m + 1) (Nat.lt_succ_of_le (natDegree_map_le.trans (fejerPoly_natDegree_le m)))]
          simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow,
            ← Polynomial.C_pow]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [Jℂ]; rw [hcoeff_real, Polynomial.C_mul]; ring
      have h1 : ∀ z : ℂ, (Φ z).coeff k =
          atC P_star z * ((Q_star.coeff k : ℝ) : ℂ) -
          atC Q_star z * ∑ i ∈ Finset.range (k + 1),
            ((P_star.coeff i : ℝ) : ℂ) * (((fejerPoly m).coeff (k - i) : ℝ) : ℂ) * z⁻¹ ^ (k - i) := fun z => by
        dsimp only [Φ]; rw [coeff_sub, coeff_C_mul, hcoeff_real Q_star k]; congr 1
        rw [mul_assoc, coeff_C_mul]; congr 1
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoeff_real P_star i, hJ_comp z, sum_coeff_aux]
        have hterm : ∑ j ∈ Finset.range (2 * m + 1),
            (Polynomial.C ((((fejerPoly m).coeff j : ℝ) : ℂ) * z⁻¹ ^ j) * Polynomial.X ^ j).coeff (k - i) =
            (((fejerPoly m).coeff (k - i) : ℝ) : ℂ) * z⁻¹ ^ (k - i) := by
          simp_rw [coeff_C_mul_X_pow]
          by_cases hle : k - i < 2 * m + 1
          · rw [Finset.sum_ite_eq (Finset.range (2 * m + 1)) (k - i), if_pos (Finset.mem_range.mpr hle)]
          · rw [Finset.sum_ite_eq (Finset.range (2 * m + 1)) (k - i), if_neg (fun h => hle (Finset.mem_range.mp h))]
            have h0 : (fejerPoly m).coeff (k - i) = 0 :=
              coeff_eq_zero_of_natDegree_lt ((fejerPoly_natDegree_le m).trans_lt (by omega))
            simp [h0]
        rw [hterm, mul_assoc]
      simp_rw [h1]
      have hatC_cont : ∀ p : Polynomial ℝ, Continuous (fun t => atC p (γ₁ t)) := fun p =>
        ((atC_diff p).continuous).comp hγ1_cont
      have hinv : Continuous (fun t => (γ₁ t)⁻¹) := hγ1_cont.inv₀ hγ1_ne
      exact ((hatC_cont P_star).mul continuous_const).sub
        ((hatC_cont Q_star).mul (cont_sum_aux _ _ fun i _ => continuous_const.mul (hinv.pow (k - i))))
    exact (cont_sum_aux _ _ fun k _ => (hΦ_cont k).mul (hγ1_cont.pow (k - 1 - r))).neg
  -- Define complex coefficients `a_r` and prove they are real by `t ↦ 2π - t`.
  let g_r : ℕ → ℝ → ℂ := fun r t => (F (γ₁ t) / atC P_star (γ₁ t)) * q_r r (γ₁ t) * γ₁' t
  let a_r : ℕ → ℂ := fun r => (2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g_r r t
  have hgr_cont : ∀ r : ℕ, Continuous (g_r r) := fun r =>
    ((hF_diff.continuousOn.comp_continuous hγ1_cont fun t =>
      hΩ_sub t (1 + Δ t) ⟨by linarith [hΔ_pos t], le_rfl⟩).div
      ((atC_diff P_star).continuous.comp hγ1_cont) hP_ne).mul (hqr_cont r) |>.mul hγ1'_cont
  have har_real : ∀ r : ℕ, ((a_r r).re : ℂ) = a_r r := fun r => by
    suffices hc : conj (a_r r) = a_r r by exact Complex.conj_eq_iff_re.mp hc
    have hγ1_ref : ∀ t : ℝ, γ₁ (2 * Real.pi - t) = conj (γ₁ t) := fun t => by
      dsimp only [γ₁]
      rw [show Δ (2 * Real.pi - t) = Δ t by rw [show 2 * Real.pi - t = -t + 2 * Real.pi by ring, hΔ_per, hΔ_even]]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 1
      rw [show Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
          Complex.I * ((-t : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      congr 1; simp [Complex.conj_I]
    have hΔ'_ref : ∀ t : ℝ, deriv Δ (2 * Real.pi - t) = -deriv Δ t := fun t => by
      have h1 : HasDerivAt (fun s => Δ (2 * Real.pi - s)) (-deriv Δ (2 * Real.pi - t)) t := by
        have := (hΔ_d1 (2 * Real.pi - t)).hasDerivAt.comp t ((hasDerivAt_const t (2 * Real.pi)).sub (hasDerivAt_id t))
        simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using this
      have h2 : (fun s => Δ (2 * Real.pi - s)) = Δ := funext fun s => by
        rw [show 2 * Real.pi - s = -s + 2 * Real.pi by ring, hΔ_per, hΔ_even]
      rw [h2] at h1
      linarith [h1.unique (hΔ_d1 t).hasDerivAt]
    have hγ1'_ref : ∀ t : ℝ, γ₁' (2 * Real.pi - t) = -conj (γ₁' t) := fun t => by
      dsimp only [γ₁']
      rw [show Δ (2 * Real.pi - t) = Δ t by rw [show 2 * Real.pi - t = -t + 2 * Real.pi by ring, hΔ_per, hΔ_even],
        hΔ'_ref t]
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) := by
        rw [show Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
            Complex.I * ((-t : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_I]
      rw [hexp]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    have hgr_ref : ∀ t : ℝ, conj (g_r r t) = -g_r r (2 * Real.pi - t) := fun t => by
      dsimp only [g_r]
      have hP_c : conj (atC P_star (γ₁ t)) = atC P_star (γ₁ (2 * Real.pi - t)) := by
        rw [hγ1_ref]; dsimp only [atC]; simp [eval₂_eq_sum_range, Complex.coe_algebraMap]
      have hF_c : conj (F (γ₁ t)) = F (γ₁ (2 * Real.pi - t)) := by rw [hγ1_ref]; exact (hF_real t).symm
      rw [map_mul, map_mul, map_div₀, hF_c, hP_c, ← hqr_conj, ← hγ1_ref, hγ1'_ref]; ring
    dsimp only [a_r]
    rw [map_mul, show conj ((2 * Real.pi * Complex.I)⁻¹) = -(2 * Real.pi * Complex.I)⁻¹ by
      simp [map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
    have hconj_int : conj (∫ t in (0 : ℝ)..(2 * Real.pi), g_r r t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), conj (g_r r t) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm ((hgr_cont r).intervalIntegrable _ _)).symm
    rw [hconj_int]
    simp_rw [hgr_ref, intervalIntegral.integral_neg]
    have hsub := intervalIntegral.integral_comp_sub_left (g_r r) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    rw [sub_self, sub_zero] at hsub
    rw [hsub]; ring
  let P_R : Polynomial ℝ := ∑ r ∈ Finset.range d, Polynomial.C (a_r r).re * Polynomial.X ^ r
  have hPR_deg : P_R.natDegree ≤ d := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le d, fun r hr => (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le r).trans (Finset.mem_range.mp hr).le)⟩
  refine ⟨P_R, hPR_deg, fun x hx => ?_⟩
  have hden_ne : ∀ t : ℝ, γ₁ t - x ≠ 0 := fun t => norm_ne_zero_iff.mp (by
    have htri := norm_sub_norm_le (γ₁ t) x
    have hγn : ‖γ₁ t‖ = 1 + Δ t := by
      dsimp only [γ₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hΔ_pos t]),
        norm_exp_I_mul, mul_one]
    linarith [hΔ_pos t, mem_closedBall_zero_iff.mp hx])
  have hPR_int : atC P_R x = (2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (F (γ₁ t) / (γ₁ t - x)) * (atC Q_star x - (atC Q_star (γ₁ t) / atC P_star (γ₁ t)) *
        atC P_star x * atC (fejerPoly m) (x / γ₁ t)) * γ₁' t := by
    have hev : atC P_R x = ∑ r ∈ Finset.range d, a_r r * x ^ r := by
      dsimp only [P_R, atC]
      rw [eval₂_sum_aux]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Complex.coe_algebraMap, har_real r]
    rw [hev]
    simp_rw [a_r, mul_assoc, ← Finset.mul_sum]
    congr 1
    calc ∑ r ∈ Finset.range d, (∫ t in (0 : ℝ)..(2 * Real.pi), g_r r t) * x ^ r
        = ∑ r ∈ Finset.range d, ∫ t in (0 : ℝ)..(2 * Real.pi), g_r r t * x ^ r :=
          Finset.sum_congr rfl fun r _ => (intervalIntegral.integral_mul_const _ _).symm
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ∑ r ∈ Finset.range d, g_r r t * x ^ r :=
          (int_sum_aux (Finset.range d) (fun r t => g_r r t * x ^ r) 0 (2 * Real.pi)
            fun r _ => (hgr_cont r).mul continuous_const).symm
      _ = _ := by
          congr 1; funext t
          have hdiv := poly_div_sub_eq (hΦ_deg (γ₁ t)) (hΦ_zero (γ₁ t) (hγ1_ne t)) x
          rw [hΦ_ev (γ₁ t) x (hγ1_ne t)] at hdiv
          have hsum_eq : ∑ r ∈ Finset.range d, g_r r t * x ^ r =
              (F (γ₁ t) / atC P_star (γ₁ t)) * (∑ r ∈ Finset.range d, q_r r (γ₁ t) * x ^ r) * γ₁' t := by
            dsimp only [g_r]; rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [hsum_eq]
          have hq_eq : ∑ r ∈ Finset.range d, q_r r (γ₁ t) * x ^ r =
              (atC P_star (γ₁ t) * atC Q_star x - atC Q_star (γ₁ t) * atC P_star x * atC (fejerPoly m) (x / γ₁ t)) /
              (γ₁ t - x) := by
            exact eq_div_of_mul_eq (hden_ne t) (by rw [mul_comm]; exact hdiv.symm)
          rw [hq_eq]
          have hPt : atC P_star (γ₁ t) ≠ 0 := hP_ne t
          have hdt : γ₁ t - x ≠ 0 := hden_ne t
          field_simp [hPt, hdt]
  have hcauchy := cauchy_starlike_C2 hΔ_sm hΔ_per hΔ_pos hΩ_open hΩ_sub hF_diff hx
  rw [hPR_int, hcauchy]
  have h1 : (2 * Real.pi * Complex.I)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x)) * γ₁' t) * atC Q_star x =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (F (γ₁ t) / (γ₁ t - x)) * atC Q_star x * γ₁' t := by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; congr 1; funext t; ring
  rw [h1, ← mul_sub, ← intervalIntegral.integral_sub]
  · rw [show -(2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (F (γ₁ t) / (γ₁ t - x)) *
          ((atC Q_star (γ₁ t) / atC P_star (γ₁ t)) * atC P_star x * atC (fejerPoly m) (x / γ₁ t)) * γ₁' t =
        (2 * Real.pi * Complex.I)⁻¹ *
        (-∫ t in (0 : ℝ)..(2 * Real.pi),
          (F (γ₁ t) / (γ₁ t - x)) *
          ((atC Q_star (γ₁ t) / atC P_star (γ₁ t)) * atC P_star x * atC (fejerPoly m) (x / γ₁ t)) * γ₁' t) by ring,
      ← intervalIntegral.integral_neg]
    congr 1; congr 1; funext t; ring
  · exact ((((hF_diff.continuousOn.comp_continuous hγ1_cont fun t =>
      hΩ_sub t (1 + Δ t) ⟨by linarith [hΔ_pos t], le_rfl⟩).div
      (hγ1_cont.sub continuous_const) hden_ne).mul
      ((atC_diff Q_star).continuous.comp continuous_const |>.sub
        ((((atC_diff Q_star).continuous.comp hγ1_cont).div ((atC_diff P_star).continuous.comp hγ1_cont) hP_ne).mul
          continuous_const |>.mul ((atC_diff (fejerPoly m)).continuous.comp (continuous_const.div hγ1_cont hγ1_ne))))).mul
      hγ1'_cont).intervalIntegrable _ _
  · exact ((((hF_diff.continuousOn.comp_continuous hγ1_cont fun t =>
      hΩ_sub t (1 + Δ t) ⟨by linarith [hΔ_pos t], le_rfl⟩).div
      (hγ1_cont.sub continuous_const) hden_ne).mul continuous_const).mul hγ1'_cont).intervalIntegrable _ _

/-! ### 4. Relative error on `T`/`E`, integer rounding, and `critical_sharp_upper` -/

/-- Radial dilation `P(ρ X)` of a real polynomial. -/
private def dilatePoly (ρ : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.C ρ * Polynomial.X)

private theorem atC_dilatePoly (ρ : ℝ) (P : Polynomial ℝ) (z : ℂ) :
    atC (dilatePoly ρ P) z = atC P ((ρ : ℂ) * z) := by
  dsimp only [atC, dilatePoly]
  rw [eval₂_comp]
  simp [Complex.coe_algebraMap]

private theorem dilatePoly_natDegree_le (ρ : ℝ) (P : Polynomial ℝ) :
    (dilatePoly ρ P).natDegree ≤ P.natDegree := by
  dsimp only [dilatePoly]
  refine natDegree_comp_le.trans ?_
  have hl : (Polynomial.C ρ * Polynomial.X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  nlinarith only [hl]

/-- Chord lower bound from a starlike outer curve `(1 + a) e^{is}` to `e^{it}`. -/
private theorem norm_starlike_sub_circle_ge {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    (1 / 2 : ℝ) * (a + circDist s t) ≤
      ‖((1 + a : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ := by
  let w : ℂ := Complex.exp (Complex.I * (t : ℂ)) / Complex.exp (Complex.I * (s : ℂ))
  have hw_n : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_div, norm_exp_I_mul, norm_exp_I_mul, div_one]
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw_n
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith only [this]
  have hfac : ‖((1 + a : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ =
      ‖((1 + a : ℝ) : ℂ) - w‖ := by
    have heq : ((1 + a : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
        (((1 + a : ℝ) : ℂ) - w) * Complex.exp (Complex.I * (s : ℂ)) := by
      dsimp only [w]; field_simp [Complex.exp_ne_zero]
    rw [heq, norm_mul, norm_exp_I_mul, mul_one]
  have hcd : ‖1 - w‖ = circDist s t := by
    have heq : 1 - w = (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) /
        Complex.exp (Complex.I * (s : ℂ)) := by
      dsimp only [w]; field_simp [Complex.exp_ne_zero]
    rw [heq, norm_div, norm_exp_I_mul, div_one]; rfl
  have hid : ‖((1 + a : ℝ) : ℂ) - w‖ ^ 2 = a ^ 2 + (1 + a) * ‖1 - w‖ ^ 2 := by
    have h1 : ‖((1 + a : ℝ) : ℂ) - w‖ ^ 2 = (1 + a - w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im]; ring
    have h2 : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im]; ring
    rw [h1, h2]
    linear_combination -a * hw2
  rw [hfac]
  have hsq : ((1 / 2 : ℝ) * (a + circDist s t)) ^ 2 ≤ ‖((1 + a : ℝ) : ℂ) - w‖ ^ 2 := by
    rw [hid, hcd]
    nlinarith only [sq_nonneg (a - circDist s t), sq_nonneg (circDist s t), ha]
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a + circDist s t) := by linarith only [ha, circDist_nonneg s t]
  nlinarith only [hsq, hnn, norm_nonneg (((1 + a : ℝ) : ℂ) - w)]

/-- Uniform upper bounds on `V`, `c₀`, and pairwise determinants on the closed unit disk `E`. -/
private theorem exists_disk_row_bounds {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p) :
    ∃ M_V M_c0 M_det : ℝ, 1 ≤ M_V ∧ 1 ≤ M_c0 ∧ 1 ≤ M_det ∧
      (∀ i : Fin p, ∀ z ∈ E, ‖values (V i) z‖ ≤ M_V) ∧
      (∀ z ∈ E, ‖values c₀ z‖ ≤ M_c0) ∧
      (∀ i : Fin p, ∀ z ∈ E, ‖det (values (V i₀) z) (values (V i) z)‖ ≤ M_det) := by
  have hE_comp : IsCompact E := isCompact_closedBall (0 : ℂ) 1
  have hV_ex : ∀ i : Fin p, ∃ m : ℝ, ∀ z ∈ E, ‖values (V i) z‖ ≤ m := fun i =>
    hE_comp.exists_bound_of_continuousOn (values_cont (V i)).continuousOn
  choose mv hmv using hV_ex
  obtain ⟨mc0, hmc0⟩ := hE_comp.exists_bound_of_continuousOn (values_cont c₀).continuousOn
  let M_V : ℝ := max 1 (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ mv)
  let M_c0 : ℝ := max 1 mc0
  let M_det : ℝ := max 1 (2 * M_V ^ 2)
  refine ⟨M_V, M_c0, M_det, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    fun i z hz => (hmv i z hz).trans ((Finset.le_sup' mv (Finset.mem_univ i)).trans (le_max_right _ _)),
    fun z hz => (hmc0 z hz).trans (le_max_right _ _),
    fun i z hz => ?_⟩
  have h0 : ‖values (V i₀) z‖ ≤ M_V :=
    (hmv i₀ z hz).trans ((Finset.le_sup' mv (Finset.mem_univ i₀)).trans (le_max_right _ _))
  have hi : ‖values (V i) z‖ ≤ M_V :=
    (hmv i z hz).trans ((Finset.le_sup' mv (Finset.mem_univ i)).trans (le_max_right _ _))
  have h01 : ‖(values (V i₀) z).1‖ ≤ M_V := (le_max_left _ _).trans (by simpa [Prod.norm_def] using h0)
  have h02 : ‖(values (V i₀) z).2‖ ≤ M_V := (le_max_right _ _).trans (by simpa [Prod.norm_def] using h0)
  have hi1 : ‖(values (V i) z).1‖ ≤ M_V := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hi)
  have hi2 : ‖(values (V i) z).2‖ ≤ M_V := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hi)
  have hd : ‖det (values (V i₀) z) (values (V i) z)‖ ≤ 2 * M_V ^ 2 := by
    unfold det
    calc ‖(values (V i₀) z).1 * (values (V i) z).2 - (values (V i₀) z).2 * (values (V i) z).1‖
        ≤ ‖(values (V i₀) z).1 * (values (V i) z).2‖ + ‖(values (V i₀) z).2 * (values (V i) z).1‖ := norm_sub_le _ _
      _ = ‖(values (V i₀) z).1‖ * ‖(values (V i) z).2‖ + ‖(values (V i₀) z).2‖ * ‖(values (V i) z).1‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ M_V * M_V + M_V * M_V := add_le_add
            (mul_le_mul h01 hi2 (norm_nonneg _) (by linarith only [le_max_left 1 (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ mv)]))
            (mul_le_mul h02 hi1 (norm_nonneg _) (by linarith only [le_max_left 1 (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ mv)]))
      _ = 2 * M_V ^ 2 := by ring
  exact hd.trans (le_max_right _ _)

/-- **Theorem 1.2 sharp upper bound (§9.3)**: for any critical separated proper family
`V` (`p ≥ 3`), there exists `C > 0` such that on all sufficiently close radial dilations
`r ∈ (r₀, 1)`, there is an integer polynomial column `u : PairZ` stabilizing `radial V r`
with degree and every coefficient bit-length bounded by `C / (1 - r)`. -/
theorem critical_sharp_upper {p : ℕ} {V : Fin p → PairR} {e : ℝ} [NeZero p]
    (hp : 3 ≤ p) (he : (e : ℂ) ∈ E) (hv : ProperRows e V)
    (hd : DistinctPlants V) (hs : Separated V) (hcrit : Critical e V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[<] 1,
      ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧ SizeAtMost u (C / (1 - r)) := by
  let i₀ : Fin p := ⟨0, by omega⟩
  obtain ⟨c₀, hc⟩ := bezout (hv i₀).1
  obtain ⟨u_feas, hu_diff, hu_prop⟩ := hcrit.1
  obtain ⟨u_n, hu_n⟩ := make_normalized i₀
    (fun i => (values_diff (V i)).differentiableOn)
    (fun z _ => by simp [values, atC_conj])
    (hu_diff.mono fun z hz => by simpa [D] using hz)
    (fun z hz => (hu_prop z (by simpa [D] using hz)).1)
    (fun j z hz => (hu_prop z (by simpa [D] using hz)).2 j)
  obtain ⟨C_cov⟩ := exists_cover_family hp hs hc hu_n
  obtain ⟨T_cov⟩ := C_cov.exists_transport hp hs hc
  let r_w : ℝ := (C_cov.r₀ + 1) / 2
  have hr_w_gt : C_cov.r₀ < r_w := by dsimp only [r_w]; linarith only [C_cov.hr₀_lt]
  have hr_w_lt : r_w < 1 := by dsimp only [r_w]; linarith only [C_cov.hr₀_lt]
  obtain ⟨w_ext, r₁, R, k, n_w, M_neg, M_pos, hr₁_gt_rw, hr₁_lt, hR, _, _, _, _, _, _, _, _, _,
    hw_d, hw_eq, hw_sym, _, hw_T, _, _⟩ :=
    critical_lift_reflection hp hcrit hs hc hu_n C_cov hr_w_gt hr_w_lt
  have hr₁_gt : C_cov.r₀ < r₁ := hr_w_gt.trans hr₁_gt_rw
  have hw_T_mem : ∀ ζ ∈ T, w_ext ζ ∈ T := fun ζ hζ =>
    mem_sphere_zero_iff_norm.mpr (hw_T ζ (mem_sphere_zero_iff_norm.mp hζ))
  have hw_sym_T : ∀ ζ ∈ T, w_ext (conj ζ) = conj (w_ext ζ) := fun ζ hζ =>
    hw_sym ζ (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr₁_lt)
      (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hR)
  obtain ⟨A⟩ := exists_cuspAtlas C_cov T_cov hp hs hc hr₁_gt.le hr₁_lt hR hw_d hw_eq hw_T_mem
  obtain ⟨P⟩ := exists_crossingParams A
  obtain ⟨η₀, c_sep_T, C_sum0, C_sum1, C_sum2, L_B, C_B, c_D, C_84,
    hη₀, _, hC_sum0, hC_sum1, hC_sum2, hL_B, hC_B, hc_D, hC_84, hW_ex⟩ :=
    exists_widthData A P hr₁_lt hR hw_d hw_T_mem hw_sym_T
  obtain ⟨τ₀, η₁, hτ₀, hη₁, hPD_ex⟩ := exists_phaseData A P hC_sum1 hC_sum2 hW_ex
  obtain ⟨τ_def, β_def, η₂, C_88, hτ_def, hτ_le_τ₀, hβ_def, hη₂, hC_88, hDS_ex⟩ :=
    exists_deformSolution A P hr₁_gt hr₁_lt hR hw_d hw_eq hw_sym hw_T_mem hu_n
      (c_sep_T := c_sep_T) (L_B := L_B) (C_84 := C_84)
      hτ₀ hη₀ hη₁ hC_sum0 hC_sum1 hC_sum2 hC_B hc_D
  obtain ⟨κ, C_92, C_93, C_H, η_arc, hκ, hC_92, hC_93, hC_H, hη_arc, hAP_ex⟩ :=
    exists_arcPartition A P hL_B hC_B hc_D hC_sum2 hC_84
  obtain ⟨hβ_max, hRW_ex⟩ :=
    exists_rational_weight A P hL_B hκ hC_92 hC_93 (c_Δ := 1) (C_Δ := 16) (by norm_num) (by norm_num)
  -- Uniform constants independent of `η = 1 - r`.
  let β_max : ℝ := 1 / (120 * 16 * max 1 L_B)
  let β₀ : ℝ := min (min (β_def / 16) β_max) 1
  have hβ₀_pos : 0 < β₀ := lt_min (lt_min (by linarith only [hβ_def]) hβ_max) one_pos
  have hβ₀_le_max : β₀ ≤ β_max := (min_le_left _ _).trans (min_le_right _ _)
  have hβ₀_le_def : 16 * β₀ ≤ β_def := by
    have : β₀ ≤ β_def / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [this]
  have hβ₀_le1 : β₀ ≤ 1 := min_le_right _ _
  let A_w : ℝ := C_88 + 1
  have hA_w_pos : 0 < A_w := by linarith only [hC_88]
  obtain ⟨C_deg, C_Q, hC_deg, hC_Q, hRW_mk⟩ := hRW_ex β₀ hβ₀_pos hβ₀_le_max A_w hA_w_pos
  obtain ⟨M_V, M_c0, M_det, hM_V1, hM_c01, hM_det1, hV_bd, hc0_bd, hdet_bd⟩ :=
    exists_disk_row_bounds V c₀ i₀
  let D₀ : ℕ := max (max c₀.1.natDegree c₀.2.natDegree) (max (V i₀).1.natDegree (V i₀).2.natDegree)
  let M_γ : ℝ := 64 * β₀ * C_sum2 + 2
  have hM_γ_pos : 0 < M_γ := by
    have : 0 < 64 * β₀ * C_sum2 := mul_pos (mul_pos (by norm_num) hβ₀_pos) hC_sum2
    linarith only [this]
  let K_m : ℝ := Real.sqrt (128 * M_det * M_γ / β₀ ^ 3) + 1
  have hK_m_pos : 0 < K_m := by linarith only [Real.sqrt_nonneg (128 * M_det * M_γ / β₀ ^ 3)]
  let η_max : ℝ := min (min (min η₀ η₁) (min η₂ η_arc))
    (min (1 / 2) ((1 / (16 * β₀ * C_B + 1)) ^ ((4 : ℝ) / 3)))
  have hη_max_pos : 0 < η_max :=
    lt_min (lt_min (lt_min hη₀ hη₁) (lt_min hη₂ hη_arc))
      (lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos one_pos (by
        have : 0 < 16 * β₀ * C_B := mul_pos (mul_pos (by norm_num) hβ₀_pos) hC_B
        linarith only [this])) _))
  let C_tot : ℝ := max (C_deg + 2 * (K_m + 1) + (D₀ : ℝ))
    (max M_V (C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1))
  have hC_tot_pos : 0 < C_tot :=
    lt_of_lt_of_le (by linarith only [hM_V1]) ((le_max_left _ _).trans (le_max_right _ _))
  let C_final : ℝ := 8 * C_tot + 12
  refine ⟨C_final, by dsimp only [C_final]; linarith only [hC_tot_pos], ?_⟩
  have hmem : Ioo (1 - η_max) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨1 - η_max, sub_lt_self 1 hη_max_pos, subset_rfl⟩
  filter_upwards [hmem] with r hr
  let η : ℝ := 1 - r
  let ρ : ℝ := r
  have hη_pos : 0 < η := sub_pos.mpr hr.2
  have hη_lt_max : η < η_max := by dsimp only [η]; linarith only [hr.1]
  have hη_le_0 : η ≤ η₀ := hη_lt_max.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_le_1 : η ≤ η₁ := hη_lt_max.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_le_2 : η ≤ η₂ := hη_lt_max.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_le_arc : η ≤ η_arc := hη_lt_max.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_le_half : η ≤ 1 / 2 := hη_lt_max.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le1 : η ≤ 1 := by linarith only [hη_le_half]
  have hρ_lo : 1 / 2 ≤ ρ := by dsimp only [ρ, η] at hη_le_half ⊢; linarith only [hη_le_half]
  have hρ_pos : 0 < ρ := by linarith only [hρ_lo]
  have hρ_lt1 : ρ < 1 := hr.2
  have hρ_eq : ρ = 1 - η := by dsimp only [ρ, η]; ring
  have hΔ_cap_η : 16 * β₀ * C_B * η ^ ((3 : ℝ) / 4) ≤ 1 := by
    have hη_r := hη_lt_max.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow := Real.rpow_le_rpow hη_pos.le hη_r (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hden_pos : 0 < 16 * β₀ * C_B + 1 := by
      have : 0 < 16 * β₀ * C_B := mul_pos (mul_pos (by norm_num) hβ₀_pos) hC_B
      linarith only [this]
    have hcancel : ((1 / (16 * β₀ * C_B + 1)) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
        1 / (16 * β₀ * C_B + 1) := by
      rw [← Real.rpow_mul (div_pos one_pos hden_pos).le]; norm_num
    rw [hcancel] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow (le_of_lt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) hβ₀_pos) hC_B))
    have h2 : (16 * β₀ * C_B) * (1 / (16 * β₀ * C_B + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hden_pos]
      exact le_add_of_nonneg_right zero_le_one
    exact h1.trans h2
  obtain ⟨W, _, hWC0, hWC1, hWC2, hWL, hWCB, hWcD, hW84⟩ := hW_ex η hη_pos hη_le_0
  obtain ⟨PD⟩ := hPD_ex τ_def hτ_def hτ_le_τ₀ η hη_pos (le_min hη_le_0 hη_le_1) W hWC1 hWC2
  obtain ⟨DS⟩ := hDS_ex η hη_pos (le_min (le_min hη_le_0 hη_le_1) hη_le_2) W hWC0 hWC1 hWC2 hWCB hWcD PD
  obtain ⟨AP⟩ := hAP_ex η hη_pos (le_min hη_le1 hη_le_arc) W hWL hWCB hWcD hWC2 hW84 τ_def PD
  let B : ℝ → ℝ := herglotzB W (W.t_phi PD.ϕ_star)
  let H : ℝ → ℝ := herglotzH W (W.t_phi PD.ϕ_star)
  have hB_spec := W.hB_bounds PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound
  have hB_lo : ∀ t : ℝ, η ≤ B t := fun t => (hB_spec.1 t).1
  have hB_hi : ∀ t : ℝ, B t ≤ C_B * η ^ ((3 : ℝ) / 4) := fun t => by rw [← hWCB]; exact (hB_spec.1 t).2
  -- Smooth outer curve `Δ(t) = β₀ * PD.B_sm t / ρ`.
  let Δ : ℝ → ℝ := fun t => β₀ * PD.B_sm t / ρ
  have hΔ_sm : ContDiff ℝ 2 Δ := (contDiff_const.mul PD.hB_sm_smooth).div_const ρ
  have hΔ_per : Function.Periodic Δ (2 * Real.pi) := fun t => by
    dsimp only [Δ]; rw [PD.hB_sm_per t]
  have hΔ_even : ∀ t : ℝ, Δ (-t) = Δ t := fun t => by
    dsimp only [Δ]; rw [PD.hB_sm_even t]
  have hΔ_bds : ∀ t : ℝ, 1 * β₀ * B t ≤ Δ t ∧ Δ t ≤ 16 * β₀ * B t := fun t => by
    have hc := PD.hB_sm_comp t
    have hBt_nn : 0 ≤ B t := hη_pos.le.trans (hB_lo t)
    dsimp only [Δ]
    constructor
    · rw [le_div_iff₀ hρ_pos]
      have h1 : 1 * β₀ * B t * ρ ≤ β₀ * B t := by
        have := mul_le_of_le_one_right (mul_nonneg hβ₀_pos.le hBt_nn) hρ_lt1.le
        linarith only [this]
      exact h1.trans (mul_le_mul_of_nonneg_left hc.1 hβ₀_pos.le)
    · rw [div_le_iff₀ hρ_pos]
      have h1 : β₀ * PD.B_sm t ≤ 8 * β₀ * B t := by
        have := mul_le_mul_of_nonneg_left hc.2 hβ₀_pos.le
        linarith only [this]
      have h2 : 8 * β₀ * B t ≤ 16 * β₀ * B t * ρ := by
        have := mul_le_mul_of_nonneg_left hρ_lo (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) (mul_nonneg hβ₀_pos.le hBt_nn))
        linarith only [this]
      exact h1.trans h2
  have hΔ_pos : ∀ t : ℝ, 0 < Δ t := fun t =>
    lt_of_lt_of_le (by have := mul_pos hβ₀_pos (hη_pos.trans_le (hB_lo t)); linarith only [this]) (hΔ_bds t).1
  have hΔ_le1 : ∀ t : ℝ, Δ t ≤ 1 := fun t =>
    (hΔ_bds t).2.trans ((mul_le_mul_of_nonneg_left (hB_hi t) (by positivity)).trans (by linarith only [hΔ_cap_η]))
  have hρ_Δ_le : ∀ t : ℝ, ρ * (1 + Δ t) ≤ ρ + β_def * B t := fun t => by
    have heq : ρ * (1 + Δ t) = ρ + β₀ * PD.B_sm t := by dsimp only [Δ]; field_simp [hρ_pos.ne']
    rw [heq]
    have h1 : β₀ * PD.B_sm t ≤ 8 * β₀ * B t := by
      have := mul_le_mul_of_nonneg_left (PD.hB_sm_comp t).2 hβ₀_pos.le; linarith only [this]
    have h2 : 8 * β₀ * B t ≤ β_def * B t :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ₀_pos, hβ₀_le_def]) (hη_pos.le.trans (hB_lo t))
    linarith only [h1, h2]
  have hΔ_deriv_bd : ∀ t : ℝ, |deriv Δ t| ≤ 64 * β₀ * C_sum2 := fun t => by
    have hd_s : deriv Δ t = β₀ * deriv PD.B_sm t / ρ := by
      have h1 : HasDerivAt (fun s => β₀ * PD.B_sm s / ρ) (β₀ * deriv PD.B_sm t / ρ) t :=
        (((PD.hB_sm_smooth.differentiable (by norm_num)) t).hasDerivAt.const_mul β₀).div_const ρ
      exact h1.deriv
    rw [hd_s, abs_div, abs_mul, abs_of_pos hβ₀_pos, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]
    have h1 := PD.hB_sm_deriv t; rw [hWC2] at h1
    calc β₀ * |deriv PD.B_sm t| ≤ β₀ * (32 * C_sum2) := mul_le_mul_of_nonneg_left h1 hβ₀_pos.le
      _ = 64 * β₀ * C_sum2 * (1 / 2) := by ring
      _ ≤ 64 * β₀ * C_sum2 * ρ := mul_le_mul_of_nonneg_left hρ_lo (by positivity)
  obtain ⟨P_star, Q_star, RW⟩ := hRW_mk η hη_pos W hWL τ_def PD AP Δ hΔ_bds
  let Ω_F : Set ℂ := {x : ℂ | (ρ : ℂ) * x ∈ DS.Ω_sol}
  let F : ℂ → ℂ := fun x => DS.f_star ((ρ : ℂ) * x)
  have hΩ_F_open : IsOpen Ω_F := DS.hΩ_open.preimage (continuous_const.mul continuous_id)
  have hΩ_F_sub : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + Δ t),
      (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Ω_F := fun t s hs => by
    change (ρ : ℂ) * ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈ DS.Ω_sol
    rw [show (ρ : ℂ) * ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
        ((ρ * s : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by push_cast; ring]
    refine DS.hΩ_collar t (ρ * s) ⟨mul_nonneg hρ_pos.le hs.1, ?_⟩
    rw [← hρ_eq]
    exact (mul_le_mul_of_nonneg_left hs.2 hρ_pos.le).trans (hρ_Δ_le t)
  have hF_diff : DifferentiableOn ℂ F Ω_F :=
    DS.hf_diff.comp (differentiableOn_id.const_mul (ρ : ℂ)) fun _ hx => hx
  have hF_real : ∀ t : ℝ, F (conj (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
      conj (F (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := fun t => by
    dsimp only [F]
    rw [show (ρ : ℂ) * conj (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
        conj ((ρ : ℂ) * (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) by
      simp [map_mul, Complex.conj_ofReal]]
    exact DS.hf_real _ (hΩ_F_sub t (1 + Δ t) ⟨by linarith only [hΔ_pos t], le_rfl⟩)
  -- Fejér parameter `m = ⌈K_m / η⌉₊`.
  let m : ℕ := ⌈K_m / η⌉₊
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.le_ceil (K_m / η)
    rw [show ⌈K_m / η⌉₊ = 0 from h0, Nat.cast_zero] at this
    exact (div_pos hK_m_pos hη_pos).not_ge this
  have hm_η_ge : K_m ≤ (m : ℝ) * η := by
    have := Nat.le_ceil (K_m / η)
    rwa [div_le_iff₀ hη_pos] at this
  have hm_le : (m : ℝ) ≤ (K_m + 1) / η := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hK_m_pos.le hη_pos.le)
    rw [le_div_iff₀ hη_pos]
    have h2 : ((m : ℝ) - 1) * η < K_m := by
      have := (lt_div_iff₀ hη_pos).mp (by linarith only [h1] : (m : ℝ) - 1 < K_m / η)
      exact this
    linarith only [h2, hη_le1]
  -- Real polynomial numerator `P_R`.
  obtain ⟨P_R, hPR_deg, hPR_err⟩ :=
    exists_real_approximant hm_pos hΔ_sm hΔ_per hΔ_even hΔ_pos hΩ_F_open hΩ_F_sub hF_diff hF_real RW.hP_ne_gamma
  let γ₁ : ℝ → ℂ := fun t => ((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  let γ₁' : ℝ → ℂ := fun t => ((deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
    ((1 + Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
  have hγ₁'_bd : ∀ t : ℝ, ‖γ₁' t‖ ≤ M_γ := fun t => by
    dsimp only [γ₁']
    calc _ ≤ ‖((deriv Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ +
            ‖((1 + Δ t : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))‖ := norm_add_le _ _
      _ = |deriv Δ t| + (1 + Δ t) := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg (by linarith only [hΔ_pos t]),
              Complex.norm_I, norm_exp_I_mul, mul_one, mul_one, mul_one]
      _ ≤ 64 * β₀ * C_sum2 + 2 := add_le_add (hΔ_deriv_bd t) (by linarith only [hΔ_le1 t])
  -- Pointwise bounds on `DS.h88` at `s = ρ` and `s = ρ * (1 + Δ t)`.
  have h88_T : ∀ t : ℝ,
      let x := Complex.exp (Complex.I * (t : ℂ))
      ‖F x‖ + ∑ i ∈ Finset.univ.erase i₀,
        ‖product (radial V r i x) (cCol V c₀ i₀ ((ρ : ℂ) * x) 0 + F x • bDir V i₀ ((ρ : ℂ) * x) 0)‖⁻¹ ≤
      Real.exp (C_88 * H t) := fun t => by
    have h := DS.h88 t ρ ⟨by linarith only [hρ_eq],
      by linarith only [hρ_eq, mul_nonneg hβ_def.le (hη_pos.le.trans (hB_lo t))]⟩
    simpa only [F, radial, values, ρ] using h
  have h88_gamma : ∀ t : ℝ, ‖F (γ₁ t)‖ ≤ Real.exp (C_88 * H t) := fun t => by
    have h := DS.h88 t (ρ * (1 + Δ t))
      ⟨by rw [← hρ_eq]; nlinarith only [hρ_pos, hΔ_pos t], by rw [← hρ_eq]; exact hρ_Δ_le t⟩
    have harg : ((ρ * (1 + Δ t) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) = (ρ : ℂ) * γ₁ t := by
      dsimp only [γ₁]; push_cast; ring
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
        ‖product (values (V i) ((ρ : ℂ) * γ₁ t))
          (cCol V c₀ i₀ ((ρ : ℂ) * γ₁ t) 0 + DS.f_star ((ρ : ℂ) * γ₁ t) • bDir V i₀ ((ρ : ℂ) * γ₁ t) 0)‖⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    dsimp only at h; rw [harg] at h; dsimp only [F]; linarith only [h, hsum_nn]
  -- Relative-error bound `‖P_R(x)/Q_*(x) - F(x)‖ ≤ (1/(2 M_det)) exp(-C_88 H(t))` on `T`.
  have herr_T : ∀ t : ℝ,
      let x := Complex.exp (Complex.I * (t : ℂ))
      ‖atC P_R x / atC Q_star x - F x‖ ≤ (1 / (2 * M_det)) * Real.exp (-C_88 * H t) := fun t => by
    intro x
    have hx_E : x ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; exact (norm_exp_I_mul t).le
    have hQx_ne : atC Q_star x ≠ 0 := by
      have := RW.hQ_ne t 1 ⟨by norm_num, by linarith only [hΔ_pos t]⟩
      simpa [x] using this
    have hQx_pos : 0 < ‖atC Q_star x‖ := norm_pos_iff.mpr hQx_ne
    have hH_nn : 0 ≤ H t := by linarith only [one_le_herglotzH hη_pos W (W.t_phi PD.ϕ_star) t]
    have hdiff_eq : atC P_R x / atC Q_star x - F x =
        (atC P_R x - F x * atC Q_star x) / atC Q_star x := by
      field_simp [hQx_ne]
    rw [hdiff_eq, norm_div, hPR_err x hx_E, norm_mul, norm_neg, norm_inv,
      show ‖(2 : ℂ) * ↑Real.pi * Complex.I‖ = 2 * Real.pi by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one]]
    have hΔ_d1 : Differentiable ℝ Δ := hΔ_sm.differentiable (by norm_num)
    have hγ1_cont : Continuous γ₁ :=
      (Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hγ1'_cont : Continuous γ₁' :=
      ((Complex.continuous_ofReal.comp (hΔ_sm.continuous_deriv (by norm_num))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add
      ((Complex.continuous_ofReal.comp (continuous_const.add hΔ_d1.continuous)).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
    have hγ1_ne : ∀ s : ℝ, γ₁ s ≠ 0 := fun s => norm_ne_zero_iff.mp (by
      dsimp only [γ₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hΔ_pos s]),
        norm_exp_I_mul, mul_one]; linarith only [hΔ_pos s])
    have hdist_lo : ∀ s : ℝ, (β₀ / 2) * (η + circDist s t) ≤ ‖γ₁ s - x‖ := fun s => by
      have h1 := norm_starlike_sub_circle_ge (hΔ_pos s) s t
      have h2 : β₀ * η ≤ Δ s :=
        (mul_le_mul_of_nonneg_left (hB_lo s) hβ₀_pos.le).trans (by linarith only [(hΔ_bds s).1])
      have h3 : β₀ * circDist s t ≤ circDist s t :=
        mul_le_of_le_one_left (circDist_nonneg s t) hβ₀_le1
      have h4 : (β₀ / 2) * (η + circDist s t) ≤ (1 / 2 : ℝ) * (Δ s + circDist s t) := by
        linarith only [h2, h3]
      exact h4.trans h1
    have hden_ne : ∀ s : ℝ, γ₁ s - x ≠ 0 := fun s =>
      norm_ne_zero_iff.mp (lt_of_lt_of_le (by have := circDist_nonneg s t; positivity) (hdist_lo s)).ne'
    let K_int : ℝ := (128 * M_γ / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2)) * Real.exp (-C_88 * H t)
    have hpt : ∀ s : ℝ,
        ‖(F (γ₁ s) / (γ₁ s - x)) *
          ((atC Q_star (γ₁ s) / atC P_star (γ₁ s)) * atC P_star x * atC (fejerPoly m) (x / γ₁ s)) * γ₁' s‖ /
          ‖atC Q_star x‖ ≤ K_int * (η ^ 2 / (η + circDist s t) ^ 3) := fun s => by
      have hγn : ‖γ₁ s‖ = 1 + Δ s := by
        dsimp only [γ₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hΔ_pos s]),
          norm_exp_I_mul, mul_one]
      have hFP_prod : ‖F (γ₁ s)‖ * (‖atC Q_star (γ₁ s)‖ / ‖atC P_star (γ₁ s)‖) ≤ 1 := by
        have h94g := RW.h94_gamma s
        have hPs_pos : 0 < ‖atC P_star (γ₁ s)‖ := norm_pos_iff.mpr (RW.hP_ne_gamma s)
        have hqdiv : ‖atC Q_star (γ₁ s)‖ / ‖atC P_star (γ₁ s)‖ ≤ Real.exp (-A_w * H s) := by
          rw [div_le_iff₀ hPs_pos]
          calc ‖atC Q_star (γ₁ s)‖
              = Real.exp (-A_w * H s) * (Real.exp (A_w * H s) * ‖atC Q_star (γ₁ s)‖) := by
                  rw [← mul_assoc, ← Real.exp_add]; simp
            _ ≤ Real.exp (-A_w * H s) * ‖atC P_star (γ₁ s)‖ :=
                  mul_le_mul_of_nonneg_left h94g (Real.exp_pos _).le
        have hHs_nn : 0 ≤ H s := by linarith only [one_le_herglotzH hη_pos W (W.t_phi PD.ϕ_star) s]
        calc ‖F (γ₁ s)‖ * (‖atC Q_star (γ₁ s)‖ / ‖atC P_star (γ₁ s)‖)
            ≤ Real.exp (C_88 * H s) * Real.exp (-A_w * H s) :=
              mul_le_mul (h88_gamma s) hqdiv (by positivity) (Real.exp_pos _).le
          _ = Real.exp (-H s) := by rw [← Real.exp_add]; congr 1; dsimp only [A_w]; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hHs_nn])
      have hPQ_T : ‖atC P_star x‖ / ‖atC Q_star x‖ ≤ Real.exp (-C_88 * H t) := by
        calc ‖atC P_star x‖ / ‖atC Q_star x‖
            ≤ Real.exp (-A_w * H t) := (div_le_iff₀ hQx_pos).mpr (RW.h94_T t)
          _ ≤ Real.exp (-C_88 * H t) := Real.exp_le_exp.mpr (by dsimp only [A_w]; linarith only [hH_nn])
      have hv_le1 : ‖x / γ₁ s‖ ≤ 1 := by
        rw [norm_div, norm_exp_I_mul, hγn, div_le_one (by linarith only [hΔ_pos s])]; linarith only [hΔ_pos s]
      have hv_ne1 : x / γ₁ s ≠ 1 := fun heq => hden_ne s (by
        have := (div_eq_one_iff_eq (hγ1_ne s)).mp heq; exact sub_eq_zero.mpr this.symm)
      have h1mv_lo : (β₀ / 4) * (η + circDist s t) ≤ ‖1 - x / γ₁ s‖ := by
        rw [show 1 - x / γ₁ s = (γ₁ s - x) / γ₁ s by field_simp [hγ1_ne s], norm_div, hγn]
        calc (β₀ / 4) * (η + circDist s t)
            = ((β₀ / 2) * (η + circDist s t)) / 2 := by ring
          _ ≤ ‖γ₁ s - x‖ / (1 + Δ s) :=
              div_le_div₀ (by have := circDist_nonneg s t; positivity) (hdist_lo s)
                (by linarith only [hΔ_pos s]) (by linarith only [hΔ_le1 s])
      have hJ_bd : ‖atC (fejerPoly m) (x / γ₁ s)‖ ≤
          64 / ((m : ℝ) ^ 2 * β₀ ^ 2 * (η + circDist s t) ^ 2) := by
        have h1 := (norm_atC_fejerPoly_le hm_pos hv_le1).2 hv_ne1
        have hD_pos : 0 < η + circDist s t := by linarith only [hη_pos, circDist_nonneg s t]
        have hsq := pow_le_pow_left₀ (by positivity) h1mv_lo 2
        calc ‖atC (fejerPoly m) (x / γ₁ s)‖
            ≤ 4 / ((m : ℝ) ^ 2 * ‖1 - x / γ₁ s‖ ^ 2) := h1
          _ ≤ 4 / ((m : ℝ) ^ 2 * ((β₀ / 4) * (η + circDist s t)) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ = 64 / ((m : ℝ) ^ 2 * β₀ ^ 2 * (η + circDist s t) ^ 2) := by
              field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne', hβ₀_pos.ne', hD_pos.ne']; ring
      have hD_pos : 0 < η + circDist s t := by linarith only [hη_pos, circDist_nonneg s t]
      have hfrac_bd : ‖atC (fejerPoly m) (x / γ₁ s)‖ / ‖γ₁ s - x‖ ≤
          128 / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2) * (η ^ 2 / (η + circDist s t) ^ 3) := by
        calc ‖atC (fejerPoly m) (x / γ₁ s)‖ / ‖γ₁ s - x‖
            ≤ (64 / ((m : ℝ) ^ 2 * β₀ ^ 2 * (η + circDist s t) ^ 2)) / ((β₀ / 2) * (η + circDist s t)) :=
              div_le_div₀ (by positivity) hJ_bd (by positivity) (hdist_lo s)
          _ = 128 / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2) * (η ^ 2 / (η + circDist s t) ^ 3) := by
              field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne', hβ₀_pos.ne', hη_pos.ne', hD_pos.ne']; ring
      simp only [norm_mul, norm_div]
      calc (‖F (γ₁ s)‖ / ‖γ₁ s - x‖ * (‖atC Q_star (γ₁ s)‖ / ‖atC P_star (γ₁ s)‖ *
              ‖atC P_star x‖ * ‖atC (fejerPoly m) (x / γ₁ s)‖) * ‖γ₁' s‖) / ‖atC Q_star x‖
          = (‖F (γ₁ s)‖ * (‖atC Q_star (γ₁ s)‖ / ‖atC P_star (γ₁ s)‖)) *
              (‖atC P_star x‖ / ‖atC Q_star x‖) *
              (‖atC (fejerPoly m) (x / γ₁ s)‖ / ‖γ₁ s - x‖) * ‖γ₁' s‖ := by ring
        _ ≤ 1 * Real.exp (-C_88 * H t) *
              (128 / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2) * (η ^ 2 / (η + circDist s t) ^ 3)) * M_γ :=
            mul_le_mul (mul_le_mul (mul_le_mul hFP_prod hPQ_T (by positivity) zero_le_one)
              hfrac_bd (by positivity) (by positivity)) (hγ₁'_bd s) (norm_nonneg _) (by positivity)
        _ = K_int * (η ^ 2 / (η + circDist s t) ^ 3) := by dsimp only [K_int]; ring
    have hint_norm_cont : Continuous (fun s : ℝ =>
        ‖(F (γ₁ s) / (γ₁ s - x)) *
          ((atC Q_star (γ₁ s) / atC P_star (γ₁ s)) * atC P_star x * atC (fejerPoly m) (x / γ₁ s)) * γ₁' s‖ /
          ‖atC Q_star x‖) :=
      ((((hF_diff.continuousOn.comp_continuous hγ1_cont fun s =>
        hΩ_F_sub s (1 + Δ s) ⟨by linarith only [hΔ_pos s], le_rfl⟩).div
        (hγ1_cont.sub continuous_const) hden_ne).mul
        ((((atC_diff Q_star).continuous.comp hγ1_cont).div ((atC_diff P_star).continuous.comp hγ1_cont) RW.hP_ne_gamma).mul
          continuous_const |>.mul ((atC_diff (fejerPoly m)).continuous.comp (continuous_const.div hγ1_cont hγ1_ne)))).mul
        hγ1'_cont).norm.div_const _
    have hdom_cont : Continuous (fun s : ℝ => K_int * (η ^ 2 / (η + circDist s t) ^ 3)) :=
      continuous_const.mul (continuous_const.div ((continuous_const.add
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm)).pow 3)
        fun s => pow_ne_zero 3 (by linarith only [hη_pos, circDist_nonneg s t]))
    have hint_bd : (∫ s in (0 : ℝ)..(2 * Real.pi),
        ‖(F (γ₁ s) / (γ₁ s - x)) *
          ((atC Q_star (γ₁ s) / atC P_star (γ₁ s)) * atC P_star x * atC (fejerPoly m) (x / γ₁ s)) * γ₁' s‖) /
        ‖atC Q_star x‖ ≤ Real.pi * K_int := by
      rw [← intervalIntegral.integral_div]
      calc _ ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), K_int * (η ^ 2 / (η + circDist s t) ^ 3) :=
            intervalIntegral.integral_mono_on (by positivity) (hint_norm_cont.intervalIntegrable _ _)
              (hdom_cont.intervalIntegrable _ _) fun s _ => hpt s
        _ = K_int * ∫ s in (0 : ℝ)..(2 * Real.pi), η ^ 2 / (η + circDist s t) ^ 3 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ K_int * Real.pi := mul_le_mul_of_nonneg_left (integral_eta_sq_div_eta_add_dist_cube hη_pos t) (by dsimp only [K_int]; positivity)
        _ = Real.pi * K_int := mul_comm _ _
    have hK_le : (64 * M_γ / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2)) ≤ 1 / (2 * M_det) := by
      have hm2 : 128 * M_det * M_γ / β₀ ^ 3 ≤ ((m : ℝ) * η) ^ 2 := by
        have h1 : Real.sqrt (128 * M_det * M_γ / β₀ ^ 3) ≤ (m : ℝ) * η := by
          dsimp only [K_m] at hm_η_ge; linarith only [hm_η_ge]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := (div_le_iff₀ (by positivity : 0 < β₀ ^ 3)).mp hm2
      linarith only [h3]
    calc (2 * Real.pi)⁻¹ * ‖∫ s in (0 : ℝ)..(2 * Real.pi), _‖ / ‖atC Q_star x‖
        ≤ (2 * Real.pi)⁻¹ * (∫ s in (0 : ℝ)..(2 * Real.pi), ‖_‖) / ‖atC Q_star x‖ := by
            gcongr; exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = (2 * Real.pi)⁻¹ * ((∫ s in (0 : ℝ)..(2 * Real.pi), ‖_‖) / ‖atC Q_star x‖) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * (Real.pi * K_int) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = (64 * M_γ / (β₀ ^ 3 * ((m : ℝ) * η) ^ 2)) * Real.exp (-C_88 * H t) := by
            dsimp only [K_int]; field_simp [Real.pi_pos.ne']; ring
      _ ≤ (1 / (2 * M_det)) * Real.exp (-C_88 * H t) :=
            mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
  -- Polynomial column `u_star = Q_star * dilate c₀ + P_R * dilate bDir`.
  let u_star : PairR :=
    (Q_star * dilatePoly ρ c₀.1 - P_R * dilatePoly ρ (V i₀).2,
     Q_star * dilatePoly ρ c₀.2 + P_R * dilatePoly ρ (V i₀).1)
  have hQ_ne_E : ∀ z ∈ E, atC Q_star z ≠ 0 := fun z hz => by
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    by_cases hz0 : z = 0
    · subst hz0; simpa using RW.hQ_ne 0 0 ⟨le_rfl, by linarith only [hΔ_pos 0]⟩
    · have h := RW.hQ_ne z.arg ‖z‖ ⟨norm_nonneg z, by linarith only [hzn, hΔ_pos z.arg]⟩
      have hze : ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
        simpa only [mul_comm (z.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I z
      rwa [hze] at h
  have hQ_inv_E : ∀ z ∈ E, ‖(atC Q_star z)⁻¹‖ ≤ Real.exp (C_Q / η) := fun z hz => by
    refine disk_max (f := fun w => (atC Q_star w)⁻¹)
      (fun w hw => ((atC_diff Q_star).differentiableAt.inv (hQ_ne_E w hw)).differentiableWithinAt)
      (fun w hw => ?_) hz
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hwe : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
      simpa only [hwn, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
    have h95 : -(C_Q / η) ≤ Real.log ‖atC Q_star w‖ := by
      have h := (abs_le.mp (RW.h95 w.arg)).1; rwa [hwe] at h
    have hpos : 0 < ‖atC Q_star w‖ := norm_pos_iff.mpr (hQ_ne_E w (sphere_subset_closedBall hw))
    rw [norm_inv]
    calc ‖atC Q_star w‖⁻¹ = Real.exp (-Real.log ‖atC Q_star w‖) := by rw [Real.exp_neg, Real.exp_log hpos]
      _ ≤ Real.exp (C_Q / η) := Real.exp_le_exp.mpr (by linarith only [h95])
  have hQ_E : ∀ z ∈ E, ‖atC Q_star z‖ ≤ Real.exp (C_Q / η) := fun z hz => by
    refine disk_max (atC_diff Q_star).differentiableOn (fun w hw => ?_) hz
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hwe : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
      simpa only [hwn, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
    have h95 := (abs_le.mp (RW.h95 w.arg)).2; rw [hwe] at h95
    have hpos : 0 < ‖atC Q_star w‖ := norm_pos_iff.mpr (hQ_ne_E w (sphere_subset_closedBall hw))
    exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr h95)
  have hdeg_u : ((max u_star.1.natDegree u_star.2.natDegree : ℕ) : ℝ) ≤ C_tot / η := by
    have hP_deg : (P_star.natDegree : ℝ) ≤ C_deg / η :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans RW.hdeg
    have hQ_deg : (Q_star.natDegree : ℝ) ≤ C_deg / η :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans RW.hdeg
    have hPR_d : (P_R.natDegree : ℝ) ≤ (C_deg + 2 * (K_m + 1)) / η := by
      have h1 : (P_R.natDegree : ℝ) ≤ max (Q_star.natDegree : ℝ) ((P_star.natDegree : ℝ) + 2 * (m : ℝ)) := by
        exact_mod_cast hPR_deg
      exact h1.trans (max_le
        (hQ_deg.trans (div_le_div_of_nonneg_right (by linarith only [hK_m_pos]) hη_pos.le))
        (by
          have h2 : (P_star.natDegree : ℝ) + 2 * (m : ℝ) ≤ C_deg / η + 2 * ((K_m + 1) / η) :=
            add_le_add hP_deg (mul_le_mul_of_nonneg_left hm_le (by norm_num))
          exact h2.trans_eq (by ring)))
    have htot_d : C_deg + 2 * (K_m + 1) + (D₀ : ℝ) ≤ C_tot := le_max_left _ _
    have h_entry : ∀ (A_p B_p : Polynomial ℝ), A_p.natDegree ≤ D₀ → B_p.natDegree ≤ D₀ →
        (Q_star * dilatePoly ρ A_p).natDegree ≤ max Q_star.natDegree P_R.natDegree + D₀ ∧
        (P_R * dilatePoly ρ B_p).natDegree ≤ max Q_star.natDegree P_R.natDegree + D₀ := fun A_p B_p hA hB =>
      ⟨natDegree_mul_le.trans (Nat.add_le_add (le_max_left _ _) ((dilatePoly_natDegree_le ρ A_p).trans hA)),
       natDegree_mul_le.trans (Nat.add_le_add (le_max_right _ _) ((dilatePoly_natDegree_le ρ B_p).trans hB))⟩
    have h1 := h_entry c₀.1 (V i₀).2 ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    have h2 := h_entry c₀.2 (V i₀).1 ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    have hnat : max u_star.1.natDegree u_star.2.natDegree ≤ max Q_star.natDegree P_R.natDegree + D₀ :=
      max_le ((natDegree_sub_le _ _).trans (max_le h1.1 h1.2)) ((natDegree_add_le _ _).trans (max_le h2.1 h2.2))
    calc ((max u_star.1.natDegree u_star.2.natDegree : ℕ) : ℝ)
        ≤ max (Q_star.natDegree : ℝ) (P_R.natDegree : ℝ) + (D₀ : ℝ) := by exact_mod_cast hnat
      _ ≤ (C_deg + 2 * (K_m + 1)) / η + (D₀ : ℝ) / η :=
          add_le_add (max_le (hQ_deg.trans (div_le_div_of_nonneg_right (by linarith only [hK_m_pos]) hη_pos.le)) hPR_d)
            (le_div_self (Nat.cast_nonneg _) hη_pos hη_le1)
      _ = (C_deg + 2 * (K_m + 1) + (D₀ : ℝ)) / η := by ring
      _ ≤ C_tot / η := div_le_div_of_nonneg_right htot_d hη_pos.le
  have hcol_bd_E : ∀ z ∈ E, ‖values u_star z‖ ≤ Real.exp (C_tot / η) := by
    have hT_bd : ∀ w ∈ sphere (0 : ℂ) 1, ‖values u_star w‖ ≤ Real.exp (C_tot / η) := fun w hw => by
      have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hwe : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
        simpa only [hwn, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
      let t := w.arg
      have hPR_bd : ‖atC P_R w‖ ≤ ‖atC Q_star w‖ * (2 * Real.exp (C_88 * H t)) := by
        have hQw_ne : atC Q_star w ≠ 0 := hQ_ne_E w (sphere_subset_closedBall hw)
        have h1 : ‖atC P_R w / atC Q_star w - F w‖ ≤ (1 / (2 * M_det)) * Real.exp (-C_88 * H t) := by
          have h := herr_T t
          dsimp only at h
          rwa [hwe] at h
        have h2 : ‖F w‖ ≤ Real.exp (C_88 * H t) := by
          have := h88_T t; rw [hwe] at this
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
              ‖product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹ :=
            Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
          linarith only [this, hsum_nn]
        have hH_nn : 0 ≤ H t := by linarith only [one_le_herglotzH hη_pos W (W.t_phi PD.ϕ_star) t]
        have h3 : (1 / (2 * M_det)) * Real.exp (-C_88 * H t) ≤ Real.exp (C_88 * H t) := by
          calc _ ≤ 1 * Real.exp (0 : ℝ) := mul_le_mul
                (by rw [div_le_one (by linarith only [hM_det1])]; linarith only [hM_det1])
                (Real.exp_le_exp.mpr (by nlinarith only [hC_88, hH_nn])) (Real.exp_pos _).le zero_le_one
            _ ≤ Real.exp (C_88 * H t) := by rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith only [hC_88, hH_nn])
        have h4 : ‖atC P_R w / atC Q_star w‖ ≤ 2 * Real.exp (C_88 * H t) := by
          have htri := norm_add_le (atC P_R w / atC Q_star w - F w) (F w)
          rw [sub_add_cancel] at htri; linarith only [htri, h1, h2, h3]
        have := mul_le_mul_of_nonneg_left h4 (norm_nonneg (atC Q_star w))
        rwa [← norm_mul, mul_div_cancel₀ _ hQw_ne] at this
      have hρw_E : (ρ : ℂ) * w ∈ E := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hwn, mul_one]
        exact hρ_lt1.le
      have hQ_bd : ‖atC Q_star w‖ ≤ Real.exp (C_Q / η) := hQ_E w (sphere_subset_closedBall hw)
      have hH_le : H t ≤ C_H / η := AP.hH_cap t
      have hcoeff_bd : ‖values u_star w‖ ≤
          Real.exp ((C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1) / η) := by
        have hmc : ‖values c₀ ((ρ : ℂ) * w)‖ ≤ M_c0 := hc0_bd _ hρw_E
        have hmv0 : ‖values (V i₀) ((ρ : ℂ) * w)‖ ≤ M_V := hV_bd i₀ _ hρw_E
        have hcm1 : ‖atC c₀.1 ((ρ : ℂ) * w)‖ ≤ M_c0 := (le_max_left _ _).trans (by simpa [Prod.norm_def, values] using hmc)
        have hcm2 : ‖atC c₀.2 ((ρ : ℂ) * w)‖ ≤ M_c0 := (le_max_right _ _).trans (by simpa [Prod.norm_def, values] using hmc)
        have hv1 : ‖atC (V i₀).1 ((ρ : ℂ) * w)‖ ≤ M_V := (le_max_left _ _).trans (by simpa [Prod.norm_def, values] using hmv0)
        have hv2 : ‖atC (V i₀).2 ((ρ : ℂ) * w)‖ ≤ M_V := (le_max_right _ _).trans (by simpa [Prod.norm_def, values] using hmv0)
        have h1 : ‖atC u_star.1 w‖ ≤ ‖atC Q_star w‖ * (M_c0 + 2 * M_V * Real.exp (C_88 * H t)) := by
          dsimp only [u_star]; rw [atC_sub, atC_mul, atC_mul, atC_dilatePoly, atC_dilatePoly]
          calc _ ≤ ‖atC Q_star w‖ * ‖atC c₀.1 ((ρ : ℂ) * w)‖ +
                  ‖atC P_R w‖ * ‖atC (V i₀).2 ((ρ : ℂ) * w)‖ := (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ ‖atC Q_star w‖ * M_c0 + (‖atC Q_star w‖ * (2 * Real.exp (C_88 * H t))) * M_V :=
                add_le_add (mul_le_mul_of_nonneg_left hcm1 (norm_nonneg _))
                  (mul_le_mul hPR_bd hv2 (norm_nonneg _) (by positivity))
            _ = _ := by ring
        have h2 : ‖atC u_star.2 w‖ ≤ ‖atC Q_star w‖ * (M_c0 + 2 * M_V * Real.exp (C_88 * H t)) := by
          dsimp only [u_star]; rw [atC_add, atC_mul, atC_mul, atC_dilatePoly, atC_dilatePoly]
          calc _ ≤ ‖atC Q_star w‖ * ‖atC c₀.2 ((ρ : ℂ) * w)‖ +
                  ‖atC P_R w‖ * ‖atC (V i₀).1 ((ρ : ℂ) * w)‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ ‖atC Q_star w‖ * M_c0 + (‖atC Q_star w‖ * (2 * Real.exp (C_88 * H t))) * M_V :=
                add_le_add (mul_le_mul_of_nonneg_left hcm2 (norm_nonneg _))
                  (mul_le_mul hPR_bd hv1 (norm_nonneg _) (by positivity))
            _ = _ := by ring
        have hmax : ‖values u_star w‖ ≤ ‖atC Q_star w‖ * (M_c0 + 2 * M_V * Real.exp (C_88 * H t)) := by
          rw [Prod.norm_def]; exact max_le h1 h2
        have hexp_ge1 : 1 ≤ Real.exp (C_88 * H t) :=
          Real.one_le_exp (by have := one_le_herglotzH hη_pos W (W.t_phi PD.ϕ_star) t; nlinarith only [hC_88, this])
        have hlin_exp : M_c0 + 2 * M_V ≤ Real.exp ((M_c0 + 2 * M_V + 1) / η) := by
          have h1' : M_c0 + 2 * M_V ≤ Real.exp (M_c0 + 2 * M_V) := by linarith only [Real.add_one_le_exp (M_c0 + 2 * M_V)]
          exact h1'.trans (Real.exp_le_exp.mpr ((by linarith only [hM_c01, hM_V1] : M_c0 + 2 * M_V ≤ M_c0 + 2 * M_V + 1).trans
            (le_div_self (by linarith only [hM_c01, hM_V1]) hη_pos hη_le1)))
        calc ‖values u_star w‖
            ≤ ‖atC Q_star w‖ * ((M_c0 + 2 * M_V) * Real.exp (C_88 * H t)) :=
              hmax.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hexp_ge1, hM_c01]) (norm_nonneg _))
          _ ≤ Real.exp (C_Q / η) * (Real.exp ((M_c0 + 2 * M_V + 1) / η) * Real.exp (C_88 * (C_H / η))) :=
              mul_le_mul hQ_bd (mul_le_mul hlin_exp
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH_le hC_88.le)) (Real.exp_pos _).le (Real.exp_pos _).le)
                (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1) / η) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      exact hcoeff_bd.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hη_pos.le))
    intro z hz
    rw [Prod.norm_def]
    exact max_le
      (disk_max (atC_diff u_star.1).differentiableOn
        (fun w hw => (le_max_left _ _).trans (by simpa [Prod.norm_def, values] using hT_bd w hw)) hz)
      (disk_max (atC_diff u_star.2).differentiableOn
        (fun w hw => (le_max_right _ _).trans (by simpa [Prod.norm_def, values] using hT_bd w hw)) hz)
  have hrow_bd_E : ∀ i : Fin p, ∀ z ∈ E, ‖radial V r i z‖ ≤ Real.exp (C_tot / η) := fun i z hz => by
    have hρz_E : (ρ : ℂ) * z ∈ E := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hρ_lt1.le).trans (mem_closedBall_zero_iff.mp hz)
    have h1 := hV_bd i _ hρz_E
    have h2 : M_V ≤ Real.exp (M_V / η) :=
      (by linarith only [Real.add_one_le_exp M_V] : M_V ≤ Real.exp M_V).trans
        (Real.exp_le_exp.mpr (le_div_self (by linarith only [hM_V1]) hη_pos hη_le1))
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hη_pos.le)))
  have hprod_lb_E : ∀ i : Fin p, ∀ z ∈ E,
      1 ≤ Real.exp (C_tot / η) * ‖product (radial V r i z) (values u_star z)‖ := fun i z hz => by
    by_cases hi : i = i₀
    · subst hi
      have heq : product (radial V r i₀ z) (values u_star z) = atC Q_star z := by
        dsimp only [radial, values, u_star, product]
        rw [atC_sub, atC_add, atC_mul, atC_mul, atC_mul, atC_mul,
          atC_dilatePoly, atC_dilatePoly, atC_dilatePoly, atC_dilatePoly]
        have hcz := hc ((ρ : ℂ) * z)
        dsimp only [values, product] at hcz
        linear_combination atC Q_star z * hcz
      rw [heq]
      have hne := hQ_ne_E z hz
      have hinv := hQ_inv_E z hz
      have hCQ_le : C_Q ≤ C_tot := by
        have h1 : C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1 ≤ C_tot :=
          (le_max_right M_V _).trans (le_max_right _ _)
        have h2 : 0 ≤ C_88 * C_H := mul_nonneg hC_88.le hC_H.le
        linarith only [h1, h2, hM_c01, hM_V1]
      have hle : ‖(atC Q_star z)⁻¹‖ ≤ Real.exp (C_tot / η) :=
        hinv.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hCQ_le hη_pos.le))
      rw [norm_inv] at hle
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)).mp hle
    · let g_i : ℂ → ℂ := fun w => product (radial V r i w) (values u_star w)
      let g_i0 : ℂ → ℂ := fun w => atC Q_star w *
        product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)
      have hgi0_ne : ∀ w ∈ E, g_i0 w ≠ 0 := fun w hw => by
        refine mul_ne_zero (hQ_ne_E w hw) ?_
        have hρw_Ω : (ρ : ℂ) * w ∈ DS.Ω_sol := by
          have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
          by_cases hw0 : w = 0
          · subst hw0
            have hB0 : 0 < β_def * B 0 := mul_pos hβ_def (lt_of_lt_of_le hη_pos (hB_lo 0))
            simpa using DS.hΩ_collar 0 0 ⟨le_rfl, by linarith only [hρ_pos, hB0]⟩
          · have hBw : 0 < β_def * B w.arg := mul_pos hβ_def (lt_of_lt_of_le hη_pos (hB_lo w.arg))
            have h := DS.hΩ_collar w.arg (ρ * ‖w‖) ⟨mul_nonneg hρ_pos.le (norm_nonneg w), by
              rw [← hρ_eq]
              exact (mul_le_of_le_one_right hρ_pos.le hwn).trans (by linarith only [hBw])⟩
            have hwe : ((ρ * ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (w.arg : ℂ)) = (ρ : ℂ) * w := by
              have h1 : (‖w‖ : ℂ) * Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
                simpa only [mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
              push_cast; rw [mul_assoc, h1]
            rwa [hwe] at h
        exact DS.havoid _ hρw_Ω i hi
      have hgi_diff : DifferentiableOn ℂ g_i E :=
        (((values_diff (V i)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).fst.mul
          (atC_diff u_star.1).differentiableOn).add
        (((values_diff (V i)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).snd.mul
          (atC_diff u_star.2).differentiableOn)
      have hF_d_E : DifferentiableOn ℂ F E := hF_diff.mono fun w hw => by
        have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
        by_cases hw0 : w = 0
        · subst hw0; simpa using hΩ_F_sub 0 0 ⟨le_rfl, by linarith only [hΔ_pos 0]⟩
        · have h := hΩ_F_sub w.arg ‖w‖ ⟨norm_nonneg w, by linarith only [hwn, hΔ_pos w.arg]⟩
          have hwe : ((‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
            simpa only [mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
          rwa [hwe] at h
      have hgi0_diff : DifferentiableOn ℂ g_i0 E := by
        have hc0_eq : ∀ w : ℂ, cCol V c₀ i₀ ((ρ : ℂ) * w) 0 = values c₀ ((ρ : ℂ) * w) := fun w => by
          unfold cCol vRow rows; simp [hc ((ρ : ℂ) * w)]
        have hfn : g_i0 = fun w => atC Q_star w *
            ((values (V i) ((ρ : ℂ) * w)).1 * ((values c₀ ((ρ : ℂ) * w)).1 + F w * -(values (V i₀) ((ρ : ℂ) * w)).2) +
             (values (V i) ((ρ : ℂ) * w)).2 * ((values c₀ ((ρ : ℂ) * w)).2 + F w * (values (V i₀) ((ρ : ℂ) * w)).1)) := by
          funext w; dsimp only [g_i0, radial, product, bDir]; rw [hc0_eq]; unfold vRow rows
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.zero_apply,
            Prod.fst_zero, Prod.snd_zero, add_zero]
          ring
        rw [hfn]
        exact (atC_diff Q_star).differentiableOn.mul
          ((((values_diff (V i)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).fst.mul
            (((values_diff c₀).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).fst.add
              (hF_d_E.mul ((values_diff (V i₀)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).snd.neg))).add
           (((values_diff (V i)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).snd.mul
            (((values_diff c₀).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).snd.add
              (hF_d_E.mul ((values_diff (V i₀)).differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) (fun _ _ => Set.mem_univ _)).fst))))
      have hrel_eq : ∀ w : ℂ, g_i w - g_i0 w =
          (atC P_R w - F w * atC Q_star w) * det (values (V i₀) ((ρ : ℂ) * w)) (values (V i) ((ρ : ℂ) * w)) := fun w => by
        have hc0_eq : cCol V c₀ i₀ ((ρ : ℂ) * w) 0 = values c₀ ((ρ : ℂ) * w) := by
          unfold cCol vRow rows; simp [hc ((ρ : ℂ) * w)]
        dsimp only [g_i, g_i0, radial, product, u_star, bDir, det, ρ]
        have hρ_eq_r : (ρ : ℂ) = (r : ℂ) := rfl
        rw [hc0_eq]; unfold vRow rows
        simp only [atC_sub, atC_add, atC_mul, atC_dilatePoly, values, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
          add_zero, hρ_eq_r, mul_comm (r : ℂ) w]
        ring
      have hrel_E : ‖(g_i z - g_i0 z) / g_i0 z‖ ≤ 1 / 2 := by
        refine disk_max (f := fun w => (g_i w - g_i0 w) / g_i0 w)
          ((hgi_diff.sub hgi0_diff).div hgi0_diff hgi0_ne) (fun w hw => ?_) hz
        have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hwe : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
          simpa only [hwn, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
        have hρw_E : (ρ : ℂ) * w ∈ E := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hwn, mul_one]
          exact hρ_lt1.le
        have hprod_inv : ‖product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹ ≤
            Real.exp (C_88 * H w.arg) := by
          have h := h88_T w.arg; rw [hwe] at h
          have hterm := Finset.single_le_sum
            (f := fun j => ‖product (radial V r j w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹)
            (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          linarith only [h, hterm, norm_nonneg (F w)]
        have hQw_ne : atC Q_star w ≠ 0 := hQ_ne_E w (sphere_subset_closedBall hw)
        have hrew : (g_i w - g_i0 w) / g_i0 w =
            (atC P_R w / atC Q_star w - F w) *
            det (values (V i₀) ((ρ : ℂ) * w)) (values (V i) ((ρ : ℂ) * w)) *
            (product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0))⁻¹ := by
          rw [hrel_eq w]; dsimp only [g_i0]; field_simp [hQw_ne]
        rw [hrew, norm_mul, norm_mul, norm_inv]
        have he1 : ‖atC P_R w / atC Q_star w - F w‖ ≤ (1 / (2 * M_det)) * Real.exp (-C_88 * H w.arg) := by
          simpa only [hwe] using herr_T w.arg
        calc _ ≤ ((1 / (2 * M_det)) * Real.exp (-C_88 * H w.arg)) * M_det * Real.exp (C_88 * H w.arg) :=
              mul_le_mul (mul_le_mul he1 (hdet_bd i _ hρw_E) (norm_nonneg _) (by positivity))
                hprod_inv (by positivity) (by positivity)
          _ = 1 / 2 := by
              rw [show ((1 / (2 * M_det)) * Real.exp (-C_88 * H w.arg)) * M_det * Real.exp (C_88 * H w.arg) =
                (1 / (2 * M_det) * M_det) * (Real.exp (-C_88 * H w.arg) * Real.exp (C_88 * H w.arg)) by ring,
                ← Real.exp_add]
              have hMne : M_det ≠ 0 := by linarith only [hM_det1]
              rw [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]; field_simp [hMne]
      have hgi0_inv_E : ‖(g_i0 z)⁻¹‖ ≤ Real.exp ((C_Q + C_88 * C_H) / η) := by
        refine disk_max (f := fun w => (g_i0 w)⁻¹)
          (fun w hw => (hgi0_diff w hw).inv (hgi0_ne w hw))
          (fun w hw => ?_) hz
        have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hwe : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
          simpa only [hwn, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] using Complex.norm_mul_exp_arg_mul_I w
        have hprod_inv : ‖product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹ ≤
            Real.exp (C_88 * H w.arg) := by
          have h := h88_T w.arg; rw [hwe] at h
          have hterm := Finset.single_le_sum
            (f := fun j => ‖product (radial V r j w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹)
            (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          linarith only [h, hterm, norm_nonneg (F w)]
        dsimp only [g_i0]; rw [norm_inv, norm_mul, mul_inv, ← norm_inv]
        calc ‖(atC Q_star w)⁻¹‖ *
              ‖product (radial V r i w) (cCol V c₀ i₀ ((ρ : ℂ) * w) 0 + F w • bDir V i₀ ((ρ : ℂ) * w) 0)‖⁻¹
            ≤ Real.exp (C_Q / η) * Real.exp (C_88 * (C_H / η)) :=
              mul_le_mul (hQ_inv_E w (sphere_subset_closedBall hw))
                (hprod_inv.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (AP.hH_cap w.arg) hC_88.le)))
                (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((C_Q + C_88 * C_H) / η) := by rw [← Real.exp_add]; congr 1; ring
      have hgi0_pos : 0 < ‖g_i0 z‖ := norm_pos_iff.mpr (hgi0_ne z hz)
      have hgi_lo : (1 / 2 : ℝ) * ‖g_i0 z‖ ≤ ‖g_i z‖ := by
        rw [norm_div, div_le_iff₀ hgi0_pos] at hrel_E
        have htri := norm_sub_norm_le (g_i0 z) (g_i0 z - g_i z)
        rw [sub_sub_cancel, norm_sub_rev] at htri
        linarith only [htri, hrel_E]
      have h2_exp : (2 : ℝ) ≤ Real.exp (1 / η) :=
        (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (le_div_self zero_le_one hη_pos hη_le1))
      rw [norm_inv] at hgi0_inv_E
      have h1_le : 1 ≤ Real.exp ((C_Q + C_88 * C_H) / η) * ‖g_i0 z‖ :=
        (inv_le_iff_one_le_mul₀ hgi0_pos).mp hgi0_inv_E
      calc (1 : ℝ) ≤ Real.exp ((C_Q + C_88 * C_H) / η) * ‖g_i0 z‖ := h1_le
        _ = (2 * Real.exp ((C_Q + C_88 * C_H) / η)) * ((1 / 2 : ℝ) * ‖g_i0 z‖) := by ring
        _ ≤ Real.exp ((C_Q + C_88 * C_H + 1) / η) * ‖g_i z‖ := by
            refine mul_le_mul ?_ hgi_lo (by positivity) (Real.exp_pos _).le
            calc 2 * Real.exp ((C_Q + C_88 * C_H) / η)
                ≤ Real.exp (1 / η) * Real.exp ((C_Q + C_88 * C_H) / η) :=
                  mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos _).le
              _ = Real.exp ((C_Q + C_88 * C_H + 1) / η) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (C_tot / η) * ‖g_i z‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (by have h1 : C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1 ≤ C_tot :=
                    (le_max_right M_V (C_Q + C_88 * C_H + M_c0 + 2 * M_V + 1)).trans (le_max_right _ _)
                  linarith only [h1, hM_c01, hM_V1]) hη_pos.le)) (norm_nonneg _)
  obtain ⟨v, hv_works, hv_size⟩ := integer_exponential e hdeg_u hcol_bd_E hrow_bd_E hprod_lb_E
  refine ⟨v, hv_works, hv_size.mono ?_⟩
  dsimp only [C_final, η]
  have h12 : (12 : ℝ) ≤ 12 / (1 - r) := le_div_self (by norm_num) hη_pos hη_le1
  calc 8 * (C_tot / (1 - r)) + 12 = (8 * C_tot) / (1 - r) + 12 := by ring
    _ ≤ (8 * C_tot) / (1 - r) + 12 / (1 - r) := add_le_add_right h12 _
    _ = (8 * C_tot + 12) / (1 - r) := by ring

end Boundary12
