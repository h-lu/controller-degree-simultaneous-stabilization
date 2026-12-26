module

public import Boundary12.DeformLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 9.1 (eqs. 9.1–9.3): integral estimate for distant arcs, symmetric
equal-mass arc subdivision of `T`, midpoint comparability, and uniform
weighted sums `∑ m_ν ≲ η⁻¹`, `∑ m_ν log (8 / (h_ν + d)) ≲ η⁻¹`,
`∑ m_ν L_ν(t)^4 ≲ H(t)`. -/

@[expose] public section

open Metric Set Filter MeasureTheory DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

noncomputable section

namespace Boundary12

/-! ### 1. Basic properties of `circDist` and the integral eq. (9.1) -/

private theorem circDist_le_two (t s : ℝ) : circDist t s ≤ 2 := by
  calc circDist t s = ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
    _ ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num

private theorem circDist_neg_right (t s : ℝ) :
    circDist t (2 * Real.pi - s) = circDist t (-s) := by
  dsimp only [circDist]
  rw [show Complex.I * ((2 * Real.pi - s : ℝ) : ℂ) =
      Complex.I * ((-s : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem continuous_circDist_left (c : ℝ) : Continuous (fun s : ℝ => circDist s c) :=
  ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
    continuous_const).norm

/-- Truncated circle integral `∫₀^{2π} (a + circDist s t)⁻² ds ≤ π / a`. -/
theorem integral_inv_circDist_shift_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), 1 / (a + circDist s t) ^ 2 ≤ Real.pi / a := by
  let f : ℝ → ℝ := fun s => 1 / (a + circDist s t) ^ 2
  have hper : Function.Periodic f (2 * Real.pi) := fun s => by
    dsimp only [f]; rw [circDist_add_two_pi_left]
  have hcont_f : Continuous f :=
    continuous_const.div ((continuous_const.add (continuous_circDist_left t)).pow 2)
      fun s => pow_ne_zero 2 (by linarith [circDist_nonneg s t])
  have hshift := hper.intervalIntegral_add_eq 0 (t - Real.pi)
  have hshift' : ∫ s in (0 : ℝ)..(2 * Real.pi), f s =
      ∫ s in (t - Real.pi)..(t + Real.pi), f s := by
    have h1 : (t - Real.pi) + 2 * Real.pi = t + Real.pi := by ring
    rw [zero_add, h1] at hshift; exact hshift
  rw [hshift']
  have hsplit : ∫ s in (t - Real.pi)..(t + Real.pi), f s =
      (∫ s in (t - Real.pi)..t, f s) + (∫ s in t..(t + Real.pi), f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hdom : ∀ s ∈ Icc (t - Real.pi) (t + Real.pi),
      f s ≤ (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + |s - t|) ^ 2 := fun s hs => by
    have h1 : |s - t| ≤ (Real.pi / 2) * circDist s t :=
      abs_le_pi_div_two_mul_circDist (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : (Real.pi / 2) * a + |s - t| ≤ (Real.pi / 2) * (a + circDist s t) := by linarith
    have hp : 0 < (Real.pi / 2) * a + |s - t| := by positivity
    dsimp only [f]
    calc 1 / (a + circDist s t) ^ 2
        = (Real.pi / 2) ^ 2 / ((Real.pi / 2) * (a + circDist s t)) ^ 2 := by
            have hpi : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
            have hden : a + circDist s t ≠ 0 := by linarith [circDist_nonneg s t]
            field_simp [hpi, hden]
      _ ≤ (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + |s - t|) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
              (pow_le_pow_left₀ hp.le h2 2)
  have hright : ∫ s in t..(t + Real.pi), f s ≤ Real.pi / (2 * a) := by
    have hg_cont : ContinuousOn (fun s => (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + (s - t)) ^ 2)
        (Icc t (t + Real.pi)) :=
      continuousOn_const.div ((continuousOn_const.add (continuousOn_id.sub continuousOn_const)).pow 2)
        fun s hs => pow_ne_zero 2 (by change (Real.pi / 2) * a + (s - t) ≠ 0; nlinarith [hs.1, Real.pi_pos, ha])
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hcont_f.intervalIntegrable _ _) (hg_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
      fun s hs => by
        have h := hdom s ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
        rwa [abs_of_nonneg (by linarith [hs.1])] at h
    calc ∫ s in t..(t + Real.pi), f s
        ≤ ∫ s in t..(t + Real.pi), (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + (s - t)) ^ 2 := hmono
      _ = (Real.pi / 2) ^ 2 * ∫ u in (0 : ℝ)..Real.pi, 1 / ((Real.pi / 2) * a + u) ^ 2 := by
            have hs := intervalIntegral.integral_comp_sub_right
              (fun u => 1 / ((Real.pi / 2) * a + u) ^ 2) t (a := t) (b := t + Real.pi)
            rw [sub_self, add_sub_cancel_left] at hs
            simp_rw [div_eq_mul_one_div ((Real.pi / 2) ^ 2)]
            rw [intervalIntegral.integral_const_mul, hs]
      _ ≤ (Real.pi / 2) ^ 2 * (1 / ((Real.pi / 2) * a)) :=
            mul_le_mul_of_nonneg_left (integral_inv_shift_sq_le (by positivity) Real.pi_pos.le) (by positivity)
      _ = Real.pi / (2 * a) := by field_simp [Real.pi_pos.ne', ha.ne']
  have hleft : ∫ s in (t - Real.pi)..t, f s ≤ Real.pi / (2 * a) := by
    have hg_cont : ContinuousOn (fun s => (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + (t - s)) ^ 2)
        (Icc (t - Real.pi) t) :=
      continuousOn_const.div ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2)
        fun s hs => pow_ne_zero 2 (by change (Real.pi / 2) * a + (t - s) ≠ 0; nlinarith [hs.2, Real.pi_pos, ha])
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hcont_f.intervalIntegrable _ _) (hg_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
      fun s hs => by
        have h := hdom s ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
        rwa [abs_of_nonpos (by linarith [hs.2]), neg_sub] at h
    calc ∫ s in (t - Real.pi)..t, f s
        ≤ ∫ s in (t - Real.pi)..t, (Real.pi / 2) ^ 2 / ((Real.pi / 2) * a + (t - s)) ^ 2 := hmono
      _ = (Real.pi / 2) ^ 2 * ∫ u in (0 : ℝ)..Real.pi, 1 / ((Real.pi / 2) * a + u) ^ 2 := by
            have hs := intervalIntegral.integral_comp_sub_left
              (fun u => 1 / ((Real.pi / 2) * a + u) ^ 2) t (a := t - Real.pi) (b := t)
            rw [sub_self, show t - (t - Real.pi) = Real.pi by ring] at hs
            simp_rw [div_eq_mul_one_div ((Real.pi / 2) ^ 2)]
            rw [intervalIntegral.integral_const_mul, hs]
      _ ≤ (Real.pi / 2) ^ 2 * (1 / ((Real.pi / 2) * a)) :=
            mul_le_mul_of_nonneg_left (integral_inv_shift_sq_le (by positivity) Real.pi_pos.le) (by positivity)
      _ = Real.pi / (2 * a) := by field_simp [Real.pi_pos.ne', ha.ne']
  exact (add_le_add hleft hright).trans_eq (by field_simp [ha.ne']; ring)

/-- **Equation (9.1)**: `∫_T B(s)² / (B(s) + d(s,t))² ds ≤ (32π + 8π C_sum2) B(t)`. -/
theorem integral_B_sq_div_B_add_dist_sq {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η)
    (W : WidthData A P η) {ϕ : ℝ → ℝ}
    (hϕ_all : IsAllowedPhase P.κ₀ ϕ) (hϕ_bd : ∀ t, |ϕ t| ≤ Real.sqrt η) (t : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi),
      (herglotzB W (W.t_phi ϕ) s) ^ 2 / (herglotzB W (W.t_phi ϕ) s + circDist s t) ^ 2 ≤
      (32 * Real.pi + 8 * Real.pi * W.C_sum2) * herglotzB W (W.t_phi ϕ) t := by
  let B := herglotzB W (W.t_phi ϕ)
  let D := fun (j : Fin W.n_c) (s : ℝ) => W.ℓ j + circDist s (W.t_phi ϕ j)
  have hℓ_pos : ∀ j : Fin W.n_c, 0 < W.ℓ j := fun j => by
    have hT_ge1 : 1 ≤ W.T_val j := by
      rw [W.hT_def j, Real.le_sqrt (by norm_num) (div_nonneg (hη.le.trans (W.ha0_ge j)) hη.le), one_pow]
      exact (one_le_div hη).mpr (W.ha0_ge j)
    rw [W.hℓ_def j]; exact mul_pos hη (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hT_ge1))
  have hD_pos : ∀ j s, 0 < D j s := fun j s => by linarith [hℓ_pos j, circDist_nonneg s (W.t_phi ϕ j)]
  have hB_pos : ∀ s, 0 < B s := fun s => hη.trans_le (herglotzB_nonneg hη W (W.t_phi ϕ) s)
  let g_dom : ℝ → ℝ := fun s =>
    128 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2 +
    8 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)
  have hpoint : ∀ s : ℝ, (B s) ^ 2 / (B s + circDist s t) ^ 2 ≤ g_dom s := fun s => by
    classical
    let S_far : Finset (Fin W.n_c) := Finset.univ.filter fun j => D j t / 2 ≤ D j s
    let S_near : Finset (Fin W.n_c) := Finset.univ.filter fun j => D j s < D j t / 2
    let B_far : ℝ := η + ∑ j ∈ S_far, (W.ℓ j) ^ 3 / (D j s) ^ 2
    let B_near : ℝ := ∑ j ∈ S_near, (W.ℓ j) ^ 3 / (D j s) ^ 2
    have hsplit : B s = B_far + B_near := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin W.n_c => D j t / 2 ≤ D j s)
        (fun j => (W.ℓ j) ^ 3 / (D j s) ^ 2)
      simp_rw [not_le] at h
      dsimp only [B, herglotzB, B_far, B_near, S_far, S_near, D]; linarith
    have hBf_nn : 0 ≤ B_far := by
      dsimp only [B_far]
      linarith [Finset.sum_nonneg (s := S_far) fun j _ => div_nonneg (pow_nonneg (hℓ_pos j).le 3) (sq_nonneg (D j s))]
    have hBn_nn : 0 ≤ B_near :=
      Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (hℓ_pos j).le 3) (sq_nonneg (D j s))
    have hBf_le_Bs : B_far ≤ B s := by linarith
    have hBf_le_4Bt : B_far ≤ 4 * B t := by
      have hsum : ∑ j ∈ S_far, (W.ℓ j) ^ 3 / (D j s) ^ 2 ≤
          4 * ∑ j ∈ S_far, (W.ℓ j) ^ 3 / (D j t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hge : D j t / 2 ≤ D j s := (Finset.mem_filter.mp hj).2
        calc (W.ℓ j) ^ 3 / (D j s) ^ 2
            ≤ (W.ℓ j) ^ 3 / (D j t / 2) ^ 2 :=
              div_le_div_of_nonneg_left (pow_nonneg (hℓ_pos j).le 3) (by have := hD_pos j t; positivity)
                (pow_le_pow_left₀ (by have := hD_pos j t; positivity) hge 2)
          _ = 4 * ((W.ℓ j) ^ 3 / (D j t) ^ 2) := by field_simp [(hD_pos j t).ne']; ring
      have hsub : ∑ j ∈ S_far, (W.ℓ j) ^ 3 / (D j t) ^ 2 ≤
          ∑ j : Fin W.n_c, (W.ℓ j) ^ 3 / (D j t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => div_nonneg (pow_nonneg (hℓ_pos j).le 3) (sq_nonneg _)
      dsimp only [B_far, B, herglotzB]; linarith
    have hfar_bd : B_far / (B s + circDist s t) ≤ 8 * B t / (4 * B t + circDist s t) := by
      have hd_nn : 0 ≤ circDist s t := circDist_nonneg s t
      have hden1 : 0 < B s + circDist s t := by linarith [hB_pos s]
      have hden2 : 0 < 4 * B t + circDist s t := by linarith [hB_pos t]
      by_cases hd : circDist s t ≤ 4 * B t
      · calc B_far / (B s + circDist s t) ≤ 1 := (div_le_one hden1).mpr (by linarith)
          _ ≤ 8 * B t / (4 * B t + circDist s t) := (one_le_div hden2).mpr (by linarith)
      · push Not at hd
        calc B_far / (B s + circDist s t)
            ≤ 4 * B t / circDist s t := div_le_div₀ (by linarith [hB_pos t]) hBf_le_4Bt (by linarith [hB_pos t]) (by linarith [hB_pos s])
          _ ≤ 8 * B t / (4 * B t + circDist s t) := by
              rw [div_le_div_iff₀ (by linarith [hB_pos t]) hden2]; nlinarith [hB_pos t]
    have hfar_sq : (B_far / (B s + circDist s t)) ^ 2 ≤ 64 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2 := by
      have := pow_le_pow_left₀ (div_nonneg hBf_nn (by linarith [hB_pos s, circDist_nonneg s t])) hfar_bd 2
      simpa only [div_pow, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] using this
    have hnear_sq : (B_near / (B s + circDist s t)) ^ 2 ≤
        4 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) := by
      have hcs : B_near ^ 2 ≤ (∑ j ∈ S_near, (W.ℓ j) ^ 2 / (D j s) ^ 2) *
          (∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_near
          (fun j => W.ℓ j / D j s) (fun j => (W.ℓ j) ^ 2 / D j s)
        have hlhs : ∑ j ∈ S_near, (W.ℓ j / D j s) * ((W.ℓ j) ^ 2 / D j s) = B_near :=
          Finset.sum_congr rfl fun j _ => by ring
        have hr1 : ∑ j ∈ S_near, (W.ℓ j / D j s) ^ 2 = ∑ j ∈ S_near, (W.ℓ j) ^ 2 / (D j s) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by ring
        have hr2 : ∑ j ∈ S_near, ((W.ℓ j) ^ 2 / D j s) ^ 2 = ∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by ring
        rwa [hlhs, hr1, hr2] at h1
      have hsum2_s : ∑ j ∈ S_near, (W.ℓ j) ^ 2 / (D j s) ^ 2 ≤ W.C_sum2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)).trans (W.hsum2 ϕ hϕ_all hϕ_bd s)
      have hBn_bd : B_near ^ 2 ≤ W.C_sum2 * ∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hsum2_s
          (Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (hℓ_pos j).le 4) (sq_nonneg _)))
      have hdiv_sum : (∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2) / (B s + circDist s t) ^ 2 ≤
          4 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
        calc ∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2 / (B s + circDist s t) ^ 2
            ≤ ∑ j ∈ S_near, 4 * (((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : D j s < D j t / 2 := (Finset.mem_filter.mp hj).2
              have htri : D j t - D j s ≤ circDist s t := by
                dsimp only [D]
                have := circDist_triangle t s (W.t_phi ϕ j)
                rw [circDist_symm t s] at this; linarith
              have hd_ge : D j t / 2 ≤ B s + circDist s t := by linarith [hB_pos s]
              have hd_sq : (D j t / 2) ^ 2 ≤ (B s + circDist s t) ^ 2 :=
                pow_le_pow_left₀ (by have := hD_pos j t; positivity) hd_ge 2
              calc (W.ℓ j) ^ 4 / (D j s) ^ 2 / (B s + circDist s t) ^ 2
                  ≤ (W.ℓ j) ^ 4 / (D j s) ^ 2 / (D j t / 2) ^ 2 :=
                    div_le_div_of_nonneg_left (div_nonneg (pow_nonneg (hℓ_pos j).le 4) (sq_nonneg _))
                      (by have := hD_pos j t; positivity) hd_sq
                _ = 4 * (((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) := by
                    field_simp [(hD_pos j s).ne', (hD_pos j t).ne']; ring
          _ ≤ ∑ j : Fin W.n_c, 4 * (((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ => mul_nonneg (by norm_num) (mul_nonneg
                  (div_nonneg (pow_nonneg (hℓ_pos j).le 4) (sq_nonneg _))
                  (div_nonneg zero_le_one (sq_nonneg _)))
      calc (B_near / (B s + circDist s t)) ^ 2 = B_near ^ 2 / (B s + circDist s t) ^ 2 := div_pow _ _ 2
        _ ≤ W.C_sum2 * ((∑ j ∈ S_near, (W.ℓ j) ^ 4 / (D j s) ^ 2) / (B s + circDist s t) ^ 2) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hBn_bd (sq_nonneg _)
        _ ≤ W.C_sum2 * (4 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_sum W.hC_sum2.le
        _ = 4 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) := by ring
    have hsq2 : ((B_far + B_near) / (B s + circDist s t)) ^ 2 ≤
        2 * (B_far / (B s + circDist s t)) ^ 2 + 2 * (B_near / (B s + circDist s t)) ^ 2 := by
      have h : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
      simpa only [add_div] using h (B_far / (B s + circDist s t)) (B_near / (B s + circDist s t))
    have hrew_lhs : (B s) ^ 2 / (B s + circDist s t) ^ 2 = ((B_far + B_near) / (B s + circDist s t)) ^ 2 := by
      rw [div_pow, ← hsplit]
    rw [hrew_lhs]; dsimp only [g_dom]
    linarith only [hsq2, hfar_sq, hnear_sq,
      show 2 * (64 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2) = 128 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2 by ring,
      show 2 * (4 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) =
        8 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) by ring]
  have hcont_lhs : Continuous (fun s => (B s) ^ 2 / (B s + circDist s t) ^ 2) :=
    ((herglotzB_cont hη W (W.t_phi ϕ)).pow 2).div
      (((herglotzB_cont hη W (W.t_phi ϕ)).add (continuous_circDist_left t)).pow 2)
      fun s => pow_ne_zero 2 (by linarith [hB_pos s, circDist_nonneg s t])
  have hcont_sum : Continuous (fun s => ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) := by
    have hterm : ∀ j : Fin W.n_c, Continuous (fun s => ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) := fun j =>
      continuous_const.mul (continuous_const.div
        ((continuous_const.add (continuous_circDist_left (W.t_phi ϕ j))).pow 2)
        fun s => pow_ne_zero 2 (hD_pos j s).ne')
    exact Finset.induction_on (Finset.univ : Finset (Fin W.n_c)) (by simpa using continuous_const)
      fun a s ha ih => by
        have hfn : (fun r => ∑ j ∈ insert a s, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2)) =
            fun r => ((W.ℓ a) ^ 4 / (D a t) ^ 2) * (1 / (D a r) ^ 2) +
              ∑ j ∈ s, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2) :=
          funext fun r => Finset.sum_insert ha
        rw [hfn]; exact (hterm a).add ih
  have hcont_rhs : Continuous g_dom :=
    (continuous_const.div ((continuous_const.add (continuous_circDist_left t)).pow 2)
      fun s => pow_ne_zero 2 (by linarith only [hB_pos t, circDist_nonneg s t] : (4 * B t + circDist s t) ≠ 0)).add
    (continuous_const.mul hcont_sum)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun s _ => hpoint s
  have hpart1 : ∫ s in (0 : ℝ)..(2 * Real.pi), 128 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2 ≤
      32 * Real.pi * B t := by
    have h1 : (fun s => 128 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2) =
        fun s => 128 * (B t) ^ 2 * (1 / (4 * B t + circDist s t) ^ 2) := by funext s; ring
    rw [h1, intervalIntegral.integral_const_mul]
    calc 128 * (B t) ^ 2 * ∫ s in (0 : ℝ)..(2 * Real.pi), 1 / (4 * B t + circDist s t) ^ 2
        ≤ 128 * (B t) ^ 2 * (Real.pi / (4 * B t)) :=
          mul_le_mul_of_nonneg_left (integral_inv_circDist_shift_sq_le (by linarith [hB_pos t]) t) (by positivity)
      _ = 32 * Real.pi * B t := by field_simp [(hB_pos t).ne']; ring
  have hpart2 : ∫ s in (0 : ℝ)..(2 * Real.pi),
      8 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) ≤
      8 * Real.pi * W.C_sum2 * B t := by
    have hfin_int : ∀ (S : Finset (Fin W.n_c)),
        ∫ s in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ S, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) =
        ∑ j ∈ S, ∫ s in (0 : ℝ)..(2 * Real.pi), ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) := fun S => by
      classical
      have hterm_i : ∀ j : Fin W.n_c, IntervalIntegrable
          (fun s => ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) volume 0 (2 * Real.pi) := fun j =>
        (continuous_const.mul (continuous_const.div
          ((continuous_const.add (continuous_circDist_left (W.t_phi ϕ j))).pow 2)
          fun s => pow_ne_zero 2 (hD_pos j s).ne')).intervalIntegrable _ _
      refine Finset.induction_on S (by simp) fun a s ha ih => ?_
      have hsum_i : IntervalIntegrable
          (fun r => ∑ j ∈ s, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2)) volume 0 (2 * Real.pi) := by
        refine Finset.induction_on s (by simpa using intervalIntegrable_const (c := (0 : ℝ))) fun b s' hb ih' => ?_
        have hfn : (fun r => ∑ j ∈ insert b s', ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2)) =
            fun r => ((W.ℓ b) ^ 4 / (D b t) ^ 2) * (1 / (D b r) ^ 2) +
              ∑ j ∈ s', ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2) := funext fun r => Finset.sum_insert hb
        rw [hfn]; exact (hterm_i b).add ih'
      have hfn : (fun r => ∑ j ∈ insert a s, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2)) =
          fun r => ((W.ℓ a) ^ 4 / (D a t) ^ 2) * (1 / (D a r) ^ 2) +
            ∑ j ∈ s, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j r) ^ 2) := funext fun r => Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha, intervalIntegral.integral_add (hterm_i a) hsum_i, ih]
    rw [intervalIntegral.integral_const_mul, hfin_int Finset.univ]
    have hsum_le : ∑ j : Fin W.n_c, ∫ s in (0 : ℝ)..(2 * Real.pi),
          ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2) ≤ Real.pi * B t := by
      calc ∑ j : Fin W.n_c, ∫ s in (0 : ℝ)..(2 * Real.pi),
            ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)
          ≤ ∑ j : Fin W.n_c, Real.pi * ((W.ℓ j) ^ 3 / (D j t) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [intervalIntegral.integral_const_mul]
            calc ((W.ℓ j) ^ 4 / (D j t) ^ 2) * ∫ s in (0 : ℝ)..(2 * Real.pi), 1 / (D j s) ^ 2
                ≤ ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (Real.pi / W.ℓ j) :=
                  mul_le_mul_of_nonneg_left (integral_inv_circDist_shift_sq_le (hℓ_pos j) (W.t_phi ϕ j)) (by positivity)
              _ = Real.pi * ((W.ℓ j) ^ 3 / (D j t) ^ 2) := by field_simp [(hℓ_pos j).ne']
        _ = Real.pi * ∑ j : Fin W.n_c, (W.ℓ j) ^ 3 / (D j t) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.pi * B t := mul_le_mul_of_nonneg_left (by dsimp only [B, herglotzB]; linarith) Real.pi_pos.le
    calc 8 * W.C_sum2 * ∑ j : Fin W.n_c, ∫ s in (0 : ℝ)..(2 * Real.pi),
            ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)
        ≤ 8 * W.C_sum2 * (Real.pi * B t) := mul_le_mul_of_nonneg_left hsum_le (by have := W.hC_sum2; positivity)
      _ = 8 * Real.pi * W.C_sum2 * B t := by ring
  have hadd : ∫ s in (0 : ℝ)..(2 * Real.pi), g_dom s =
      (∫ s in (0 : ℝ)..(2 * Real.pi), 128 * (B t) ^ 2 / (4 * B t + circDist s t) ^ 2) +
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        8 * W.C_sum2 * ∑ j : Fin W.n_c, ((W.ℓ j) ^ 4 / (D j t) ^ 2) * (1 / (D j s) ^ 2)) :=
    intervalIntegral.integral_add
      ((continuous_const.div ((continuous_const.add (continuous_circDist_left t)).pow 2)
        fun s => pow_ne_zero 2 (by linarith only [hB_pos t, circDist_nonneg s t] : (4 * B t + circDist s t) ≠ 0)).intervalIntegrable _ _)
      ((continuous_const.mul hcont_sum).intervalIntegrable _ _)
  linarith only [hmono, hadd, hpart1, hpart2]

/-! ### 2. Symmetric equal-mass arc subdivision and eqs. (9.2)–(9.3) -/

/-- Output bundle of the symmetric arc subdivision of `T` in §9.1 (eqs. 9.2–9.3). -/
structure ArcPartition {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A) (η : ℝ) (W : WidthData A P η) (τ : ℝ)
    (PD : PhaseData A P η W τ) (κ C_92 C_93 C_H : ℝ) where
  N_half : ℕ
  x : Fin (N_half + 1) → ℝ
  θ : Fin N_half → ℝ
  h : Fin N_half → ℝ
  m : Fin N_half → ℕ
  hN_pos : 1 ≤ N_half
  hκ_le : κ ≤ 1 / 8
  hx0 : x 0 = 0
  hxN : x ⟨N_half, Nat.lt_succ_self N_half⟩ = Real.pi
  hx_lt : ∀ k : Fin N_half, x k.castSucc < x k.succ
  hθ_eq : ∀ k : Fin N_half, θ k = (x k.castSucc + x k.succ) / 2
  hθ_mem : ∀ k : Fin N_half, θ k ∈ Ioo (0 : ℝ) Real.pi
  hh_eq : ∀ k : Fin N_half, h k = herglotzB W (W.t_phi PD.ϕ_star) (θ k)
  hh_pos : ∀ k : Fin N_half, 0 < h k
  hh_le_quarter : ∀ k : Fin N_half, h k ≤ 1 / 4
  hh_ge_eta : ∀ k : Fin N_half, η ≤ h k
  hm_pos : ∀ k : Fin N_half, 1 ≤ m k
  hm_comp : ∀ k : Fin N_half,
    herglotzH W (W.t_phi PD.ϕ_star) (θ k) ≤ (m k : ℝ) ∧
    (m k : ℝ) ≤ 2 * herglotzH W (W.t_phi PD.ϕ_star) (θ k)
  hlen_bounds : ∀ k : Fin N_half,
    (κ / 2) * h k ≤ x k.succ - x k.castSucc ∧ x k.succ - x k.castSucc ≤ 4 * κ * h k
  hcover : ∀ t : ℝ, ∃ k : Fin N_half,
    (circDist t (θ k) ≤ 2 * κ * h k ∨ circDist t (-θ k) ≤ 2 * κ * h k) ∧
    (1 / 2 : ℝ) * herglotzB W (W.t_phi PD.ϕ_star) t ≤ h k ∧
    h k ≤ 2 * herglotzB W (W.t_phi PD.ϕ_star) t ∧
    (1 / 8 : ℝ) * herglotzH W (W.t_phi PD.ϕ_star) t ≤ herglotzH W (W.t_phi PD.ϕ_star) (θ k) ∧
    herglotzH W (W.t_phi PD.ϕ_star) (θ k) ≤ 8 * herglotzH W (W.t_phi PD.ϕ_star) t ∧
    (1 / 8 : ℝ) * herglotzH W (W.t_phi PD.ϕ_star) t ≤ (m k : ℝ) ∧
    (m k : ℝ) ≤ 16 * herglotzH W (W.t_phi PD.ϕ_star) t
  h92a : ∑ k : Fin N_half, (m k : ℝ) ≤ C_92 / η
  h92b : ∀ t : ℝ, ∑ k : Fin N_half, (m k : ℝ) *
    (Real.log (8 / (h k + circDist t (θ k))) + Real.log (8 / (h k + circDist t (-θ k)))) ≤ C_92 / η
  hH_cap : ∀ t : ℝ, herglotzH W (W.t_phi PD.ϕ_star) t ≤ C_H / η
  h93 : ∀ t : ℝ, ∑ k : Fin N_half, (m k : ℝ) *
    ((h k / (h k + circDist t (θ k))) ^ 4 + (h k / (h k + circDist t (-θ k))) ^ 4) ≤
    C_93 * herglotzH W (W.t_phi PD.ϕ_star) t

/-- **Section 9.1**: existence of a symmetric equal-`F`-mass `ArcPartition` with uniform
constants `κ, C_92, C_93, C_H` independent of `η` and `τ`. -/
theorem exists_arcPartition {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    {L_B C_B c_D C_sum2 C_84 : ℝ}
    (hL_B : 0 < L_B) (hC_B : 0 < C_B) (hc_D : 0 < c_D) (hC_sum2 : 0 < C_sum2) (hC_84 : 0 < C_84) :
    ∃ (κ C_92 C_93 C_H η_arc : ℝ),
      0 < κ ∧ 0 < C_92 ∧ 0 < C_93 ∧ 0 < C_H ∧ 0 < η_arc ∧
      ∀ η : ℝ, 0 < η → η ≤ min 1 η_arc →
      ∀ W : WidthData A P η,
        W.L_B = L_B → W.C_B = C_B → W.c_D = c_D → W.C_sum2 = C_sum2 → W.C_84 = C_84 →
      ∀ τ : ℝ, ∀ PD : PhaseData A P η W τ,
        Nonempty (ArcPartition A P η W τ PD κ C_92 C_93 C_H) := by
  let κ : ℝ := min (1 / (4 * L_B)) (min (c_D / 8) (1 / 8))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hκ_LB : 4 * κ * L_B ≤ 1 := by
    have : κ ≤ 1 / (4 * L_B) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * L_B)
    rw [one_div_mul_cancel (by positivity)] at this; linarith
  have hκ_cD : 4 * κ ≤ c_D / 2 := by
    have : κ ≤ c_D / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hκ_8 : κ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let C_92 : ℝ := 32 * C_84 / κ
  let C_M : ℝ := max 1 c_D⁻¹
  let C_93 : ℝ := 16 * 6 ^ 4 / κ * C_M ^ 2 * (32 * Real.pi + 8 * Real.pi * C_sum2)
  let C_H : ℝ := 8 * C_92
  let η_arc : ℝ := (min (1 / 4) (Real.pi / (2 * κ)) / C_B) ^ ((4 : ℝ) / 3)
  have hC_92 : 0 < C_92 := by positivity
  have hC_M : 1 ≤ C_M := le_max_left _ _
  have hC_93 : 0 < C_93 := by positivity
  have hC_H : 0 < C_H := by positivity
  have hη_arc : 0 < η_arc := Real.rpow_pos_of_pos (div_pos (lt_min (by norm_num) (by positivity)) hC_B) _
  refine ⟨κ, C_92, C_93, C_H, η_arc, hκ, hC_92, hC_93, hC_H, hη_arc,
    fun η hη hη_le W hWL hWC hWcD hWS hW84 τ PD => ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans (min_le_left _ _)
  have hη_a : η ≤ η_arc := hη_le.trans (min_le_right _ _)
  have hB_qtr : C_B * η ^ ((3 : ℝ) / 4) ≤ min (1 / 4) (Real.pi / (2 * κ)) := by
    have hpow := Real.rpow_le_rpow hη.le hη_a (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hcancel : η_arc ^ ((3 : ℝ) / 4) = min (1 / 4) (Real.pi / (2 * κ)) / C_B := by
      dsimp only [η_arc]
      rw [← Real.rpow_mul (div_pos (lt_min (by norm_num) (by positivity)) hC_B).le]
      norm_num
    rw [hcancel] at hpow
    have := mul_le_mul_of_nonneg_left hpow hC_B.le
    rwa [mul_div_cancel₀ _ hC_B.ne'] at this
  let B := herglotzB W (W.t_phi PD.ϕ_star)
  let M0 := herglotzM0 W (W.t_phi PD.ϕ_star)
  let H := herglotzH W (W.t_phi PD.ϕ_star)
  have hB_bds := W.hB_bounds PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound
  have hB_pos : ∀ t, 0 < B t := fun t => hη.trans_le (hB_bds.1 t).1
  have hB_le_q : ∀ t, B t ≤ 1 / 4 := fun t =>
    (hB_bds.1 t).2.trans (hWC ▸ hB_qtr.trans (min_le_left _ _))
  have hB_lip : ∀ t₁ t₂, |B t₁ - B t₂| ≤ L_B * circDist t₁ t₂ := fun t₁ t₂ => hWL ▸ hB_bds.2.2 t₁ t₂
  have hB_D : ∀ t j, c_D * B t ≤ W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) := fun t j => hWcD ▸ hB_bds.2.1 t j
  have hB_cont : Continuous B := herglotzB_cont hη W (W.t_phi PD.ϕ_star)
  have hM0_cont : Continuous M0 := herglotzM0_cont hη W (W.t_phi PD.ϕ_star)
  have hH_cont : Continuous H := herglotzH_cont hη W (W.t_phi PD.ϕ_star)
  have hB_inv_cont : Continuous (fun s => (B s)⁻¹) := hB_cont.inv₀ fun s => (hB_pos s).ne'
  -- Cumulative mass `F(x) = ∫₀^x B(s)⁻¹ ds` on `[0, π]`.
  let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, (B s)⁻¹
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF_deriv : ∀ x, HasDerivAt F (B x)⁻¹ x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hB_inv_cont.intervalIntegrable _ _)
      (hB_inv_cont.stronglyMeasurableAtFilter _ _) hB_inv_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF_deriv x).continuousAt
  have hF_strictMono : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(hF_deriv x).deriv]; exact inv_pos.mpr (hB_pos x)
  have hF_pi : 2 * κ ≤ F Real.pi := by
    have hlow : ∀ s ∈ Icc (0 : ℝ) Real.pi, (C_B * η ^ ((3 : ℝ) / 4))⁻¹ ≤ (B s)⁻¹ := fun s _ =>
      inv_anti₀ (hB_pos s) (hWC ▸ (hB_bds.1 s).2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
      intervalIntegrable_const (hB_inv_cont.intervalIntegrable _ _) hlow
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have h1 : 2 * κ ≤ Real.pi * (C_B * η ^ ((3 : ℝ) / 4))⁻¹ := by
      have hq : C_B * η ^ ((3 : ℝ) / 4) ≤ Real.pi / (2 * κ) := hB_qtr.trans (min_le_right _ _)
      rw [← div_eq_mul_inv, le_div_iff₀ (by have := Real.rpow_pos_of_pos hη ((3 : ℝ) / 4); positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).mp hq
      linarith
    exact h1.trans hmono
  let N_half : ℕ := ⌊F Real.pi / κ⌋₊
  have hN_ge2 : 2 ≤ N_half := Nat.le_floor (by rw [le_div_iff₀ hκ]; push_cast; linarith)
  have hN_pos : 0 < (N_half : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ_F : ℝ := F Real.pi / (N_half : ℝ)
  have hδ_lo : κ ≤ δ_F := by
    rw [le_div_iff₀ hN_pos]
    have h1 : (N_half : ℝ) ≤ F Real.pi / κ := Nat.floor_le (div_nonneg (by linarith) hκ.le)
    have := (le_div_iff₀ hκ).mp h1; linarith
  have hδ_hi : δ_F ≤ 2 * κ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : F Real.pi / κ < (N_half : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : F Real.pi < ((N_half : ℝ) + 1) * κ := (div_lt_iff₀ hκ).mp h1
    have h3 : (1 : ℝ) ≤ (N_half : ℝ) := by exact_mod_cast (show 1 ≤ N_half by omega)
    nlinarith
  -- Construct partition points `x k ∈ [0, π]` with `F (x k) = k * δ_F`.
  have hex_x : ∀ k : Fin (N_half + 1), ∃ r ∈ Icc (0 : ℝ) Real.pi, F r = (k.val : ℝ) * δ_F := fun k => by
    have hk_le : (k.val : ℝ) ≤ (N_half : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hδ_pos : 0 < δ_F := lt_of_lt_of_le hκ hδ_lo
    have hmem : (k.val : ℝ) * δ_F ∈ Icc (F 0) (F Real.pi) := by
      rw [hF0]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ_pos.le, ?_⟩
      calc (k.val : ℝ) * δ_F ≤ (N_half : ℝ) * δ_F := mul_le_mul_of_nonneg_right hk_le hδ_pos.le
        _ = F Real.pi := by dsimp only [δ_F]; field_simp [hN_pos.ne']
    exact intermediate_value_Icc Real.pi_pos.le hF_cont.continuousOn hmem
  let x : Fin (N_half + 1) → ℝ := fun k =>
    if k.val = 0 then 0 else if k.val = N_half then Real.pi else (hex_x k).choose
  have hx_F : ∀ k : Fin (N_half + 1), F (x k) = (k.val : ℝ) * δ_F := fun k => by
    dsimp only [x]
    split_ifs with h0 hN
    · rw [h0, Nat.cast_zero, zero_mul, hF0]
    · rw [hN]; dsimp only [δ_F]; field_simp [hN_pos.ne']
    · exact (hex_x k).choose_spec.2
  have hx_mem : ∀ k : Fin (N_half + 1), x k ∈ Icc (0 : ℝ) Real.pi := fun k => by
    dsimp only [x]
    split_ifs with h0 hN
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨Real.pi_pos.le, le_rfl⟩
    · exact (hex_x k).choose_spec.1
  have hx_lt : ∀ k : Fin N_half, x k.castSucc < x k.succ := fun k => by
    by_contra hle; push Not at hle
    have h1 := hF_strictMono.monotone hle
    rw [hx_F k.succ, hx_F k.castSucc] at h1
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1
    linarith [show 0 < δ_F by linarith]
  have hx_mono : Monotone x := fun i j hij => by
    by_contra hlt; push Not at hlt
    have h1 := hF_strictMono hlt
    rw [hx_F i, hx_F j] at h1
    have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    nlinarith [show 0 < δ_F by linarith]
  let θ : Fin N_half → ℝ := fun k => (x k.castSucc + x k.succ) / 2
  let h : Fin N_half → ℝ := fun k => B (θ k)
  let m : Fin N_half → ℕ := fun k => ⌈H (θ k)⌉₊
  have hθ_mem : ∀ k : Fin N_half, θ k ∈ Ioo (0 : ℝ) Real.pi := fun k => by
    have h0 := (hx_mem k.castSucc).1
    have h1 := (hx_mem k.succ).2
    have hlt := hx_lt k
    exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hH_ge1 : ∀ t, 1 ≤ H t := fun t => one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t
  have hm_pos : ∀ k : Fin N_half, 1 ≤ m k := fun k =>
    Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.le_ceil (H (θ k)); rw [show ⌈H (θ k)⌉₊ = 0 from h0, Nat.cast_zero] at this
      linarith [hH_ge1 (θ k)]
  have hm_comp : ∀ k : Fin N_half, H (θ k) ≤ (m k : ℝ) ∧ (m k : ℝ) ≤ 2 * H (θ k) := fun k =>
    ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ H (θ k) by linarith [hH_ge1 (θ k)]), hH_ge1 (θ k)]⟩
  -- Oscillation lemma on each interval `[x k.castSucc, x k.succ]`.
  have hosc : ∀ k : Fin N_half,
      (∀ s ∈ Icc (x k.castSucc) (x k.succ),
        (1 / 2 : ℝ) * h k ≤ B s ∧ B s ≤ 2 * h k ∧
        (1 / 4 : ℝ) * M0 (θ k) ≤ M0 s ∧ M0 s ≤ 4 * M0 (θ k) ∧
        (1 / 8 : ℝ) * H (θ k) ≤ H s ∧ H s ≤ 8 * H (θ k)) ∧
      ((κ / 2) * h k ≤ x k.succ - x k.castSucc ∧ x k.succ - x k.castSucc ≤ 4 * κ * h k) := fun k => by
    have hcomp : IsCompact (Icc (x k.castSucc) (x k.succ)) := isCompact_Icc
    have hne : (Icc (x k.castSucc) (x k.succ)).Nonempty := ⟨x k.castSucc, le_rfl, (hx_lt k).le⟩
    obtain ⟨s_max, hs_max, hB_max⟩ := hcomp.exists_isMaxOn hne hB_cont.continuousOn
    obtain ⟨s_min, hs_min, hB_min⟩ := hcomp.exists_isMinOn hne hB_cont.continuousOn
    have hθ_in : θ k ∈ Icc (x k.castSucc) (x k.succ) := by
      have := hx_lt k; dsimp only [θ]; exact ⟨by linarith, by linarith⟩
    have hmass : ∫ s in x k.castSucc..x k.succ, (B s)⁻¹ = δ_F := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hB_inv_cont.intervalIntegrable 0 (x k.castSucc))
        (hB_inv_cont.intervalIntegrable (x k.castSucc) (x k.succ))
      have hsub : ∫ s in x k.castSucc..x k.succ, (B s)⁻¹ = F (x k.succ) - F (x k.castSucc) := by
        dsimp only [F]; linarith
      rw [hsub, hx_F k.succ, hx_F k.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    have hlen_hi_M : x k.succ - x k.castSucc ≤ 2 * κ * B s_max := by
      have hlo : ∀ s ∈ Icc (x k.castSucc) (x k.succ), (B s_max)⁻¹ ≤ (B s)⁻¹ := fun s hs =>
        inv_anti₀ (hB_pos s) (hB_max hs)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (hx_lt k).le intervalIntegrable_const
        (hB_inv_cont.intervalIntegrable _ _) hlo
      simp only [intervalIntegral.integral_const, smul_eq_mul, hmass] at hm
      have h1 : (x k.succ - x k.castSucc) * (B s_max)⁻¹ ≤ 2 * κ := hm.trans hδ_hi
      have h2 := mul_le_mul_of_nonneg_right h1 (hB_pos s_max).le
      rwa [mul_assoc, inv_mul_cancel₀ (hB_pos s_max).ne', mul_one] at h2
    have hlen_lo_m : κ * B s_min ≤ x k.succ - x k.castSucc := by
      have hhi : ∀ s ∈ Icc (x k.castSucc) (x k.succ), (B s)⁻¹ ≤ (B s_min)⁻¹ := fun s hs =>
        inv_anti₀ (hB_pos s_min) (hB_min hs)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (hx_lt k).le
        (hB_inv_cont.intervalIntegrable _ _) intervalIntegrable_const hhi
      simp only [intervalIntegral.integral_const, smul_eq_mul, hmass] at hm
      have h1 : κ ≤ (x k.succ - x k.castSucc) * (B s_min)⁻¹ := hδ_lo.trans hm
      have h2 := mul_le_mul_of_nonneg_right h1 (hB_pos s_min).le
      rwa [mul_assoc, inv_mul_cancel₀ (hB_pos s_min).ne', mul_one] at h2
    have hosc_B : B s_max - B s_min ≤ B s_max / 2 := by
      have hcd : circDist s_max s_min ≤ x k.succ - x k.castSucc :=
        (circDist_le_abs _ _).trans (abs_le.mpr ⟨by linarith [hs_max.1, hs_min.2], by linarith [hs_max.2, hs_min.1]⟩)
      have h1 := hB_lip s_max s_min
      have h2 : B s_max - B s_min ≤ L_B * (x k.succ - x k.castSucc) :=
        (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hcd hL_B.le))
      nlinarith [hlen_hi_M, hκ_LB, hB_pos s_max]
    have hBm_ge : B s_max / 2 ≤ B s_min := by linarith
    have hM_le_2h : B s_max ≤ 2 * h k := by
      have : B s_min ≤ h k := hB_min hθ_in; linarith
    have hm_ge_half : (1 / 2 : ℝ) * h k ≤ B s_min := by
      have : h k ≤ B s_max := hB_max hθ_in; linarith
    have hlen_bds : (κ / 2) * h k ≤ x k.succ - x k.castSucc ∧ x k.succ - x k.castSucc ≤ 4 * κ * h k :=
      ⟨by nlinarith [hlen_lo_m, hm_ge_half, hκ], by nlinarith [hlen_hi_M, hM_le_2h, hκ]⟩
    refine ⟨fun s hs => ?_, hlen_bds⟩
    have hB_lo : (1 / 2 : ℝ) * h k ≤ B s := hm_ge_half.trans (hB_min hs)
    have hB_hi : B s ≤ 2 * h k := (hB_max hs).trans hM_le_2h
    have hcd_s : circDist s (θ k) ≤ 2 * κ * h k := by
      have h1 : |s - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
        dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (circDist_le_abs _ _).trans (by linarith [hlen_bds.2])
    have hM0_comp : (1 / 4 : ℝ) * M0 (θ k) ≤ M0 s ∧ M0 s ≤ 4 * M0 (θ k) := by
      have hD_comp : ∀ j : Fin W.n_c,
          (1 / 2 : ℝ) * (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) ≤
          W.ℓ j + circDist s (W.t_phi PD.ϕ_star j) ∧
          W.ℓ j + circDist s (W.t_phi PD.ϕ_star j) ≤
          2 * (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) := fun j => by
        have hDj_ge := hB_D (θ k) j
        have htri1 := circDist_triangle s (θ k) (W.t_phi PD.ϕ_star j)
        have htri2 := circDist_triangle (θ k) s (W.t_phi PD.ϕ_star j)
        rw [circDist_symm (θ k) s] at htri2
        have hsmall : circDist s (θ k) ≤ (1 / 2 : ℝ) * (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) := by
          nlinarith [hcd_s, hκ_cD, hDj_ge, hB_pos (θ k)]
        exact ⟨by linarith, by linarith⟩
      have hDj_pos : ∀ j : Fin W.n_c, 0 < W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j) := fun j =>
        lt_of_lt_of_le (mul_pos hc_D (hB_pos (θ k))) (hB_D (θ k) j)
      have hlo_s : (1 / 4 : ℝ) * ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) ^ 2 ≤
          ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hup := (hD_comp j).2
        have hp := hDj_pos j
        calc (1 / 4 : ℝ) * (W.a0 j / (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) ^ 2)
            = W.a0 j / (2 * (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j))) ^ 2 := by
                field_simp [hp.ne']; ring
          _ ≤ W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2 :=
                div_le_div_of_nonneg_left (hη.le.trans (W.ha0_ge j))
                  (sq_pos_of_pos (by linarith [(hD_comp j).1, hp]))
                  (pow_le_pow_left₀ (by linarith [(hD_comp j).1, hp]) hup 2)
      have hhi_s : ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2 ≤
          4 * ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hlo := (hD_comp j).1
        have hp := hDj_pos j
        calc W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2
            ≤ W.a0 j / ((1 / 2 : ℝ) * (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j))) ^ 2 :=
                div_le_div_of_nonneg_left (hη.le.trans (W.ha0_ge j)) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hlo 2)
          _ = 4 * (W.a0 j / (W.ℓ j + circDist (θ k) (W.t_phi PD.ϕ_star j)) ^ 2) := by
                field_simp [hp.ne']; ring
      dsimp only [M0, herglotzM0]
      exact ⟨by linarith [show 0 ≤ 1 / η by positivity], by linarith [show 0 ≤ 1 / η by positivity]⟩
    have hM0_nn : 0 ≤ M0 (θ k) := by linarith [herglotzM0_ge hη W (W.t_phi PD.ϕ_star) (θ k), show 0 ≤ 1 / η by positivity]
    refine ⟨hB_lo, hB_hi, hM0_comp.1, hM0_comp.2, ?_, ?_⟩
    · dsimp only [H, herglotzH]
      calc (1 / 8 : ℝ) * (h k * M0 (θ k)) = ((1 / 2 : ℝ) * h k) * ((1 / 4 : ℝ) * M0 (θ k)) := by ring
        _ ≤ B s * M0 s := mul_le_mul hB_lo hM0_comp.1 (by positivity) (hB_pos s).le
    · dsimp only [H, herglotzH]
      calc B s * M0 s ≤ (2 * h k) * (4 * M0 (θ k)) :=
          mul_le_mul hB_hi hM0_comp.2 (by linarith only [hM0_comp.1, hM0_nn]) (by linarith only [hB_pos (θ k)])
        _ = 8 * (h k * M0 (θ k)) := by ring
  -- Covering property for every `t : ℝ` via `[0, 2π)` and reflection.
  have hcover_half : ∀ r ∈ Icc (0 : ℝ) Real.pi, ∃ k : Fin N_half, r ∈ Icc (x k.castSucc) (x k.succ) := fun r hr => by
    have hfin : ∃ k : Fin N_half, r ≤ x k.succ := by
      refine ⟨⟨N_half - 1, by omega⟩, ?_⟩
      have heq : (⟨N_half - 1, by omega⟩ : Fin N_half).succ = ⟨N_half, Nat.lt_succ_self N_half⟩ := by
        apply Fin.ext; dsimp only [Fin.succ]; omega
      rw [heq, show x ⟨N_half, Nat.lt_succ_self N_half⟩ = Real.pi by simp [x, show N_half ≠ 0 by omega]]
      exact hr.2
    let k0 := Nat.find (show ∃ n : ℕ, ∃ hn : n < N_half, r ≤ x ⟨n + 1, Nat.succ_lt_succ hn⟩ from
      let ⟨k, hk⟩ := hfin; ⟨k.val, k.isLt, hk⟩)
    obtain ⟨hk0_lt, hk0_le⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < N_half, r ≤ x ⟨n + 1, Nat.succ_lt_succ hn⟩ from
      let ⟨k, hk⟩ := hfin; ⟨k.val, k.isLt, hk⟩)
    refine ⟨⟨k0, hk0_lt⟩, ?_, hk0_le⟩
    by_cases h0 : k0 = 0
    · change x ⟨k0, _⟩ ≤ r
      rw [show x ⟨k0, _⟩ = 0 by simp [x, h0]]; exact hr.1
    · have hprev := Nat.find_min (show ∃ n : ℕ, ∃ hn : n < N_half, r ≤ x ⟨n + 1, Nat.succ_lt_succ hn⟩ from
        let ⟨k, hk⟩ := hfin; ⟨k.val, k.isLt, hk⟩) (show k0 - 1 < k0 by omega)
      push Not at hprev
      have := hprev (by omega)
      change x ⟨k0, _⟩ ≤ r
      have heq : (⟨k0 - 1 + 1, by omega⟩ : Fin (N_half + 1)) = ⟨k0, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [← heq]; exact this.le
  have hB_per : Function.Periodic B (2 * Real.pi) := herglotzB_per W (W.t_phi PD.ϕ_star)
  have hH_per : Function.Periodic H (2 * Real.pi) := herglotzH_per W (W.t_phi PD.ϕ_star)
  have hM0_per : Function.Periodic M0 (2 * Real.pi) := herglotzM0_per W (W.t_phi PD.ϕ_star)
  have hB_even : ∀ s : ℝ, B (-s) = B s := herglotzB_even W (W.hconj_phi PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound PD.hϕ_odd)
  have hM0_even : ∀ s : ℝ, M0 (-s) = M0 s := herglotzM0_even W (W.hconj_phi PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound PD.hϕ_odd)
  have hH_even : ∀ s : ℝ, H (-s) = H s := herglotzH_even W (W.hconj_phi PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound PD.hϕ_odd)
  have hcd_ref : ∀ a b : ℝ, circDist a (-b) = circDist (2 * Real.pi - a) b := fun a b => by
    dsimp only [circDist]
    have h1 : Complex.exp (Complex.I * ((2 * Real.pi - a : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (a : ℂ))) := by
      rw [show Complex.I * ((2 * Real.pi - a : ℝ) : ℂ) = Complex.I * ((-a : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    have h2 : Complex.exp (Complex.I * ((-b : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (b : ℂ))) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    rw [h1, h2]
    calc ‖Complex.exp (Complex.I * (a : ℂ)) - conj (Complex.exp (Complex.I * (b : ℂ)))‖
        = ‖conj (Complex.exp (Complex.I * (a : ℂ)) - conj (Complex.exp (Complex.I * (b : ℂ))))‖ :=
          (Complex.norm_conj _).symm
      _ = ‖conj (Complex.exp (Complex.I * (a : ℂ))) - Complex.exp (Complex.I * (b : ℂ))‖ := by
          rw [map_sub, Complex.conj_conj]
  have hcover : ∀ t : ℝ, ∃ k : Fin N_half,
      (circDist t (θ k) ≤ 2 * κ * h k ∨ circDist t (-θ k) ≤ 2 * κ * h k) ∧
      (1 / 2 : ℝ) * B t ≤ h k ∧ h k ≤ 2 * B t ∧
      (1 / 8 : ℝ) * H t ≤ H (θ k) ∧ H (θ k) ≤ 8 * H t ∧
      (1 / 8 : ℝ) * H t ≤ (m k : ℝ) ∧ (m k : ℝ) ≤ 16 * H t := fun t => by
    let t0 : ℝ := t - 2 * Real.pi * ⌊t / (2 * Real.pi)⌋
    have ht0_mem : t0 ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (t / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
      have hpi : 0 < 2 * Real.pi := by positivity
      exact ⟨by dsimp only [t0]; nlinarith [(le_div_iff₀ hpi).mp h1],
             by dsimp only [t0]; nlinarith [(div_lt_iff₀ hpi).mp h2]⟩
    have hexp_t : Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (t0 : ℂ)) := by
      rw [show t = t0 + (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by dsimp only [t0]; ring,
        show Complex.I * ((t0 + (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (t0 : ℂ) + (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hBt_eq : B t = B t0 := by
      dsimp only [B, herglotzB]; simp_rw [circDist, hexp_t]
    have hHt_eq : H t = H t0 := by
      dsimp only [H, herglotzH, herglotzB, herglotzM0]; simp_rw [circDist, hexp_t]
    have hcdt_eq : ∀ s, circDist t s = circDist t0 s := fun s => by dsimp only [circDist]; rw [hexp_t]
    by_cases hle_pi : t0 ≤ Real.pi
    · obtain ⟨k, hk⟩ := hcover_half t0 ⟨ht0_mem.1, hle_pi⟩
      have ho := (hosc k).1 t0 hk
      have hcd : circDist t0 (θ k) ≤ 2 * κ * h k :=
        (circDist_le_abs _ _).trans (by
          have : |t0 - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
            dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
          linarith [(hosc k).2.2])
      exact ⟨k, Or.inl (by rwa [hcdt_eq]),
        by rw [hBt_eq]; linarith [ho.2.1], by rw [hBt_eq]; linarith [ho.1],
        by rw [hHt_eq]; linarith [ho.2.2.2.2.2], by rw [hHt_eq]; linarith [ho.2.2.2.2.1],
        by rw [hHt_eq]; linarith [ho.2.2.2.2.2, (hm_comp k).1],
        by rw [hHt_eq]; linarith [ho.2.2.2.2.1, (hm_comp k).2]⟩
    · push Not at hle_pi
      have hr : 2 * Real.pi - t0 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [ht0_mem.2], by linarith⟩
      obtain ⟨k, hk⟩ := hcover_half (2 * Real.pi - t0) hr
      have ho := (hosc k).1 (2 * Real.pi - t0) hk
      have hcd : circDist t0 (-θ k) ≤ 2 * κ * h k := by
        rw [hcd_ref t0 (θ k)]
        exact (circDist_le_abs _ _).trans (by
          have : |2 * Real.pi - t0 - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
            dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
          linarith [(hosc k).2.2])
      have hB_eq' : B (2 * Real.pi - t0) = B t0 := by
        rw [show 2 * Real.pi - t0 = -t0 + 2 * Real.pi by ring, hB_per, hB_even]
      have hH_eq' : H (2 * Real.pi - t0) = H t0 := by
        rw [show 2 * Real.pi - t0 = -t0 + 2 * Real.pi by ring, hH_per, hH_even]
      exact ⟨k, Or.inr (by rwa [hcdt_eq]),
        by rw [hBt_eq, ← hB_eq']; linarith [ho.2.1], by rw [hBt_eq, ← hB_eq']; linarith [ho.1],
        by rw [hHt_eq, ← hH_eq']; linarith [ho.2.2.2.2.2], by rw [hHt_eq, ← hH_eq']; linarith [ho.2.2.2.2.1],
        by rw [hHt_eq, ← hH_eq']; linarith [ho.2.2.2.2.2, (hm_comp k).1],
        by rw [hHt_eq, ← hH_eq']; linarith [ho.2.2.2.2.1, (hm_comp k).2]⟩
  -- Helper to telescope `∑_{k : Fin N_half} ∫_{x k}^{x (k+1)} f = ∫_0^π f`.
  have hsum_int : ∀ (f : ℝ → ℝ), Continuous f →
      ∑ k : Fin N_half, ∫ s in x k.castSucc..x k.succ, f s = ∫ s in (0 : ℝ)..Real.pi, f s := fun f hf => by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := f) (a := fun i : ℕ => x ⟨min i N_half, by omega⟩) (n := N_half)
      (fun i hi => hf.intervalIntegrable _ _)
    have hlhs : ∑ k : Fin N_half, ∫ s in x k.castSucc..x k.succ, f s =
        ∑ k ∈ Finset.range N_half, ∫ s in x ⟨min k N_half, by omega⟩..x ⟨min (k + 1) N_half, by omega⟩, f s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : min k.val N_half = k.val := Nat.min_eq_left k.isLt.le
      have h2 : min (k.val + 1) N_half = k.val + 1 := Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)
      simp only [h1, h2]; rfl
    rw [hlhs, h]
    have h0 : x ⟨min 0 N_half, by omega⟩ = 0 := by simp [x]
    have hN : x ⟨min N_half N_half, by omega⟩ = Real.pi := by simp [x, show N_half ≠ 0 by omega]
    rw [h0, hN]
  -- Eq. (9.2b):
  have h92b : ∀ t : ℝ, ∑ k : Fin N_half, (m k : ℝ) *
      (Real.log (8 / (h k + circDist t (θ k))) + Real.log (8 / (h k + circDist t (-θ k)))) ≤ C_92 / η := fun t => by
    let g : ℝ → ℝ := fun s => M0 s * Real.log (8 / (η + circDist s t))
    have hg_cont : Continuous g := hM0_cont.mul
      ((continuous_const.div (continuous_const.add (continuous_circDist_left t))
        fun s => (by linarith only [hη, circDist_nonneg s t] : 0 < η + circDist s t).ne').log
        fun s => (div_pos (by norm_num) (by linarith only [hη, circDist_nonneg s t] : 0 < η + circDist s t)).ne')
    have hlog_ge : ∀ s : ℝ, Real.log 2 ≤ Real.log (8 / (η + circDist s t)) := fun s =>
      Real.log_le_log (by norm_num) (by
        rw [le_div_iff₀ (by linarith [circDist_nonneg s t])]
        linarith [hη1, circDist_le_two s t])
    have hterm_pos : ∀ k : Fin N_half,
        (m k : ℝ) * Real.log (8 / (h k + circDist t (θ k))) ≤
        (32 / κ) * ∫ s in x k.castSucc..x k.succ, g s := fun k => by
      have hlen_lo := (hosc k).2.1
      have hlen_hi := (hosc k).2.2
      have hpt : ∀ s ∈ Icc (x k.castSucc) (x k.succ),
          (m k : ℝ) / (x k.succ - x k.castSucc) * Real.log (8 / (h k + circDist t (θ k))) ≤
          (32 / κ) * g s := fun s hs => by
        have ho := (hosc k).1 s hs
        have hcd_s : circDist s (θ k) ≤ 2 * κ * h k :=
          (circDist_le_abs _ _).trans (by
            have : |s - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
              dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith)
        have hM_ratio : (m k : ℝ) / (x k.succ - x k.castSucc) ≤ (16 / κ) * M0 s := by
          have h1 : (m k : ℝ) ≤ 2 * h k * M0 (θ k) := by
            have := (hm_comp k).2; dsimp only [H, herglotzH, h] at this ⊢; linarith only [this]
          have h2 : M0 (θ k) ≤ 4 * M0 s := by linarith only [ho.2.2.1]
          have hden_p : 0 < x k.succ - x k.castSucc := by linarith only [hx_lt k]
          have hM0_nn : 0 ≤ M0 s := by
            have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
            linarith only [this, div_pos one_pos hη]
          rw [div_le_iff₀ hden_p]
          calc (m k : ℝ) ≤ 2 * h k * M0 (θ k) := h1
            _ ≤ 2 * h k * (4 * M0 s) := mul_le_mul_of_nonneg_left h2 (by linarith only [hB_pos (θ k)])
            _ = (16 / κ) * M0 s * ((κ / 2) * h k) := by field_simp [hκ.ne']; ring
            _ ≤ (16 / κ) * M0 s * (x k.succ - x k.castSucc) :=
                mul_le_mul_of_nonneg_left hlen_lo (mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn)
        have hlog_le : Real.log (8 / (h k + circDist t (θ k))) ≤ 2 * Real.log (8 / (η + circDist s t)) := by
          have hden_le : η + circDist s t ≤ 2 * (h k + circDist t (θ k)) := by
            have htri := circDist_triangle s (θ k) t
            rw [circDist_symm (θ k) t] at htri
            have hη_h : η ≤ h k := (hB_bds.1 (θ k)).1
            have h2κ : 2 * κ * h k ≤ h k := mul_le_of_le_one_left (hB_pos (θ k)).le (by linarith only [hκ_8])
            linarith only [htri, hcd_s, hη_h, h2κ, circDist_nonneg t (θ k)]
          have hpos_st : 0 < η + circDist s t := by linarith only [hη, circDist_nonneg s t]
          have hpos_tk : 0 < h k + circDist t (θ k) := by linarith only [hB_pos (θ k), circDist_nonneg t (θ k)]
          have h1 : Real.log (8 / (h k + circDist t (θ k))) ≤ Real.log (2 * (8 / (η + circDist s t))) :=
            Real.log_le_log (div_pos (by norm_num) hpos_tk) (by
              rw [show 2 * (8 / (η + circDist s t)) = 16 / (η + circDist s t) by ring,
                div_le_div_iff₀ hpos_tk hpos_st]
              linarith only [hden_le])
          rw [Real.log_mul (by norm_num) (div_pos (by norm_num) hpos_st).ne'] at h1
          linarith only [h1, hlog_ge s]
        have hlog_nn : 0 ≤ Real.log (8 / (h k + circDist t (θ k))) :=
          Real.log_nonneg (by
            rw [one_le_div (by linarith [hB_pos (θ k), circDist_nonneg t (θ k)])]
            linarith [hB_le_q (θ k), circDist_le_two t (θ k)])
        have hM_nn : 0 ≤ (m k : ℝ) / (x k.succ - x k.castSucc) :=
          div_nonneg (Nat.cast_nonneg _) (by linarith [hx_lt k])
        dsimp only [g]
        calc _ ≤ ((16 / κ) * M0 s) * (2 * Real.log (8 / (η + circDist s t))) :=
              mul_le_mul hM_ratio hlog_le hlog_nn (by
                have : 0 ≤ M0 s := by linarith [herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s, show 0 ≤ 1 / η by positivity]
                positivity)
          _ = (32 / κ) * (M0 s * Real.log (8 / (η + circDist s t))) := by ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (hx_lt k).le intervalIntegrable_const
        ((hg_cont.const_mul (32 / κ)).intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
      have hden_ne : x k.succ - x k.castSucc ≠ 0 := by linarith only [hx_lt k]
      have hcancel : (x k.succ - x k.castSucc) * ((m k : ℝ) / (x k.succ - x k.castSucc) *
          Real.log (8 / (h k + circDist t (θ k)))) = (m k : ℝ) * Real.log (8 / (h k + circDist t (θ k))) := by
        field_simp [hden_ne]
      linarith only [hmono, hcancel]
    have hterm_neg : ∀ k : Fin N_half,
        (m k : ℝ) * Real.log (8 / (h k + circDist t (-θ k))) ≤
        (32 / κ) * ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g s := fun k => by
      have hlen_lo := (hosc k).2.1
      have hlen_hi := (hosc k).2.2
      have hlo_lt : 2 * Real.pi - x k.succ < 2 * Real.pi - x k.castSucc := by linarith [hx_lt k]
      have hpt : ∀ s ∈ Icc (2 * Real.pi - x k.succ) (2 * Real.pi - x k.castSucc),
          (m k : ℝ) / (x k.succ - x k.castSucc) * Real.log (8 / (h k + circDist t (-θ k))) ≤
          (32 / κ) * g s := fun s hs => by
        let r : ℝ := 2 * Real.pi - s
        have hr : r ∈ Icc (x k.castSucc) (x k.succ) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have ho := (hosc k).1 r hr
        have hM0_sr : M0 s = M0 r := by
          dsimp only [r]; rw [show 2 * Real.pi - s = -s + 2 * Real.pi by ring, hM0_per, hM0_even]
        have hcd_s : circDist s (-θ k) ≤ 2 * κ * h k := by
          rw [hcd_ref s (θ k)]
          exact (circDist_le_abs _ _).trans (by
            have : |r - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
              dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
            linarith)
        have hM_ratio : (m k : ℝ) / (x k.succ - x k.castSucc) ≤ (16 / κ) * M0 s := by
          have h1 : (m k : ℝ) ≤ 2 * h k * M0 (θ k) := by
            have := (hm_comp k).2; dsimp only [H, herglotzH, h] at this ⊢; linarith only [this]
          have h2 : M0 (θ k) ≤ 4 * M0 s := by rw [hM0_sr]; linarith only [ho.2.2.1]
          have hden_p : 0 < x k.succ - x k.castSucc := by linarith only [hx_lt k]
          have hM0_nn : 0 ≤ M0 s := by
            have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
            linarith only [this, div_pos one_pos hη]
          rw [div_le_iff₀ hden_p]
          calc (m k : ℝ) ≤ 2 * h k * M0 (θ k) := h1
            _ ≤ 2 * h k * (4 * M0 s) := mul_le_mul_of_nonneg_left h2 (by linarith only [hB_pos (θ k)])
            _ = (16 / κ) * M0 s * ((κ / 2) * h k) := by field_simp [hκ.ne']; ring
            _ ≤ (16 / κ) * M0 s * (x k.succ - x k.castSucc) :=
                mul_le_mul_of_nonneg_left hlen_lo (mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn)
        have hlog_le : Real.log (8 / (h k + circDist t (-θ k))) ≤ 2 * Real.log (8 / (η + circDist s t)) := by
          have hden_le : η + circDist s t ≤ 2 * (h k + circDist t (-θ k)) := by
            have htri := circDist_triangle s (-θ k) t
            rw [circDist_symm (-θ k) t] at htri
            have hη_h : η ≤ h k := (hB_bds.1 (θ k)).1
            have h2κ : 2 * κ * h k ≤ h k := mul_le_of_le_one_left (hB_pos (θ k)).le (by linarith only [hκ_8])
            linarith only [htri, hcd_s, hη_h, h2κ, circDist_nonneg t (-θ k)]
          have hpos_st : 0 < η + circDist s t := by linarith only [hη, circDist_nonneg s t]
          have hpos_tk : 0 < h k + circDist t (-θ k) := by linarith only [hB_pos (θ k), circDist_nonneg t (-θ k)]
          have h1 : Real.log (8 / (h k + circDist t (-θ k))) ≤ Real.log (2 * (8 / (η + circDist s t))) :=
            Real.log_le_log (div_pos (by norm_num) hpos_tk) (by
              rw [show 2 * (8 / (η + circDist s t)) = 16 / (η + circDist s t) by ring,
                div_le_div_iff₀ hpos_tk hpos_st]
              linarith only [hden_le])
          rw [Real.log_mul (by norm_num) (div_pos (by norm_num) hpos_st).ne'] at h1
          linarith only [h1, hlog_ge s]
        have hlog_nn : 0 ≤ Real.log (8 / (h k + circDist t (-θ k))) :=
          Real.log_nonneg (by
            rw [one_le_div (by linarith [hB_pos (θ k), circDist_nonneg t (-θ k)])]
            linarith [hB_le_q (θ k), circDist_le_two t (-θ k)])
        dsimp only [g]
        calc _ ≤ ((16 / κ) * M0 s) * (2 * Real.log (8 / (η + circDist s t))) :=
              mul_le_mul hM_ratio hlog_le hlog_nn (by
                have : 0 ≤ M0 s := by linarith [herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s, show 0 ≤ 1 / η by positivity]
                positivity)
          _ = (32 / κ) * (M0 s * Real.log (8 / (η + circDist s t))) := by ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hlo_lt.le intervalIntegrable_const
        ((hg_cont.const_mul (32 / κ)).intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
      have hsub_eq : (2 * Real.pi - x k.castSucc) - (2 * Real.pi - x k.succ) = x k.succ - x k.castSucc := by ring
      rw [hsub_eq] at hmono
      have hden_ne : x k.succ - x k.castSucc ≠ 0 := by linarith only [hx_lt k]
      have hcancel : (x k.succ - x k.castSucc) * ((m k : ℝ) / (x k.succ - x k.castSucc) *
          Real.log (8 / (h k + circDist t (-θ k)))) = (m k : ℝ) * Real.log (8 / (h k + circDist t (-θ k))) := by
        field_simp [hden_ne]
      linarith only [hmono, hcancel]
    have hsum_neg : ∑ k : Fin N_half, ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g s =
        ∫ s in Real.pi..(2 * Real.pi), g s := by
      let g_ref : ℝ → ℝ := fun r => g (2 * Real.pi - r)
      have hgr_cont : Continuous g_ref := hg_cont.comp (continuous_const.sub continuous_id)
      have hterm_eq : ∀ k : Fin N_half,
          ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g s =
          ∫ r in x k.castSucc..x k.succ, g_ref r := fun k => by
        have h := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
          (a := x k.castSucc) (b := x k.succ)
        exact h.symm
      simp_rw [hterm_eq, hsum_int g_ref hgr_cont]
      have h := intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := 0) (b := Real.pi)
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
      exact h
    have htot := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))
    have hlog_int : ∫ s in (0 : ℝ)..(2 * Real.pi), g s ≤ C_84 / η := by
      have h := W.hlog_int PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound t
      rw [hW84] at h
      simpa only [g, M0, herglotzM0, one_div] using h
    calc ∑ k : Fin N_half, (m k : ℝ) *
            (Real.log (8 / (h k + circDist t (θ k))) + Real.log (8 / (h k + circDist t (-θ k))))
        = (∑ k : Fin N_half, (m k : ℝ) * Real.log (8 / (h k + circDist t (θ k)))) +
          (∑ k : Fin N_half, (m k : ℝ) * Real.log (8 / (h k + circDist t (-θ k)))) := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
      _ ≤ (32 / κ) * (∑ k : Fin N_half, ∫ s in x k.castSucc..x k.succ, g s) +
          (32 / κ) * (∑ k : Fin N_half, ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g s) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact add_le_add (Finset.sum_le_sum fun k _ => hterm_pos k) (Finset.sum_le_sum fun k _ => hterm_neg k)
      _ = (32 / κ) * ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
            rw [hsum_int g hg_cont, hsum_neg, ← mul_add, htot]
      _ ≤ (32 / κ) * (C_84 / η) := mul_le_mul_of_nonneg_left hlog_int (by positivity)
      _ = C_92 / η := by dsimp only [C_92]; ring
  -- Eq. (9.2a) immediately from eq. (9.2b) since `log (8 / (h k + d)) ≥ log 2 > 1/2`.
  have h92a : ∑ k : Fin N_half, (m k : ℝ) ≤ C_92 / η := by
    have hlog_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; linarith
      have h3 : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith only [Real.exp_pos (1 / 2 : ℝ), h1, h2]
      exact ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mpr h3).le
    have h1 : ∀ k : Fin N_half, (m k : ℝ) ≤ (m k : ℝ) *
        (Real.log (8 / (h k + circDist 0 (θ k))) + Real.log (8 / (h k + circDist 0 (-θ k)))) := fun k => by
      have hl1 : Real.log 2 ≤ Real.log (8 / (h k + circDist 0 (θ k))) :=
        Real.log_le_log (by norm_num) (by
          rw [le_div_iff₀ (by linarith only [hB_pos (θ k), circDist_nonneg 0 (θ k)])]
          linarith only [hB_le_q (θ k), circDist_le_two 0 (θ k)])
      have hl2 : Real.log 2 ≤ Real.log (8 / (h k + circDist 0 (-θ k))) :=
        Real.log_le_log (by norm_num) (by
          rw [le_div_iff₀ (by linarith only [hB_pos (θ k), circDist_nonneg 0 (-θ k)])]
          linarith only [hB_le_q (θ k), circDist_le_two 0 (-θ k)])
      have hsum_ge1 : 1 ≤ Real.log (8 / (h k + circDist 0 (θ k))) + Real.log (8 / (h k + circDist 0 (-θ k))) := by
        linarith only [hl1, hl2, hlog_half]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hsum_ge1
    exact (Finset.sum_le_sum fun k _ => h1 k).trans (h92b 0)
  have hH_cap : ∀ t : ℝ, H t ≤ C_H / η := fun t => by
    obtain ⟨k, _, _, _, _, _, hlo, _⟩ := hcover t
    have hle : (m k : ℝ) ≤ ∑ j : Fin N_half, (m j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ k)
    have h1 : H t ≤ 8 * (m k : ℝ) := by linarith only [hlo]
    exact h1.trans ((mul_le_mul_of_nonneg_left (hle.trans h92a) (by norm_num)).trans_eq (by dsimp only [C_H]; ring))
  -- Eq. (9.3):
  have h93 : ∀ t : ℝ, ∑ k : Fin N_half, (m k : ℝ) *
      ((h k / (h k + circDist t (θ k))) ^ 4 + (h k / (h k + circDist t (-θ k))) ^ 4) ≤
      C_93 * H t := fun t => by
    let g4 : ℝ → ℝ := fun s => M0 s * (B s / (B s + circDist s t)) ^ 4
    have hg4_cont : Continuous g4 := hM0_cont.mul
      ((hB_cont.div (hB_cont.add (continuous_circDist_left t))
        fun s => (by linarith only [hB_pos s, circDist_nonneg s t] : 0 < B s + circDist s t).ne').pow 4)
    have hM0_t_pos : 0 < M0 t := by linarith [herglotzM0_ge hη W (W.t_phi PD.ϕ_star) t, show 0 < 1 / η by positivity]
    have hpt_g4 : ∀ s : ℝ, g4 s ≤ C_M ^ 2 * M0 t * ((B s) ^ 2 / (B s + circDist s t) ^ 2) := fun s => by
      have hM_ratio : M0 s ≤ C_M ^ 2 * M0 t * (1 + circDist s t / B s) ^ 2 := by
        have h1_le : 1 ≤ C_M ^ 2 * (1 + circDist s t / B s) ^ 2 := by
          have ha : 1 ≤ 1 + circDist s t / B s := by linarith only [div_nonneg (circDist_nonneg s t) (hB_pos s).le]
          have hb : 1 ≤ C_M ^ 2 := by nlinarith only [hC_M]
          have hc : 1 ≤ (1 + circDist s t / B s) ^ 2 := by nlinarith only [ha]
          nlinarith only [hb, hc]
        have hsum_le : ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2 ≤
            C_M ^ 2 * (1 + circDist s t / B s) ^ 2 *
            ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hDs_ge := hB_D s j
          have hDs_pos : 0 < W.ℓ j + circDist s (W.t_phi PD.ϕ_star j) := lt_of_lt_of_le (mul_pos hc_D (hB_pos s)) hDs_ge
          have hDt_pos : 0 < W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) := lt_of_lt_of_le (mul_pos hc_D (hB_pos t)) (hB_D t j)
          have htri : W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) ≤
              (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) + circDist s t := by
            have := circDist_triangle t s (W.t_phi PD.ϕ_star j)
            rw [circDist_symm t s] at this; linarith
          have hrat : (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ≤
              C_M * (1 + circDist s t / B s) := by
            rw [div_le_iff₀ hDs_pos]
            have hterm : circDist s t ≤ C_M * (circDist s t / B s) * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) := by
              have h1 : B s ≤ c_D⁻¹ * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) := by
                have := mul_le_mul_of_nonneg_left hDs_ge (inv_pos.mpr hc_D).le
                rwa [← mul_assoc, inv_mul_cancel₀ hc_D.ne', one_mul] at this
              have h2 : B s ≤ C_M * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) :=
                h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hDs_pos.le)
              calc circDist s t = (circDist s t / B s) * B s := by field_simp [(hB_pos s).ne']
                _ ≤ (circDist s t / B s) * (C_M * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j))) :=
                    mul_le_mul_of_nonneg_left h2 (div_nonneg (circDist_nonneg s t) (hB_pos s).le)
                _ = C_M * (circDist s t / B s) * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) := by ring
            have h1_le_C : W.ℓ j + circDist s (W.t_phi PD.ϕ_star j) ≤
                C_M * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) :=
              le_mul_of_one_le_left hDs_pos.le hC_M
            linarith only [htri, hterm, h1_le_C]
          have hsq : (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 ≤
              C_M ^ 2 * (1 + circDist s t / B s) ^ 2 * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2 := by
            have h := pow_le_pow_left₀ (div_nonneg hDt_pos.le hDs_pos.le) hrat 2
            rw [div_pow, div_le_iff₀ (sq_pos_of_pos hDs_pos)] at h
            have heq : (C_M * (1 + circDist s t / B s)) ^ 2 = C_M ^ 2 * (1 + circDist s t / B s) ^ 2 := mul_pow _ _ 2
            rwa [heq] at h
          have hC_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one hC_M
          have h1s_pos : 0 < 1 + circDist s t / B s :=
            by linarith only [div_nonneg (circDist_nonneg s t) (hB_pos s).le]
          have hfac_nn : 0 ≤ C_M ^ 2 * (1 + circDist s t / B s) ^ 2 :=
            mul_nonneg (sq_nonneg C_M) (sq_nonneg _)
          calc W.a0 j / (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2
              = C_M ^ 2 * (1 + circDist s t / B s) ^ 2 *
                (W.a0 j / (C_M ^ 2 * (1 + circDist s t / B s) ^ 2 * (W.ℓ j + circDist s (W.t_phi PD.ϕ_star j)) ^ 2)) := by
                  field_simp [hC_pos.ne', h1s_pos.ne', hDs_pos.ne']
            _ ≤ C_M ^ 2 * (1 + circDist s t / B s) ^ 2 *
                (W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hη.le.trans (W.ha0_ge j))
                    (sq_pos_of_pos hDt_pos) hsq) hfac_nn
        dsimp only [M0, herglotzM0]
        have h1_eta : 0 ≤ 1 / η := div_nonneg zero_le_one hη.le
        have hmul1 : 1 / η ≤ C_M ^ 2 * (1 + circDist s t / B s) ^ 2 * (1 / η) :=
          le_mul_of_one_le_left h1_eta h1_le
        linarith only [hmul1, hsum_le]
      dsimp only [g4]
      calc M0 s * (B s / (B s + circDist s t)) ^ 4
          ≤ (C_M ^ 2 * M0 t * (1 + circDist s t / B s) ^ 2) * (B s / (B s + circDist s t)) ^ 4 :=
            mul_le_mul_of_nonneg_right hM_ratio (by positivity)
        _ = C_M ^ 2 * M0 t * ((B s) ^ 2 / (B s + circDist s t) ^ 2) := by
            have h1 : B s ≠ 0 := (hB_pos s).ne'
            have h2 : B s + circDist s t ≠ 0 := by linarith [hB_pos s, circDist_nonneg s t]
            field_simp [h1, h2]
    have hterm_pos : ∀ k : Fin N_half,
        (m k : ℝ) * (h k / (h k + circDist t (θ k))) ^ 4 ≤
        (16 * 6 ^ 4 / κ) * ∫ s in x k.castSucc..x k.succ, g4 s := fun k => by
      have hlen_lo := (hosc k).2.1
      have hlen_hi := (hosc k).2.2
      have hpt : ∀ s ∈ Icc (x k.castSucc) (x k.succ),
          (m k : ℝ) / (x k.succ - x k.castSucc) * (h k / (h k + circDist t (θ k))) ^ 4 ≤
          (16 * 6 ^ 4 / κ) * g4 s := fun s hs => by
        have ho := (hosc k).1 s hs
        have hcd_s : circDist s (θ k) ≤ 2 * κ * h k :=
          (circDist_le_abs _ _).trans (by
            have : |s - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
              dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith)
        have hM_ratio : (m k : ℝ) / (x k.succ - x k.castSucc) ≤ (16 / κ) * M0 s := by
          have h1 : (m k : ℝ) ≤ 2 * h k * M0 (θ k) := by
            have := (hm_comp k).2; dsimp only [H, herglotzH, h] at this ⊢; linarith only [this]
          have h2 : M0 (θ k) ≤ 4 * M0 s := by linarith only [ho.2.2.1]
          have hden_p : 0 < x k.succ - x k.castSucc := by linarith only [hx_lt k]
          have hM0_nn : 0 ≤ M0 s := by
            have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
            linarith only [this, div_pos one_pos hη]
          rw [div_le_iff₀ hden_p]
          calc (m k : ℝ) ≤ 2 * h k * M0 (θ k) := h1
            _ ≤ 2 * h k * (4 * M0 s) := mul_le_mul_of_nonneg_left h2 (by linarith only [hB_pos (θ k)])
            _ = (16 / κ) * M0 s * ((κ / 2) * h k) := by field_simp [hκ.ne']; ring
            _ ≤ (16 / κ) * M0 s * (x k.succ - x k.castSucc) :=
                mul_le_mul_of_nonneg_left hlen_lo (mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn)
        have hL_le : h k / (h k + circDist t (θ k)) ≤ 6 * (B s / (B s + circDist s t)) := by
          have htri := circDist_triangle s (θ k) t
          rw [circDist_symm (θ k) t] at htri
          have h2κ : 2 * κ * h k ≤ h k :=
            mul_le_of_le_one_left (hB_pos (θ k)).le (by linarith only [hκ_8])
          have hden_s : B s + circDist s t ≤ 3 * (h k + circDist t (θ k)) := by
            linarith only [ho.2.1, h2κ, hB_pos (θ k), circDist_nonneg t (θ k), hcd_s, htri]
          have hp2 : 0 < B s + circDist s t := by linarith only [hB_pos s, circDist_nonneg s t]
          have hp2_3 : 0 < (1 / 3 : ℝ) * (B s + circDist s t) := mul_pos (by norm_num) hp2
          have hden_le : (1 / 3 : ℝ) * (B s + circDist s t) ≤ h k + circDist t (θ k) := by
            linarith only [hden_s]
          calc h k / (h k + circDist t (θ k))
              ≤ (2 * B s) / ((1 / 3 : ℝ) * (B s + circDist s t)) :=
                div_le_div₀ (by linarith only [hB_pos s]) (by linarith only [ho.1]) hp2_3 hden_le
            _ = 6 * (B s / (B s + circDist s t)) := by field_simp [hp2.ne']; ring
        have hL_nn : 0 ≤ h k / (h k + circDist t (θ k)) :=
          div_nonneg (hB_pos (θ k)).le (by linarith only [hB_pos (θ k), circDist_nonneg t (θ k)])
        have hL4_le : (h k / (h k + circDist t (θ k))) ^ 4 ≤ 6 ^ 4 * (B s / (B s + circDist s t)) ^ 4 := by
          have h := pow_le_pow_left₀ hL_nn hL_le 4
          rwa [mul_pow] at h
        have hM0_nn : 0 ≤ M0 s := by
          have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
          linarith only [this, div_pos one_pos hη]
        have hL4_nn : 0 ≤ (h k / (h k + circDist t (θ k))) ^ 4 := pow_nonneg hL_nn 4
        have hR_nn : 0 ≤ (16 / κ) * M0 s := mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn
        dsimp only [g4]
        calc _ ≤ ((16 / κ) * M0 s) * (6 ^ 4 * (B s / (B s + circDist s t)) ^ 4) :=
              mul_le_mul hM_ratio hL4_le hL4_nn hR_nn
          _ = (16 * 6 ^ 4 / κ) * (M0 s * (B s / (B s + circDist s t)) ^ 4) := by ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (hx_lt k).le intervalIntegrable_const
        ((hg4_cont.const_mul (16 * 6 ^ 4 / κ)).intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
      have hden_ne : x k.succ - x k.castSucc ≠ 0 := by linarith only [hx_lt k]
      have hcancel : (x k.succ - x k.castSucc) * ((m k : ℝ) / (x k.succ - x k.castSucc) *
          (h k / (h k + circDist t (θ k))) ^ 4) = (m k : ℝ) * (h k / (h k + circDist t (θ k))) ^ 4 := by
        field_simp [hden_ne]
      linarith only [hmono, hcancel]
    have hterm_neg : ∀ k : Fin N_half,
        (m k : ℝ) * (h k / (h k + circDist t (-θ k))) ^ 4 ≤
        (16 * 6 ^ 4 / κ) * ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g4 s := fun k => by
      have hlen_lo := (hosc k).2.1
      have hlen_hi := (hosc k).2.2
      have hlo_lt : 2 * Real.pi - x k.succ < 2 * Real.pi - x k.castSucc := by linarith [hx_lt k]
      have hpt : ∀ s ∈ Icc (2 * Real.pi - x k.succ) (2 * Real.pi - x k.castSucc),
          (m k : ℝ) / (x k.succ - x k.castSucc) * (h k / (h k + circDist t (-θ k))) ^ 4 ≤
          (16 * 6 ^ 4 / κ) * g4 s := fun s hs => by
        let r : ℝ := 2 * Real.pi - s
        have hr : r ∈ Icc (x k.castSucc) (x k.succ) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have ho := (hosc k).1 r hr
        have hB_sr : B s = B r := by
          dsimp only [r]; rw [show 2 * Real.pi - s = -s + 2 * Real.pi by ring, hB_per, hB_even]
        have hM0_sr : M0 s = M0 r := by
          dsimp only [r]; rw [show 2 * Real.pi - s = -s + 2 * Real.pi by ring, hM0_per, hM0_even]
        have hcd_s : circDist s (-θ k) ≤ 2 * κ * h k := by
          rw [hcd_ref s (θ k)]
          exact (circDist_le_abs _ _).trans (by
            have : |r - θ k| ≤ (x k.succ - x k.castSucc) / 2 := by
              dsimp only [θ]; exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
            linarith)
        have hM_ratio : (m k : ℝ) / (x k.succ - x k.castSucc) ≤ (16 / κ) * M0 s := by
          have h1 : (m k : ℝ) ≤ 2 * h k * M0 (θ k) := by
            have := (hm_comp k).2; dsimp only [H, herglotzH, h] at this ⊢; linarith only [this]
          have h2 : M0 (θ k) ≤ 4 * M0 s := by rw [hM0_sr]; linarith only [ho.2.2.1]
          have hden_p : 0 < x k.succ - x k.castSucc := by linarith only [hx_lt k]
          have hM0_nn : 0 ≤ M0 s := by
            have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
            linarith only [this, div_pos one_pos hη]
          rw [div_le_iff₀ hden_p]
          calc (m k : ℝ) ≤ 2 * h k * M0 (θ k) := h1
            _ ≤ 2 * h k * (4 * M0 s) := mul_le_mul_of_nonneg_left h2 (by linarith only [hB_pos (θ k)])
            _ = (16 / κ) * M0 s * ((κ / 2) * h k) := by field_simp [hκ.ne']; ring
            _ ≤ (16 / κ) * M0 s * (x k.succ - x k.castSucc) :=
                mul_le_mul_of_nonneg_left hlen_lo (mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn)
        have hL_le : h k / (h k + circDist t (-θ k)) ≤ 6 * (B s / (B s + circDist s t)) := by
          have htri := circDist_triangle s (-θ k) t
          rw [circDist_symm (-θ k) t] at htri
          have h2κ : 2 * κ * h k ≤ h k :=
            mul_le_of_le_one_left (hB_pos (θ k)).le (by linarith only [hκ_8])
          have hden_s : B s + circDist s t ≤ 3 * (h k + circDist t (-θ k)) := by
            rw [hB_sr]; linarith only [ho.2.1, h2κ, hB_pos (θ k), circDist_nonneg t (-θ k), hcd_s, htri]
          have hp2 : 0 < B s + circDist s t := by linarith only [hB_pos s, circDist_nonneg s t]
          have hp2_3 : 0 < (1 / 3 : ℝ) * (B s + circDist s t) := mul_pos (by norm_num) hp2
          have hden_le : (1 / 3 : ℝ) * (B s + circDist s t) ≤ h k + circDist t (-θ k) := by
            linarith only [hden_s]
          calc h k / (h k + circDist t (-θ k))
              ≤ (2 * B s) / ((1 / 3 : ℝ) * (B s + circDist s t)) :=
                div_le_div₀ (by linarith only [hB_pos s]) (by rw [hB_sr]; linarith only [ho.1]) hp2_3 hden_le
            _ = 6 * (B s / (B s + circDist s t)) := by field_simp [hp2.ne']; ring
        have hL_nn : 0 ≤ h k / (h k + circDist t (-θ k)) :=
          div_nonneg (hB_pos (θ k)).le (by linarith only [hB_pos (θ k), circDist_nonneg t (-θ k)])
        have hL4_le : (h k / (h k + circDist t (-θ k))) ^ 4 ≤ 6 ^ 4 * (B s / (B s + circDist s t)) ^ 4 := by
          have h := pow_le_pow_left₀ hL_nn hL_le 4
          rwa [mul_pow] at h
        have hM0_nn : 0 ≤ M0 s := by
          have := herglotzM0_ge hη W (W.t_phi PD.ϕ_star) s
          linarith only [this, div_pos one_pos hη]
        have hL4_nn : 0 ≤ (h k / (h k + circDist t (-θ k))) ^ 4 := pow_nonneg hL_nn 4
        have hR_nn : 0 ≤ (16 / κ) * M0 s := mul_nonneg (div_nonneg (by norm_num) hκ.le) hM0_nn
        dsimp only [g4]
        calc _ ≤ ((16 / κ) * M0 s) * (6 ^ 4 * (B s / (B s + circDist s t)) ^ 4) :=
              mul_le_mul hM_ratio hL4_le hL4_nn hR_nn
          _ = (16 * 6 ^ 4 / κ) * (M0 s * (B s / (B s + circDist s t)) ^ 4) := by ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hlo_lt.le intervalIntegrable_const
        ((hg4_cont.const_mul (16 * 6 ^ 4 / κ)).intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
      have hsub_eq : (2 * Real.pi - x k.castSucc) - (2 * Real.pi - x k.succ) = x k.succ - x k.castSucc := by ring
      rw [hsub_eq] at hmono
      have hden_ne : x k.succ - x k.castSucc ≠ 0 := by linarith only [hx_lt k]
      have hcancel : (x k.succ - x k.castSucc) * ((m k : ℝ) / (x k.succ - x k.castSucc) *
          (h k / (h k + circDist t (-θ k))) ^ 4) = (m k : ℝ) * (h k / (h k + circDist t (-θ k))) ^ 4 := by
        field_simp [hden_ne]
      linarith only [hmono, hcancel]
    have hsum_neg : ∑ k : Fin N_half, ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g4 s =
        ∫ s in Real.pi..(2 * Real.pi), g4 s := by
      let g_ref : ℝ → ℝ := fun r => g4 (2 * Real.pi - r)
      have hgr_cont : Continuous g_ref := hg4_cont.comp (continuous_const.sub continuous_id)
      have hterm_eq : ∀ k : Fin N_half,
          ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g4 s =
          ∫ r in x k.castSucc..x k.succ, g_ref r := fun k =>
        (intervalIntegral.integral_comp_sub_left g4 (2 * Real.pi) (a := x k.castSucc) (b := x k.succ)).symm
      simp_rw [hterm_eq, hsum_int g_ref hgr_cont]
      have h := intervalIntegral.integral_comp_sub_left g4 (2 * Real.pi) (a := 0) (b := Real.pi)
      rwa [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    have htot := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg4_cont.intervalIntegrable 0 Real.pi) (hg4_cont.intervalIntegrable Real.pi (2 * Real.pi))
    have hdom_cont : Continuous (fun s => C_M ^ 2 * M0 t * ((B s) ^ 2 / (B s + circDist s t) ^ 2)) :=
      continuous_const.mul ((hB_cont.pow 2).div ((hB_cont.add (continuous_circDist_left t)).pow 2)
        fun s => pow_ne_zero 2 (by linarith [hB_pos s, circDist_nonneg s t]))
    have h91_int : ∫ s in (0 : ℝ)..(2 * Real.pi), g4 s ≤
        C_M ^ 2 * (32 * Real.pi + 8 * Real.pi * C_sum2) * H t := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (hg4_cont.intervalIntegrable _ _) (hdom_cont.intervalIntegrable _ _) fun s _ => hpt_g4 s
      rw [intervalIntegral.integral_const_mul] at hm
      have h91 := integral_B_sq_div_B_add_dist_sq hη W PD.hϕ_allowed PD.hϕ_bound t
      rw [hWS] at h91
      have hmul := mul_le_mul_of_nonneg_left h91 (by positivity : 0 ≤ C_M ^ 2 * M0 t)
      calc ∫ s in (0 : ℝ)..(2 * Real.pi), g4 s
          ≤ C_M ^ 2 * M0 t * ((32 * Real.pi + 8 * Real.pi * C_sum2) * B t) := hm.trans hmul
        _ = C_M ^ 2 * (32 * Real.pi + 8 * Real.pi * C_sum2) * H t := by dsimp only [H, herglotzH]; ring
    calc ∑ k : Fin N_half, (m k : ℝ) *
            ((h k / (h k + circDist t (θ k))) ^ 4 + (h k / (h k + circDist t (-θ k))) ^ 4)
        = (∑ k : Fin N_half, (m k : ℝ) * (h k / (h k + circDist t (θ k))) ^ 4) +
          (∑ k : Fin N_half, (m k : ℝ) * (h k / (h k + circDist t (-θ k))) ^ 4) := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
      _ ≤ (16 * 6 ^ 4 / κ) * (∑ k : Fin N_half, ∫ s in x k.castSucc..x k.succ, g4 s) +
          (16 * 6 ^ 4 / κ) * (∑ k : Fin N_half, ∫ s in (2 * Real.pi - x k.succ)..(2 * Real.pi - x k.castSucc), g4 s) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact add_le_add (Finset.sum_le_sum fun k _ => hterm_pos k) (Finset.sum_le_sum fun k _ => hterm_neg k)
      _ = (16 * 6 ^ 4 / κ) * ∫ s in (0 : ℝ)..(2 * Real.pi), g4 s := by
            rw [hsum_int g4 hg4_cont, hsum_neg, ← mul_add, htot]
      _ ≤ (16 * 6 ^ 4 / κ) * (C_M ^ 2 * (32 * Real.pi + 8 * Real.pi * C_sum2) * H t) :=
            mul_le_mul_of_nonneg_left h91_int (by positivity)
      _ = C_93 * H t := by dsimp only [C_93]; ring
  exact ⟨{
    N_half := N_half
    x := x
    θ := θ
    h := h
    m := m
    hN_pos := by omega
    hκ_le := hκ_8
    hx0 := by simp [x]
    hxN := by simp [x, show N_half ≠ 0 by omega]
    hx_lt := hx_lt
    hθ_eq := fun _ => rfl
    hθ_mem := hθ_mem
    hh_eq := fun _ => rfl
    hh_pos := fun k => hB_pos (θ k)
    hh_le_quarter := fun k => hB_le_q (θ k)
    hh_ge_eta := fun k => (hB_bds.1 (θ k)).1
    hm_pos := hm_pos
    hm_comp := hm_comp
    hlen_bounds := fun k => (hosc k).2
    hcover := hcover
    h92a := h92a
    h92b := h92b
    hH_cap := hH_cap
    h93 := h93
  }⟩

end Boundary12
