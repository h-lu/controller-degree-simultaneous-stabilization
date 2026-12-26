module

public import Boundary12.Centers
public import Boundary12.PerturbLift
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Lemma 7.1 (eqs. 7.1 & 7.1a): local inverse branches `L(t, y)` over a
compact part of the punctured fiber, with uniform Cauchy derivative bounds,
plus reusable Möbius–Schwarz, linear motion-error, and uniform `h_rc` lemmas. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

variable {p : ℕ}

/-! ### 1. Reusable Schwarz and chord helpers -/

/-- Elementary bound `D ^ (-C * D) ≤ exp C` for `D > 0`, `C ≥ 0`. -/
theorem rpow_neg_mul_le_exp {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) :
    D ^ (-C * D) ≤ Real.exp C := by
  rw [Real.rpow_def_of_pos hD]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log D⁻¹ ≤ D⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hD)
  rw [Real.log_inv] at hlog
  have hmul : D * (-Real.log D) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog hD.le
    rw [mul_sub, mul_inv_cancel₀ hD.ne', mul_one] at this
    linarith
  calc Real.log D * (-C * D) = C * (D * (-Real.log D)) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmul hC
    _ = C := mul_one C

/-- From `‖F t x' - F t x‖ ≤ B_err * d` and `‖t‖ ≤ C_t * d`, deduce `‖x' - x‖ ≤ κ * d`
once `B_err` is small enough compared to `κ`. -/
theorem chord_inv_le_of_small {s K C_t κ d B_err : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t : Param p} (ht_ball : t ∈ ball (0 : Param p) (2 * s))
    (ht : ‖t‖ ≤ C_t * d) (hC_t : 0 ≤ C_t) (hκ : 0 < κ) (hd : 0 < d)
    {x x' : ℂ} (hx : x ∈ E) (hx' : x' ∈ E)
    (himg : ‖F t x' - F t x‖ ≤ B_err * d)
    (hsmall : B_err * Real.exp (C_t * K / (κ * s)) ≤ κ) :
    ‖x' - x‖ ≤ κ * d := by
  by_contra hgt
  push Not at hgt
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  have hne : x' ≠ x := fun h => by
    have h0 : ‖x' - x‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith [mul_pos hκ hd]
  have hlo := (chord_ratio_bounds hF ht_ball hx' hx hne).1
  have hD_pos : 0 < κ * d / K := div_pos (mul_pos hκ hd) hK
  have hle1 : κ * d / K ≤ 1 := by
    rw [div_le_one hK]
    have hdx : ‖x' - x‖ ≤ 2 := by
      linarith [norm_sub_le x' x, mem_closedBall_zero_iff.mp hx', mem_closedBall_zero_iff.mp hx]
    linarith [hF.large]
  have hle_D : κ * d / K ≤ ‖x' - x‖ / K := div_le_div_of_nonneg_right hgt.le hK.le
  have hexp_le : ‖t‖ / s ≤ C_t * d / s := div_le_div_of_nonneg_right ht hs.le
  have hpow_ge : Real.exp (-(C_t * K / (κ * s))) ≤ (κ * d / K) ^ (C_t * d / s) := by
    have heq : C_t * d / s = (C_t * K / (κ * s)) * (κ * d / K) := by
      field_simp [hκ.ne', hs.ne', hK.ne']
    have h1 := rpow_neg_mul_le_exp hD_pos (show 0 ≤ C_t * K / (κ * s) by positivity)
    have h2 : ((κ * d / K) ^ (C_t * d / s))⁻¹ = (κ * d / K) ^ (-(C_t * K / (κ * s)) * (κ * d / K)) := by
      rw [heq, ← Real.rpow_neg hD_pos.le]; ring_nf
    have h3 : ((κ * d / K) ^ (C_t * d / s))⁻¹ ≤ Real.exp (C_t * K / (κ * s)) := h2.symm ▸ h1
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hD_pos _) (Real.exp_pos _)).mp h3
  have hpow_chain : Real.exp (-(C_t * K / (κ * s))) ≤ (‖x' - x‖ / K) ^ (‖t‖ / s) :=
    hpow_ge.trans ((Real.rpow_le_rpow_of_exponent_ge hD_pos hle1 hexp_le).trans
      (Real.rpow_le_rpow hD_pos.le hle_D (div_nonneg (norm_nonneg t) hs.le)))
  have hprod : ‖x' - x‖ * Real.exp (-(C_t * K / (κ * s))) ≤ B_err * d :=
    (mul_le_mul_of_nonneg_left hpow_chain (norm_nonneg _)).trans (hlo.trans himg)
  have hmul : ‖x' - x‖ ≤ B_err * Real.exp (C_t * K / (κ * s)) * d := by
    have := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (C_t * K / (κ * s))).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    linarith
  have := hmul.trans (mul_le_mul_of_nonneg_right hsmall hd.le)
  linarith

/-- Möbius–Schwarz estimate on a disk mapped into `U`: if `k` is holomorphic on `ball y₀ r_p`,
maps into `U`, and `k y₀ = x' ∈ U`, then on `ball y₀ (r_p / 2)`,
`‖k y - x'‖ ≤ 2 * (1 - ‖x'‖)` and `1 - ‖k y‖ ≤ 3 * (1 - ‖x'‖)`. -/
theorem mobius_schwarz_disk_bound {k : ℂ → ℂ} {y₀ x' : ℂ} {r_p : ℝ}
    (hr : 0 < r_p) (hk_d : DifferentiableOn ℂ k (ball y₀ r_p))
    (hk_U : ∀ y ∈ ball y₀ r_p, k y ∈ U) (hx' : k y₀ = x') :
    ∀ y ∈ ball y₀ (r_p / 2),
      ‖k y - x'‖ ≤ 2 * (1 - ‖x'‖) ∧ 1 - ‖k y‖ ≤ 3 * (1 - ‖x'‖) := by
  have hx'_lt : ‖x'‖ < 1 := mem_ball_zero_iff.mp (hx' ▸ hk_U y₀ (mem_ball_self hr))
  have hden_ne : ∀ w ∈ U, 1 - conj x' * w ≠ 0 := fun w hw h => by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hmul : ‖conj x' * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg x', norm_nonneg w]
    have : ‖conj x' * w‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
    linarith
  let g : ℂ → ℂ := fun v =>
    (k (y₀ + (r_p : ℂ) * v) - x') / (1 - conj x' * k (y₀ + (r_p : ℂ) * v))
  have hmaps_y : ∀ v ∈ ball (0 : ℂ) 1, y₀ + (r_p : ℂ) * v ∈ ball y₀ r_p := fun v hv => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith [mem_ball_zero_iff.mp hv]
  have hg_d : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := fun v hv => by
    have hy := hmaps_y v hv
    have hk_at := (hk_d.differentiableAt (isOpen_ball.mem_nhds hy)).comp v
      ((differentiableAt_const y₀).add ((differentiableAt_const (r_p : ℂ)).mul differentiableAt_id))
    exact ((hk_at.sub (differentiableAt_const x')).div
      ((differentiableAt_const 1).sub ((differentiableAt_const (conj x')).mul hk_at))
      (hden_ne _ (hk_U _ hy))).differentiableWithinAt
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun v hv => by
    rw [mem_closedBall_zero_iff]
    let w := k (y₀ + (r_p : ℂ) * v)
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hk_U _ (hmaps_y v hv))
    have hden_p : 0 < ‖1 - conj x' * w‖ := norm_pos_iff.mpr (hden_ne w (hk_U _ (hmaps_y v hv)))
    rw [show g v = (w - x') / (1 - conj x' * w) from rfl, norm_div, div_le_one hden_p]
    have hsq : ‖1 - conj x' * w‖ ^ 2 - ‖w - x'‖ ^ 2 = (1 - ‖x'‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    have hnn : 0 ≤ (1 - ‖x'‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg x']) (by nlinarith [norm_nonneg w])
    nlinarith [norm_nonneg (1 - conj x' * w), norm_nonneg (w - x')]
  have hg_0 : g 0 = 0 := by simp [g, hx']
  intro y hy
  let v : ℂ := (y - y₀) / (r_p : ℂ)
  have hv_lt : ‖v‖ < 1 / 2 := by
    dsimp only [v]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_lt_div_iff₀ hr (by norm_num)]
    have : ‖y - y₀‖ < r_p / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    linarith
  have hgv : ‖g v‖ ≤ 1 / 2 :=
    (Complex.norm_le_norm_of_mapsTo_ball hg_d hg_maps hg_0 (by linarith)).trans hv_lt.le
  have hy_eq : y₀ + (r_p : ℂ) * v = y := by
    dsimp only [v]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring
  let u := g v
  let w := k y
  have hu_eq : u = (w - x') / (1 - conj x' * w) := by dsimp only [u, g, w]; rw [hy_eq]
  have hden_w : 1 - conj x' * w ≠ 0 := hden_ne w (hk_U y (ball_subset_ball (by linarith) hy))
  have h1pu_ne : 1 + conj x' * u ≠ 0 := fun h => by
    have : ‖conj x' * u‖ < 1 := by rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg x', norm_nonneg u]
    have : ‖conj x' * u‖ = 1 := by
      have he : conj x' * u = -1 := by linear_combination h
      rw [he, norm_neg, norm_one]
    linarith
  have hwx : w - x' = u * (1 - conj x' * x') / (1 + conj x' * u) := by
    have hmul : u * (1 - conj x' * w) = w - x' := by rw [hu_eq, div_mul_cancel₀ _ hden_w]
    rw [eq_div_iff h1pu_ne]
    linear_combination -hmul
  have hnum : ‖1 - conj x' * x'‖ = 1 - ‖x'‖ ^ 2 := by
    have he : (1 : ℂ) - conj x' * x' = ((1 - ‖x'‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg x'])]
  have hden_lb : 1 / 2 ≤ ‖1 + conj x' * u‖ := by
    have htri := norm_sub_le (1 + conj x' * u) (conj x' * u)
    rw [add_sub_cancel_right, norm_one, norm_mul, Complex.norm_conj] at htri
    nlinarith [norm_nonneg x', norm_nonneg u]
  have hdist : ‖w - x'‖ ≤ 2 * (1 - ‖x'‖) := by
    rw [hwx, norm_div, norm_mul, hnum]
    calc ‖u‖ * (1 - ‖x'‖ ^ 2) / ‖1 + conj x' * u‖
        ≤ (1 / 2) * (1 - ‖x'‖ ^ 2) / (1 / 2) :=
          div_le_div₀ (by nlinarith [norm_nonneg x']) (mul_le_mul_of_nonneg_right hgv (by nlinarith [norm_nonneg x']))
            (by norm_num) hden_lb
      _ = 1 - ‖x'‖ ^ 2 := by ring
      _ = (1 + ‖x'‖) * (1 - ‖x'‖) := by ring
      _ ≤ 2 * (1 - ‖x'‖) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨hdist, ?_⟩
  have htri : ‖x'‖ - ‖w‖ ≤ ‖x' - w‖ := norm_sub_norm_le x' w
  rw [norm_sub_rev] at htri
  linarith

/-- Linear-in-`t` error bound on `(F t x - F t ξ) - (x - ξ)` via 1D Schwarz lemma
and `chord_holder_half`. -/
theorem motion_diff_linear_error {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t : Param p} (ht : ‖t‖ ≤ s / 4)
    {x ξ : ℂ} (hx : x ∈ E) (hξ : ξ ∈ E) :
    ‖(F t x - F t ξ) - (x - ξ)‖ ≤ (4 * Real.sqrt (2 * K) / s) * ‖t‖ * Real.sqrt ‖x - ξ‖ := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  by_cases ht0 : t = 0
  · subst ht0; simp [hF.base x hx, hF.base ξ hξ]
  have htn_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let v : Param p := ((‖t‖⁻¹ : ℝ) : ℂ) • t
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr htn_pos.le),
      inv_mul_cancel₀ htn_pos.ne']
  let g : ℂ → ℂ := fun u => (F (u • v) x - F (u • v) ξ) - (x - ξ)
  have hmaps_s : ∀ u ∈ ball (0 : ℂ) (s / 2), u • v ∈ ball (0 : Param p) (4 * s) := fun u hu => by
    rw [mem_ball_zero_iff, norm_smul, hv_norm, mul_one]
    linarith [mem_ball_zero_iff.mp hu]
  have hg_d : DifferentiableOn ℂ g (ball (0 : ℂ) (s / 2)) := fun u hu => by
    have hsm : DifferentiableAt ℂ (fun u' : ℂ => u' • v) u :=
      differentiableAt_id.smul_const v
    have h1 := ((hF.diff x hx).differentiableAt (isOpen_ball.mem_nhds (hmaps_s u hu))).comp u hsm
    have h2 := ((hF.diff ξ hξ).differentiableAt (isOpen_ball.mem_nhds (hmaps_s u hu))).comp u hsm
    exact ((h1.sub h2).sub (differentiableAt_const _)).differentiableWithinAt
  have hg_0 : g 0 = 0 := by simp [g, hF.base x hx, hF.base ξ hξ]
  let M : ℝ := 2 * Real.sqrt (2 * K) * Real.sqrt ‖x - ξ‖
  by_cases hxy : x = ξ
  · subst hxy; simp
  have hM_pos : 0 < M := by
    have : 0 < ‖x - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  have hscale_maps : MapsTo (fun u : ℂ => ((s / (2 * M) : ℝ) : ℂ) • g u)
      (ball (0 : ℂ) (s / 2)) (closedBall (0 : ℂ) (s / 2)) := fun u hu => by
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hun : ‖u • v‖ ≤ s / 2 := by rw [norm_smul, hv_norm, mul_one]; exact (mem_ball_zero_iff.mp hu).le
    have hch := chord_holder_half hF hun hx hξ
    have hdx_le : ‖x - ξ‖ ≤ Real.sqrt 2 * Real.sqrt ‖x - ξ‖ := by
      have hdx2 : ‖x - ξ‖ ≤ 2 := by
        linarith [norm_sub_le x ξ, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hξ]
      have hsq : Real.sqrt ‖x - ξ‖ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hdx2
      have h := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg ‖x - ξ‖)
      rwa [Real.mul_self_sqrt (norm_nonneg _)] at h
    have hgu : ‖g u‖ ≤ M := by
      have h1 : ‖g u‖ ≤ ‖F (u • v) x - F (u • v) ξ‖ + ‖x - ξ‖ := norm_sub_le _ _
      have h2 : Real.sqrt 2 ≤ Real.sqrt (2 * K) := Real.sqrt_le_sqrt (by linarith [hF.large])
      have h3 : ‖x - ξ‖ ≤ Real.sqrt (2 * K) * Real.sqrt ‖x - ξ‖ :=
        hdx_le.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      dsimp only [M]; linarith
    calc (s / (2 * M)) * ‖g u‖ ≤ (s / (2 * M)) * M := mul_le_mul_of_nonneg_left hgu (by positivity)
      _ = s / 2 := by field_simp [hM_pos.ne']
  have hsch := Complex.norm_le_norm_of_mapsTo_ball
    (hg_d.const_smul ((s / (2 * M) : ℝ) : ℂ)) hscale_maps
    (by simp [hg_0])
    (show ‖(‖t‖ : ℂ)‖ < s / 2 by
      rw [Complex.norm_real, Real.norm_of_nonneg htn_pos.le]; linarith)
  change ‖((s / (2 * M) : ℝ) : ℂ) • g (‖t‖ : ℂ)‖ ≤ ‖(‖t‖ : ℂ)‖ at hsch
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_of_nonneg htn_pos.le] at hsch
  have hgt_eq : g (‖t‖ : ℂ) = (F t x - F t ξ) - (x - ξ) := by
    dsimp only [g, v]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ htn_pos.ne', Complex.ofReal_one, one_smul]
  rw [hgt_eq] at hsch
  calc ‖(F t x - F t ξ) - (x - ξ)‖
      = (2 * M / s) * ((s / (2 * M)) * ‖(F t x - F t ξ) - (x - ξ)‖) := by
        field_simp [hs.ne', hM_pos.ne']
    _ ≤ (2 * M / s) * ‖t‖ := mul_le_mul_of_nonneg_left hsch (by positivity)
    _ = (4 * Real.sqrt (2 * K) / s) * ‖t‖ * Real.sqrt ‖x - ξ‖ := by dsimp only [M]; ring

/-- Holomorphy on an open set in any complex normed space implies `HasStrictFDerivAt`
at every point, via uniform local Cauchy bounds on `fderiv`. -/
theorem hasStrictFDerivAt_of_diffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {Ω : Set E} {c : E} (hΩ : IsOpen Ω) (hc : c ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    HasStrictFDerivAt f (fderiv ℂ f c) c := by
  have hfc_cont : ContinuousAt f c := hf.continuousOn.continuousAt (hΩ.mem_nhds hc)
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.isOpen_iff.mp hΩ c hc
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.continuousAt_iff.mp hfc_cont 1 one_pos
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let M : ℝ := ‖f c‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hf_bd : ∀ x ∈ ball c r, ‖f x‖ ≤ M := fun x hx => by
    have h1 : ‖f x - f c‖ < 1 := by
      rw [← dist_eq_norm]; exact hr₂' (ball_subset_ball (min_le_right _ _) hx)
    have htri := norm_add_le (f x - f c) (f c); rw [sub_add_cancel] at htri
    dsimp only [M]; linarith
  have hslice_cb : ∀ (x : E) (v : E) (ρ B : ℝ), 0 < ρ → 0 ≤ B →
      (∀ s ∈ closedBall (0 : ℂ) ρ, x + s • v ∈ ball c r) →
      (∀ s ∈ closedBall (0 : ℂ) ρ, ‖f (x + s • v)‖ ≤ B) →
      ‖fderiv ℂ f x v‖ ≤ B / ρ := by
    intro x v ρ B hρ hB hmem hbd
    have hd : ∀ s ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (fun s' : ℂ => f (x + s' • v)) s := fun s hs => by
      have hm := hr₁' (ball_subset_ball (min_le_left _ _) (hmem s hs))
      exact (hf.differentiableAt (hΩ.mem_nhds hm)).comp s
        ((differentiableAt_const x).add (differentiableAt_id.smul_const v))
    have hcb := cauchy_deriv_bound hρ hB
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (ball_subset_closedBall hs)).differentiableWithinAt)
      (fun s hs => hbd s (sphere_subset_closedBall hs))
    have hdeq : deriv (fun s' : ℂ => f (x + s' • v)) 0 = fderiv ℂ f x v := by
      have hm_b : x ∈ ball c r := by simpa using hmem 0 (mem_closedBall_self hρ.le)
      have hm : x ∈ Ω := hr₁' (ball_subset_ball (min_le_left _ _) hm_b)
      have hlin : HasFDerivAt (fun s' : ℂ => x + s' • v) ((ContinuousLinearMap.id ℂ ℂ).smulRight v) (0 : ℂ) := by
        have h1 : HasDerivAt (fun s' : ℂ => x + s' • v) v (0 : ℂ) := by
          have := (hasDerivAt_const (0 : ℂ) x).add ((hasDerivAt_id (0 : ℂ)).smul_const v)
          rwa [zero_add, one_smul] at this
        exact h1.hasFDerivAt
      have h2 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
        simpa only [zero_smul, add_zero] using (hf.differentiableAt (hΩ.mem_nhds hm)).hasFDerivAt
      have h3 := HasFDerivAt.comp (g := f) (f := fun s' : ℂ => x + s' • v) (0 : ℂ) h2 hlin
      simpa [Function.comp_def] using h3.hasDerivAt.deriv
    rwa [hdeq] at hcb
  have hfder_bd : ∀ x ∈ ball c (r / 2), ‖fderiv ℂ f x‖ ≤ 4 * M / r := fun x hx => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hwn : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']
    have hmem : ∀ s ∈ closedBall (0 : ℂ) (r / 4), x + s • w ∈ ball c r := fun s hs => by
      rw [mem_ball, dist_eq_norm, show x + s • w - c = (x - c) + s • w by abel]
      have hxc : ‖x - c‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hx
      have hsw : ‖s • w‖ ≤ r / 4 := by rw [norm_smul, hwn, mul_one]; exact mem_closedBall_zero_iff.mp hs
      linarith [norm_add_le (x - c) (s • w)]
    have hb := hslice_cb x w (r / 4) M (by positivity) hM_nn hmem (fun s hs => hf_bd _ (hmem s hs))
    have hsm : fderiv ℂ f x w = ((‖v‖⁻¹ : ℝ) : ℂ) • fderiv ℂ f x v := by simp [w, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)] at hb
    calc ‖fderiv ℂ f x v‖ = (‖v‖⁻¹ * ‖fderiv ℂ f x v‖) * ‖v‖ := by field_simp [hvn.ne']
      _ ≤ (M / (r / 4)) * ‖v‖ := mul_le_mul_of_nonneg_right hb hvn.le
      _ = (4 * M / r) * ‖v‖ := by ring
  have hf_lip : ∀ x ∈ ball c (r / 2), ∀ y ∈ ball c (r / 2), ‖f x - f y‖ ≤ (4 * M / r) * ‖x - y‖ :=
    fun x hx y hy =>
      (convex_ball c (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => hf.differentiableAt (hΩ.mem_nhds (hr₁' (ball_subset_ball (by linarith [min_le_left r₁ r₂]) hz))))
        hfder_bd hy hx
  have hfder_cont : ContinuousAt (fderiv ℂ f) c := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L_c : ℝ := 16 * M / r ^ 2 + 1
    refine ⟨min (r / 4) (ε / L_c), lt_min (by positivity) (by positivity), fun x hx => ?_⟩
    rw [dist_eq_norm]
    have hx_r4 : ‖x - c‖ < r / 4 := by
      have := (mem_ball.mp hx).trans_le (min_le_left _ _); rwa [dist_eq_norm] at this
    have hx_eps : ‖x - c‖ < ε / L_c := by
      have := (mem_ball.mp hx).trans_le (min_le_right _ _); rwa [dist_eq_norm] at this
    have hnorm_le : ‖fderiv ℂ f x - fderiv ℂ f c‖ ≤ (16 * M / r ^ 2) * ‖x - c‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      by_cases hv : v = 0
      · subst hv; simp
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hwn : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hmem1 : ∀ s ∈ closedBall (0 : ℂ) (r / 4), x + s • w ∈ ball c (r / 2) := fun s hs => by
        rw [mem_ball, dist_eq_norm, show x + s • w - c = (x - c) + s • w by abel]
        have hsw : ‖s • w‖ ≤ r / 4 := by rw [norm_smul, hwn, mul_one]; exact mem_closedBall_zero_iff.mp hs
        linarith [norm_add_le (x - c) (s • w)]
      have hmem2 : ∀ s ∈ closedBall (0 : ℂ) (r / 4), c + s • w ∈ ball c (r / 2) := fun s hs => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hsw : ‖s • w‖ ≤ r / 4 := by rw [norm_smul, hwn, mul_one]; exact mem_closedBall_zero_iff.mp hs
        linarith
      let φ : ℂ → ℂ := fun s => f (x + s • w) - f (c + s • w)
      have hφ_d : ∀ s ∈ closedBall (0 : ℂ) (r / 4), DifferentiableAt ℂ φ s := fun s hs => by
        have h1 := (hf.differentiableAt (hΩ.mem_nhds (hr₁' (ball_subset_ball (by linarith [min_le_left r₁ r₂]) (hmem1 s hs))))).comp s
          ((differentiableAt_const x).add (differentiableAt_id.smul_const w))
        have h2 := (hf.differentiableAt (hΩ.mem_nhds (hr₁' (ball_subset_ball (by linarith [min_le_left r₁ r₂]) (hmem2 s hs))))).comp s
          ((differentiableAt_const c).add (differentiableAt_id.smul_const w))
        exact h1.sub h2
      have hcb := cauchy_deriv_bound (by positivity : 0 < r / 4) (by positivity)
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hφ_d s (ball_subset_closedBall hs)).differentiableWithinAt)
        (M := (4 * M / r) * ‖x - c‖)
        (fun s hs => by
          have := hf_lip _ (hmem1 s (sphere_subset_closedBall hs)) _ (hmem2 s (sphere_subset_closedBall hs))
          simpa [add_sub_add_right_eq_sub] using this)
      have hdeq : deriv φ 0 = (fderiv ℂ f x - fderiv ℂ f c) w := by
        have hm1_b : x ∈ ball c (r / 2) := by simpa using hmem1 0 (mem_closedBall_self (by positivity))
        have hm2_b : c ∈ ball c (r / 2) := by simpa using hmem2 0 (mem_closedBall_self (by positivity))
        have hm1 : x ∈ Ω := hr₁' (ball_subset_ball (by have := min_le_left r₁ r₂; linarith) hm1_b)
        have hm2 : c ∈ Ω := hr₁' (ball_subset_ball (by have := min_le_left r₁ r₂; linarith) hm2_b)
        have hlin1 : HasFDerivAt (fun s' : ℂ => x + s' • w) ((ContinuousLinearMap.id ℂ ℂ).smulRight w) (0 : ℂ) := by
          have hd : HasDerivAt (fun s' : ℂ => x + s' • w) w (0 : ℂ) := by
            have := (hasDerivAt_const (0 : ℂ) x).add ((hasDerivAt_id (0 : ℂ)).smul_const w)
            rwa [zero_add, one_smul] at this
          exact hd.hasFDerivAt
        have hlin2 : HasFDerivAt (fun s' : ℂ => c + s' • w) ((ContinuousLinearMap.id ℂ ℂ).smulRight w) (0 : ℂ) := by
          have hd : HasDerivAt (fun s' : ℂ => c + s' • w) w (0 : ℂ) := by
            have := (hasDerivAt_const (0 : ℂ) c).add ((hasDerivAt_id (0 : ℂ)).smul_const w)
            rwa [zero_add, one_smul] at this
          exact hd.hasFDerivAt
        have hf1 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • w) := by
          simpa only [zero_smul, add_zero] using (hf.differentiableAt (hΩ.mem_nhds hm1)).hasFDerivAt
        have hf2 : HasFDerivAt f (fderiv ℂ f c) (c + (0 : ℂ) • w) := by
          simpa only [zero_smul, add_zero] using (hf.differentiableAt (hΩ.mem_nhds hm2)).hasFDerivAt
        have h1 : HasDerivAt (fun s' : ℂ => f (x + s' • w)) (fderiv ℂ f x w) 0 := by
          simpa [Function.comp_def] using (HasFDerivAt.comp (g := f) (f := fun s' : ℂ => x + s' • w) (0 : ℂ) hf1 hlin1).hasDerivAt
        have h2 : HasDerivAt (fun s' : ℂ => f (c + s' • w)) (fderiv ℂ f c w) 0 := by
          simpa [Function.comp_def] using (HasFDerivAt.comp (g := f) (f := fun s' : ℂ => c + s' • w) (0 : ℂ) hf2 hlin2).hasDerivAt
        exact (h1.sub h2).deriv.trans (by rfl)
      rw [hdeq] at hcb
      have hsm : (fderiv ℂ f x - fderiv ℂ f c) w = ((‖v‖⁻¹ : ℝ) : ℂ) • (fderiv ℂ f x - fderiv ℂ f c) v := by
        dsimp only [w]; rw [map_smul]
      rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)] at hcb
      calc ‖(fderiv ℂ f x - fderiv ℂ f c) v‖
          = (‖v‖⁻¹ * ‖(fderiv ℂ f x - fderiv ℂ f c) v‖) * ‖v‖ := by field_simp [hvn.ne']
        _ ≤ (((4 * M / r) * ‖x - c‖) / (r / 4)) * ‖v‖ := mul_le_mul_of_nonneg_right hcb hvn.le
        _ = (16 * M / r ^ 2) * ‖x - c‖ * ‖v‖ := by ring
    calc ‖fderiv ℂ f x - fderiv ℂ f c‖ ≤ (16 * M / r ^ 2) * ‖x - c‖ := hnorm_le
      _ < L_c * (ε / L_c) := by
          have hLpos : 0 < L_c := by positivity
          nlinarith [norm_nonneg (x - c)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hev : ∀ᶠ x in 𝓝 c, HasFDerivAt f (fderiv ℂ f x) x := by
    filter_upwards [hΩ.mem_nhds hc] with x hx
    exact (hf.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hev hfder_cont

/-! ### 2. Total inverse `invH_rc`, uniform continuity at `t = 0`, and joint continuity -/

/-- Total inverse of `A.h_rc ζ_m θ t` (identity outside `ball 0 (4 * A.s₂)`). -/
def invH_rc {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (ζ_m : ℂ) (θ : ℝ) (t : Param p) (y : ℂ) : ℂ := by
  classical
  exact if h : ζ_m ∈ A.centers ∧ θ ∈ Icc (-A.r_arc) A.r_arc ∧ t ∈ ball (0 : Param p) (4 * A.s₂) then
    Function.surjInv (A.hh_bij_rc ζ_m h.1 θ h.2.1 t h.2.2).2 y
  else y

theorem h_rc_invH_rc {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * A.s₂)) (y : ℂ) :
    A.h_rc ζ_m θ t (invH_rc A ζ_m θ t y) = y := by
  dsimp only [invH_rc]; rw [dite_eq_left ⟨hζ_m, hθ, ht⟩]
  exact Function.surjInv_eq (A.hh_bij_rc ζ_m hζ_m θ hθ t ht).2 y

theorem invH_rc_h_rc {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * A.s₂)) (y : ℂ) :
    invH_rc A ζ_m θ t (A.h_rc ζ_m θ t y) = y :=
  (A.hh_bij_rc ζ_m hζ_m θ hθ t ht).1 (h_rc_invH_rc A hζ_m hθ ht _)

theorem invH_rc_lip {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * A.s₂)) (y₁ y₂ : ℂ) :
    (1 / 9 : ℝ) * ‖y₁ - y₂‖ ≤ ‖invH_rc A ζ_m θ t y₁ - invH_rc A ζ_m θ t y₂‖ ∧
    ‖invH_rc A ζ_m θ t y₁ - invH_rc A ζ_m θ t y₂‖ ≤ 9 * ‖y₁ - y₂‖ := by
  have hb := A.hh_lip_rc ζ_m hζ_m θ hθ t ht (invH_rc A ζ_m θ t y₁) (invH_rc A ζ_m θ t y₂)
  rw [h_rc_invH_rc A hζ_m hθ ht, h_rc_invH_rc A hζ_m hθ ht] at hb
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Uniform continuity of `A.h_rc ζ_m θ t y` at `t = 0` over the entire atlas `A`
and any compact subset of punctured fibers, proved solely from exposed fields of
`CoverFamily` and `CuspAtlas`. -/
theorem h_rc_unif_at_zero {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {M r_p ε : ℝ} (hM : 0 ≤ M) (hr_p : 0 < r_p) (hε : 0 < ε) :
    ∃ r_t : ℝ, 0 < r_t ∧ r_t ≤ 2 * A.s₂ ∧
      ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc,
        let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
        ∀ y : ℂ, ‖y‖ ≤ M → (∀ s ∈ punctureSet V c₀ i₀ ζ 0, r_p ≤ ‖y - s‖) →
        ∀ t ∈ ball (0 : Param p) r_t, ‖A.h_rc ζ_m θ t y - y‖ < ε := by
  -- Step 1: Compactness of `K` and uniform preimage radius `r_comp < 1`.
  let K : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.1 ∈ T ∧ ‖q.2‖ ≤ M ∧
    ∀ j : Fin p, j ≠ i₀ → r_p ≤ ‖q.2 - puncture V c₀ i₀ q.1 0 j‖}
  have hpunc_cont : ∀ j : Fin p, j ≠ i₀ → ContinuousOn (fun ζ : ℂ => puncture V c₀ i₀ ζ 0 j) T := by
    intro j hj ζ hζ
    refine ContinuousAt.continuousWithinAt ?_
    have hdet : det (vRow V ζ 0 i₀) (vRow V ζ 0 j) ≠ 0 := by
      simpa [vRow, rows] using hsep i₀ j hj.symm ζ (mem_sphere_zero_iff_norm.mp hζ)
    have hprod : product (vRow V ζ 0 i₀) (values c₀ ζ) ≠ 0 := by
      simpa [vRow, rows] using (hc ζ).trans_ne one_ne_zero
    have hv_c : ∀ k, Continuous (fun z : ℂ => vRow V z 0 k) := fun k => by
      have : (fun z : ℂ => vRow V z 0 k) = values (V k) := by funext z; simp [vRow, rows]
      rw [this]; exact values_cont (V k)
    have hc_c : ContinuousAt (fun z : ℂ => cCol V c₀ i₀ z 0) ζ :=
      ((product_cont.continuousAt.comp ((hv_c i₀).continuousAt.prodMk (values_cont c₀).continuousAt)).inv₀ hprod).smul
        (values_cont c₀).continuousAt
    have h1 : ContinuousAt (fun z : ℂ => -(product (vRow V z 0 j) (cCol V c₀ i₀ z 0))) ζ :=
      (((hv_c j).continuousAt.fst.mul hc_c.fst).add
        ((hv_c j).continuousAt.snd.mul hc_c.snd)).neg
    have h2 : ContinuousAt (fun z : ℂ => det (vRow V z 0 i₀) (vRow V z 0 j)) ζ :=
      ((hv_c i₀).continuousAt.fst.mul (hv_c j).continuousAt.snd).sub
        ((hv_c i₀).continuousAt.snd.mul (hv_c j).continuousAt.fst)
    exact h1.div h2 hdet
  have hK_comp : IsCompact K := by
    refine (isCompact_sphere (0 : ℂ) 1 |>.prod (isCompact_closedBall (0 : ℂ) M)).of_isClosed_subset ?_
      fun q hq => ⟨hq.1, mem_closedBall_zero_iff.mpr hq.2.1⟩
    refine isSeqClosed_iff_isClosed.mp fun seq q hseq htend => ?_
    have h1 : q.1 ∈ T := (isClosed_sphere.isSeqClosed (fun n => (hseq n).1)
      (continuous_fst.continuousAt.tendsto.comp htend))
    have h2 : ‖q.2‖ ≤ M := mem_closedBall_zero_iff.mp
      (isClosed_closedBall.isSeqClosed (fun n => mem_closedBall_zero_iff.mpr (hseq n).2.1)
        (continuous_snd.continuousAt.tendsto.comp htend))
    refine ⟨h1, h2, fun j hj => ?_⟩
    have hc_p : ContinuousAt (fun z : ℂ => puncture V c₀ i₀ z 0 j) q.1 := by
      have hdet : det (vRow V q.1 0 i₀) (vRow V q.1 0 j) ≠ 0 := by
        simpa [vRow, rows] using hsep i₀ j hj.symm q.1 (mem_sphere_zero_iff_norm.mp h1)
      have hprod : product (vRow V q.1 0 i₀) (values c₀ q.1) ≠ 0 := by
        simpa [vRow, rows] using (hc q.1).trans_ne one_ne_zero
      have hv_c : ∀ k, Continuous (fun z : ℂ => vRow V z 0 k) := fun k => by
        have : (fun z : ℂ => vRow V z 0 k) = values (V k) := by funext z; simp [vRow, rows]
        rw [this]; exact values_cont (V k)
      have hc_c : ContinuousAt (fun z : ℂ => cCol V c₀ i₀ z 0) q.1 :=
        ((product_cont.continuousAt.comp ((hv_c i₀).continuousAt.prodMk (values_cont c₀).continuousAt)).inv₀ hprod).smul
          (values_cont c₀).continuousAt
      exact ((((hv_c j).continuousAt.fst.mul hc_c.fst).add
        ((hv_c j).continuousAt.snd.mul hc_c.snd)).neg).div
        (((hv_c i₀).continuousAt.fst.mul (hv_c j).continuousAt.snd).sub
          ((hv_c i₀).continuousAt.snd.mul (hv_c j).continuousAt.fst)) hdet
    have ht_n : Tendsto (fun n => ‖(seq n).2 - puncture V c₀ i₀ (seq n).1 0 j‖) atTop
        (𝓝 ‖q.2 - puncture V c₀ i₀ q.1 0 j‖) :=
      ((continuous_snd.continuousAt.tendsto.comp htend).sub
        (hc_p.tendsto.comp (continuous_fst.continuousAt.tendsto.comp htend))).norm
    exact ge_of_tendsto ht_n (Eventually.of_forall fun n => (hseq n).2.2 j hj)
  have hr_comp_ex : ∃ r_comp : ℝ, 0 ≤ r_comp ∧ r_comp < 1 ∧
      ∀ q ∈ K, ∃ x ∈ closedBall (0 : ℂ) r_comp, C.π q.1 0 x = q.2 := by
    have hloc : ∀ q ∈ K, ∃ (O : Set (ℂ × ℂ)) (ρ : ℝ), IsOpen O ∧ q ∈ O ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ q' ∈ O, q'.1 ∈ T → ∃ x ∈ closedBall (0 : ℂ) ρ, C.π q'.1 0 x = q'.2 := by
      intro q hq
      have hζ_T : q.1 ∈ T := hq.1
      have hζ_n : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
      have hζ_ne : q.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
      have hl0 : |Real.log ‖q.1‖| < C.s₀ := by rw [hζ_n, Real.log_one, abs_zero]; exact C.hs₀
      have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
      have hGU : C.G q.1 0 = U := C.hG_unit q.1 0 hζ_n hE0 (fun _ => by simp)
      have hq_av : q.2 ∉ punctureSet V c₀ i₀ q.1 0 := by
        rintro ⟨j, _, he⟩
        have h : r_p ≤ ‖q.2 - puncture V c₀ i₀ q.1 0 j.1‖ := hq.2.2 j.1 j.2
        change puncture V c₀ i₀ q.1 0 j.1 = q.2 at he
        rw [he, sub_self, norm_zero] at h; linarith
      obtain ⟨x₀, hx₀U, hx₀_eq⟩ := (diskFiberCover C hp hsep hc hζ_T).toCover.onto hq_av
      have hx₀_lt : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀U
      let ρ := (‖x₀‖ + 1) / 2
      have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
      let Φ : ℂ × ℂ → ℂ × ℂ := fun p' => (p'.1, C.π p'.1 0 p'.2)
      have hdom_mem : (q.1, x₀) ∈ {p' : ℂ × ℂ | p'.1 ≠ 0 ∧ |Real.log ‖p'.1‖| < C.s₀ ∧ p'.2 ∈ C.G p'.1 0} :=
        ⟨hζ_ne, hl0, hGU.symm ▸ hx₀U⟩
      have hΦ_diff : DifferentiableAt ℂ Φ (q.1, x₀) :=
        differentiableAt_fst.prodMk (C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds hdom_mem))
      have hL_der : fderiv ℂ Φ (q.1, x₀) (0, 1) = (0, deriv (C.π q.1 0) x₀) := by
        have h1 : HasFDerivAt (fun w : ℂ => Φ (q.1, w))
            ((fderiv ℂ Φ (q.1, x₀)).comp ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ))) x₀ :=
          hΦ_diff.hasFDerivAt.comp x₀ ((hasFDerivAt_const q.1 x₀).prodMk (hasFDerivAt_id x₀))
        have h2 : HasDerivAt (fun w : ℂ => Φ (q.1, w)) (fderiv ℂ Φ (q.1, x₀) (0, 1)) x₀ := by
          simpa using h1.hasDerivAt
        have h3 : HasDerivAt (fun w : ℂ => (q.1, C.π q.1 0 w)) (0, deriv (C.π q.1 0) x₀) x₀ :=
          (hasDerivAt_const x₀ q.1).prodMk
            (((C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds hdom_mem)).comp x₀
              ((differentiableAt_const q.1).prodMk differentiableAt_id)).hasDerivAt)
        exact h2.unique h3
      let L := fderiv ℂ Φ (q.1, x₀)
      have hb_ne : (L (0, 1)).2 ≠ 0 := by
        rw [hL_der]; exact C.hπ_deriv q.1 0 hζ_ne hl0 hE0 x₀ (hGU.symm ▸ hx₀U)
      let e₀ := upperTriangularCLE (L (1, 0)).2 (L (0, 1)).2 hb_ne
      have hL_fst : ∀ v : ℂ × ℂ, (L v).1 = v.1 := fun v => by
        have h1 : HasFDerivAt (fun p' : ℂ × ℂ => (Φ p').1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp L) (q.1, x₀) :=
          HasFDerivAt.comp (g := ContinuousLinearMap.fst ℂ ℂ ℂ) (f := Φ) (q.1, x₀)
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt hΦ_diff.hasFDerivAt
        have h2 : (ContinuousLinearMap.fst ℂ ℂ ℂ).comp L = ContinuousLinearMap.fst ℂ ℂ ℂ :=
          h1.unique (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
        exact congrArg (fun f : ℂ × ℂ →L[ℂ] ℂ => f v) h2
      have he₀_eq : (e₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ) = L := by
        apply ContinuousLinearMap.ext; intro v
        have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by apply Prod.ext <;> simp
        apply Prod.ext
        · change v.1 = (L v).1; exact (hL_fst v).symm
        · change (L (1, 0)).2 * v.1 + (L (0, 1)).2 * v.2 = (L v).2
          conv_rhs => rw [hv]
          rw [map_add, map_smul, map_smul]
          simp [smul_eq_mul, mul_comm]
      have hstrict : HasStrictFDerivAt Φ (e₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ) (q.1, x₀) := by
        have hst : HasStrictFDerivAt Φ
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ (fun p' : ℂ × ℂ => C.π p'.1 0 p'.2) (q.1, x₀))) (q.1, x₀) :=
          (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).prodMk
            (hasStrictFDerivAt_of_diffOn C.hdom_z_open hdom_mem C.hπ_diff_z)
        have hfeq : ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
            (fderiv ℂ (fun p' : ℂ × ℂ => C.π p'.1 0 p'.2) (q.1, x₀))) = L := hst.hasFDerivAt.fderiv.symm
        rwa [hfeq, ← he₀_eq] at hst
      let Ψ := hstrict.localInverse Φ e₀ (q.1, x₀)
      have hΦq : Φ (q.1, x₀) = q := Prod.ext rfl hx₀_eq
      have hΨ_q : Ψ q = (q.1, x₀) := hΦq ▸ hstrict.localInverse_apply_image
      have hΨ_t : Tendsto Ψ (𝓝 q) (𝓝 (q.1, x₀)) := by
        simpa [hΦq] using hstrict.localInverse_tendsto
      have hev_eq : ∀ᶠ q' in 𝓝 q, Φ (Ψ q') = q' := by
        simpa [hΦq] using hstrict.eventually_right_inverse
      have hev_lt : ∀ᶠ q' in 𝓝 q, ‖(Ψ q').2‖ < ρ := by
        have hlt : ‖x₀‖ < ρ := by dsimp only [ρ]; linarith
        exact ((continuous_snd.norm.tendsto (q.1, x₀)).comp hΨ_t).eventually (gt_mem_nhds hlt)
      obtain ⟨O, hO_sub, hO_open, hqO⟩ := _root_.mem_nhds_iff.mp (hev_eq.and hev_lt)
      refine ⟨O, ρ, hO_open, hqO, by dsimp only [ρ]; positivity, hρ_lt, fun q' hq' _ => ?_⟩
      obtain ⟨h1, h2⟩ := hO_sub hq'
      have hfst : (Ψ q').1 = q'.1 := by
        have := congrArg Prod.fst h1; simpa [Φ] using this
      have hsnd : C.π q'.1 0 (Ψ q').2 = q'.2 := by
        have := congrArg Prod.snd h1; dsimp only [Φ] at this; rwa [hfst] at this
      exact ⟨(Ψ q').2, mem_closedBall_zero_iff.mpr h2.le, hsnd⟩
    choose O ρ hO_open hqO hρ_nn hρ_lt hsec using fun q : K => hloc q.1 q.2
    obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover O hO_open (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqO ⟨q, hq⟩⟩)
    by_cases hFne : F.Nonempty
    · let r_comp : ℝ := (F.image ρ).max' (hFne.image ρ)
      refine ⟨r_comp, ?_, ?_, fun q hq => ?_⟩
      · obtain ⟨i, hi⟩ := hFne
        exact (hρ_nn i).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem ρ hi))
      · rw [show r_comp = (F.image ρ).max' _ from rfl, Finset.max'_lt_iff]
        intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hρ_lt i
      · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (hF_cov hq)
        obtain ⟨x, hx, hx_eq⟩ := hsec i q hqi hq.1
        exact ⟨x, closedBall_subset_closedBall (Finset.le_max' _ _ (Finset.mem_image_of_mem ρ hi)) hx, hx_eq⟩
    · refine ⟨0, le_rfl, one_pos, fun q hq => ?_⟩
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hF_cov hq)
      exact (hFne ⟨i, hi⟩).elim
  obtain ⟨r_comp, hr_comp_nn, hr_comp_lt, hpre⟩ := hr_comp_ex
  -- Step 2: Uniform continuity of `C.π` on `closedBall 0 r_1` (`r_1 = (r_comp + 1) / 2`).
  let r_1 : ℝ := (r_comp + 1) / 2
  have hr_1_gt : r_comp < r_1 := by dsimp only [r_1]; linarith
  have hr_1_lt : r_1 < 1 := by dsimp only [r_1]; linarith
  have hr_1_nn : 0 ≤ r_1 := by linarith
  let δ_1 : ℝ := min (C.s₀ / 2) ((1 - r_1) * C.s₀ / C.K₀)
  have hδ_1 : 0 < δ_1 := lt_min (by linarith [C.hs₀]) (by have := C.hs₀; have := C.hK₀; positivity)
  have hball_sub_G : ∀ ζ₀ ∈ T, ∀ s ∈ ball (0 : Param p) δ_1, closedBall (0 : ℂ) r_1 ⊆ C.F ζ₀ s '' U := by
    intro ζ₀ hζ₀ s hs
    have hs_half : ‖s‖ ≤ C.s₀ / 2 := (mem_ball_zero_iff.mp hs).le.trans (min_le_left _ _)
    have hs_4s : s ∈ ball (0 : Param p) (4 * C.s₀) := mem_ball_zero_iff.mpr (by linarith [C.hs₀])
    have hK_dist : ∀ x ∈ T, r_1 < ‖C.F ζ₀ s x‖ := fun x hx => by
      have hlip := (C.hF ζ₀ hζ₀).lipschitz (sphere_subset_closedBall hx)
        (mem_ball_zero_iff.mpr (by linarith [C.hs₀] : ‖s‖ < 4 * C.s₀ / 2))
        (mem_ball_self (by linarith [C.hs₀] : 0 < 4 * C.s₀ / 2))
        (by rw [dist_comm, dist_zero_right]; linarith [C.hs₀])
      rw [(C.hF ζ₀ hζ₀).base x (sphere_subset_closedBall hx), dist_comm 0 s, dist_zero_right, dist_eq_norm, norm_sub_rev] at hlip
      have hlt : ‖s‖ < (1 - r_1) * C.s₀ / C.K₀ := (mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _)
      have hdiff_lt : ‖C.F ζ₀ s x - x‖ < 1 - r_1 := by
        have hKpos : 0 < C.K₀ := by linarith [C.hK₀]
        have hspos : 0 < C.s₀ := C.hs₀
        calc ‖C.F ζ₀ s x - x‖ ≤ C.K₀ / (4 * C.s₀ / 2) * ‖s‖ := hlip
          _ < C.K₀ / (2 * C.s₀) * ((1 - r_1) * C.s₀ / C.K₀) := by
              rw [show 4 * C.s₀ / 2 = 2 * C.s₀ by ring]
              exact mul_lt_mul_of_pos_left hlt (by positivity)
          _ = (1 - r_1) / 2 := by field_simp [hspos.ne', hKpos.ne']
          _ < 1 - r_1 := by linarith
      have htri : ‖x‖ - ‖C.F ζ₀ s x‖ ≤ ‖x - C.F ζ₀ s x‖ := norm_sub_norm_le x (C.F ζ₀ s x)
      rw [mem_sphere_zero_iff_norm.mp hx, norm_sub_rev] at htri
      linarith
    have hG_open : IsOpen (C.F ζ₀ s '' U) := by
      have h := C.hG_eq ζ₀ hζ₀ s hs_4s
      have hzn : paramZ ζ₀ s ≠ 0 := by
        unfold paramZ; exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ₀]; norm_num))
          (Complex.exp_ne_zero _)
      have hl : |Real.log ‖paramZ ζ₀ s‖| < C.s₀ := by
        unfold paramZ
        rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ₀, one_mul, Complex.norm_exp, Real.log_exp]
        have hs0 : ‖s 0‖ ≤ C.s₀ / 2 := (norm_le_pi_norm s 0).trans hs_half
        have him : |(Complex.I * s 0).re| ≤ ‖s 0‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
        have := C.hs₀; linarith
      have hE : ∀ i, ‖paramE s i‖ < C.s₀ := fun i => by
        have : ‖paramE s i‖ ≤ ‖s‖ := by
          dsimp only [paramE]; rw [Prod.norm_def]
          exact max_le (norm_le_pi_norm s _) (norm_le_pi_norm s _)
        linarith [C.hs₀]
      rw [← h]; exact C.hG_open _ _ hzn hl hE
    have hE_closed : IsClosed (C.F ζ₀ s '' E) :=
      (isCompact_closedBall (0 : ℂ) 1 |>.image_of_continuousOn
        ((bounded_joint_cont (C.hF ζ₀ hζ₀)).comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx => ⟨mem_closedBall_zero_iff.mpr hs_half, hx⟩)).isClosed
    have hsub_union : closedBall (0 : ℂ) r_1 ⊆ (C.F ζ₀ s '' U) ∪ (C.F ζ₀ s '' E)ᶜ := by
      intro w hw
      by_cases hmem : w ∈ C.F ζ₀ s '' E
      · left; obtain ⟨x, hxE, rfl⟩ := hmem
        have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxE
        rcases eq_or_lt_of_le hx_le with hx1 | hxlt
        · have := hK_dist x (mem_sphere_zero_iff_norm.mpr hx1)
          linarith [mem_closedBall_zero_iff.mp hw]
        · exact ⟨x, mem_ball_zero_iff.mpr hxlt, rfl⟩
      · exact Or.inr hmem
    have hdisj : (closedBall (0 : ℂ) r_1 ∩ ((C.F ζ₀ s '' U) ∩ (C.F ζ₀ s '' E)ᶜ)) = ∅ := by
      ext w; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      rintro _ ⟨x, hxU, rfl⟩; exact ⟨x, ball_subset_closedBall hxU, rfl⟩
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r_1 ∩ (C.F ζ₀ s '' U) := by
      refine ⟨mem_closedBall_self hr_1_nn, ?_⟩
      have hzn : paramZ ζ₀ s ≠ 0 := by
        unfold paramZ; exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ₀]; norm_num))
          (Complex.exp_ne_zero _)
      have hl : |Real.log ‖paramZ ζ₀ s‖| < C.s₀ := by
        unfold paramZ
        rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ₀, one_mul, Complex.norm_exp, Real.log_exp]
        have hs0 : ‖s 0‖ ≤ C.s₀ / 2 := (norm_le_pi_norm s 0).trans hs_half
        have him : |(Complex.I * s 0).re| ≤ ‖s 0‖ := by
          calc |(Complex.I * s 0).re| ≤ ‖Complex.I * s 0‖ := Complex.abs_re_le_norm _
            _ = ‖s 0‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        linarith [C.hs₀]
      have hE : ∀ i, ‖paramE s i‖ < C.s₀ := fun i => by
        have : ‖paramE s i‖ ≤ ‖s‖ := by
          dsimp only [paramE]; rw [Prod.norm_def]
          exact max_le (norm_le_pi_norm s _) (norm_le_pi_norm s _)
        linarith [C.hs₀]
      rw [← C.hG_eq ζ₀ hζ₀ s hs_4s]; exact C.hG_zero _ _ hzn hl hE
    exact (convex_closedBall (0 : ℂ) r_1).isPreconnected.subset_left_of_subset_union
      hG_open hE_closed.isOpen_compl
      (disjoint_iff_inter_eq_empty.mpr (by
        ext w; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
        rintro ⟨x, hxU, rfl⟩; exact ⟨x, ball_subset_closedBall hxU, rfl⟩))
      hsub_union ⟨0, h0_mem⟩
  -- Cover `T` by finitely many arcs of half-width `δ_1 / 4`.
  let r_arc_π : ℝ := δ_1 / 4
  have hr_arc_π : 0 < r_arc_π := by positivity
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨S_π, hS_π⟩ := isCompact_univ.elim_finite_subcover
    (fun ζ₀ : T => {z : T | ∃ φ : ℝ, |φ| < r_arc_π ∧ ζ₀.1 * Complex.exp (Complex.I * (φ : ℂ)) = z.1})
    (fun ζ₀ => isOpen_shortArc ζ₀.2 hr_arc_π)
    (fun z _ => mem_iUnion.mpr ⟨z, 0, by simp [hr_arc_π], by simp⟩)
  have hδ_π_each : ∀ ζ₀ ∈ S_π, ∃ δ > 0, δ ≤ δ_1 / 4 ∧
      ∀ φ ∈ Icc (-r_arc_π) r_arc_π, ∀ t ∈ ball (0 : Param p) δ,
      ∀ w₁ ∈ closedBall (0 : ℂ) r_1, ∀ w₂ ∈ closedBall (0 : ℂ) r_1, ‖w₁ - w₂‖ < δ →
        ‖C.π (paramZ (ζ₀.1 * Complex.exp (Complex.I * (φ : ℂ))) t) (paramE t) w₁ -
         C.π (ζ₀.1 * Complex.exp (Complex.I * (φ : ℂ))) 0 w₂‖ < ε := by
    intro ζ₀ _
    let K_loc := Icc (-r_arc_π) r_arc_π ×ˢ closedBall (0 : Param p) (δ_1 / 4) ×ˢ closedBall (0 : ℂ) r_1
    have hK_loc : IsCompact K_loc := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    let G_loc : ℝ × Param p × ℂ → ℂ := fun q =>
      C.π (paramZ ζ₀.1 (angleParam (q.1 : ℂ) + q.2.1)) (paramE (angleParam (q.1 : ℂ) + q.2.1)) q.2.2
    have hG_cont : ContinuousOn G_loc K_loc := by
      refine (C.hπ_diff ζ₀.1 ζ₀.2).continuousOn.comp
        (((angleParam_diff.continuous.comp Complex.continuous_ofReal).comp continuous_fst).add
          (continuous_fst.comp continuous_snd) |>.prodMk (continuous_snd.comp continuous_snd)).continuousOn ?_
      rintro ⟨φ, t, w⟩ ⟨hφ, ht, hw⟩
      have hsum_n : ‖angleParam (p := p) (φ : ℂ) + t‖ < δ_1 := by
        have h1 : ‖angleParam (p := p) (φ : ℂ)‖ ≤ r_arc_π := by
          rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hφ
        have h2 : ‖t‖ ≤ δ_1 / 4 := mem_closedBall_zero_iff.mp ht
        calc ‖angleParam (p := p) (φ : ℂ) + t‖ ≤ ‖angleParam (p := p) (φ : ℂ)‖ + ‖t‖ := norm_add_le _ _
          _ ≤ δ_1 / 4 + δ_1 / 4 := add_le_add h1 h2
          _ < δ_1 := by linarith
      refine ⟨mem_ball_zero_iff.mpr (hsum_n.trans_le ((min_le_left _ _).trans (by linarith [C.hs₀]))), ?_⟩
      exact hball_sub_G ζ₀.1 ζ₀.2 _ (mem_ball_zero_iff.mpr hsum_n) hw
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp (hK_loc.uniformContinuousOn_of_continuous hG_cont) ε hε
    refine ⟨min δ (δ_1 / 4), lt_min hδ (by positivity), min_le_right _ _, fun φ hφ t ht w₁ hw₁ w₂ hw₂ hwd => ?_⟩
    have hparam : paramZ ζ₀.1 (angleParam (φ : ℂ) + t) =
        paramZ (ζ₀.1 * Complex.exp (Complex.I * (φ : ℂ))) t ∧
        paramE (angleParam (φ : ℂ) + t) = paramE t := by
      constructor
      · unfold paramZ; rw [Pi.add_apply, show angleParam (p := p) (φ : ℂ) 0 = (φ : ℂ) by simp [angleParam],
          mul_add, Complex.exp_add, ← mul_assoc]
      · ext i <;> simp [paramE, angleParam]
    have hparam0 : paramZ ζ₀.1 (angleParam (p := p) (φ : ℂ) + 0) = ζ₀.1 * Complex.exp (Complex.I * (φ : ℂ)) ∧
        paramE (angleParam (p := p) (φ : ℂ) + 0) = 0 := by
      rw [add_zero, paramZ_angleParam, paramE_angleParam]; exact ⟨rfl, rfl⟩
    have hmem1 : (φ, t, w₁) ∈ K_loc := ⟨hφ, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp ht).le.trans (min_le_right _ _)), hw₁⟩
    have hmem2 : (φ, 0, w₂) ∈ K_loc := ⟨hφ, mem_closedBall_self (by positivity), hw₂⟩
    have hd : dist (φ, t, w₁) (φ, 0, w₂) < δ := by
      rw [Prod.dist_eq, max_lt_iff]; refine ⟨by simp [hδ], ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_zero_right] using (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _),
        by simpa [dist_eq_norm] using hwd.trans_le (min_le_left _ _)⟩
    have hres := hδ' _ hmem1 _ hmem2 hd
    dsimp only [G_loc] at hres
    rw [hparam.1, hparam.2, hparam0.1, hparam0.2] at hres
    simpa [dist_eq_norm] using hres
  have hS_π_ne : S_π.Nonempty := by
    obtain ⟨ζ₀, hζ₀, _⟩ := mem_iUnion₂.mp (hS_π (mem_univ ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩))
    exact ⟨ζ₀, hζ₀⟩
  let δ_π : ℝ := (S_π.attach.image fun m => (hδ_π_each m.1 m.2).choose).min' (hS_π_ne.attach.image _)
  have hδ_π : 0 < δ_π := by
    change 0 < (S_π.attach.image _).min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact (hδ_π_each m.1 m.2).choose_spec.1
  -- Step 3: Apply `A.hh_comm_rc` and `(A.hF_rc ...).lipschitz`.
  let r_t : ℝ := min (min (2 * A.s₂) δ_π)
    (min ((r_1 - r_comp) * (2 * A.s₂) / A.K₂) (δ_π * (2 * A.s₂) / A.K₂))
  have hr_t : 0 < r_t := by
    have := A.hs₂; have := A.hK₂
    exact lt_min (lt_min (by positivity) hδ_π) (lt_min (by positivity) (by positivity))
  refine ⟨r_t, hr_t, (min_le_left _ _).trans (min_le_left _ _), fun ζ_m hζ_m θ hθ y hy hsep_y t ht => ?_⟩
  let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
  have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (A.hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
    simp [Complex.mul_re])
  have hy_K : (ζ, y) ∈ K := ⟨hζ_T, hy, fun j hj => hsep_y _ ⟨⟨j, hj⟩, mem_univ _, rfl⟩⟩
  obtain ⟨x, hx_c, hx_eq⟩ := hpre (ζ, y) hy_K
  have hx_U : x ∈ U := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx_c).trans_lt hr_comp_lt)
  have ht_2s : ‖t‖ < 2 * A.s₂ := (mem_ball_zero_iff.mp ht).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_4s : t ∈ ball (0 : Param p) (4 * A.s₂) := mem_ball_zero_iff.mpr (by linarith [A.hs₂])
  have hlip := (A.hF_rc ζ_m hζ_m θ hθ).lipschitz (ball_subset_closedBall hx_U)
    (mem_ball_self (by linarith [A.hs₂] : 0 < 4 * A.s₂ / 2))
    (mem_ball_zero_iff.mpr (by linarith [A.hs₂] : ‖t‖ < 4 * A.s₂ / 2))
    (by rw [dist_zero_right]; linarith [A.hs₂])
  rw [(A.hF_rc ζ_m hζ_m θ hθ).base x (ball_subset_closedBall hx_U), dist_zero_right, dist_eq_norm] at hlip
  have hK2_pos : 0 < A.K₂ := by linarith [A.hK₂]
  have hFx_diff_r : ‖A.F_rc ζ_m θ t x - x‖ < r_1 - r_comp := by
    have h1 : ‖t‖ < (r_1 - r_comp) * (2 * A.s₂) / A.K₂ :=
      (mem_ball_zero_iff.mp ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : A.K₂ / (2 * A.s₂) * ‖t‖ < r_1 - r_comp := by
      calc A.K₂ / (2 * A.s₂) * ‖t‖ < A.K₂ / (2 * A.s₂) * ((r_1 - r_comp) * (2 * A.s₂) / A.K₂) :=
            mul_lt_mul_of_pos_left h1 (by have := A.hs₂; positivity)
        _ = r_1 - r_comp := by have := A.hs₂; field_simp
    exact hlip.trans_lt (by simpa only [show 4 * A.s₂ / 2 = 2 * A.s₂ by ring] using h2)
  have hFx_diff_δ : ‖A.F_rc ζ_m θ t x - x‖ < δ_π := by
    have h1 : ‖t‖ < δ_π * (2 * A.s₂) / A.K₂ :=
      (mem_ball_zero_iff.mp ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : A.K₂ / (2 * A.s₂) * ‖t‖ < δ_π := by
      calc A.K₂ / (2 * A.s₂) * ‖t‖ < A.K₂ / (2 * A.s₂) * (δ_π * (2 * A.s₂) / A.K₂) :=
            mul_lt_mul_of_pos_left h1 (by have := A.hs₂; positivity)
        _ = δ_π := by have := A.hs₂; field_simp
    exact hlip.trans_lt (by simpa only [show 4 * A.s₂ / 2 = 2 * A.s₂ by ring] using h2)
  have hFx_r1 : A.F_rc ζ_m θ t x ∈ closedBall (0 : ℂ) r_1 := mem_closedBall_zero_iff.mpr (by
    have htri := norm_add_le (A.F_rc ζ_m θ t x - x) x; rw [sub_add_cancel] at htri
    linarith [mem_closedBall_zero_iff.mp hx_c])
  have hx_r1 : x ∈ closedBall (0 : ℂ) r_1 := closedBall_subset_closedBall hr_1_gt.le hx_c
  have hx_eq' : C.π ζ 0 x = y := hx_eq
  rw [← hx_eq', ← A.hh_comm_rc ζ_m hζ_m θ hθ t ht_4s x hx_U, hx_eq']
  obtain ⟨ζ₀, hζ₀, φ, hφ, hφ_eq⟩ := mem_iUnion₂.mp (hS_π (mem_univ ⟨ζ, hζ_T⟩))
  have hδ_le : δ_π ≤ (hδ_π_each ζ₀ hζ₀).choose :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨ζ₀, hζ₀⟩))
  have hres := (hδ_π_each ζ₀ hζ₀).choose_spec.2.2 φ (abs_le.mp hφ.le) t
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _) |>.trans hδ_le) ht)
    (A.F_rc ζ_m θ t x) hFx_r1 x hx_r1 (hFx_diff_δ.trans_le hδ_le)
  rw [hφ_eq] at hres
  change ‖C.π (paramZ ζ t) (paramE t) (A.F_rc ζ_m θ t x) - C.π ζ 0 x‖ < ε at hres
  rwa [hx_eq'] at hres

/-- Joint continuity of `A.h_rc ζ_m θ` at any `(t₁, y₁) ∈ ball 0 (2 * A.s₂) ×ˢ Sᶜ`. -/
theorem h_rc_cont_at {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t₁ : Param p} (ht₁ : t₁ ∈ ball (0 : Param p) (min (A.s₂ / 2) C.s₀))
    {y₁ : ℂ} (hy₁ : y₁ ∉ punctureSet V c₀ i₀ (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) 0) :
    ContinuousAt (fun q : Param p × ℂ => A.h_rc ζ_m θ q.1 q.2) (t₁, y₁) := by
  let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
  have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (A.hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
    simp [Complex.mul_re])
  have hcov := (diskFiberCover C hp hsep hc hζ_T).toCover
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hcov.fin.isClosed.isOpen_compl y₁ hy₁
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hcov.onto hy₁
  obtain ⟨k, hk_d, hk_U, _, hpk⟩ := hcov.inverse hx₁ (hx₁_eq.symm ▸ mem_ball_self hr) hsub
  have ht₁_s2 : t₁ ∈ ball (0 : Param p) (A.s₂ / 2) := ball_subset_ball (min_le_left _ _) ht₁
  have ht₁_C : t₁ ∈ ball (0 : Param p) C.s₀ := ball_subset_ball (min_le_right _ _) ht₁
  have hev : (fun q : Param p × ℂ => A.h_rc ζ_m θ q.1 q.2) =ᶠ[𝓝 (t₁, y₁)]
      fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) (A.F_rc ζ_m θ q.1 (k q.2)) := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₁_s2, mem_ball_self hr⟩] with q ⟨hqt, hqy⟩
    have hqt4 : q.1 ∈ ball (0 : Param p) (4 * A.s₂) :=
      ball_subset_ball (by linarith [A.hs₂]) hqt
    have h1 := A.hh_comm_rc ζ_m hζ_m θ hθ q.1 hqt4 (k q.2) (hk_U hqy)
    rw [hpk q.2 hqy] at h1; exact h1.symm
  refine ContinuousAt.congr ?_ hev.symm
  have hF_c : ContinuousAt (fun q : Param p × ℂ => A.F_rc ζ_m θ q.1 (k q.2)) (t₁, y₁) := by
    have h1 : ContinuousAt (fun q : Param p × ℂ => A.F_rc ζ_m θ q.1 q.2) (t₁, k y₁) :=
      (bounded_joint_cont (A.hF_rc ζ_m hζ_m θ hθ)).continuousAt
        (Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₁_s2, hk_U (mem_ball_self hr)⟩)
          (prod_mono ball_subset_closedBall ball_subset_closedBall))
    have harg : ContinuousAt (fun q : Param p × ℂ => (q.1, k q.2)) (t₁, y₁) :=
      continuousAt_fst.prodMk ((hk_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp continuousAt_snd)
    exact ContinuousAt.comp (g := fun q : Param p × ℂ => A.F_rc ζ_m θ q.1 q.2) (f := fun q : Param p × ℂ => (q.1, k q.2)) h1 harg
  have hmem_dom : (t₁, A.F_rc ζ_m θ t₁ (k y₁)) ∈ motionDomain C.s₀ (C.F ζ) := by
    refine ⟨ht₁_C, ?_⟩
    rw [← C.hG_eq ζ hζ_T t₁ (ball_subset_ball (by linarith [C.hs₀]) ht₁_C),
      A.hG_rc ζ_m hζ_m θ hθ t₁ (ball_subset_ball (by linarith [A.hs₂]) ht₁_s2)]
    exact ⟨k y₁, hk_U (mem_ball_self hr), rfl⟩
  have hopen_dom : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
    simpa only [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ_T).isOpen_motionDomain
  have hπ_c : ContinuousAt (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (t₁, A.F_rc ζ_m θ t₁ (k y₁)) :=
    (C.hπ_diff ζ hζ_T).continuousOn.continuousAt (hopen_dom.mem_nhds hmem_dom)
  exact ContinuousAt.comp (g := fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2)
    (f := fun q : Param p × ℂ => (q.1, A.F_rc ζ_m θ q.1 (k q.2))) hπ_c (continuousAt_fst.prodMk hF_c)

/-- Joint continuity of `(t, y) ↦ invH_rc A ζ_m θ t y` whenever `invH_rc` avoids punctures. -/
theorem invH_rc_cont_at {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t₁ : Param p} (ht₁ : t₁ ∈ ball (0 : Param p) (min (A.s₂ / 2) C.s₀)) {y₁ : ℂ}
    (hy₁ : invH_rc A ζ_m θ t₁ y₁ ∉ punctureSet V c₀ i₀ (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) 0) :
    ContinuousAt (fun q : Param p × ℂ => invH_rc A ζ_m θ q.1 q.2) (t₁, y₁) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let x₁ := invH_rc A ζ_m θ t₁ y₁
  have ht₁_4s : t₁ ∈ ball (0 : Param p) (4 * A.s₂) :=
    ball_subset_ball ((min_le_left _ _).trans (by linarith [A.hs₂])) ht₁
  have hx₁ : A.h_rc ζ_m θ t₁ x₁ = y₁ := h_rc_invH_rc A hζ_m hθ ht₁_4s y₁
  have hc : ContinuousAt (fun t : Param p => A.h_rc ζ_m θ t x₁) t₁ :=
    ContinuousAt.comp (g := fun q : Param p × ℂ => A.h_rc ζ_m θ q.1 q.2) (f := fun t : Param p => (t, x₁))
      (h_rc_cont_at A hζ_m hθ ht₁ hy₁) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hc (ε / 18) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.mp isOpen_ball t₁ ht₁_4s
  refine ⟨min δ₁ (min δ₂ (ε / 18)), lt_min hδ₁ (lt_min hδ₂ (by positivity)), fun q hq => ?_⟩
  have hdt : dist q.1 t₁ < min δ₁ (min δ₂ (ε / 18)) :=
    (le_max_left (dist q.1 t₁) (dist q.2 y₁)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hdy : dist q.2 y₁ < min δ₁ (min δ₂ (ε / 18)) :=
    (le_max_right (dist q.1 t₁) (dist q.2 y₁)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hqt : q.1 ∈ ball (0 : Param p) (4 * A.s₂) :=
    hδ₂' (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlow := (A.hh_lip_rc ζ_m hζ_m θ hθ q.1 hqt (invH_rc A ζ_m θ q.1 q.2) x₁).1
  rw [h_rc_invH_rc A hζ_m hθ hqt q.2] at hlow
  have hHt : ‖A.h_rc ζ_m θ q.1 x₁ - y₁‖ < ε / 18 := by
    rw [← hx₁, ← dist_eq_norm]; exact hδ₁' (hdt.trans_le (min_le_left _ _))
  have hdy' : ‖q.2 - y₁‖ < ε / 18 := by
    rw [← dist_eq_norm]; exact hdy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htri : ‖q.2 - A.h_rc ζ_m θ q.1 x₁‖ ≤ ‖q.2 - y₁‖ + ‖A.h_rc ζ_m θ q.1 x₁ - y₁‖ := by
    have := norm_sub_le (q.2 - y₁) (A.h_rc ζ_m θ q.1 x₁ - y₁)
    simpa [sub_sub_sub_cancel_right] using this
  rw [dist_eq_norm]
  linarith

/-! ### 3. Lemma 7.1: local inverse branches and Cauchy derivative bounds (eq. 7.1) -/

/-- **Lemma 7.1 (eqs. 7.1 & 7.1a)**: at a good angle where `sup Y ≤ B_63`, for every `x'`
with `‖x' - x‖ ≤ κ * d`, the continued inverse branch `L(t, y) = F_rc(t, k(h_rc(t)⁻¹(y)))`
exists on a fixed-size neighborhood `ball 0 r_t ×ˢ ball y₀ r_y`, is jointly holomorphic,
satisfies `L(t, h_rc(t, y₀)) = F_rc(t, x')`, and satisfies the derivative bounds (7.1). -/
theorem local_inverse_branch {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    {B_63 C_t : ℝ} (hB_63 : 1 < B_63) (hC_t : 0 < C_t) :
    ∃ (κ r_t r_y d_71 C_71 M_71 : ℝ),
      0 < κ ∧ κ ≤ A.c_66 / 4 ∧ 0 < r_t ∧ r_t ≤ min (A.s₂ / 2) C.s₀ ∧
      0 < r_y ∧ 0 < d_71 ∧ d_71 ≤ A.d₀ ∧ 0 < C_71 ∧ 0 < M_71 ∧
      ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc,
      ∀ d : ℝ, 0 < d → d ≤ d_71 →
        let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
        ∀ x x' : ℂ, x ∈ U →
          A.c_66 * d ≤ 1 - ‖x‖ → 1 - ‖x‖ ≤ A.C_66 * d → ‖x - w_ext ζ‖ ≤ A.C_66 * d →
          sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x} ≤ B_63 →
          ‖x' - x‖ ≤ κ * d →
          x' ∈ U ∧
          let y₀ := C.π ζ 0 x'
          ‖y₀‖ ≤ M_71 ∧ (∀ s ∈ punctureSet V c₀ i₀ ζ 0, 36 * r_y ≤ ‖y₀ - s‖) ∧
          ∃ L : Param p × ℂ → ℂ,
            ContinuousOn L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) ∧
            DifferentiableOn ℂ L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) ∧
            L (0, y₀) = x' ∧
            (∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ r_y,
              L (t, y) ∈ C.G (paramZ ζ t) (paramE t) ∧
              C.π (paramZ ζ t) (paramE t) (L (t, y)) = y) ∧
            (∀ t ∈ ball (0 : Param p) r_t,
              A.h_rc ζ_m θ t y₀ ∈ ball y₀ r_y ∧
              L (t, A.h_rc ζ_m θ t y₀) = A.F_rc ζ_m θ t x') ∧
            (∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ (r_y / 2), ‖t‖ ≤ C_t * d →
              ‖deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y)) 0 -
                angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ ≤ C_71 * Real.sqrt d ∧
              (∀ k : Fin (1 + 2 * p), k.val ≠ 0 →
                ‖deriv (fun s : ℂ => L (t + (Pi.single k s : Param p), y)) 0‖ ≤ C_71) ∧
              ‖deriv (fun y' : ℂ => L (t, y')) y‖ ≤ C_71 * d) := by
  let κ : ℝ := min (A.c_66 / 4) (1 / 4)
  have hκ : 0 < κ := lt_min (by linarith [A.hc_66]) (by norm_num)
  have hκ_le : κ ≤ A.c_66 / 4 := min_le_left _ _
  let B' : ℝ := 5 * B_63
  let M_71 : ℝ := Real.exp (A.C_63 * (1 + B')) + 1
  have hM_71 : 0 < M_71 := by positivity
  let r_p : ℝ := M_71⁻¹
  have hr_p : 0 < r_p := inv_pos.mpr hM_71
  let r_y : ℝ := r_p / 36
  have hr_y : 0 < r_y := by positivity
  obtain ⟨r_t0, hr_t0, hr_t0_2s, hunif⟩ := h_rc_unif_at_zero A hM_71.le hr_p hr_y
  let r_t : ℝ := min r_t0 (min (A.s₂ / 2) C.s₀)
  have hr_t : 0 < r_t := lt_min hr_t0 (lt_min (by linarith [A.hs₂]) C.hs₀)
  have hr_t_le : r_t ≤ min (A.s₂ / 2) C.s₀ := min_le_right _ _
  have hr_t_s2 : r_t ≤ A.s₂ / 2 := hr_t_le.trans (min_le_left _ _)
  let C_x : ℝ := 3 * A.C_66 + 3 * κ
  have hC_x : 0 < C_x := by dsimp only [C_x]; linarith [A.hc_66, A.hC_66, hκ]
  let d_71 : ℝ := min A.d₀ (min (r_t / (4 * C_t)) (min (1 / C_x) 1))
  have hd_71 : 0 < d_71 := lt_min A.hd₀ (lt_min (by positivity) (lt_min (by positivity) one_pos))
  have hd_71_le : d_71 ≤ A.d₀ := min_le_left _ _
  have hK2 : 0 < A.K₂ := by linarith [A.hK₂]
  have hs2 : 0 < A.s₂ := A.hs₂
  let C_h0 : ℝ := Real.sqrt (2 * A.K₂) * Real.sqrt C_x
  let C_d1 : ℝ := 4 * C_h0 / r_t
  let C_lin_d : ℝ := C_x * Real.exp (C_t * A.K₂ / (C_x * A.s₂))
  let C_lip : ℝ := A.K₂ / (2 * A.s₂)
  let C_d2 : ℝ := 4 * C_lip * C_t / r_t
  let C_71 : ℝ := C_d1 + C_d2 + C_lip + 2 * C_lin_d / r_y + 1
  have hC_71 : 0 < C_71 := by
    have h1 : 0 ≤ C_d1 := by dsimp only [C_d1, C_h0]; positivity
    have h2 : 0 ≤ C_d2 := by dsimp only [C_d2, C_lip]; positivity
    have h3 : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
    have h4 : 0 ≤ 2 * C_lin_d / r_y := by
      dsimp only [C_lin_d]
      exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC_x.le (Real.exp_pos _).le)) hr_y.le
    dsimp only [C_71]; linarith
  refine ⟨κ, r_t, r_y, d_71, C_71, M_71, hκ, hκ_le, hr_t, hr_t_le, hr_y, hd_71, hd_71_le, hC_71, hM_71, ?_⟩
  intro ζ_m hζ_m θ hθ d hd hd_le ζ x x' hxU h1mx_lo h1mx_hi hxW hsup_le hxx'
  have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (A.hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
    simp [Complex.mul_re])
  have hx'_U : x' ∈ U := mem_ball_zero_iff.mpr (by
    have htri := norm_add_le (x' - x) x; rw [sub_add_cancel] at htri
    have hκc : κ * d < A.c_66 * d := mul_lt_mul_of_pos_right (hκ_le.trans_lt (by linarith [A.hc_66])) hd
    linarith)
  have h1mx'_hi : 1 - ‖x'‖ ≤ (A.C_66 + κ) * d := by
    have htri : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := norm_sub_norm_le x x'; rw [norm_sub_rev] at htri; linarith
  have h1mx'_lo : (3 / 4) * A.c_66 * d ≤ 1 - ‖x'‖ := by
    have htri := norm_add_le (x' - x) x; rw [sub_add_cancel] at htri
    linarith [mul_le_mul_of_nonneg_right hκ_le hd.le]
  -- Bound `horoHeight ξ h x' ≤ 5 * B_63` and deduce `‖y₀‖ ≤ M_71`, `dist(y₀, S) ≥ r_p`.
  have hsup' : sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x'} ≤ B' := by
    refine csSup_le ?_ ?_
    · obtain ⟨ξ, h, hc_⟩ := (A.hhoroball ζ hζ_T).1; exact ⟨_, ξ, h, hc_, rfl⟩
    · rintro _ ⟨ξ, h, hc_, rfl⟩
      have hξ_n : ‖ξ‖ = 1 := hc_.1
      have hh_pos : 0 < h := hc_.2.1
      have hY_x : horoHeight ξ h x ≤ B_63 :=
        (le_csSup ((A.hhoroball ζ hζ_T).2.2.2.1 x hxU) ⟨ξ, h, hc_, rfl⟩).trans hsup_le
      have hξx_ge : A.c_66 * d ≤ ‖ξ - x‖ := by
        have htri : ‖ξ‖ - ‖x‖ ≤ ‖ξ - x‖ := norm_sub_norm_le ξ x; rw [hξ_n] at htri; linarith
      have hξx'_ge : (3 / 4) * ‖ξ - x‖ ≤ ‖ξ - x'‖ := by
        have htri := norm_sub_norm_le (ξ - x) (x' - x)
        rw [show (ξ - x) - (x' - x) = ξ - x' by ring] at htri
        have hxx'_le : ‖x' - x‖ ≤ (1 / 4) * ‖ξ - x‖ :=
          hxx'.trans ((mul_le_mul_of_nonneg_right hκ_le hd.le).trans (by linarith))
        linarith
      have h1mx2_le : 1 - ‖x'‖ ^ 2 ≤ (5 / 2) * (1 - ‖x‖ ^ 2) := by
        have h1 : 1 - ‖x'‖ ≤ (5 / 4) * (1 - ‖x‖) := by
          have htri : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := norm_sub_norm_le x x'; rw [norm_sub_rev] at htri
          linarith [mul_le_mul_of_nonneg_right hκ_le hd.le]
        have h2 : 1 + ‖x'‖ ≤ 2 * (1 + ‖x‖) := by
          have hx'_lt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'_U
          linarith [norm_nonneg x]
        calc 1 - ‖x'‖ ^ 2 = (1 - ‖x'‖) * (1 + ‖x'‖) := by ring
          _ ≤ ((5 / 4) * (1 - ‖x‖)) * (2 * (1 + ‖x‖)) :=
              mul_le_mul h1 h2 (by linarith [norm_nonneg x']) (by linarith [mem_ball_zero_iff.mp hxU])
          _ = (5 / 2) * (1 - ‖x‖ ^ 2) := by ring
      have hξx_pos : 0 < ‖ξ - x‖ := by linarith [mul_pos A.hc_66 hd]
      have hden_ge : (9 / 16) * ‖ξ - x‖ ^ 2 ≤ ‖ξ - x'‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) hξx'_ge 2]
      have hY_ratio : horoHeight ξ h x' ≤ (40 / 9 : ℝ) * horoHeight ξ h x := by
        unfold horoHeight
        calc h * (1 - ‖x'‖ ^ 2) / ‖ξ - x'‖ ^ 2
            ≤ h * ((5 / 2) * (1 - ‖x‖ ^ 2)) / ((9 / 16) * ‖ξ - x‖ ^ 2) :=
              div_le_div₀ (by have := mem_ball_zero_iff.mp hxU; exact mul_nonneg hh_pos.le (mul_nonneg (by norm_num) (by nlinarith [norm_nonneg x])))
                (mul_le_mul_of_nonneg_left h1mx2_le hh_pos.le) (by positivity) hden_ge
          _ = (40 / 9 : ℝ) * (h * (1 - ‖x‖ ^ 2) / ‖ξ - x‖ ^ 2) := by ring
      have hY_x_nn : 0 ≤ horoHeight ξ h x := by
        unfold horoHeight; exact div_nonneg (mul_nonneg hh_pos.le (by nlinarith [mem_ball_zero_iff.mp hxU, norm_nonneg x])) (sq_nonneg _)
      dsimp only [B']; linarith
  have h63 := (A.hhoroball ζ hζ_T).2.2.2.2 x' hx'_U
  let y₀ := C.π ζ 0 x'
  have hsum_le : 2 + ‖y₀‖ + ∑ s ∈ (diskFiberCover C hp hsep hc hζ_T).fin.toFinset, ‖y₀ - s‖⁻¹ ≤
      Real.exp (A.C_63 * (1 + B')) := by
    have hlog : Real.log (2 + ‖y₀‖ + ∑ s ∈ (diskFiberCover C hp hsep hc hζ_T).fin.toFinset, ‖y₀ - s‖⁻¹) ≤
        A.C_63 * (1 + B') := h63.trans (mul_le_mul_of_nonneg_left (by linarith) A.hC_63.le)
    have hpos : 0 < 2 + ‖y₀‖ + ∑ s ∈ (diskFiberCover C hp hsep hc hζ_T).fin.toFinset, ‖y₀ - s‖⁻¹ := by
      have : 0 ≤ ∑ s ∈ (diskFiberCover C hp hsep hc hζ_T).fin.toFinset, ‖y₀ - s‖⁻¹ :=
        Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
      linarith [norm_nonneg y₀]
    exact (Real.log_le_iff_le_exp hpos).mp hlog
  have hsnn : 0 ≤ ∑ s ∈ (diskFiberCover C hp hsep hc hζ_T).fin.toFinset, ‖y₀ - s‖⁻¹ :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  have hy₀_bd : ‖y₀‖ ≤ M_71 := by dsimp only [M_71]; linarith
  have hy₀_sep : ∀ s ∈ punctureSet V c₀ i₀ ζ 0, r_p ≤ ‖y₀ - s‖ := fun s hs => by
    have hsm := (diskFiberCover C hp hsep hc hζ_T).fin.mem_toFinset.mpr hs
    have hle := Finset.single_le_sum (fun s' _ => inv_nonneg.mpr (norm_nonneg (y₀ - s'))) hsm
    have hne : ‖y₀ - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun he : y₀ = s =>
      (diskFiberCover C hp hsep hc hζ_T).avoids x' hx'_U (by change y₀ ∈ _; rwa [he]))
    dsimp only [r_p]
    exact (inv_le_comm₀ hM_71 (lt_of_le_of_ne (norm_nonneg _) hne.symm)).mpr (by dsimp only [M_71]; linarith [norm_nonneg y₀])
  refine ⟨hx'_U, hy₀_bd, by simpa only [show 36 * r_y = r_p by dsimp only [r_y]; ring] using hy₀_sep, ?_⟩
  -- Construct `k` and `L(t, y) = A.F_rc ζ_m θ t (k (invH_rc A ζ_m θ t y))`.
  have hcov := (diskFiberCover C hp hsep hc hζ_T).toCover
  have hball_sub : ball y₀ r_p ⊆ (punctureSet V c₀ i₀ ζ 0)ᶜ := fun y hy hs => by
    have h := hy₀_sep y hs
    have hlt : ‖y - y₀‖ < r_p := by simpa [mem_ball, dist_eq_norm] using hy
    rw [norm_sub_rev] at hlt; linarith
  obtain ⟨k, hk_d, hk_U, hk_y₀, hpk⟩ := hcov.inverse hx'_U (mem_ball_self hr_p) hball_sub
  let L : Param p × ℂ → ℂ := fun q => A.F_rc ζ_m θ q.1 (k (invH_rc A ζ_m θ q.1 q.2))
  have hinv_mem : ∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ r_y,
      invH_rc A ζ_m θ t y ∈ ball y₀ (r_p / 2) := fun t ht y hy => by
    have ht_4s : t ∈ ball (0 : Param p) (4 * A.s₂) :=
      ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht
    have h1 := (invH_rc_lip A hζ_m hθ ht_4s y (A.h_rc ζ_m θ t y₀)).2
    rw [invH_rc_h_rc A hζ_m hθ ht_4s y₀] at h1
    have h2 : ‖A.h_rc ζ_m θ t y₀ - y₀‖ < r_y :=
      hunif ζ_m hζ_m θ hθ y₀ hy₀_bd hy₀_sep t (ball_subset_ball (min_le_left _ _) ht)
    have h3 : ‖y - y₀‖ < r_y := by simpa [mem_ball, dist_eq_norm] using hy
    have htri := norm_sub_le (y - y₀) (A.h_rc ζ_m θ t y₀ - y₀)
    simp only [sub_sub_sub_cancel_right] at htri
    rw [mem_ball, dist_eq_norm]; dsimp only [r_y] at h2 h3 ⊢; linarith
  have hL_G : ∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ r_y,
      L (t, y) ∈ C.G (paramZ ζ t) (paramE t) ∧ C.π (paramZ ζ t) (paramE t) (L (t, y)) = y := by
    intro t ht y hy
    have ht_4s : t ∈ ball (0 : Param p) (4 * A.s₂) :=
      ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht
    have hiu : invH_rc A ζ_m θ t y ∈ ball y₀ r_p := ball_subset_ball (by linarith) (hinv_mem t ht y hy)
    have hku : k (invH_rc A ζ_m θ t y) ∈ U := hk_U hiu
    constructor
    · rw [A.hG_rc ζ_m hζ_m θ hθ t ht_4s]; exact ⟨_, hku, rfl⟩
    · dsimp only [L]; rw [A.hh_comm_rc ζ_m hζ_m θ hθ t ht_4s _ hku, hpk _ hiu]
      change A.h_rc ζ_m θ t (invH_rc A ζ_m θ t y) = y
      exact h_rc_invH_rc A hζ_m hθ ht_4s y
  have hL_cont : ContinuousOn L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) := by
    rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hiu : invH_rc A ζ_m θ t₁ y₁ ∈ ball y₀ (r_p / 2) := hinv_mem t₁ ht₁ y₁ hy₁
    have hi_c : ContinuousAt (fun q : Param p × ℂ => invH_rc A ζ_m θ q.1 q.2) (t₁, y₁) :=
      invH_rc_cont_at A hζ_m hθ (ball_subset_ball hr_t_le ht₁)
        (hball_sub (ball_subset_ball (by linarith) hiu))
    have hki_c : ContinuousAt (fun q : Param p × ℂ => k (invH_rc A ζ_m θ q.1 q.2)) (t₁, y₁) :=
      ContinuousAt.comp (g := k) (f := fun q : Param p × ℂ => invH_rc A ζ_m θ q.1 q.2)
        (hk_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hiu))) hi_c
    have hF_c : ContinuousAt (fun q : Param p × ℂ => A.F_rc ζ_m θ q.1 q.2) (t₁, k (invH_rc A ζ_m θ t₁ y₁)) :=
      (bounded_joint_cont (A.hF_rc ζ_m hζ_m θ hθ)).continuousAt
        (Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨ball_subset_ball hr_t_s2 ht₁, hk_U (ball_subset_ball (by linarith) hiu)⟩)
          (prod_mono ball_subset_closedBall ball_subset_closedBall))
    exact ContinuousAt.comp (g := fun q : Param p × ℂ => A.F_rc ζ_m θ q.1 q.2)
      (f := fun q : Param p × ℂ => (q.1, k (invH_rc A ζ_m θ q.1 q.2))) hF_c (continuousAt_fst.prodMk hki_c)
  -- Holomorphy of `L` via holomorphic IFT on `Φ(t, w) = (t, C.π (paramZ ζ t) (paramE t) w)`.
  have hL_diff : DifferentiableOn ℂ L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) := by
    rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    let w₁ := L (t₁, y₁)
    have ht₁_C : t₁ ∈ ball (0 : Param p) C.s₀ := ball_subset_ball (hr_t_le.trans (min_le_right _ _)) ht₁
    have hG₁ : w₁ ∈ C.G (paramZ ζ t₁) (paramE t₁) := (hL_G t₁ ht₁ y₁ hy₁).1
    have hπ₁ : C.π (paramZ ζ t₁) (paramE t₁) w₁ = y₁ := (hL_G t₁ ht₁ y₁ hy₁).2
    have hdom_mem : (t₁, w₁) ∈ motionDomain C.s₀ (C.F ζ) := by
      refine ⟨ht₁_C, ?_⟩
      rwa [← C.hG_eq ζ hζ_T t₁ (ball_subset_ball (by linarith [C.hs₀]) ht₁_C)]
    let Φ : Param p × ℂ → Param p × ℂ := fun q => (q.1, C.π (paramZ ζ q.1) (paramE q.1) q.2)
    have hΦ_open : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
      simpa only [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ_T).isOpen_motionDomain
    have hΦ_diff : DifferentiableOn ℂ Φ (motionDomain C.s₀ (C.F ζ)) :=
      differentiableOn_fst.prodMk (C.hπ_diff ζ hζ_T)
    let Df := fderiv ℂ Φ (t₁, w₁)
    have hDf_fst : ∀ v : Param p × ℂ, (Df v).1 = v.1 := fun v => by
      have h1 : HasFDerivAt (fun q : Param p × ℂ => (Φ q).1) ((ContinuousLinearMap.fst ℂ (Param p) ℂ).comp Df) (t₁, w₁) :=
        HasFDerivAt.comp (g := ContinuousLinearMap.fst ℂ (Param p) ℂ) (f := Φ) (t₁, w₁)
          (ContinuousLinearMap.fst ℂ (Param p) ℂ).hasFDerivAt
          (hΦ_diff.differentiableAt (hΦ_open.mem_nhds hdom_mem)).hasFDerivAt
      have h2 := h1.unique (ContinuousLinearMap.fst ℂ (Param p) ℂ).hasFDerivAt
      exact congrArg (fun f : Param p × ℂ →L[ℂ] Param p => f v) h2
    have hDf_01 : Df (0, 1) = (0, deriv (C.π (paramZ ζ t₁) (paramE t₁)) w₁) := by
      have h1 : HasFDerivAt (fun w : ℂ => Φ (t₁, w))
          (Df.comp ((0 : ℂ →L[ℂ] Param p).prod (ContinuousLinearMap.id ℂ ℂ))) w₁ :=
        HasFDerivAt.comp (g := Φ) (f := fun w : ℂ => (t₁, w)) w₁
          (hΦ_diff.differentiableAt (hΦ_open.mem_nhds hdom_mem)).hasFDerivAt
          ((hasFDerivAt_const t₁ w₁).prodMk (hasFDerivAt_id w₁))
      have h2 : HasDerivAt (fun w : ℂ => Φ (t₁, w)) (Df (0, 1)) w₁ := by
        simpa [Function.comp_def] using h1.hasDerivAt
      have h3 : HasDerivAt (fun w : ℂ => (t₁, C.π (paramZ ζ t₁) (paramE t₁) w))
          (0, deriv (C.π (paramZ ζ t₁) (paramE t₁)) w₁) w₁ :=
        (hasDerivAt_const w₁ t₁).prodMk
          (((C.hπ_diff ζ hζ_T).differentiableAt (hΦ_open.mem_nhds hdom_mem) |>.comp w₁
            ((differentiableAt_const t₁).prodMk differentiableAt_id)).hasDerivAt)
      exact h2.unique h3
    have hb_ne : (Df (0, 1)).2 ≠ 0 := by
      rw [hDf_01]
      have hzn : paramZ ζ t₁ ≠ 0 := by
        unfold paramZ; exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ_T]; norm_num))
          (Complex.exp_ne_zero _)
      have hl : |Real.log ‖paramZ ζ t₁‖| < C.s₀ := by
        unfold paramZ; rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, one_mul, Complex.norm_exp, Real.log_exp]
        have hs0 : ‖t₁ 0‖ < C.s₀ := (norm_le_pi_norm t₁ 0).trans_lt (mem_ball_zero_iff.mp ht₁_C)
        have him : |(Complex.I * t₁ 0).re| ≤ ‖t₁ 0‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
        linarith
      have hE : ∀ i, ‖paramE t₁ i‖ < C.s₀ := fun i => by
        have : ‖paramE t₁ i‖ ≤ ‖t₁‖ := by
          dsimp only [paramE]; rw [Prod.norm_def]
          exact max_le (norm_le_pi_norm t₁ _) (norm_le_pi_norm t₁ _)
        exact this.trans_lt (mem_ball_zero_iff.mp ht₁_C)
      exact C.hπ_deriv _ _ hzn hl hE w₁ hG₁
    let b := (Df (0, 1)).2
    let e_inv : (Param p × ℂ) ≃L[ℂ] (Param p × ℂ) := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => (v.1, (Df (v.1, 0)).2 + b * v.2)
        invFun := fun v => (v.1, (v.2 - (Df (v.1, 0)).2) / b)
        map_add' := fun u v => Prod.ext rfl (by
          change (Df (u.1 + v.1, 0)).2 + b * (u.2 + v.2) = _
          rw [show (u.1 + v.1, (0 : ℂ)) = (u.1, 0) + (v.1, 0) by simp, map_add]; dsimp; ring)
        map_smul' := fun c v => Prod.ext rfl (by
          change (Df (c • v.1, 0)).2 + b * (c * v.2) = _
          rw [show (c • v.1, (0 : ℂ)) = c • (v.1, 0) by simp, map_smul]; dsimp [smul_eq_mul]; ring)
        left_inv := fun v => Prod.ext rfl (by
          change ((Df (v.1, 0)).2 + b * v.2 - (Df (v.1, 0)).2) / b = v.2
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb_ne])
        right_inv := fun v => Prod.ext rfl (by
          change (Df (v.1, 0)).2 + b * ((v.2 - (Df (v.1, 0)).2) / b) = v.2
          rw [mul_div_cancel₀ _ hb_ne, add_sub_cancel]) }
    have he_eq : (e_inv : Param p × ℂ →L[ℂ] Param p × ℂ) = Df := by
      apply ContinuousLinearMap.ext; intro v
      have hv : v = (v.1, 0) + v.2 • ((0 : Param p), (1 : ℂ)) := by apply Prod.ext <;> simp
      apply Prod.ext
      · change v.1 = (Df v).1; exact (hDf_fst v).symm
      · change (Df (v.1, 0)).2 + b * v.2 = (Df v).2
        conv_rhs => rw [hv]
        rw [map_add, map_smul]; dsimp [b, smul_eq_mul]; ring
    have hstrict : HasStrictFDerivAt Φ (e_inv : Param p × ℂ →L[ℂ] Param p × ℂ) (t₁, w₁) := by
      have hst : HasStrictFDerivAt Φ
          ((ContinuousLinearMap.fst ℂ (Param p) ℂ).prod (fderiv ℂ (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (t₁, w₁))) (t₁, w₁) :=
        (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := Param p) (F := ℂ)).prodMk
          (hasStrictFDerivAt_of_diffOn hΦ_open hdom_mem (C.hπ_diff ζ hζ_T))
      have hfeq : ((ContinuousLinearMap.fst ℂ (Param p) ℂ).prod
          (fderiv ℂ (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (t₁, w₁))) = Df :=
        hst.hasFDerivAt.fderiv.symm
      rwa [hfeq, ← he_eq] at hst
    let Ψ := hstrict.localInverse Φ e_inv (t₁, w₁)
    have hΦ_eq : Φ (t₁, w₁) = (t₁, y₁) := Prod.ext rfl hπ₁
    have hev_left : ∀ᶠ p' in 𝓝 (t₁, w₁), Ψ (Φ p') = p' := hstrict.eventually_left_inverse
    have hL_at : ContinuousAt (fun q : Param p × ℂ => (q.1, L q)) (t₁, y₁) :=
      continuousAt_fst.prodMk (hL_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₁, hy₁⟩))
    have hev_L : L =ᶠ[𝓝 (t₁, y₁)] fun q => (Ψ q).2 := by
      have h1 : ∀ᶠ q in 𝓝 (t₁, y₁), Ψ (Φ (q.1, L q)) = (q.1, L q) := hL_at.eventually hev_left
      have h2 : ∀ᶠ q in 𝓝 (t₁, y₁), Φ (q.1, L q) = q := by
        filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₁, hy₁⟩] with q ⟨hqt, hqy⟩
        exact Prod.ext rfl (hL_G q.1 hqt q.2 hqy).2
      filter_upwards [h1, h2] with q hq1 hq2
      rw [hq2] at hq1; exact (congrArg Prod.snd hq1).symm
    have hΨ_d : DifferentiableAt ℂ Ψ (t₁, y₁) := hΦ_eq ▸ hstrict.to_localInverse.differentiableAt
    exact (hΨ_d.snd).congr_of_eventuallyEq hev_L
  have hL_0 : L (0, y₀) = x' := by
    have h0_4s : (0 : Param p) ∈ ball (0 : Param p) (4 * A.s₂) := mem_ball_self (by linarith [A.hs₂])
    have hi0 : invH_rc A ζ_m θ 0 y₀ = y₀ := by
      have := invH_rc_h_rc A hζ_m hθ h0_4s y₀
      rwa [A.hh_zero_rc ζ_m hζ_m θ hθ y₀] at this
    dsimp only [L]; rw [hi0, hk_y₀, (A.hF_rc ζ_m hζ_m θ hθ).base x' (ball_subset_closedBall hx'_U)]
  have hL_h : ∀ t ∈ ball (0 : Param p) r_t,
      A.h_rc ζ_m θ t y₀ ∈ ball y₀ r_y ∧ L (t, A.h_rc ζ_m θ t y₀) = A.F_rc ζ_m θ t x' := fun t ht => by
    have ht_4s : t ∈ ball (0 : Param p) (4 * A.s₂) :=
      ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht
    refine ⟨by
      rw [mem_ball, dist_eq_norm]
      exact hunif ζ_m hζ_m θ hθ y₀ hy₀_bd hy₀_sep t (ball_subset_ball (min_le_left _ _) ht), ?_⟩
    dsimp only [L]; rw [invH_rc_h_rc A hζ_m hθ ht_4s y₀, hk_y₀]
  refine ⟨L, hL_cont, hL_diff, hL_0, hL_G, hL_h, ?_⟩
  -- Derivative estimates (7.1) via 1D Cauchy bounds on `L(t, y) - A.F_rc ζ_m θ t (w_ext ζ)`.
  intro t ht y hy ht_norm
  have hξ_T : w_ext ζ ∈ T := hw_T ζ hζ_T
  have hξ_E : w_ext ζ ∈ E := sphere_subset_closedBall hξ_T
  have hdist_kw : ∀ t' ∈ ball (0 : Param p) r_t, ∀ y' ∈ ball y₀ r_y,
      ‖k (invH_rc A ζ_m θ t' y') - w_ext ζ‖ ≤ C_x * d := fun t' ht' y' hy' => by
    have hms := (mobius_schwarz_disk_bound hr_p hk_d hk_U hk_y₀ _ (hinv_mem t' ht' y' hy')).1
    have h1 := norm_sub_le_norm_sub_add_norm_sub (k (invH_rc A ζ_m θ t' y')) x' (w_ext ζ)
    have h2 := norm_sub_le_norm_sub_add_norm_sub x' x (w_ext ζ)
    have hκ_le_C : κ ≤ A.C_66 := (min_le_left _ _).trans (by linarith [A.hc_66, A.hC_66])
    dsimp only [C_x]; linarith
  have hCt_d_le : C_t * d ≤ r_t / 4 := by
    have hd_rt : d ≤ r_t / (4 * C_t) := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := mul_le_mul_of_nonneg_left hd_rt hC_t.le
    rwa [show C_t * (r_t / (4 * C_t)) = r_t / 4 by field_simp [hC_t.ne']] at this
  have hnorm_single : ∀ (k_idx : Fin (1 + 2 * p)) (s : ℂ), ‖(Pi.single k_idx s : Param p)‖ = ‖s‖ :=
    fun k_idx s => le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun j => by
        simp only [Pi.single_apply]; split_ifs <;> simp)
      (by simpa [Pi.single_eq_same] using norm_le_pi_norm (Pi.single k_idx s : Param p) k_idx)
  have hslice_mem : ∀ k_idx : Fin (1 + 2 * p), ∀ s ∈ closedBall (0 : ℂ) (r_t / 4),
      t + (Pi.single k_idx s : Param p) ∈ ball (0 : Param p) r_t := fun k_idx s hs => by
    rw [mem_ball_zero_iff]
    have hsn : ‖(Pi.single k_idx s : Param p)‖ = ‖s‖ := hnorm_single k_idx s
    calc ‖t + (Pi.single k_idx s : Param p)‖ ≤ ‖t‖ + ‖(Pi.single k_idx s : Param p)‖ := norm_add_le _ _
      _ = ‖t‖ + ‖s‖ := by rw [hsn]
      _ ≤ r_t / 4 + r_t / 4 := add_le_add (ht_norm.trans hCt_d_le) (mem_closedBall_zero_iff.mp hs)
      _ < r_t := by linarith
  have hg_bd : ∀ t' ∈ ball (0 : Param p) r_t, ∀ y' ∈ ball y₀ r_y,
      ‖L (t', y') - A.F_rc ζ_m θ t' (w_ext ζ)‖ ≤ C_h0 * Real.sqrt d := fun t' ht' y' hy' => by
    have htn : ‖t'‖ ≤ A.s₂ / 2 := (mem_ball_zero_iff.mp ht').le.trans hr_t_s2
    have hku : k (invH_rc A ζ_m θ t' y') ∈ E := ball_subset_closedBall (hk_U (ball_subset_ball (by linarith) (hinv_mem t' ht' y' hy')))
    calc ‖L (t', y') - A.F_rc ζ_m θ t' (w_ext ζ)‖
        ≤ Real.sqrt (2 * A.K₂) * Real.sqrt ‖k (invH_rc A ζ_m θ t' y') - w_ext ζ‖ :=
          chord_holder_half (A.hF_rc ζ_m hζ_m θ hθ) htn hku hξ_E
      _ ≤ Real.sqrt (2 * A.K₂) * Real.sqrt (C_x * d) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist_kw t' ht' y' hy')) (Real.sqrt_nonneg _)
      _ = C_h0 * Real.sqrt d := by dsimp only [C_h0]; rw [Real.sqrt_mul hC_x.le]; ring
  have hpart_g : ∀ k_idx : Fin (1 + 2 * p),
      ‖deriv (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y) - A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0‖ ≤
        C_d1 * Real.sqrt d := fun k_idx => by
    have hdiff_s : DifferentiableOn ℂ
        (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y) - A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ))
        (ball (0 : ℂ) (r_t / 4)) := fun s hs => by
      have hm := hslice_mem k_idx s (ball_subset_closedBall hs)
      have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) s :=
        differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
          simp only [Pi.single_apply]; split_ifs
          · exact differentiable_id
          · exact differentiable_const 0).differentiableAt
      have h1 := (hL_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hm, ball_subset_ball (by linarith) hy⟩)).comp s
        (hlin.prodMk (differentiableAt_const y))
      have h2 := ((A.hF_rc ζ_m hζ_m θ hθ).diff (w_ext ζ) hξ_E).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)) |>.comp s hlin
      exact (h1.sub h2).differentiableWithinAt
    have hcont_s : ContinuousOn
        (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y) - A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ))
        (closedBall (0 : ℂ) (r_t / 4)) := fun s hs => by
      have hm := hslice_mem k_idx s hs
      have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) s :=
        differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
          simp only [Pi.single_apply]; split_ifs
          · exact differentiable_id
          · exact differentiable_const 0).differentiableAt
      have h1 := (hL_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hm, ball_subset_ball (by linarith) hy⟩)).comp s
        (hlin.prodMk (differentiableAt_const y))
      have h2 := ((A.hF_rc ζ_m hζ_m θ hθ).diff (w_ext ζ) hξ_E).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)) |>.comp s hlin
      exact (h1.sub h2).continuousAt.continuousWithinAt
    have hcb := cauchy_deriv_bound (by positivity : 0 < r_t / 4) (by positivity) hcont_s hdiff_s
      (fun s hs => hg_bd _ (hslice_mem k_idx s (sphere_subset_closedBall hs)) y (ball_subset_ball (by linarith) hy))
    exact hcb.trans_eq (by dsimp only [C_d1]; ring)
  have hd_F : ∀ k_idx : Fin (1 + 2 * p),
      DifferentiableAt ℂ (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0 := fun k_idx => by
    have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) 0 :=
      differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
        simp only [Pi.single_apply]; split_ifs
        · exact differentiable_id
        · exact differentiable_const 0).differentiableAt
    exact ((A.hF_rc ζ_m hζ_m θ hθ).diff (w_ext ζ) hξ_E).differentiableAt
      (isOpen_ball.mem_nhds (by simpa using ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht)) |>.comp 0 hlin
  have hd_L : ∀ k_idx : Fin (1 + 2 * p),
      DifferentiableAt ℂ (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y)) 0 := fun k_idx => by
    have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) 0 :=
      differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
        simp only [Pi.single_apply]; split_ifs
        · exact differentiable_id
        · exact differentiable_const 0).differentiableAt
    exact (hL_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (by simpa using And.intro ht (ball_subset_ball (by linarith) hy)))).comp 0
      (hlin.prodMk (differentiableAt_const y))
  have hd_le1 : d ≤ 1 := hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq_ge : d ≤ Real.sqrt d := by
    have := Real.sqrt_le_sqrt (show d ^ 2 ≤ d by nlinarith); rwa [Real.sqrt_sq hd.le] at this
  have hsqrt_le1 : Real.sqrt d ≤ 1 := by
    have := Real.sqrt_le_sqrt hd_le1; rwa [Real.sqrt_one] at this
  refine ⟨?_, ?_, ?_⟩
  · -- `k = 0`: compare `∂_{t_0} F_rc` at `t` vs `0`.
    have hangle_eq : angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) =
        deriv (fun s : ℂ => A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)) 0 := by
      unfold angleDeriv; congr 1; funext s; rw [zero_add]
      congr 2; ext j; simp only [angleParam, Pi.single_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hj, hval]
    have hF_shift : ‖deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0 -
        deriv (fun s : ℂ => A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)) 0‖ ≤ C_d2 * d := by
      let φ : ℂ → ℂ := fun s => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ) - A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)
      have hφ_d : ∀ s ∈ closedBall (0 : ℂ) (r_t / 4), DifferentiableAt ℂ φ s := fun s hs => by
        have hm := hslice_mem 0 s hs
        have hm0 : (Pi.single 0 s : Param p) ∈ ball (0 : Param p) r_t := by
          rw [mem_ball_zero_iff, hnorm_single]; linarith [mem_closedBall_zero_iff.mp hs]
        have hlin1 : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single 0 s' : Param p)) s :=
          differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
            simp only [Pi.single_apply]; split_ifs
            · exact differentiable_id
            · exact differentiable_const 0).differentiableAt
        have hlin0 : DifferentiableAt ℂ (fun s' : ℂ => (Pi.single 0 s' : Param p)) s :=
          (differentiable_pi.mpr fun j => by
            simp only [Pi.single_apply]; split_ifs
            · exact differentiable_id
            · exact differentiable_const 0).differentiableAt
        exact (((A.hF_rc ζ_m hζ_m θ hθ).diff _ hξ_E).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)) |>.comp s hlin1).sub
          (((A.hF_rc ζ_m hζ_m θ hθ).diff _ hξ_E).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm0)) |>.comp s hlin0)
      have hcb := cauchy_deriv_bound (M := C_lip * (C_t * d)) (by positivity : 0 < r_t / 4)
        (mul_nonneg (by dsimp only [C_lip]; positivity) (mul_nonneg hC_t.le hd.le))
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hφ_d s (ball_subset_closedBall hs)).differentiableWithinAt)
        (fun s hs => by
          have hm := hslice_mem 0 s (sphere_subset_closedBall hs)
          have hm0 : (Pi.single 0 s : Param p) ∈ ball (0 : Param p) r_t := by
            rw [mem_ball_zero_iff, hnorm_single]
            have : ‖s‖ = r_t / 4 := by simpa [mem_sphere_zero_iff_norm] using hs
            linarith
          have hlip := (A.hF_rc ζ_m hζ_m θ hθ).lipschitz hξ_E
            (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)
            (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm0)
            (by rw [dist_comm, dist_eq_norm, add_sub_cancel_right]; linarith [ht_norm.trans hCt_d_le, A.hs₂])
          rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_right, norm_neg, norm_sub_rev] at hlip
          exact hlip.trans (by
            have hsimp : A.K₂ / (4 * A.s₂ / 2) = C_lip := by dsimp only [C_lip]; ring
            rw [hsimp]; exact mul_le_mul_of_nonneg_left ht_norm (by dsimp only [C_lip]; positivity)))
      have hdeq : deriv φ 0 = deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0 -
          deriv (fun s : ℂ => A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)) 0 := by
        refine deriv_sub (hd_F 0) ?_
        have hlin0 : DifferentiableAt ℂ (fun s' : ℂ => (Pi.single 0 s' : Param p)) 0 :=
          (differentiable_pi.mpr fun j => by
            simp only [Pi.single_apply]; split_ifs
            · exact differentiable_id
            · exact differentiable_const 0).differentiableAt
        exact ((A.hF_rc ζ_m hζ_m θ hθ).diff _ hξ_E).differentiableAt
          (isOpen_ball.mem_nhds (by
            rw [show (Pi.single 0 (0 : ℂ) : Param p) = 0 from Pi.single_zero 0]
            exact mem_ball_self (by linarith [A.hs₂]))) |>.comp 0 hlin0
      rw [hdeq] at hcb
      exact hcb.trans_eq (by dsimp only [C_d2]; ring)
    have hpg := hpart_g 0
    have hsub0 : deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y) -
        A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0 =
        deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y)) 0 -
        deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0 :=
      deriv_sub (hd_L 0) (hd_F 0)
    rw [hsub0] at hpg
    rw [hangle_eq]
    have htri := norm_add_le
      (deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y)) 0 - deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0)
      (deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single 0 s : Param p)) (w_ext ζ)) 0 - deriv (fun s : ℂ => A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)) 0)
    rw [sub_add_sub_cancel] at htri
    have hC_ge : C_d1 + C_d2 ≤ C_71 := by
      have h3 : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
      have h4 : 0 ≤ 2 * C_lin_d / r_y := div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC_x.le (Real.exp_pos _).le)) hr_y.le
      dsimp only [C_71]; linarith
    have hCd2_nn : 0 ≤ C_d2 := by dsimp only [C_d2, C_lip]; positivity
    calc ‖deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y)) 0 - deriv (fun s : ℂ => A.F_rc ζ_m θ (Pi.single 0 s : Param p) (w_ext ζ)) 0‖
        ≤ C_d1 * Real.sqrt d + C_d2 * d := htri.trans (add_le_add hpg hF_shift)
      _ ≤ C_d1 * Real.sqrt d + C_d2 * Real.sqrt d := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_ge hCd2_nn)
      _ = (C_d1 + C_d2) * Real.sqrt d := by ring
      _ ≤ C_71 * Real.sqrt d := mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)
  · -- `k ≠ 0`: bound `‖∂_{t_k} F_rc‖ ≤ C_lip`.
    intro k_idx _
    have hF_k : ‖deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0‖ ≤ C_lip := by
      have hcb := cauchy_deriv_bound (by positivity : 0 < r_t / 4) (by positivity)
        (fun s hs => by
          have hm := hslice_mem k_idx s hs
          have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) s :=
            differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
              simp only [Pi.single_apply]; split_ifs
              · exact differentiable_id
              · exact differentiable_const 0).differentiableAt
          have hd := ((A.hF_rc ζ_m hζ_m θ hθ).diff _ hξ_E).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)) |>.comp s hlin
          exact (hd.sub (differentiableAt_const _)).continuousAt.continuousWithinAt)
        (fun s hs => by
          have hm := hslice_mem k_idx s (ball_subset_closedBall hs)
          have hlin : DifferentiableAt ℂ (fun s' : ℂ => t + (Pi.single k_idx s' : Param p)) s :=
            differentiableAt_const t |>.add (differentiable_pi.mpr fun j => by
              simp only [Pi.single_apply]; split_ifs
              · exact differentiable_id
              · exact differentiable_const 0).differentiableAt
          have hd := ((A.hF_rc ζ_m hζ_m θ hθ).diff _ hξ_E).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)) |>.comp s hlin
          exact (hd.sub (differentiableAt_const _)).differentiableWithinAt)
        (g := fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ) - A.F_rc ζ_m θ t (w_ext ζ))
        (M := C_lip * (r_t / 4))
        (fun s hs => by
          have hm := hslice_mem k_idx s (sphere_subset_closedBall hs)
          have hsn : ‖s‖ = r_t / 4 := by simpa [mem_sphere_zero_iff_norm] using hs
          have hlip := (A.hF_rc ζ_m hζ_m θ hθ).lipschitz hξ_E
            (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) hm)
            (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht)
            (by rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hnorm_single, hsn]; linarith [A.hs₂])
          rw [dist_eq_norm, dist_eq_norm, show t - (t + (Pi.single k_idx s : Param p)) = -(Pi.single k_idx s : Param p) by abel,
            norm_neg, hnorm_single, hsn, norm_sub_rev] at hlip
          exact hlip.trans_eq (by dsimp only [C_lip]; ring))
      rw [deriv_sub_const] at hcb
      exact hcb.trans_eq (by field_simp)
    have hpg := hpart_g k_idx
    have hsubk : deriv (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y) -
        A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0 =
        deriv (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y)) 0 -
        deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0 :=
      deriv_sub (hd_L k_idx) (hd_F k_idx)
    rw [hsubk] at hpg
    have htri := norm_add_le
      (deriv (fun s : ℂ => L (t + (Pi.single k_idx s : Param p), y)) 0 - deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0)
      (deriv (fun s : ℂ => A.F_rc ζ_m θ (t + (Pi.single k_idx s : Param p)) (w_ext ζ)) 0)
    rw [sub_add_cancel] at htri
    dsimp only [C_71]
    nlinarith [show 0 ≤ C_d1 by positivity, show 0 ≤ C_d2 by positivity, show 0 ≤ 2 * C_lin_d / r_y by positivity]
  · -- `∂_y L`: Cauchy bound on `ball y (r_y / 2)` using `chord_ratio_bounds` + `rpow_neg_mul_le_exp`.
    have hg_lin : ∀ y' ∈ closedBall y (r_y / 2),
        ‖L (t, y') - A.F_rc ζ_m θ t (w_ext ζ)‖ ≤ C_lin_d * d := fun y' hy' => by
      have hy'_mem : y' ∈ ball y₀ r_y := by
        rw [mem_ball]
        have h1 : dist y' y ≤ r_y / 2 := mem_closedBall.mp hy'
        have h2 : dist y y₀ < r_y / 2 := mem_ball.mp hy
        linarith [dist_triangle y' y y₀]
      set w' := k (invH_rc A ζ_m θ t y')
      have hdw : ‖w' - w_ext ζ‖ ≤ C_x * d := hdist_kw t ht y' hy'_mem
      by_cases heq : w' = w_ext ζ
      · have h0 : L (t, y') - A.F_rc ζ_m θ t (w_ext ζ) = 0 := by
          change A.F_rc ζ_m θ t w' - A.F_rc ζ_m θ t (w_ext ζ) = 0; rw [heq, sub_self]
        rw [h0, norm_zero]; exact mul_nonneg (by dsimp only [C_lin_d]; positivity) hd.le
      have hpos : 0 < ‖w' - w_ext ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hku : w' ∈ E := ball_subset_closedBall (hk_U (ball_subset_ball (by linarith) (hinv_mem t ht y' hy'_mem)))
      have hhi := (chord_ratio_bounds (A.hF_rc ζ_m hζ_m θ hθ) (ball_subset_ball (hr_t_s2.trans (by linarith [A.hs₂])) ht)
        hku hξ_E heq).2
      have hCxd_le1 : C_x * d ≤ 1 := by
        have := hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have := mul_le_mul_of_nonneg_left this hC_x.le
        rwa [mul_one_div_cancel hC_x.ne'] at this
      have hD_le1 : C_x * d / A.K₂ ≤ 1 := (div_le_one hK2).mpr (by linarith [A.hK₂])
      have hexp_le : ‖t‖ / A.s₂ ≤ C_t * d / A.s₂ := div_le_div_of_nonneg_right ht_norm hs2.le
      have hK_ge1 : 1 ≤ A.K₂ / ‖w' - w_ext ζ‖ := by rw [one_le_div hpos]; linarith [A.hK₂]
      have hα_le1 : ‖t‖ / A.s₂ ≤ 1 := by
        have := (mem_ball_zero_iff.mp ht).le.trans hr_t_s2
        rw [div_le_one hs2]; linarith
      have hmono : ‖w' - w_ext ζ‖ * (A.K₂ / ‖w' - w_ext ζ‖) ^ (‖t‖ / A.s₂) ≤
          (C_x * d) * (A.K₂ / (C_x * d)) ^ (‖t‖ / A.s₂) := by
        have hrew : ∀ u : ℝ, 0 < u → u * (A.K₂ / u) ^ (‖t‖ / A.s₂) =
            u ^ (1 - ‖t‖ / A.s₂) * A.K₂ ^ (‖t‖ / A.s₂) := fun u hu => by
          rw [Real.div_rpow hK2.le hu.le, mul_div_left_comm, Real.rpow_sub hu, Real.rpow_one]
          ring
        rw [hrew _ hpos, hrew _ (mul_pos hC_x hd)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hdw (by linarith)) (Real.rpow_nonneg hK2.le _)
      have hpow_bd : (A.K₂ / (C_x * d)) ^ (C_t * d / A.s₂) ≤ Real.exp (C_t * A.K₂ / (C_x * A.s₂)) := by
        have heq_p : (A.K₂ / (C_x * d)) ^ (C_t * d / A.s₂) =
            (C_x * d / A.K₂) ^ (-(C_t * A.K₂ / (C_x * A.s₂)) * (C_x * d / A.K₂)) := by
          rw [show -(C_t * A.K₂ / (C_x * A.s₂)) * (C_x * d / A.K₂) = -(C_t * d / A.s₂) by
            field_simp [hC_x.ne', hs2.ne', hK2.ne'],
            Real.rpow_neg (div_pos (mul_pos hC_x hd) hK2).le, ← Real.inv_rpow (div_pos (mul_pos hC_x hd) hK2).le,
            inv_div]
        rw [heq_p]; exact rpow_neg_mul_le_exp (div_pos (mul_pos hC_x hd) hK2) (by positivity)
      calc ‖L (t, y') - A.F_rc ζ_m θ t (w_ext ζ)‖
          ≤ (C_x * d) * (A.K₂ / (C_x * d)) ^ (‖t‖ / A.s₂) := hhi.trans hmono
        _ ≤ (C_x * d) * (A.K₂ / (C_x * d)) ^ (C_t * d / A.s₂) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
              ((one_le_div (mul_pos hC_x hd)).mpr (by linarith [A.hK₂])) hexp_le) (by positivity)
        _ ≤ (C_x * d) * Real.exp (C_t * A.K₂ / (C_x * A.s₂)) :=
            mul_le_mul_of_nonneg_left hpow_bd (by positivity)
        _ = C_lin_d * d := by dsimp only [C_lin_d]; ring
    have hdiff_y : ∀ y' ∈ closedBall y (r_y / 2),
        DifferentiableAt ℂ (fun y'' : ℂ => L (t, y'') - A.F_rc ζ_m θ t (w_ext ζ)) y' := fun y' hy' => by
      have hy'_mem : y' ∈ ball y₀ r_y := by
        rw [mem_ball]; linarith [mem_closedBall.mp hy', mem_ball.mp hy, dist_triangle y' y y₀]
      exact ((hL_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht, hy'_mem⟩)).comp y'
        ((differentiableAt_const t).prodMk differentiableAt_id)).sub (differentiableAt_const _)
    have hcb := cauchy_deriv_bound (by positivity : 0 < r_y / 2)
      (mul_nonneg (mul_nonneg hC_x.le (Real.exp_pos _).le) hd.le)
      (fun y' hy' => (hdiff_y y' hy').continuousAt.continuousWithinAt)
      (fun y' hy' => (hdiff_y y' (ball_subset_closedBall hy')).differentiableWithinAt)
      (fun y' hy' => hg_lin y' (sphere_subset_closedBall hy'))
    rw [deriv_sub_const] at hcb
    have hC_ge_y : 2 * C_lin_d / r_y ≤ C_71 := by
      have h1 : 0 ≤ C_d1 := by dsimp only [C_d1, C_h0]; positivity
      have h2 : 0 ≤ C_d2 := by dsimp only [C_d2, C_lip]; positivity
      have h3 : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
      dsimp only [C_71]; linarith
    calc ‖deriv (fun y' : ℂ => L (t, y')) y‖ ≤ C_lin_d * d / (r_y / 2) := hcb
      _ = (2 * C_lin_d / r_y) * d := by ring
      _ ≤ C_71 * d := mul_le_mul_of_nonneg_right hC_ge_y hd.le

end Boundary12
