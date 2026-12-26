module

public import Boundary12.CuspMotion
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! §6.2 Lemma 6.2 (separation eq. 6.7, height near a center eq. 6.8) and
Corollary 6.3 (good-angle set of normalized measure at least `3/4`). -/

@[expose] public section
noncomputable section
open Metric Set Filter MeasureTheory DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

variable {p : ℕ}

/-! ### 1. Phase-shifted lift, circle distance, and intrinsic centers -/

/-- Phase-shifted boundary lift `W_ϕ(t) = e^{-i ϕ(t)} w_ext(e^{it})`. -/
def W_phi (w_ext : ℂ → ℂ) (ϕ : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ϕ t : ℂ)) * w_ext (Complex.exp (Complex.I * (t : ℂ)))

/-- Chordal distance on the unit circle between angles `t` and `s`. -/
def circDist (t s : ℝ) : ℝ :=
  ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖

/-- Intrinsic chart-independent center predicate: `W_ϕ(t)` is a primitive cusp of height `a`
in the fiber over `e^{it}`. -/
def IsCenter {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (w_ext : ℂ → ℂ) (ϕ : ℝ → ℝ) (t a : ℝ) : Prop :=
  IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t : ℂ))) 0) (W_phi w_ext ϕ t) a

/-- Allowed real `2π`-periodic `C¹` phase functions with bound `κ₀`. -/
def IsAllowedPhase (κ₀ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  Function.Periodic ϕ (2 * Real.pi) ∧
  Differentiable ℝ ϕ ∧
  Continuous (deriv ϕ) ∧
  (∀ t : ℝ, |ϕ t| ≤ κ₀) ∧
  (∀ t : ℝ, |deriv ϕ t| ≤ κ₀)

theorem zero_isAllowedPhase {κ₀ : ℝ} (hκ : 0 ≤ κ₀) : IsAllowedPhase κ₀ (fun _ => 0) :=
  ⟨fun _ => rfl, differentiable_const 0, by simp [continuous_const],
   fun _ => by simpa using hκ, fun _ => by simpa using hκ⟩

theorem IsCenter.unique_weight {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} {w_ext : ℂ → ℂ} {ϕ : ℝ → ℝ} {t a₁ a₂ : ℝ}
    (h₁ : IsCenter C w_ext ϕ t a₁) (h₂ : IsCenter C w_ext ϕ t a₂) : a₁ = a₂ :=
  IsPrimitiveCusp.unique_height h₁ h₂

theorem exp_I_mul_mem_T (t : ℝ) : Complex.exp (Complex.I * (t : ℂ)) ∈ T :=
  mem_sphere_zero_iff_norm.mpr (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t)

theorem norm_exp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (exp_I_mul_mem_T t)

theorem W_phi_mem_T {w_ext : ℂ → ℂ} (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T) (ϕ : ℝ → ℝ) (t : ℝ) :
    W_phi w_ext ϕ t ∈ T := by
  refine mem_sphere_zero_iff_norm.mpr ?_
  dsimp only [W_phi]
  rw [norm_mul, show -Complex.I * (ϕ t : ℂ) = ((-(ϕ t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mem_sphere_zero_iff_norm.mp (hw_T _ (exp_I_mul_mem_T t))

theorem norm_W_phi_sub_w_ext {w_ext : ℂ → ℂ} (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T) (ϕ : ℝ → ℝ) (t : ℝ) :
    ‖W_phi w_ext ϕ t - w_ext (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ |ϕ t| := by
  have hw1 : ‖w_ext (Complex.exp (Complex.I * (t : ℂ)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hw_T _ (exp_I_mul_mem_T t))
  calc ‖W_phi w_ext ϕ t - w_ext (Complex.exp (Complex.I * (t : ℂ)))‖
      = ‖(Complex.exp ((-(ϕ t) : ℝ) * Complex.I) - 1) * w_ext (Complex.exp (Complex.I * (t : ℂ)))‖ := by
        dsimp only [W_phi]; congr 1; push_cast; ring
    _ = ‖Complex.exp ((-(ϕ t) : ℝ) * Complex.I) - 1‖ := by rw [norm_mul, hw1, mul_one]
    _ = 2 * |Real.sin (-(ϕ t) / 2)| := by
        rw [show ((-(ϕ t) : ℝ) : ℂ) * Complex.I = (((-(ϕ t) : ℝ) : ℂ) * Complex.I) from rfl]
        have hsq : ‖Complex.exp (((-(ϕ t) : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
            4 * Real.sin (-(ϕ t) / 2) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
          have hcos : Real.cos (-(ϕ t)) = 1 - 2 * Real.sin (-(ϕ t) / 2) ^ 2 := by
            have h1 := Real.cos_two_mul (-(ϕ t) / 2)
            rw [show 2 * (-(ϕ t) / 2) = -(ϕ t) by ring] at h1
            nlinarith [Real.sin_sq_add_cos_sq (-(ϕ t) / 2)]
          nlinarith [Real.sin_sq_add_cos_sq (-(ϕ t))]
        have hnn : 0 ≤ 2 * |Real.sin (-(ϕ t) / 2)| := by positivity
        have hsq2 : (2 * |Real.sin (-(ϕ t) / 2)|) ^ 2 = 4 * Real.sin (-(ϕ t) / 2) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        nlinarith [norm_nonneg (Complex.exp (((-(ϕ t) : ℝ) : ℂ) * Complex.I) - 1), hsq, hsq2]
    _ ≤ 2 * |-(ϕ t) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |ϕ t| := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

theorem circDist_symm (t s : ℝ) : circDist t s = circDist s t := norm_sub_rev _ _
theorem circDist_nonneg (t s : ℝ) : 0 ≤ circDist t s := norm_nonneg _
theorem circDist_self (t : ℝ) : circDist t t = 0 := by simp [circDist]
theorem circDist_triangle (t u s : ℝ) : circDist t s ≤ circDist t u + circDist u s :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem circDist_eq_two_abs_sin (t s : ℝ) :
    circDist t s = 2 * |Real.sin ((t - s) / 2)| := by
  dsimp only [circDist]
  have hfac : Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * (s : ℂ)) * (Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_I_mul, one_mul]
  have hsq : ‖Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * Real.sin ((t - s) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    have hcos : Real.cos (t - s) = 1 - 2 * Real.sin ((t - s) / 2) ^ 2 := by
      have h1 := Real.cos_two_mul ((t - s) / 2)
      rw [show 2 * ((t - s) / 2) = t - s by ring] at h1
      nlinarith [Real.sin_sq_add_cos_sq ((t - s) / 2)]
    nlinarith [Real.sin_sq_add_cos_sq (t - s)]
  have hsq2 : (2 * |Real.sin ((t - s) / 2)|) ^ 2 = 4 * Real.sin ((t - s) / 2) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have hnn : 0 ≤ 2 * |Real.sin ((t - s) / 2)| := by positivity
  nlinarith [norm_nonneg (Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) - 1)]

theorem circDist_le_abs (t s : ℝ) : circDist t s ≤ |t - s| := by
  rw [circDist_eq_two_abs_sin]
  calc 2 * |Real.sin ((t - s) / 2)| ≤ 2 * |(t - s) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |t - s| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

theorem abs_le_pi_div_two_mul_circDist {t s : ℝ} (h : |t - s| ≤ Real.pi) :
    |t - s| ≤ (Real.pi / 2) * circDist t s := by
  rw [circDist_eq_two_abs_sin]
  have hhalf : |(t - s) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin := Real.mul_le_sin (abs_nonneg ((t - s) / 2)) hhalf
  have hsin_eq : Real.sin |(t - s) / 2| = |Real.sin ((t - s) / 2)| := by
    rcases le_total 0 ((t - s) / 2) with hnn | hnp
    · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [abs_of_nonneg hnn]))]
    · rw [abs_of_nonpos hnp, Real.sin_neg, abs_of_nonpos (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnp) (by linarith [abs_of_nonpos hnp])
        rw [Real.sin_neg] at this; linarith)]
  rw [hsin_eq] at hsin
  calc |t - s| = 2 * |(t - s) / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ = Real.pi * ((2 / Real.pi) * |(t - s) / 2|) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * |Real.sin ((t - s) / 2)| := mul_le_mul_of_nonneg_left hsin Real.pi_pos.le
    _ = (Real.pi / 2) * (2 * |Real.sin ((t - s) / 2)|) := by ring

theorem exists_angle_rep_of_circDist {t s : ℝ} :
    ∃ r : ℝ, Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (r : ℂ)) ∧
      |r| ≤ Real.pi ∧ |r| ≤ (Real.pi / 2) * circDist t s := by
  let z : ℂ := Complex.exp (Complex.I * ((t - s : ℝ) : ℂ))
  have hz_n : ‖z‖ = 1 := norm_exp_I_mul (t - s)
  let r : ℝ := z.arg
  refine ⟨r, ?_, ?_, ?_⟩
  · have harg : Complex.exp ((r : ℂ) * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz_n, Complex.ofReal_one, one_mul] at this
    rw [mul_comm Complex.I (r : ℂ), harg]; dsimp only [z]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · exact Complex.abs_arg_le_pi z
  · have hcd : circDist t s = circDist (s + r) s := by
      dsimp only [circDist]; congr 2
      have harg : Complex.exp ((r : ℂ) * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rwa [hz_n, Complex.ofReal_one, one_mul] at this
      rw [show Complex.I * ((s + r : ℝ) : ℂ) = Complex.I * (s : ℂ) + (r : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, harg]; dsimp only [z]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hcd]
    have := abs_le_pi_div_two_mul_circDist (t := s + r) (s := s) (by simpa using Complex.abs_arg_le_pi z)
    simpa using this

/-- Unimodular argument-to-chord comparison: `‖w₁ - w₂‖ ≤ |(-I * log(w₁/w₂)).re|` and
for `‖w₁ - w₂‖ ≤ √2`, `|(-I * log(w₁/w₂)).re| ≤ (π/2) * ‖w₁ - w₂‖`. -/
theorem arg_ratio_chord_bounds {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) :
    let θ := (-Complex.I * Complex.log (w₁ / w₂)).re
    ‖w₁ - w₂‖ ≤ |θ| ∧ |θ| ≤ (Real.pi / 2) * ‖w₁ - w₂‖ ∧
    Complex.exp (Complex.I * (θ : ℂ)) = w₁ / w₂ := by
  intro θ
  have h2_ne : w₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [h₂]; norm_num)
  have h12_n : ‖w₁ / w₂‖ = 1 := by rw [norm_div, h₁, h₂, div_one]
  have hθ_eq : θ = (w₁ / w₂).arg := by
    dsimp only [θ]
    simp [Complex.mul_re, Complex.log_im]
  have harg : Complex.exp (Complex.I * (θ : ℂ)) = w₁ / w₂ := by
    rw [hθ_eq, mul_comm]
    have := Complex.norm_mul_exp_arg_mul_I (w₁ / w₂)
    rwa [h12_n, Complex.ofReal_one, one_mul] at this
  have hcd : ‖w₁ - w₂‖ = circDist θ 0 := by
    dsimp only [circDist]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, harg]
    rw [show w₁ / w₂ - 1 = (w₁ - w₂) / w₂ by field_simp [h2_ne], norm_div, h₂, div_one]
  refine ⟨?_, ?_, harg⟩
  · rw [hcd]; simpa using circDist_le_abs θ 0
  · rw [hcd]
    have := abs_le_pi_div_two_mul_circDist (t := θ) (s := 0) (by rw [sub_zero, hθ_eq]; exact Complex.abs_arg_le_pi _)
    simpa using this

/-! ### 2. Chart margin and angular derivative of `W_ϕ / ξ` -/

/-- Uniform chart-margin cover: every `ζ ∈ T` lies at angle at least `r_m > 0` inside
some chart `Icc (-A.r_arc) A.r_arc` of `A`. -/
theorem exists_chart_margin {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R) :
    ∃ r_m : ℝ, 0 < r_m ∧ r_m ≤ min (A.r_arc / 2) (A.s₂ / 2) ∧
      ∀ ζ ∈ T, ∃ ζ_m ∈ A.centers, ∃ θ₀ : ℝ,
        ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) = ζ ∧
        Icc (θ₀ - r_m) (θ₀ + r_m) ⊆ Icc (-A.r_arc) A.r_arc := by
  have hmargin : ∀ z : T, ∃ (ζ_m : ℂ) (θ₀ μ : ℝ),
      ζ_m ∈ A.centers ∧ 0 < μ ∧ ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) = z.1 ∧
      Icc (θ₀ - μ) (θ₀ + μ) ⊆ Icc (-A.r_arc) A.r_arc := fun z => by
    obtain ⟨ζ_m, hζ_m, θ₀, hθ₀, heq⟩ := A.hcover z.1 z.2
    refine ⟨ζ_m, θ₀, (A.r_arc - |θ₀|) / 2, hζ_m, by linarith, heq, fun t ht => ?_⟩
    have ha := abs_lt.mp hθ₀
    rcases le_total 0 θ₀ with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, ha.2]⟩
    · rw [abs_of_nonpos h0] at ht
      exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, ha.2]⟩
  choose ζ_of θ_of μ_of hζ_of hμ_of heq_of hsub_of using hmargin
  have hopen : ∀ z : T, IsOpen {w : T | ∃ s : ℝ, |s| < μ_of z / 2 ∧
      z.1 * Complex.exp (Complex.I * (s : ℂ)) = w.1} := fun z => by
    have hμz : 0 < μ_of z := hμ_of z
    let δ : ℝ := 2 * Real.sin (min (μ_of z / 2) (Real.pi / 2) / 2)
    have hδ : 0 < δ := mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by linarith [min_le_right (μ_of z / 2) (Real.pi / 2), Real.pi_pos]))
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    obtain ⟨s, hs, hsw⟩ := hw
    have hdist_lt : ∃ ε > 0, ∀ w' : T, ‖w'.1 - w.1‖ < ε →
        ∃ s' : ℝ, |s'| < μ_of z / 2 ∧ z.1 * Complex.exp (Complex.I * (s' : ℂ)) = w'.1 := by
      let ρ : ℝ := (μ_of z / 2 - |s|) / 2
      have hρ : 0 < ρ := half_pos (sub_pos.mpr hs)
      let ε : ℝ := (2 / Real.pi) * ρ
      refine ⟨ε, by positivity, fun w' hww' => ?_⟩
      let q : ℂ := w'.1 / w.1
      have hqn : ‖q‖ = 1 := by rw [norm_div, mem_sphere_zero_iff_norm.mp w'.2, mem_sphere_zero_iff_norm.mp w.2, div_one]
      let τ : ℝ := q.arg
      have hτ_bd : |τ| < ρ := by
        have h1 : ‖w'.1 - w.1‖ = circDist τ 0 := by
          dsimp only [circDist]; rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            show Complex.exp (Complex.I * (τ : ℂ)) = q by
              rw [mul_comm]; have := Complex.norm_mul_exp_arg_mul_I q; rwa [hqn, Complex.ofReal_one, one_mul] at this,
            show q - 1 = (w'.1 - w.1) / w.1 by dsimp only [q]; field_simp [norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num)],
            norm_div, mem_sphere_zero_iff_norm.mp w.2, div_one]
        have h2 := abs_le_pi_div_two_mul_circDist (t := τ) (s := 0) (by simpa using Complex.abs_arg_le_pi q)
        rw [sub_zero, ← h1] at h2
        calc |τ| ≤ (Real.pi / 2) * ‖w'.1 - w.1‖ := h2
          _ < (Real.pi / 2) * ε := mul_lt_mul_of_pos_left hww' (by positivity)
          _ = ρ := by dsimp only [ε]; field_simp [Real.pi_ne_zero]
      refine ⟨s + τ, ?_, ?_⟩
      · calc |s + τ| ≤ |s| + |τ| := abs_add_le _ _
          _ < |s| + ρ := by linarith [hτ_bd]
          _ < μ_of z / 2 := by dsimp only [ρ]; linarith
      · rw [show Complex.I * ((s + τ : ℝ) : ℂ) = Complex.I * (s : ℂ) + (τ : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, ← mul_assoc, hsw]
        have harg : Complex.exp ((τ : ℂ) * Complex.I) = q := by
          have := Complex.norm_mul_exp_arg_mul_I q; rwa [hqn, Complex.ofReal_one, one_mul] at this
        rw [harg]; dsimp only [q]
        exact mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num))
    obtain ⟨ε, hε, hε'⟩ := hdist_lt
    exact Filter.mem_of_superset (Metric.ball_mem_nhds w hε) fun w' hw' =>
      hε' w' (by simpa [Subtype.dist_eq, dist_eq_norm] using mem_ball.mp hw')
  obtain ⟨S, hS⟩ := isCompact_iff_finite_subcover.mp (isCompact_univ : IsCompact (univ : Set T))
    (fun z : T => {w : T | ∃ s : ℝ, |s| < μ_of z / 2 ∧ z.1 * Complex.exp (Complex.I * (s : ℂ)) = w.1})
    hopen
    (fun z _ => mem_iUnion.mpr ⟨z, 0, by simpa using half_pos (hμ_of z), by simp⟩)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hS (mem_univ ⟨1, mem_sphere_zero_iff_norm.mpr (by simp)⟩)
    simp [h] at this
  let r_raw : ℝ := (S.image fun z => μ_of z / 2).min' (hSne.image _)
  have hr_raw : 0 < r_raw := by
    change 0 < (S.image _).min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact half_pos (hμ_of z)
  let r_m : ℝ := min r_raw (min (A.r_arc / 2) (A.s₂ / 2))
  refine ⟨r_m, lt_min hr_raw (lt_min (half_pos A.hr_arc) (half_pos A.hs₂)), min_le_right _ _, fun ζ hζ => ?_⟩
  obtain ⟨z, hzS, s, hs, hsz⟩ := mem_iUnion₂.mp (hS (mem_univ ⟨ζ, hζ⟩))
  have hr_le : r_m ≤ μ_of z / 2 := (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hzS))
  refine ⟨ζ_of z, hζ_of z, θ_of z + s, ?_, fun t ht => hsub_of z ?_⟩
  · rw [show Complex.I * ((θ_of z + s : ℝ) : ℂ) = Complex.I * (θ_of z : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
      Complex.exp_add, ← mul_assoc, heq_of z, hsz]
  · have ha := abs_lt.mp hs
    exact ⟨by linarith [ht.1, hr_le], by linarith [ht.2, hr_le]⟩

/-- Uniform crossing parameters derived from a `CuspAtlas`. -/
structure CrossingParams {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R) where
  r_m : ℝ
  κ₀ : ℝ
  δ_gap : ℝ
  r_arc_c : ℝ
  hr_m : 0 < r_m
  hκ₀ : 0 < κ₀
  hδ_gap : 0 < δ_gap
  hr_arc_c : 0 < r_arc_c
  hmargin : ∀ ζ ∈ T, ∃ ζ_m ∈ A.centers, ∃ θ₀ : ℝ,
    ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) = ζ ∧
    Icc (θ₀ - r_m) (θ₀ + r_m) ⊆ Icc (-A.r_arc) A.r_arc
  hκ₀_le_δ : κ₀ ≤ A.δ_ang / 4
  hκ₀_le_c : κ₀ ≤ min (A.c_65 / 4) (1 / 4)
  hδ_gap_le : δ_gap ≤ min (A.δ_ang / 4) (1 / 4)
  hr_arc_le_rm : r_arc_c ≤ r_m
  hr_arc_le_s2 : r_arc_c ≤ A.s₂ / 2
  harc_small : (2 * A.C_65 + 2 * (A.K₂ / A.s₂) + 1) * r_arc_c ≤ min (A.δ_ang / 4) (1 / 4)

theorem exists_crossingParams {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R) :
    Nonempty (CrossingParams A) := by
  obtain ⟨r_m, hr_m, hrm_le, hmargin⟩ := exists_chart_margin A
  let κ₀ : ℝ := min (A.δ_ang / 4) (min (A.c_65 / 4) (1 / 4))
  let δ_gap : ℝ := min (A.δ_ang / 4) (1 / 4)
  let M_ang : ℝ := 2 * A.C_65 + 2 * (A.K₂ / A.s₂) + 1
  have hM_ang : 0 < M_ang := by
    have hC65 : 0 < A.C_65 := A.hc_65.trans_le A.hC_65
    have hK2 : 0 < A.K₂ := by linarith [A.hK₂]
    have hs2 : 0 < A.s₂ := A.hs₂
    positivity
  let r_arc_c : ℝ := min r_m (min (A.s₂ / 2) (min (A.δ_ang / 4) (1 / 4) / M_ang))
  have hκ₀ : 0 < κ₀ := lt_min (by linarith [A.hδ_ang]) (lt_min (by linarith [A.hc_65]) (by norm_num))
  have hδ_gap : 0 < δ_gap := lt_min (by linarith [A.hδ_ang]) (by norm_num)
  have hr_arc_c : 0 < r_arc_c := lt_min hr_m (lt_min (half_pos A.hs₂)
    (div_pos (lt_min (by linarith [A.hδ_ang]) (by norm_num)) hM_ang))
  refine ⟨{
    r_m := r_m
    κ₀ := κ₀
    δ_gap := δ_gap
    r_arc_c := r_arc_c
    hr_m := hr_m
    hκ₀ := hκ₀
    hδ_gap := hδ_gap
    hr_arc_c := hr_arc_c
    hmargin := hmargin
    hκ₀_le_δ := min_le_left _ _
    hκ₀_le_c := min_le_right _ _
    hδ_gap_le := le_rfl
    hr_arc_le_rm := min_le_left _ _
    hr_arc_le_s2 := (min_le_right _ _).trans (min_le_left _ _)
    harc_small := by
      have h1 : r_arc_c ≤ min (A.δ_ang / 4) (1 / 4) / M_ang := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ hM_ang).mp h1
      linarith
  }⟩

/-- Derivative of `angleDeriv` under recentering along a real arc in `A`. -/
theorem angleDeriv_recenter_eq {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers)
    {θ₀ s : ℝ} (hθ₀ : θ₀ ∈ Icc (-A.r_arc) A.r_arc)
    (hθs : θ₀ + s ∈ Icc (-A.r_arc) A.r_arc) (hs : |s| ≤ A.s₂ / 2)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ E) :
    angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 (A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) ξ₀) =
      angleDeriv (A.F_rc ζ_m θ₀) (angleParam (s : ℂ)) ξ₀ := by
  let x_s : ℂ := A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) ξ₀
  have hts_4 : angleParam (p := p) (s : ℂ) ∈ ball (0 : Param p) (4 * A.s₂) :=
    mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
  have hxs_E : x_s ∈ E := by
    have h1 := (bounded_real_image_eq (A.hF_rc ζ_m hζ_m θ₀ hθ₀)
      (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hs)
      (star_angleParam_real s)).2.1
    exact h1 ▸ ⟨ξ₀, hξ₀, rfl⟩
  have hev : (fun τ : ℂ => A.F_rc ζ_m (θ₀ + s) (0 + angleParam τ) x_s) =ᶠ[𝓝 0]
      fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam (s : ℂ) + angleParam τ) ξ₀ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.hs₂)] with τ hτ
    have hτn : ‖τ‖ < A.s₂ := mem_ball_zero_iff.mp hτ
    have hτ4 : angleParam (p := p) τ ∈ ball (0 : Param p) (4 * A.s₂) :=
      mem_ball_zero_iff.mpr (by rw [norm_angleParam]; linarith [A.hs₂])
    have hst4 : angleParam (p := p) (s : ℂ) + angleParam τ ∈ ball (0 : Param p) (4 * A.s₂) :=
      mem_ball_zero_iff.mpr (by
        calc ‖angleParam (p := p) (s : ℂ) + angleParam τ‖
            ≤ ‖angleParam (p := p) (s : ℂ)‖ + ‖angleParam (p := p) τ‖ := norm_add_le _ _
          _ = |s| + ‖τ‖ := by rw [norm_angleParam, norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
          _ < 4 * A.s₂ := by linarith [A.hs₂])
    rw [zero_add, A.hF_rc_eq ζ_m hζ_m (θ₀ + s) hθs _ hτ4 x_s hxs_E,
      A.hF_rc_eq ζ_m hζ_m θ₀ hθ₀ _ hst4 ξ₀ hξ₀]
    have hg_eq : A.g_inv_rc ζ_m (θ₀ + s) x_s = A.g_inv_rc ζ_m θ₀ ξ₀ := by
      dsimp only [x_s]
      rw [A.hF_rc_eq ζ_m hζ_m θ₀ hθ₀ _ hts_4 ξ₀ hξ₀, ← angleParam_add,
        show ((θ₀ : ℂ) + (s : ℂ)) = ((θ₀ + s : ℝ) : ℂ) by push_cast; ring]
      exact (A.hginv_spec ζ_m hζ_m (θ₀ + s) hθs).2.1 _ ((A.hginv_spec ζ_m hζ_m θ₀ hθ₀).1 ξ₀ hξ₀).1
    rw [hg_eq, ← angleParam_add, ← angleParam_add]
    have hsum : ((θ₀ + s : ℝ) : ℂ) + τ = (θ₀ : ℂ) + ((s : ℂ) + τ) := by push_cast; ring
    rw [hsum, angleParam_add]
  exact hev.deriv_eq

/-- Derivative of the local angular difference `θ(s) = (-I * log (W_ϕ(t₀ + s) / ξ(s))).re`. -/
theorem hasDerivAt_crossing_angle {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    {ϕ : ℝ → ℝ} (hϕ_d : Differentiable ℝ ϕ)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers)
    {t₀ θ₀ s : ℝ} (ht₀ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (hθ₀ : θ₀ ∈ Icc (-A.r_arc) A.r_arc)
    (hθs : θ₀ + s ∈ Icc (-A.r_arc) A.r_arc) (hs : |s| ≤ A.s₂ / 2)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ T)
    (hslit : W_phi w_ext ϕ (t₀ + s) / A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) ξ₀ ∈ Complex.slitPlane) :
    let ζ := ζ_m * Complex.exp (Complex.I * ((θ₀ + s : ℝ) : ℂ))
    let ξ_s := A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) ξ₀
    let q := (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 ξ_s / ξ_s).re -
      deriv ϕ (t₀ + s)
    HasDerivAt (fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + τ) /
      A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) ξ₀)).re) q s := by
  intro ζ ξ_s q
  have hζ_eq : ζ = Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ)) := by
    rw [show Complex.I * ((t₀ + s : ℝ) : ℂ) = Complex.I * (t₀ : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
      Complex.exp_add, ht₀, mul_assoc, ← Complex.exp_add]; dsimp only [ζ]; congr 2; push_cast; ring
  have hζ_T : ζ ∈ T := hζ_eq ▸ exp_I_mul_mem_T (t₀ + s)
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
  have hw_ne : w_ext ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (hw_T ζ hζ_T)]; norm_num)
  have hξ_E : ξ₀ ∈ E := sphere_subset_closedBall hξ₀
  have hξs_T : ξ_s ∈ T := (bounded_real_image_eq (A.hF_rc ζ_m hζ_m θ₀ hθ₀)
    (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hs)
    (star_angleParam_real s)).2.2 ▸ ⟨ξ₀, hξ₀, rfl⟩
  have hξs_ne : ξ_s ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξs_T]; norm_num)
  have hW_ne : W_phi w_ext ϕ (t₀ + s) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ (t₀ + s))]; norm_num)
  -- Derivative of `τ ↦ exp (I * (t₀ + τ))` at `s`.
  have h_exp : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ))) (Complex.I * ζ) s := by
    have h1 : HasDerivAt (fun τ : ℝ => ((t₀ + τ : ℝ) : ℂ)) 1 s :=
      ((hasDerivAt_id s).const_add t₀).ofReal_comp
    have h2 : HasDerivAt (fun τ : ℝ => Complex.I * ((t₀ + τ : ℝ) : ℂ)) Complex.I s := by
      simpa using h1.const_mul Complex.I
    have h3 := h2.cexp
    rwa [← hζ_eq, mul_comm ζ Complex.I] at h3
  -- Derivative of `τ ↦ w_ext (exp (I * (t₀ + τ)))` at `s`.
  have hopen_ann : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h_wext : HasDerivAt (fun τ : ℝ => w_ext (Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ))))
      (deriv w_ext ζ * (Complex.I * ζ)) s := by
    have hd : HasDerivAt w_ext (deriv w_ext ζ) (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ))) := by
      rw [← hζ_eq]
      exact (hw_d.differentiableAt (hopen_ann.mem_nhds ⟨by rw [hζ_n]; exact hr₁_lt, by rw [hζ_n]; exact hR⟩)).hasDerivAt
    exact hd.comp s h_exp
  -- Derivative of `τ ↦ exp (-I * ϕ(t₀ + τ))` at `s`.
  have h_ph : HasDerivAt (fun τ : ℝ => Complex.exp (-Complex.I * (ϕ (t₀ + τ) : ℂ)))
      (Complex.exp (-Complex.I * (ϕ (t₀ + s) : ℂ)) * (-Complex.I * ((deriv ϕ (t₀ + s) : ℝ) : ℂ))) s := by
    have h1 : HasDerivAt (fun τ : ℝ => ϕ (t₀ + τ)) (deriv ϕ (t₀ + s)) s := by
      simpa using (hϕ_d (t₀ + s)).hasDerivAt.comp_const_add t₀ s
    have h1c : HasDerivAt (fun τ : ℝ => (ϕ (t₀ + τ) : ℂ)) ((deriv ϕ (t₀ + s) : ℝ) : ℂ) s :=
      h1.ofReal_comp
    exact (h1c.const_mul (-Complex.I)).cexp
  -- Derivative of `τ ↦ W_phi w_ext ϕ (t₀ + τ)` at `s`.
  have h_W : HasDerivAt (fun τ : ℝ => W_phi w_ext ϕ (t₀ + τ))
      (W_phi w_ext ϕ (t₀ + s) * (Complex.I * (ζ * deriv w_ext ζ / w_ext ζ - ((deriv ϕ (t₀ + s) : ℝ) : ℂ)))) s := by
    have hmul := h_ph.mul h_wext
    refine hmul.congr_deriv ?_
    dsimp only [W_phi]; rw [← hζ_eq]
    field_simp [hw_ne]; ring
  -- Derivative of `τ ↦ A.F_rc ζ_m θ₀ (angleParam τ) ξ₀` at `s`.
  have h_ξ : HasDerivAt (fun τ : ℝ => A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) ξ₀)
      (angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 ξ_s) s := by
    have hF_d : DifferentiableOn ℂ (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀) (ball 0 (4 * A.s₂)) :=
      ((A.hF_rc ζ_m hζ_m θ₀ hθ₀).diff ξ₀ hξ_E).comp angleParam_diff.differentiableOn fun τ hτ =>
        mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)
    have hs_in : (s : ℂ) ∈ ball (0 : ℂ) (4 * A.s₂) :=
      mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
    have hd_c := (hF_d.differentiableAt (isOpen_ball.mem_nhds hs_in)).hasDerivAt
    have hd_r : HasDerivAt (fun τ : ℝ => A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) ξ₀)
        (deriv (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀) (s : ℂ)) s :=
      hd_c.comp_ofReal
    have heq_d : deriv (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀) (s : ℂ) =
        angleDeriv (A.F_rc ζ_m θ₀) (angleParam (s : ℂ)) ξ₀ := by
      have hshift : (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam (s : ℂ) + angleParam τ) ξ₀) =
          fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam ((s : ℂ) + τ)) ξ₀ := by
        funext τ; rw [angleParam_add]
      dsimp only [angleDeriv]; rw [hshift]
      have hd_c' : HasDerivAt (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀)
          (deriv (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀) (s : ℂ)) ((s : ℂ) + 0) := by
        rwa [add_zero]
      exact (hd_c'.comp_const_add (s : ℂ) (0 : ℂ)).deriv.symm
    rw [angleDeriv_recenter_eq A hζ_m hθ₀ hθs hs hξ_E, ← heq_d]
    exact hd_r
  -- Combine via quotient and `clog`.
  have h_div := h_W.div h_ξ hξs_ne
  have h_log := (Complex.hasDerivAt_log hslit).comp s h_div
  have h_mul := h_log.const_mul (-Complex.I)
  have h_re : HasDerivAt (fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + τ) /
      A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) ξ₀)).re)
      ((-Complex.I * ((W_phi w_ext ϕ (t₀ + s) / ξ_s)⁻¹ *
        ((W_phi w_ext ϕ (t₀ + s) * (Complex.I * (ζ * deriv w_ext ζ / w_ext ζ - ((deriv ϕ (t₀ + s) : ℝ) : ℂ))) * ξ_s -
        W_phi w_ext ϕ (t₀ + s) * angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 ξ_s) / ξ_s ^ 2))).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h_mul
  refine h_re.congr_deriv ?_
  have hsimp : -Complex.I * ((W_phi w_ext ϕ (t₀ + s) / ξ_s)⁻¹ *
        ((W_phi w_ext ϕ (t₀ + s) * (Complex.I * (ζ * deriv w_ext ζ / w_ext ζ - ((deriv ϕ (t₀ + s) : ℝ) : ℂ))) * ξ_s -
        W_phi w_ext ϕ (t₀ + s) * angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 ξ_s) / ξ_s ^ 2)) =
      (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + s)) 0 ξ_s / ξ_s) -
        ((deriv ϕ (t₀ + s) : ℝ) : ℂ) := by
    field_simp [hW_ne, hξs_ne]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsimp, Complex.sub_re, Complex.ofReal_re]

/-- **Lemma 6.2 Step 1 (crossing existence and uniqueness)**: for any allowed phase `ϕ` and
starting cusp `ξ₀ ∈ T` at `t₀` within `δ_gap` of `W_phi t₀`, the transported cusp crosses
`W_phi` uniquely on `[t₀ - r_arc_c, t₀ + r_arc_c]`, at distance comparable to the gap. -/
theorem crossing_exists_unique {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    {ϕ : ℝ → ℝ} (hϕ : IsAllowedPhase P.κ₀ ϕ)
    {t₀ : ℝ} {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ₀ : ℝ}
    (ht₀ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (hmargin : Icc (θ₀ - P.r_m) (θ₀ + P.r_m) ⊆ Icc (-A.r_arc) A.r_arc)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ T) (hgap : ‖W_phi w_ext ϕ t₀ - ξ₀‖ ≤ P.δ_gap) :
    let ξ_fn := fun s : ℝ => A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) ξ₀
    (∀ s₁ ∈ Icc (-P.r_arc_c) P.r_arc_c, ∀ s₂ ∈ Icc (-P.r_arc_c) P.r_arc_c,
      ξ_fn s₁ = W_phi w_ext ϕ (t₀ + s₁) → ξ_fn s₂ = W_phi w_ext ϕ (t₀ + s₂) → s₁ = s₂) ∧
    (∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c,
      ‖ξ_fn s - W_phi w_ext ϕ (t₀ + s)‖ ≤ A.δ_ang / 2 ∧
      let θ_s := (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + s) / ξ_fn s)).re
      DifferentiableAt ℝ (fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + τ) / ξ_fn τ)).re) s ∧
      A.c_65 / 4 ≤ deriv (fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + τ) / ξ_fn τ)).re) s ∧
      deriv (fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + τ) / ξ_fn τ)).re) s ≤ 3 * A.C_65 ∧
      ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ ≤ |θ_s| ∧ |θ_s| ≤ (Real.pi / 2) * ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖) ∧
    (‖W_phi w_ext ϕ t₀ - ξ₀‖ ≤ (A.c_65 / (2 * Real.pi)) * P.r_arc_c →
      ∃ s ∈ Icc (-P.r_arc_c) P.r_arc_c, ξ_fn s = W_phi w_ext ϕ (t₀ + s) ∧
        |s| ≤ (2 * Real.pi / A.c_65) * ‖W_phi w_ext ϕ t₀ - ξ₀‖) := by
  intro ξ_fn
  have hθ₀_Icc : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmargin ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
  have hθs_Icc : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c, θ₀ + s ∈ Icc (-A.r_arc) A.r_arc := fun s hs =>
    hmargin ⟨by linarith [hs.1, P.hr_arc_le_rm], by linarith [hs.2, P.hr_arc_le_rm]⟩
  have hξ_T : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c, ξ_fn s ∈ T := fun s hs =>
    (bounded_real_image_eq (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc)
      (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hs).trans P.hr_arc_le_s2)
      (star_angleParam_real s)).2.2 ▸ ⟨ξ₀, hξ₀, rfl⟩
  -- Lipschitz bound on `s ↦ ξ_fn s` via `angleDeriv_props`.
  have hξ_lip : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c, ‖ξ_fn s - ξ₀‖ ≤ (A.K₂ / A.s₂) * |s| := fun s hs => by
    have hF_d : DifferentiableOn ℂ (fun τ : ℂ => A.F_rc ζ_m θ₀ (angleParam τ) ξ₀) (ball 0 (4 * A.s₂)) :=
      ((A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc).diff ξ₀ (sphere_subset_closedBall hξ₀)).comp
        angleParam_diff.differentiableOn fun τ hτ =>
        mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)
    have hd_bd : ∀ τ ∈ Icc (-P.r_arc_c) P.r_arc_c, ‖deriv ξ_fn τ‖ ≤ A.K₂ / A.s₂ := fun τ hτ => by
      have hτs : |τ| ≤ A.s₂ / 2 := (abs_le.mpr hτ).trans P.hr_arc_le_s2
      have hτ4 : (τ : ℂ) ∈ ball (0 : ℂ) (4 * A.s₂) :=
        mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
      have hd_r : HasDerivAt ξ_fn (deriv (fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam z) ξ₀) (τ : ℂ)) τ :=
        (hF_d.differentiableAt (isOpen_ball.mem_nhds hτ4)).hasDerivAt.comp_ofReal
      rw [hd_r.deriv]
      have hshift : deriv (fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam z) ξ₀) (τ : ℂ) =
          angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (ξ_fn τ) := by
        rw [angleDeriv_recenter_eq A hζ_m hθ₀_Icc (hθs_Icc τ hτ) hτs (sphere_subset_closedBall hξ₀)]
        dsimp only [angleDeriv]
        have heq : (fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam (τ : ℂ) + angleParam z) ξ₀) =
            fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam ((τ : ℂ) + z)) ξ₀ := by funext z; rw [angleParam_add]
        rw [heq]
        have h' : HasDerivAt (fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam z) ξ₀)
            (deriv (fun z : ℂ => A.F_rc ζ_m θ₀ (angleParam z) ξ₀) (τ : ℂ)) ((τ : ℂ) + 0) := by
          rw [add_zero]; exact (hF_d.differentiableAt (isOpen_ball.mem_nhds hτ4)).hasDerivAt
        exact (h'.comp_const_add (τ : ℂ) (0 : ℂ)).deriv.symm
      rw [hshift]
      exact (angleDeriv_props (A.hF_rc ζ_m hζ_m (θ₀ + τ) (hθs_Icc τ hτ))).2.1 0
        (mem_closedBall_self (half_pos A.hs₂).le) (ξ_fn τ) (sphere_subset_closedBall (hξ_T τ hτ))
    have hdiff_ξ : ∀ τ ∈ Icc (-P.r_arc_c) P.r_arc_c, DifferentiableAt ℝ ξ_fn τ := fun τ hτ => by
      have hτs : |τ| ≤ A.s₂ / 2 := (abs_le.mpr hτ).trans P.hr_arc_le_s2
      have hτ4 : (τ : ℂ) ∈ ball (0 : ℂ) (4 * A.s₂) :=
        mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
      exact (hF_d.differentiableAt (isOpen_ball.mem_nhds hτ4)).hasDerivAt.comp_ofReal.differentiableAt
    have h0 : ξ_fn 0 = ξ₀ := by simp [ξ_fn, angleParam_zero, (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc).base ξ₀ (sphere_subset_closedBall hξ₀)]
    rw [← h0]
    have hres := (convex_Icc (-P.r_arc_c) P.r_arc_c).norm_image_sub_le_of_norm_deriv_le
      (f := ξ_fn) (C := A.K₂ / A.s₂)
      (fun τ hτ => hdiff_ξ τ hτ) hd_bd
      (show (0 : ℝ) ∈ Icc (-P.r_arc_c) P.r_arc_c from ⟨by linarith [P.hr_arc_c], by linarith [P.hr_arc_c]⟩) hs
    simpa [sub_zero, Real.norm_eq_abs] using hres
  -- Lipschitz bound on `s ↦ W_phi w_ext ϕ (t₀ + s)`.
  have hW_lip : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c,
      ‖W_phi w_ext ϕ (t₀ + s) - W_phi w_ext ϕ t₀‖ ≤ (2 * A.C_65 + A.K₂ / A.s₂ + 1) * |s| := fun s hs => by
    have hopen_ann : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hhd : ∀ τ ∈ Icc (-P.r_arc_c) P.r_arc_c,
        ∃ d : ℂ, HasDerivAt (fun r : ℝ => W_phi w_ext ϕ (t₀ + r)) d τ ∧ ‖d‖ ≤ 2 * A.C_65 + A.K₂ / A.s₂ + 1 := by
      intro τ hτ
      let ζ := ζ_m * Complex.exp (Complex.I * ((θ₀ + τ : ℝ) : ℂ))
      have hζ_eq : ζ = Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) := by
        rw [show Complex.I * ((t₀ + τ : ℝ) : ℂ) = Complex.I * (t₀ : ℂ) + Complex.I * (τ : ℂ) by push_cast; ring,
          Complex.exp_add, ht₀, mul_assoc, ← Complex.exp_add]; dsimp only [ζ]; congr 2; push_cast; ring
      have hζ_T : ζ ∈ T := hζ_eq ▸ exp_I_mul_mem_T (t₀ + τ)
      have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
      have hw_Tζ : w_ext ζ ∈ T := hw_T ζ hζ_T
      have hw_n : ‖w_ext ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hw_Tζ
      have hw_ne : w_ext ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_n]; norm_num)
      have h_exp : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((t₀ + r : ℝ) : ℂ))) (Complex.I * ζ) τ := by
        have h1 : HasDerivAt (fun r : ℝ => Complex.I * ((t₀ + r : ℝ) : ℂ)) Complex.I τ := by
          simpa using (((hasDerivAt_id τ).const_add t₀).ofReal_comp).const_mul Complex.I
        have h2 := h1.cexp; rwa [← hζ_eq, mul_comm ζ Complex.I] at h2
      have h_wext : HasDerivAt (fun r : ℝ => w_ext (Complex.exp (Complex.I * ((t₀ + r : ℝ) : ℂ))))
          (deriv w_ext ζ * (Complex.I * ζ)) τ :=
        (by
          have hd : HasDerivAt w_ext (deriv w_ext ζ) (Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ))) := by
            rw [← hζ_eq]
            exact (hw_d.differentiableAt (hopen_ann.mem_nhds ⟨by rw [hζ_n]; exact hr₁_lt, by rw [hζ_n]; exact hR⟩)).hasDerivAt
          exact hd.comp τ h_exp)
      have h_ph : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (ϕ (t₀ + r) : ℂ)))
          (Complex.exp (-Complex.I * (ϕ (t₀ + τ) : ℂ)) * (-Complex.I * ((deriv ϕ (t₀ + τ) : ℝ) : ℂ))) τ := by
        have h1 : HasDerivAt (fun r : ℝ => ϕ (t₀ + r)) (deriv ϕ (t₀ + τ)) τ := by
          simpa using (hϕ.2.1 (t₀ + τ)).hasDerivAt.comp_const_add t₀ τ
        exact (h1.ofReal_comp.const_mul (-Complex.I)).cexp
      let d : ℂ := W_phi w_ext ϕ (t₀ + τ) *
        (Complex.I * (ζ * deriv w_ext ζ / w_ext ζ - ((deriv ϕ (t₀ + τ) : ℝ) : ℂ)))
      have h_W : HasDerivAt (fun r : ℝ => W_phi w_ext ϕ (t₀ + r)) d τ :=
        (h_ph.mul h_wext).congr_deriv (by dsimp only [W_phi, d]; rw [← hζ_eq]; field_simp [hw_ne]; ring)
      refine ⟨d, h_W, ?_⟩
      dsimp only [d]
      rw [norm_mul, mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ (t₀ + τ)), one_mul,
        norm_mul, Complex.norm_I, one_mul]
      have h65 := A.h65 ζ_m hζ_m (θ₀ + τ) (hθs_Icc τ hτ)
      have hang : ‖Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (w_ext ζ) / w_ext ζ‖ ≤ A.K₂ / A.s₂ := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, hw_n, div_one]
        exact (angleDeriv_props (A.hF_rc ζ_m hζ_m (θ₀ + τ) (hθs_Icc τ hτ))).2.1 0
          (mem_closedBall_self (half_pos A.hs₂).le) (w_ext ζ) (sphere_subset_closedBall hw_Tζ)
      have hsum_n : ‖ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (w_ext ζ) / w_ext ζ‖ ≤ A.C_65 := by
        let qv := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (w_ext ζ) / w_ext ζ
        have heq_q : qv = (qv.re : ℂ) := Complex.ext rfl h65.1
        change ‖qv‖ ≤ A.C_65
        rw [heq_q, Complex.norm_real, Real.norm_of_nonneg (A.hc_65.trans_le h65.2.1).le]
        exact h65.2.2
      have hq_bd : ‖ζ * deriv w_ext ζ / w_ext ζ‖ ≤ A.C_65 + A.K₂ / A.s₂ := by
        have htri := norm_sub_le (ζ * deriv w_ext ζ / w_ext ζ +
            Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (w_ext ζ) / w_ext ζ)
          (Complex.I * angleDeriv (A.F_rc ζ_m (θ₀ + τ)) 0 (w_ext ζ) / w_ext ζ)
        rw [add_sub_cancel_right] at htri
        linarith
      have hdph : ‖((deriv ϕ (t₀ + τ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hϕ.2.2.2.2 (t₀ + τ)).trans ((P.hκ₀_le_c.trans (min_le_right _ _)).trans (by norm_num))
      linarith [norm_sub_le (ζ * deriv w_ext ζ / w_ext ζ) ((deriv ϕ (t₀ + τ) : ℝ) : ℂ), A.hc_65, A.hC_65]
    have hres := (convex_Icc (-P.r_arc_c) P.r_arc_c).norm_image_sub_le_of_norm_deriv_le
      (f := fun r : ℝ => W_phi w_ext ϕ (t₀ + r)) (C := 2 * A.C_65 + A.K₂ / A.s₂ + 1)
      (fun τ hτ => (hhd τ hτ).choose_spec.1.differentiableAt)
      (fun τ hτ => by rw [(hhd τ hτ).choose_spec.1.deriv]; exact (hhd τ hτ).choose_spec.2)
      (show (0 : ℝ) ∈ Icc (-P.r_arc_c) P.r_arc_c from ⟨by linarith [P.hr_arc_c], by linarith [P.hr_arc_c]⟩) hs
    simpa [add_zero, sub_zero, Real.norm_eq_abs] using hres
  have hgap_s : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c,
      ‖ξ_fn s - W_phi w_ext ϕ (t₀ + s)‖ ≤ min (A.δ_ang / 2) (1 / 2) := fun s hs => by
    calc ‖ξ_fn s - W_phi w_ext ϕ (t₀ + s)‖
        ≤ ‖ξ_fn s - ξ₀‖ + ‖ξ₀ - W_phi w_ext ϕ t₀‖ + ‖W_phi w_ext ϕ t₀ - W_phi w_ext ϕ (t₀ + s)‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (ξ_fn s) ξ₀ (W_phi w_ext ϕ (t₀ + s))
          have h2 := norm_sub_le_norm_sub_add_norm_sub ξ₀ (W_phi w_ext ϕ t₀) (W_phi w_ext ϕ (t₀ + s))
          linarith
      _ ≤ (A.K₂ / A.s₂) * |s| + P.δ_gap + (2 * A.C_65 + A.K₂ / A.s₂ + 1) * |s| := by
          rw [norm_sub_rev ξ₀ (W_phi w_ext ϕ t₀), norm_sub_rev (W_phi w_ext ϕ t₀) (W_phi w_ext ϕ (t₀ + s))]
          linarith [hξ_lip s hs, hW_lip s hs, hgap]
      _ ≤ (2 * A.C_65 + 2 * (A.K₂ / A.s₂) + 1) * P.r_arc_c + min (A.δ_ang / 4) (1 / 4) := by
          have ha : |s| ≤ P.r_arc_c := abs_le.mpr hs
          have hpos : 0 ≤ 2 * A.C_65 + 2 * (A.K₂ / A.s₂) + 1 := by
            have hC65 : 0 < A.C_65 := A.hc_65.trans_le A.hC_65
            have hK2 : 0 < A.K₂ := by linarith [A.hK₂]
            have hs2 : 0 < A.s₂ := A.hs₂
            positivity
          have hle := mul_le_mul_of_nonneg_left ha hpos
          linarith [P.hδ_gap_le]
      _ ≤ min (A.δ_ang / 2) (1 / 2) := by
          have h1 := P.harc_small
          refine le_min ?_ ?_
          · linarith [h1.trans (min_le_left _ _), min_le_left (A.δ_ang / 4) (1 / 4)]
          · linarith [h1.trans (min_le_right _ _), min_le_right (A.δ_ang / 4) (1 / 4)]
  -- Pointwise derivative bounds for `θ_fn s`.
  let θ_fn : ℝ → ℝ := fun s => (-Complex.I * Complex.log (W_phi w_ext ϕ (t₀ + s) / ξ_fn s)).re
  have hθ_der : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c,
      HasDerivAt θ_fn (deriv θ_fn s) s ∧ A.c_65 / 4 ≤ deriv θ_fn s ∧ deriv θ_fn s ≤ 3 * A.C_65 := by
    intro s hs
    have hgs := hgap_s s hs
    have hW_T : W_phi w_ext ϕ (t₀ + s) ∈ T := W_phi_mem_T hw_T ϕ (t₀ + s)
    have hξ_Ts : ξ_fn s ∈ T := hξ_T s hs
    have hslit : W_phi w_ext ϕ (t₀ + s) / ξ_fn s ∈ Complex.slitPlane := by
      left
      have hre : (W_phi w_ext ϕ (t₀ + s) / ξ_fn s).re = 1 - ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ ^ 2 / 2 := by
        have hξn : ‖ξ_fn s‖ = 1 := mem_sphere_zero_iff_norm.mp hξ_Ts
        have hWn : ‖W_phi w_ext ϕ (t₀ + s)‖ = 1 := mem_sphere_zero_iff_norm.mp hW_T
        have h1 : ‖W_phi w_ext ϕ (t₀ + s) / ξ_fn s - 1‖ = ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ := by
          rw [show W_phi w_ext ϕ (t₀ + s) / ξ_fn s - 1 = (W_phi w_ext ϕ (t₀ + s) - ξ_fn s) / ξ_fn s by
            field_simp [norm_ne_zero_iff.mp (by rw [hξn]; norm_num)], norm_div, hξn, div_one]
        have hsq : ‖W_phi w_ext ϕ (t₀ + s) / ξ_fn s - 1‖ ^ 2 =
            2 - 2 * (W_phi w_ext ϕ (t₀ + s) / ξ_fn s).re := by
          have hqn : ‖W_phi w_ext ϕ (t₀ + s) / ξ_fn s‖ ^ 2 = 1 := by rw [norm_div, hWn, hξn, div_one, one_pow]
          rw [Complex.sq_norm, Complex.normSq_apply] at hqn ⊢
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
          nlinarith
        rw [h1] at hsq; linarith
      rw [hre]
      have hlt2 : ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ ≤ 1 := by
        rw [norm_sub_rev]
        exact (hgs.trans (min_le_right _ _)).trans (by norm_num)
      have hsq1 : ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hlt2 2; simpa using this
      linarith
    have hd := hasDerivAt_crossing_angle A hr₁_lt hR hw_d hw_T hϕ.2.1 hζ_m ht₀ hθ₀_Icc
      (hθs_Icc s hs) ((abs_le.mpr hs).trans P.hr_arc_le_s2) hξ₀ hslit
    have hξ_pert : ‖ξ_fn s - w_ext (ζ_m * Complex.exp (Complex.I * ((θ₀ + s : ℝ) : ℂ)))‖ ≤ A.δ_ang := by
      have hζ_eq : ζ_m * Complex.exp (Complex.I * ((θ₀ + s : ℝ) : ℂ)) = Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ)) := by
        rw [show Complex.I * ((t₀ + s : ℝ) : ℂ) = Complex.I * (t₀ : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
          Complex.exp_add, ht₀, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hζ_eq]
      calc ‖ξ_fn s - w_ext (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ)))‖
          ≤ ‖ξ_fn s - W_phi w_ext ϕ (t₀ + s)‖ + ‖W_phi w_ext ϕ (t₀ + s) - w_ext (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ)))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ A.δ_ang / 2 + |ϕ (t₀ + s)| := add_le_add (hgs.trans (min_le_left _ _)) (norm_W_phi_sub_w_ext hw_T ϕ (t₀ + s))
        _ ≤ A.δ_ang / 2 + P.κ₀ := add_le_add le_rfl (hϕ.2.2.2.1 _)
        _ ≤ A.δ_ang := by linarith [P.hκ₀_le_δ, A.hδ_ang]
    have h65p := A.h65_perturb ζ_m hζ_m (θ₀ + s) (hθs_Icc s hs) (ξ_fn s) hξ_Ts hξ_pert
    have hdp := abs_le.mp (hϕ.2.2.2.2 (t₀ + s))
    have hκ_c : P.κ₀ ≤ A.c_65 / 4 := P.hκ₀_le_c.trans (min_le_left _ _)
    refine ⟨by rw [hd.deriv]; exact hd, ?_, ?_⟩
    · rw [hd.deriv]; linarith [h65p.1, hdp.2, hκ_c]
    · rw [hd.deriv]; linarith [h65p.2, hdp.1, hκ_c, A.hC_65]
  have hθ_mono : StrictMonoOn θ_fn (Icc (-P.r_arc_c) P.r_arc_c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hθ_der s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (by linarith [(hθ_der s (interior_subset hs)).2.1, A.hc_65] : 0 < deriv θ_fn s))
  have hθ_zero_iff : ∀ s ∈ Icc (-P.r_arc_c) P.r_arc_c, θ_fn s = 0 ↔ ξ_fn s = W_phi w_ext ϕ (t₀ + s) := by
    intro s hs
    have hch := arg_ratio_chord_bounds (mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ (t₀ + s)))
      (mem_sphere_zero_iff_norm.mp (hξ_T s hs))
    constructor
    · intro h0
      have := hch.1; change ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ ≤ |θ_fn s| at this
      rw [h0, abs_zero] at this
      exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))).symm
    · intro heq
      have := hch.2.1; change |θ_fn s| ≤ (Real.pi / 2) * ‖W_phi w_ext ϕ (t₀ + s) - ξ_fn s‖ at this
      rw [heq, sub_self, norm_zero, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  refine ⟨fun s₁ hs₁ s₂ hs₂ h1 h2 => hθ_mono.injOn hs₁ hs₂ (((hθ_zero_iff s₁ hs₁).mpr h1).trans ((hθ_zero_iff s₂ hs₂).mpr h2).symm),
    fun s hs => by
      have hch := arg_ratio_chord_bounds (mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ (t₀ + s)))
        (mem_sphere_zero_iff_norm.mp (hξ_T s hs))
      exact ⟨(hgap_s s hs).trans (min_le_left _ _), (hθ_der s hs).1.differentiableAt, (hθ_der s hs).2.1, (hθ_der s hs).2.2, hch.1, hch.2.1⟩, ?_⟩
  intro hsmall
  have h0_mem : (0 : ℝ) ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨by linarith [P.hr_arc_c], by linarith [P.hr_arc_c]⟩
  have hθ0_bd : |θ_fn 0| ≤ (Real.pi / 2) * ‖W_phi w_ext ϕ t₀ - ξ₀‖ := by
    have hch := (arg_ratio_chord_bounds (mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ t₀))
      (mem_sphere_zero_iff_norm.mp hξ₀)).2.1
    simpa [θ_fn, ξ_fn, angleParam_zero, (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc).base ξ₀ (sphere_subset_closedBall hξ₀)] using hch
  have hMVT_lo : ∀ a b : ℝ, a ∈ Icc (-P.r_arc_c) P.r_arc_c → b ∈ Icc (-P.r_arc_c) P.r_arc_c → a ≤ b →
      (A.c_65 / 4) * (b - a) ≤ θ_fn b - θ_fn a := fun a b ha hb hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc_m, hsl⟩ := exists_deriv_eq_slope θ_fn hlt
        (fun τ hτ => (hθ_der τ ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩).1.continuousAt.continuousWithinAt)
        (fun τ hτ => (hθ_der τ ⟨ha.1.trans hτ.1.le, hτ.2.le.trans hb.2⟩).1.differentiableAt.differentiableWithinAt)
      have hge := (hθ_der c ⟨ha.1.trans hc_m.1.le, hc_m.2.le.trans hb.2⟩).2.1
      rw [hsl, le_div_iff₀ (sub_pos.mpr hlt)] at hge; exact hge
  have hcont_θ : ContinuousOn θ_fn (Icc (-P.r_arc_c) P.r_arc_c) :=
    fun s hs => (hθ_der s hs).1.continuousAt.continuousWithinAt
  have hθ0_le : |θ_fn 0| ≤ (A.c_65 / 4) * P.r_arc_c := by
    calc |θ_fn 0| ≤ (Real.pi / 2) * ‖W_phi w_ext ϕ t₀ - ξ₀‖ := hθ0_bd
      _ ≤ (Real.pi / 2) * ((A.c_65 / (2 * Real.pi)) * P.r_arc_c) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (A.c_65 / 4) * P.r_arc_c := by field_simp [Real.pi_ne_zero]; ring
  rcases le_total 0 (θ_fn 0) with hnn | hnp
  · rcases eq_or_lt_of_le hnn with h0 | hpos
    · exact ⟨0, h0_mem, (hθ_zero_iff 0 h0_mem).mp h0.symm, by
        rw [abs_zero]; exact mul_nonneg (div_nonneg (by linarith [Real.pi_pos]) A.hc_65.le) (norm_nonneg _)⟩
    · have hnr_mem : -P.r_arc_c ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨le_rfl, by linarith [P.hr_arc_c]⟩
      have hθ_neg : θ_fn (-P.r_arc_c) ≤ 0 := by
        have h1 := hMVT_lo (-P.r_arc_c) 0 hnr_mem h0_mem (by linarith [P.hr_arc_c])
        linarith [hθ0_le, abs_of_pos hpos]
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc (by linarith [P.hr_arc_c] : -P.r_arc_c ≤ 0)
        (hcont_θ.mono fun τ hτ => ⟨hnr_mem.1.trans hτ.1, hτ.2.trans h0_mem.2⟩) ⟨hθ_neg, hpos.le⟩
      have hs_m : s ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨hnr_mem.1.trans hs.1, hs.2.trans h0_mem.2⟩
      refine ⟨s, hs_m, (hθ_zero_iff s hs_m).mp hθs, ?_⟩
      have h1 := hMVT_lo s 0 hs_m h0_mem hs.2; rw [hθs, sub_zero] at h1
      rw [abs_of_nonpos hs.2]
      calc -s ≤ (4 / A.c_65) * θ_fn 0 := by
            have := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) A.hc_65.le)
            have hc : (4 / A.c_65) * (A.c_65 / 4) = 1 := by field_simp [A.hc_65.ne']
            rw [← mul_assoc, hc, one_mul, zero_sub] at this; exact this
        _ ≤ (4 / A.c_65) * ((Real.pi / 2) * ‖W_phi w_ext ϕ t₀ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hθ0_bd) (div_nonneg (by norm_num) A.hc_65.le)
        _ = (2 * Real.pi / A.c_65) * ‖W_phi w_ext ϕ t₀ - ξ₀‖ := by ring
  · rcases eq_or_lt_of_le hnp with h0 | hneg
    · exact ⟨0, h0_mem, (hθ_zero_iff 0 h0_mem).mp h0, by
        rw [abs_zero]; exact mul_nonneg (div_nonneg (by linarith [Real.pi_pos]) A.hc_65.le) (norm_nonneg _)⟩
    · have hr_mem : P.r_arc_c ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨by linarith [P.hr_arc_c], le_rfl⟩
      have hθ_pos : 0 ≤ θ_fn P.r_arc_c := by
        have h1 := hMVT_lo 0 P.r_arc_c h0_mem hr_mem P.hr_arc_c.le
        linarith [hθ0_le, abs_of_neg hneg]
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc P.hr_arc_c.le
        (hcont_θ.mono fun τ hτ => ⟨h0_mem.1.trans hτ.1, hτ.2.trans hr_mem.2⟩) ⟨hneg.le, hθ_pos⟩
      have hs_m : s ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨h0_mem.1.trans hs.1, hs.2.trans hr_mem.2⟩
      refine ⟨s, hs_m, (hθ_zero_iff s hs_m).mp hθs, ?_⟩
      have h1 := hMVT_lo 0 s h0_mem hs_m hs.1; rw [hθs, zero_sub] at h1
      rw [abs_of_nonneg hs.1]
      calc s ≤ (4 / A.c_65) * (-θ_fn 0) := by
            have := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) A.hc_65.le)
            have hc : (4 / A.c_65) * (A.c_65 / 4) = 1 := by field_simp [A.hc_65.ne']
            rw [← mul_assoc, hc, one_mul, sub_zero] at this; exact this
        _ ≤ (4 / A.c_65) * ((Real.pi / 2) * ‖W_phi w_ext ϕ t₀ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hθ0_bd) (div_nonneg (by norm_num) A.hc_65.le)
        _ = (2 * Real.pi / A.c_65) * ‖W_phi w_ext ϕ t₀ - ξ₀‖ := by ring

/-! ### 3. Lemma 6.2: separation (eq. 6.7), dyadic shell count, and height near a center (eq. 6.8) -/

/-- Elementary bound: for `0 < D ≤ 1` and `C ≥ 0`, `D ^ (-C * D) ≤ Real.exp C`. -/
private theorem rpow_neg_mul_le_exp {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) :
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

/-- **Lemma 6.2 — Separation (eq. 6.7)**: distinct centers satisfy
`c_67 * √(a_j * a_k) ≤ circDist t_j t_k`, uniformly over all allowed phases `ϕ`. -/
theorem center_separation {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T) :
    ∃ c_67 : ℝ, 0 < c_67 ∧
      ∀ {ϕ : ℝ → ℝ}, IsAllowedPhase P.κ₀ ϕ →
      ∀ {t_j t_k a_j a_k : ℝ},
        Complex.exp (Complex.I * (t_j : ℂ)) ≠ Complex.exp (Complex.I * (t_k : ℂ)) →
        IsCenter C w_ext ϕ t_j a_j → IsCenter C w_ext ϕ t_k a_k →
        c_67 * Real.sqrt (a_j * a_k) ≤ circDist t_j t_k := by
  let r_sep : ℝ := min 1 ((2 / Real.pi) * P.r_arc_c)
  have hr_sep : 0 < r_sep := lt_min one_pos (mul_pos (div_pos (by norm_num) Real.pi_pos) P.hr_arc_c)
  let C_tr : ℝ := (1 + 4 * A.H_max ^ 2) / A.s₂
  have hC_tr : 0 < C_tr := by have := A.hH_max; have := A.hs₂; positivity
  let K_tr : ℝ := max (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) (max (2 * A.H_max) 3)
  have hK_tr_ge1 : 1 ≤ K_tr := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hK_tr_pos : 0 < K_tr := lt_of_lt_of_le one_pos hK_tr_ge1
  have hK_tr_geH : 2 * A.H_max ≤ K_tr := (le_max_left _ _).trans (le_max_right _ _)
  let C_1 : ℝ := (Real.pi / 2) * C_tr
  have hC_1 : 0 < C_1 := by positivity
  let C_θ : ℝ := max 1 ((3 * Real.pi / 2) * A.C_65)
  have hC_θ : 1 ≤ C_θ := le_max_left _ _
  let K_u : ℝ := Real.sqrt (A.H_max * K_tr)
  have hK_u_pos : 0 < K_u := Real.sqrt_pos.mpr (mul_pos A.hH_max hK_tr_pos)
  let K_u' : ℝ := max K_u 1
  have hK_u'_ge1 : 1 ≤ K_u' := le_max_right _ _
  have hK_u'_pos : 0 < K_u' := lt_of_lt_of_le one_pos hK_u'_ge1
  let C_big : ℝ := max (A.H_max / r_sep) (C_θ * (K_u' ^ C_1) * Real.exp C_1)
  have hC_big : 0 < C_big := lt_of_lt_of_le (div_pos A.hH_max hr_sep) (le_max_left _ _)
  refine ⟨C_big⁻¹, inv_pos.mpr hC_big, fun {ϕ} hϕ {t_j t_k a_j a_k} hne Hj Hk => ?_⟩
  let D : ℝ := circDist t_j t_k
  have hD_pos : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have haj_pos : 0 < a_j := Hj.2.1
  have hak_pos : 0 < a_k := Hk.2.1
  have haj_le : a_j ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t_j)).2.1 _ _ Hj
  have hak_le : a_k ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t_k)).2.1 _ _ Hk
  have hmain : Real.sqrt (a_j * a_k) ≤ C_big * D := by
    by_cases hfar : r_sep ≤ D
    · calc Real.sqrt (a_j * a_k)
          ≤ Real.sqrt (A.H_max * A.H_max) := Real.sqrt_le_sqrt (mul_le_mul haj_le hak_le hak_pos.le A.hH_max.le)
        _ = A.H_max := Real.sqrt_mul_self A.hH_max.le
        _ = (A.H_max / r_sep) * r_sep := by field_simp [hr_sep.ne']
        _ ≤ C_big * D := mul_le_mul (le_max_left _ _) hfar hr_sep.le hC_big.le
    · push Not at hfar
      have hD_le1 : D ≤ 1 := (hfar.trans_le (min_le_left _ _)).le
      -- Express `exp (I * t_j) = exp (I * t_k) * exp (I * s)` with `|s| ≤ (π/2) * D < P.r_arc_c`.
      obtain ⟨s, hs_exp, _, hs_bd⟩ := exists_angle_rep_of_circDist (t := t_j) (s := t_k)
      have hs_lt : |s| < P.r_arc_c := by
        have h1 : D < (2 / Real.pi) * P.r_arc_c := hfar.trans_le (min_le_right _ _)
        calc |s| ≤ (Real.pi / 2) * D := hs_bd
          _ < (Real.pi / 2) * ((2 / Real.pi) * P.r_arc_c) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = P.r_arc_c := by field_simp [Real.pi_ne_zero]
      have hs_ne : s ≠ 0 := fun h0 => by
        subst h0; simp at hs_exp; exact hne hs_exp
      have htj_eq : Complex.exp (Complex.I * ((t_k + s : ℝ) : ℂ)) = Complex.exp (Complex.I * (t_j : ℂ)) := by
        rw [show Complex.I * ((t_k + s : ℝ) : ℂ) = Complex.I * (t_k : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
          Complex.exp_add, ← hs_exp]
      -- Chart around `exp (I * t_k)`.
      obtain ⟨ζ_m, hζ_m, θ₀, hζ_eq, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T t_k)
      have hθ₀_Icc : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
      have hs_s2 : |s| ≤ A.s₂ / 2 := hs_lt.le.trans P.hr_arc_le_s2
      -- Transport `(W_phi t_k, a_k)` from `t_k` to `t_k + s` (same fiber as `t_j`).
      have htr := transport_cusp C hp hsep hc (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc) A.hH_max (exp_I_mul_mem_T t_k)
        (by rw [← hζ_eq]; exact A.hG_rc ζ_m hζ_m θ₀ hθ₀_Icc)
        (A.hh_bij_rc ζ_m hζ_m θ₀ hθ₀_Icc)
        (by rw [← hζ_eq]; exact A.hh_comm_rc ζ_m hζ_m θ₀ hθ₀_Icc)
        (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1)
        Hk hs_s2
      obtain ⟨hξ'_T, h', hcusp', hlog_h'⟩ := htr
      let ξ' : ℂ := A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) (W_phi w_ext ϕ t_k)
      rw [show Complex.exp (Complex.I * (t_k : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
        Complex.exp (Complex.I * (t_j : ℂ)) from hs_exp.symm] at hcusp'
      -- Crossing bounds give `ξ' ≠ W_phi t_j` and `‖W_phi t_j - ξ'‖ ≤ C_θ * D`.
      have hcr := crossing_exists_unique A P hr₁_lt hR hw_d hw_T hϕ hζ_m hζ_eq.symm hmarg
        (W_phi_mem_T hw_T ϕ t_k) (by simp [P.hδ_gap.le])
      have hW_per : W_phi w_ext ϕ (t_k + s) = W_phi w_ext ϕ t_j := by
        -- WAIT: `ϕ` is `2π`-periodic, and `exp (I * (t_k + s)) = exp (I * t_j)`, so `t_k + s - t_j = 2πn`!
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp htj_eq
        have hdiff : t_k + s = t_j + (n : ℝ) * (2 * Real.pi) := by
          have hpi : (n : ℂ) * (2 * Real.pi * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hpi] at hn
          have him := congrArg Complex.im hn
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him
          exact him
        dsimp only [W_phi]
        rw [hdiff, hϕ.1.int_mul n t_j, show t_j + (n : ℝ) * (2 * Real.pi) = t_k + s by linarith]
        rw [show t_k + s = t_j + (n : ℝ) * (2 * Real.pi) by linarith] at htj_eq
        rw [← hdiff] at htj_eq
        rw [htj_eq]
      have hs_Icc : s ∈ Icc (-P.r_arc_c) P.r_arc_c := abs_le.mp hs_lt.le
      have h0_Icc : (0 : ℝ) ∈ Icc (-P.r_arc_c) P.r_arc_c := ⟨by linarith [P.hr_arc_c], by linarith [P.hr_arc_c]⟩
      have hξ'_ne : W_phi w_ext ϕ t_j ≠ ξ' := fun heq => by
        have h0_eq : A.F_rc ζ_m θ₀ (angleParam (0 : ℂ)) (W_phi w_ext ϕ t_k) = W_phi w_ext ϕ (t_k + 0) := by
          simp [angleParam_zero, (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc).base _ (sphere_subset_closedBall (W_phi_mem_T hw_T ϕ t_k))]
        have hs_eq : A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) (W_phi w_ext ϕ t_k) = W_phi w_ext ϕ (t_k + s) := by
          rw [hW_per]; exact heq.symm
        exact hs_ne (hcr.1 s hs_Icc 0 h0_Icc hs_eq h0_eq)
      have hchord_up : ‖W_phi w_ext ϕ t_j - ξ'‖ ≤ C_θ * D := by
        let θ_fn := fun τ : ℝ => (-Complex.I * Complex.log (W_phi w_ext ϕ (t_k + τ) /
          A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) (W_phi w_ext ϕ t_k))).re
        have hθ0 : θ_fn 0 = 0 := by
          simp [θ_fn, angleParam_zero, (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc).base _ (sphere_subset_closedBall (W_phi_mem_T hw_T ϕ t_k)),
            div_self (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ t_k)]; norm_num))]
        have hθs_bd : |θ_fn s| ≤ (3 * A.C_65) * |s| := by
          rw [← sub_zero (θ_fn s), ← hθ0]
          have hmvt := (convex_Icc (-P.r_arc_c) P.r_arc_c).norm_image_sub_le_of_norm_deriv_le
            (f := θ_fn)
            (fun τ hτ => (hcr.2.1 τ hτ).2.1)
            (fun τ hτ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hcr.2.1 τ hτ).2.2.1, A.hc_65])]
              exact (hcr.2.1 τ hτ).2.2.2.1)
            h0_Icc hs_Icc
          simpa [Real.norm_eq_abs] using hmvt
        calc ‖W_phi w_ext ϕ t_j - ξ'‖
            = ‖W_phi w_ext ϕ (t_k + s) - ξ'‖ := by rw [hW_per]
          _ ≤ |θ_fn s| := (hcr.2.1 s hs_Icc).2.2.2.2.1
          _ ≤ (3 * A.C_65) * |s| := hθs_bd
          _ ≤ (3 * A.C_65) * ((Real.pi / 2) * D) := mul_le_mul_of_nonneg_left hs_bd (by linarith [A.hc_65, A.hC_65])
          _ = ((3 * Real.pi / 2) * A.C_65) * D := by ring
          _ ≤ C_θ * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD_pos.le
      -- Horoball separation gives `2 * √(a_j * h') ≤ ‖W_phi t_j - ξ'‖ ≤ C_θ * D`.
      have hsep_horo : 2 * Real.sqrt (a_j * h') ≤ C_θ * D :=
        ((A.hhoroball _ (exp_I_mul_mem_T t_j)).2.2.1 _ _ _ _ Hj hcusp' hξ'_ne).2.trans hchord_up
      -- Lower bound `h'` from `transport_cusp`: `h' ≥ a_k * (a_k / K_tr) ^ (C_1 * D)`.
      have hh'_lb : a_k * (a_k / K_tr) ^ (C_1 * D) ≤ h' := by
        have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a_k) ≤ K_tr / a_k := by
          rw [show A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a_k) =
            (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / a_k by ring]
          exact div_le_div_of_nonneg_right (le_max_left _ _) hak_pos.le
        have hlog_pos : 0 < Real.log (K_tr / a_k) := by
          apply Real.log_pos; rw [one_lt_div hak_pos]
          linarith [hak_le, hK_tr_geH, A.hH_max]
        have hlo : -(C_1 * D * Real.log (K_tr / a_k)) ≤ Real.log (h' / a_k) := by
          have h1 : |Real.log (h' / a_k)| ≤ C_tr * |s| * Real.log (K_tr / a_k) :=
            hlog_h'.trans (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by have := A.hK₂; positivity) harg) (by positivity))
          have h2 : C_tr * |s| ≤ C_1 * D := by dsimp only [C_1]; linarith [mul_le_mul_of_nonneg_left hs_bd hC_tr.le]
          have h3 : |Real.log (h' / a_k)| ≤ C_1 * D * Real.log (K_tr / a_k) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 hlog_pos.le)
          linarith [(abs_le.mp h3).1]
        have hdiv : (a_k / K_tr) ^ (C_1 * D) ≤ h' / a_k := by
          have hlog_eq : Real.log ((a_k / K_tr) ^ (C_1 * D)) = -(C_1 * D * Real.log (K_tr / a_k)) := by
            rw [Real.log_rpow (div_pos hak_pos hK_tr_pos), ← inv_div K_tr a_k, Real.log_inv]; ring
          rw [← hlog_eq] at hlo
          exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hak_pos hK_tr_pos) _) (div_pos hcusp'.2.1 hak_pos)).mp hlo
        rwa [le_div_iff₀ hak_pos, mul_comm] at hdiv
      -- Let `u = √(a_j * a_k)`. Since `a_k = u² / a_j ≥ u² / H_max`, deduce `u ^ (1 + C_1 * D) ≤ C_θ * K_u' ^ (C_1 * D) * D`.
      let uv : ℝ := Real.sqrt (a_j * a_k)
      have huv_pos : 0 < uv := Real.sqrt_pos.mpr (mul_pos haj_pos hak_pos)
      have hak_ge : (uv / K_u') ^ 2 ≤ a_k / K_tr := by
        have h1 : uv ^ 2 = a_j * a_k := Real.sq_sqrt (mul_pos haj_pos hak_pos).le
        have h2 : uv ^ 2 / (A.H_max * K_tr) ≤ a_k / K_tr := by
          rw [h1, div_le_div_iff₀ (mul_pos A.hH_max hK_tr_pos) hK_tr_pos]
          calc a_j * a_k * K_tr ≤ A.H_max * a_k * K_tr := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haj_le hak_pos.le) hK_tr_pos.le
            _ = a_k * (A.H_max * K_tr) := by ring
        refine le_trans ?_ h2
        rw [div_pow]
        have hKu_sq : A.H_max * K_tr ≤ K_u' ^ 2 := by
          have := pow_le_pow_left₀ hK_u_pos.le (le_max_left K_u 1) 2
          rwa [Real.sq_sqrt (mul_pos A.hH_max hK_tr_pos).le] at this
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos A.hH_max hK_tr_pos) hKu_sq
      have hpow_ineq : uv * (uv / K_u') ^ (C_1 * D) ≤ C_θ * D := by
        have hsqrt_lb : uv * ((uv / K_u') ^ 2) ^ (C_1 * D / 2) ≤ Real.sqrt (a_j * h') := by
          have h1 : a_j * a_k * (a_k / K_tr) ^ (C_1 * D) ≤ a_j * h' := by
            calc a_j * a_k * (a_k / K_tr) ^ (C_1 * D) = a_j * (a_k * (a_k / K_tr) ^ (C_1 * D)) := by ring
              _ ≤ a_j * h' := mul_le_mul_of_nonneg_left hh'_lb haj_pos.le
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul (mul_pos haj_pos hak_pos).le, Real.sqrt_eq_rpow ((a_k / K_tr) ^ (C_1 * D)),
            ← Real.rpow_mul (div_pos hak_pos hK_tr_pos).le, show C_1 * D * (1 / 2 : ℝ) = C_1 * D / 2 by ring] at h2
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hak_ge (by positivity)) huv_pos.le).trans h2
        have hsimp : ((uv / K_u') ^ 2) ^ (C_1 * D / 2) = (uv / K_u') ^ (C_1 * D) := by
          rw [← Real.rpow_natCast (uv / K_u') 2, ← Real.rpow_mul (div_pos huv_pos hK_u'_pos).le]
          push_cast; ring_nf
        rw [hsimp] at hsqrt_lb
        have hnn : 0 ≤ Real.sqrt (a_j * h') := Real.sqrt_nonneg _
        linarith [hsqrt_lb, hsep_horo, hnn]
      have hupow : uv ^ (1 + C_1 * D) ≤ C_θ * K_u' ^ (C_1 * D) * D := by
        rw [Real.rpow_add huv_pos, Real.rpow_one]
        rw [Real.div_rpow huv_pos.le hK_u'_pos.le, mul_div_assoc'] at hpow_ineq
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hK_u'_pos _)).mp hpow_ineq |>.trans_eq (by ring)
      have hexp_pos : 0 < 1 + C_1 * D := by positivity
      have hfinal : uv ≤ (C_θ * K_u' ^ C_1 * D) ^ (1 / (1 + C_1 * D)) := by
        have hK_pow : K_u' ^ (C_1 * D) ≤ K_u' ^ C_1 :=
          Real.rpow_le_rpow_of_exponent_le hK_u'_ge1 (by linarith [mul_le_of_le_one_right hC_1.le hD_le1])
        have h1 := hupow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_pow (by linarith)) hD_pos.le)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (1 + C_1 * D))
        rwa [← Real.rpow_mul huv_pos.le, mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at h2
      have hbase_ge1 : 1 ≤ C_θ * K_u' ^ C_1 :=
        one_le_mul_of_one_le_of_one_le hC_θ (Real.one_le_rpow hK_u'_ge1 hC_1.le)
      have hD_pow : D ^ (1 / (1 + C_1 * D)) ≤ Real.exp C_1 * D := by
        have hsplit : 1 / (1 + C_1 * D) = 1 + (-C_1 * D / (1 + C_1 * D)) := by field_simp [hexp_pos.ne']; ring
        rw [hsplit, Real.rpow_add hD_pos, Real.rpow_one, mul_comm D]
        refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
        have hle_exp : -C_1 * D ≤ -C_1 * D / (1 + C_1 * D) := by
          rw [le_div_iff₀ hexp_pos]; nlinarith [mul_nonneg hC_1.le hD_pos.le]
        exact (Real.rpow_le_rpow_of_exponent_ge hD_pos hD_le1 hle_exp).trans (rpow_neg_mul_le_exp hD_pos hC_1.le)
      calc uv ≤ (C_θ * K_u' ^ C_1) ^ (1 / (1 + C_1 * D)) * D ^ (1 / (1 + C_1 * D)) := by
            rwa [Real.mul_rpow (by positivity) hD_pos.le] at hfinal
        _ ≤ (C_θ * K_u' ^ C_1) * (Real.exp C_1 * D) :=
            mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hbase_ge1
              ((div_le_one hexp_pos).mpr (by linarith [mul_nonneg hC_1.le hD_pos.le]))).trans_eq (Real.rpow_one _))
              hD_pow (Real.rpow_nonneg hD_pos.le _) (by positivity)
        _ = (C_θ * K_u' ^ C_1 * Real.exp C_1) * D := by ring
        _ ≤ C_big * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD_pos.le
  calc C_big⁻¹ * Real.sqrt (a_j * a_k) ≤ C_big⁻¹ * (C_big * D) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hC_big.le)
    _ = D := by field_simp [hC_big.ne']

/-- Packing bound on `[0, 2π)`: any finite set of angles with pairwise `circDist ≥ δ > 0`
has cardinality at most `2 * π / δ + 1` (via disjoint open intervals of length `δ` in `[0, 2π + δ)`). -/
theorem card_le_of_circDist_sep {S : Finset ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ t ∈ S, t ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → δ ≤ circDist t s) :
    (S.card : ℝ) ≤ 2 * Real.pi / δ + 1 := by
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) (fun t => Ico t (t + δ)) := by
    intro t ht s hs hts
    change Disjoint (Ico t (t + δ)) (Ico s (s + δ))
    rw [Set.disjoint_iff]
    rintro x ⟨hxt, hxs⟩
    have hlt : |t - s| < δ := abs_lt.mpr ⟨by linarith [hxt.2, hxs.1], by linarith [hxs.2, hxt.1]⟩
    have hcd := (hsep t ht s hs hts).trans (circDist_le_abs t s)
    linarith
  have hsub : ⋃ t ∈ S, Ico t (t + δ) ⊆ Ico (0 : ℝ) (2 * Real.pi + δ) :=
    iUnion₂_subset fun t ht x hx => ⟨(hmem t ht).1.trans hx.1, by linarith [(hmem t ht).2, hx.2]⟩
  have hmeas_sum : (∑ t ∈ S, volume (Ico t (t + δ))) = volume (⋃ t ∈ S, Ico t (t + δ)) :=
    (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)).symm
  have hle : (∑ t ∈ S, volume (Ico t (t + δ))) ≤ volume (Ico (0 : ℝ) (2 * Real.pi + δ)) :=
    hmeas_sum.le.trans (measure_mono hsub)
  have hreal : (S.card : ℝ) * δ ≤ 2 * Real.pi + δ := by
    simp only [Real.volume_Ico, Finset.sum_const, nsmul_eq_mul, add_sub_cancel_left, sub_zero] at hle
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [Real.pi_pos])).mp hle
  rw [show 2 * Real.pi / δ + 1 = (2 * Real.pi + δ) / δ by field_simp [hδ.ne']]
  exact (le_div_iff₀ hδ).mpr hreal

/-- Dyadic shell finiteness and count: at most `C_cnt / u` centers in `[0, 2π)` have `u ≤ a < 2u`. -/
theorem center_shell_finite_and_card {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u_row : Row}
    {C : CoverFamily V c₀ i₀ u_row} {w_ext : ℂ → ℂ} {ϕ : ℝ → ℝ}
    {c_67 H_max u : ℝ} (hc_67 : 0 < c_67) (hH_max : 0 < H_max) (hu : 0 < u)
    (hbd_H : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ a : ℝ, IsCenter C w_ext ϕ t a → a ≤ H_max)
    (hsep : ∀ {t_j t_k a_j a_k : ℝ},
      Complex.exp (Complex.I * (t_j : ℂ)) ≠ Complex.exp (Complex.I * (t_k : ℂ)) →
      IsCenter C w_ext ϕ t_j a_j → IsCenter C w_ext ϕ t_k a_k →
      c_67 * Real.sqrt (a_j * a_k) ≤ circDist t_j t_k) :
    let S_u : Set ℝ := {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ∃ a, IsCenter C w_ext ϕ t a ∧ u ≤ a ∧ a < 2 * u}
    S_u.Finite ∧ (S_u.ncard : ℝ) ≤ (2 * Real.pi / c_67 + H_max) / u := by
  intro S_u
  have hcard_fin : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ S_u → (F.card : ℝ) ≤ (2 * Real.pi / c_67 + H_max) / u := by
    intro F hF
    by_cases hFe : F = ∅
    · subst hFe; simp; positivity
    · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      obtain ⟨ht₀_I, a₀, ha₀, hu_le, _⟩ := hF ht₀
      have hu_H : u ≤ H_max := hu_le.trans (hbd_H t₀ ht₀_I a₀ ha₀)
      have hδ := card_le_of_circDist_sep (S := F) (δ := c_67 * u) (mul_pos hc_67 hu)
        (fun t ht => (hF ht).1)
        (fun t ht s hs hts => by
          obtain ⟨htI, at_, hat, htu, _⟩ := hF ht
          obtain ⟨hsI, as_, has, hsu, _⟩ := hF hs
          have hexp_ne : Complex.exp (Complex.I * (t : ℂ)) ≠ Complex.exp (Complex.I * (s : ℂ)) := fun heq => by
            obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
            have hdiff : t - s = (n : ℝ) * (2 * Real.pi) := by
              have hpi : (n : ℂ) * (2 * Real.pi * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [hpi] at hn
              have him' := congrArg Complex.im hn
              simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him'
              linarith
            have habs : |t - s| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [htI.1, hsI.2], by linarith [hsI.1, htI.2]⟩
            rw [hdiff, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at habs
            have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
            have hlo_z : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hn1).1
            have hhi_z : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hn1).2
            have hn0 : n = 0 := by omega
            subst hn0; simp at hdiff; exact hts (by linarith)
          have h1 := hsep hexp_ne hat has
          have hsq : u ≤ Real.sqrt (at_ * as_) := by
            rw [Real.le_sqrt hu.le (by nlinarith)]; nlinarith
          exact (mul_le_mul_of_nonneg_left hsq hc_67.le).trans h1)
      calc (F.card : ℝ) ≤ 2 * Real.pi / (c_67 * u) + 1 := hδ
        _ = (2 * Real.pi / c_67 + u) / u := by field_simp [hc_67.ne', hu.ne']
        _ ≤ (2 * Real.pi / c_67 + H_max) / u := div_le_div_of_nonneg_right (by linarith) hu.le
  have hfin : S_u.Finite := by
    by_contra hinf
    let N : ℕ := ⌈(2 * Real.pi / c_67 + H_max) / u⌉₊ + 1
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hle := hcard_fin F hFsub
    rw [hFcard] at hle
    have : ((⌈(2 * Real.pi / c_67 + H_max) / u⌉₊ : ℕ) : ℝ) + 1 ≤ (2 * Real.pi / c_67 + H_max) / u := by
      simpa [N] using hle
    linarith [Nat.le_ceil ((2 * Real.pi / c_67 + H_max) / u)]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S_u hfin]
  exact hcard_fin hfin.toFinset (by intro t ht; exact hfin.mem_toFinset.mp ht)

/-- **Lemma 6.2 — Height near a center (eq. 6.8)**: for `1 - ‖x‖ ≍ b` and `‖x - W_phi t‖ ≤ C_b * b`
with small `b`, any primitive cusp `(ξ, h)` at `e^{it}` with `1 < horoHeight ξ h x` yields a
center `(t_j, a_j)` in `[0, 2π)` with `a_j ≍ h` and `horoHeight ξ h x ≤ C * a_j * b / (b + circDist t t_j)^2`. -/
theorem height_near_center {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    {c_b C_b : ℝ} (hc_b : 0 < c_b) (hC_b : c_b ≤ C_b) :
    ∃ (b₀ c_a C_a C_h C_d : ℝ),
      0 < b₀ ∧ 0 < c_a ∧ c_a ≤ C_a ∧ 0 < C_h ∧ 0 < C_d ∧
      ∀ {ϕ : ℝ → ℝ}, IsAllowedPhase P.κ₀ ϕ →
      ∀ {t b : ℝ} {x ξ : ℂ} {h : ℝ},
        0 < b → b ≤ b₀ → x ∈ U →
        c_b * b ≤ 1 - ‖x‖ → 1 - ‖x‖ ≤ C_b * b → ‖x - W_phi w_ext ϕ t‖ ≤ C_b * b →
        IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t : ℂ))) 0) ξ h →
        1 < horoHeight ξ h x →
        ∃ (t_j a_j : ℝ), t_j ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
          IsCenter C w_ext ϕ t_j a_j ∧
          c_a * h ≤ a_j ∧ a_j ≤ C_a * h ∧
          c_a * b ≤ h ∧
          circDist t t_j ≤ C_d * Real.sqrt (b * h) ∧
          horoHeight ξ h x ≤ C_h * (a_j * b / (b + circDist t t_j) ^ 2) := by
  let C_tr : ℝ := (1 + 4 * A.H_max ^ 2) / A.s₂
  have hC_tr : 0 < C_tr := by have := A.hH_max; have := A.hs₂; positivity
  let K_tr : ℝ := max (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) (max (2 * A.H_max) 3)
  have hK_tr_pos : 0 < K_tr := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hK_tr_geH : 2 * A.H_max ≤ K_tr := (le_max_left _ _).trans (le_max_right _ _)
  let C_d0 : ℝ := Real.sqrt (2 * C_b * A.H_max) + C_b
  have hC_b_pos : 0 < C_b := hc_b.trans_le hC_b
  let c_h_lo : ℝ := c_b ^ 2 / (2 * C_b)
  have hc_h_lo : 0 < c_h_lo := by positivity
  let C_s : ℝ := (2 * Real.pi / A.c_65) * C_d0
  -- Choose `b₀` so that `√b * C_d0 ≤ d_lim_target` and `C_tr * C_s * √b * log (K_tr / (c_h_lo * b)) ≤ 1`.
  let d_lim_target : ℝ := min P.δ_gap ((A.c_65 / (2 * Real.pi)) * P.r_arc_c)
  have hd_lim_pos : 0 < d_lim_target := lt_min P.hδ_gap (by have := A.hc_65; have := P.hr_arc_c; positivity)
  have hlog_ex : ∃ b_l : ℝ, 0 < b_l ∧ ∀ b : ℝ, 0 < b → b ≤ b_l →
      C_tr * C_s * Real.sqrt b * Real.log (K_tr / (c_h_lo * b)) ≤ 1 := by
    have h_log0 : Tendsto (fun r : ℝ => r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun r : ℝ => r * Real.log r) (𝓝 0) (𝓝 0) := by
        have := Real.continuous_mul_log.tendsto 0; rwa [zero_mul] at this
      have h : Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := hc.mono_left nhdsWithin_le_nhds
      have hneg : Tendsto (fun r : ℝ => -(r * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using h.neg
      exact hneg.congr fun r => by simp [one_div, Real.log_inv]
    let K_e : ℝ := K_tr / c_h_lo
    have hK_e : 0 < K_e := by positivity
    let α := C_tr * C_s
    have hsqrt_t : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
         Filter.mem_of_superset self_mem_nhdsWithin fun b hb => Real.sqrt_pos.mpr hb⟩
    have hsum_t : Tendsto (fun b : ℝ => α * Real.sqrt b * Real.log K_e + 2 * α * (Real.sqrt b * Real.log (1 / Real.sqrt b)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun b : ℝ => α * Real.sqrt b * Real.log K_e) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using (((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul α).mul_const (Real.log K_e)
      have h2 := (h_log0.comp hsqrt_t).const_mul (2 * α)
      simpa using h1.add h2
    obtain ⟨b_l, hb_l, hb_l'⟩ := Metric.mem_nhdsWithin_iff.mp (hsum_t.eventually (gt_mem_nhds one_pos))
    refine ⟨b_l / 2, half_pos hb_l, fun b hb hle => ?_⟩
    have hmem : b ∈ ball (0 : ℝ) b_l ∩ Ioi 0 :=
      ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hb.le]; linarith, hb⟩
    have hlt := hb_l' hmem
    have heq : K_tr / (c_h_lo * b) = K_e * (1 / Real.sqrt b) ^ 2 := by
      dsimp only [K_e]; rw [one_div, inv_pow, Real.sq_sqrt hb.le]; ring
    rw [heq, Real.log_mul hK_e.ne' (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hb)) 2).ne', Real.log_pow]
    calc C_tr * C_s * Real.sqrt b * (Real.log K_e + ((2 : ℕ) : ℝ) * Real.log (1 / Real.sqrt b))
        = α * Real.sqrt b * Real.log K_e + 2 * α * (Real.sqrt b * Real.log (1 / Real.sqrt b)) := by
          dsimp only [α]; push_cast; ring
      _ ≤ 1 := hlt.le
  obtain ⟨b_l, hb_l, hb_l'⟩ := hlog_ex
  let b₀ : ℝ := min 1 (min b_l ((d_lim_target / (C_d0 + 1)) ^ 2))
  have hb₀ : 0 < b₀ := lt_min one_pos (lt_min hb_l (sq_pos_of_pos (div_pos hd_lim_pos (by
    have : 0 ≤ C_d0 := by dsimp only [C_d0]; positivity
    linarith))))
  let c_a0 : ℝ := min (Real.exp (-1)) c_h_lo
  let c_a : ℝ := min c_a0 1
  let C_a : ℝ := max (Real.exp 1) 1
  let C_d : ℝ := (2 * Real.pi / A.c_65) * (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) + 1
  let C_den : ℝ := 1 / c_b + (2 * Real.pi / A.c_65) * (1 + C_b / c_b)
  have hC_den : 0 < C_den := by have := A.hc_65; have := Real.pi_pos; positivity
  let C_h : ℝ := 2 * C_b * C_a * C_den ^ 2
  have hC_a_pos : 0 < C_a := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_d_pos : 0 < C_d := by
    have := A.hc_65; have := Real.pi_pos
    have : 0 ≤ (2 * Real.pi / A.c_65) * (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) := by positivity
    linarith
  refine ⟨b₀, c_a, C_a, C_h, C_d, hb₀, lt_min (lt_min (Real.exp_pos _) hc_h_lo) one_pos,
    le_trans (min_le_right _ _) (le_max_right _ _), by positivity, hC_d_pos, ?_⟩
  intro ϕ hϕ t b x ξ h hb hb_le hxU h1mx_lo h1mx_hi hxW Hcusp hY_gt1
  have hb1 : b ≤ 1 := hb_le.trans (min_le_left _ _)
  have hsqrt_b_ge : b ≤ Real.sqrt b := by
    have := Real.sqrt_le_sqrt (by nlinarith [hb, hb1] : b ^ 2 ≤ b); rwa [Real.sqrt_sq hb.le] at this
  have hξ_n : ‖ξ‖ = 1 := Hcusp.1
  have hh_pos : 0 < h := Hcusp.2.1
  have hh_le : h ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t)).2.1 ξ h Hcusp
  -- From `1 < horoHeight ξ h x = h * (1 - ‖x‖²) / ‖ξ - x‖²`, deduce `‖ξ - x‖² < 2 * C_b * h * b` and `c_b * b / 2 < h`.
  have hξx_pos : 0 < ‖ξ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => by
    have := mem_ball_zero_iff.mp hxU; rw [← heq, hξ_n] at this; exact lt_irrefl 1 this)
  have h1mx2_lo : c_b * b ≤ 1 - ‖x‖ ^ 2 := by
    have h1 : 1 - ‖x‖ ≤ 1 - ‖x‖ ^ 2 := by
      have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxU).le
      have hsq : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
      linarith
    linarith
  have h1mx2_hi : 1 - ‖x‖ ^ 2 ≤ 2 * C_b * b := by
    have hx1 : 1 + ‖x‖ ≤ 2 := by linarith [(mem_ball_zero_iff.mp hxU).le]
    have hnn : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hxU).le
    calc 1 - ‖x‖ ^ 2 = (1 + ‖x‖) * (1 - ‖x‖) := by ring
      _ ≤ 2 * (C_b * b) := mul_le_mul hx1 h1mx_hi hnn (by norm_num)
      _ = 2 * C_b * b := by ring
  have hξx_sq_lt : ‖ξ - x‖ ^ 2 < 2 * C_b * h * b := by
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hξx_pos)).mp hY_gt1
    nlinarith [hh_pos, h1mx2_hi]
  have hξx_ge : c_b * b ≤ ‖ξ - x‖ := by
    have := norm_sub_norm_le ξ x; rw [hξ_n] at this; linarith
  have hh_lo : c_h_lo * b ≤ h := by
    have hsq : (c_b * b) ^ 2 ≤ ‖ξ - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hξx_ge 2
    have hlt : c_b ^ 2 * b ^ 2 < 2 * C_b * h * b := by
      rw [mul_pow] at hsq; exact lt_of_le_of_lt hsq hξx_sq_lt
    have hdiv : c_b ^ 2 * b < 2 * C_b * h := by nlinarith [hb]
    dsimp only [c_h_lo]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hc_b, hC_b] : 0 < 2 * C_b)]
    linarith
  have hξx_le : ‖ξ - x‖ ≤ Real.sqrt (2 * C_b * b * h) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith
  let d₀ : ℝ := ‖ξ - W_phi w_ext ϕ t‖
  have hd₀_le : d₀ ≤ (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) * Real.sqrt (b * h) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub ξ x (W_phi w_ext ϕ t)
    have hb_le_bh : b ≤ Real.sqrt (1 / c_h_lo) * Real.sqrt (b * h) := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [Real.le_sqrt hb.le (by positivity)]
      have : b ≤ (1 / c_h_lo) * h := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc_h_lo]; linarith
      nlinarith [hb]
    calc d₀ ≤ ‖ξ - x‖ + ‖x - W_phi w_ext ϕ t‖ := htri
      _ ≤ Real.sqrt (2 * C_b * b * h) + C_b * b := add_le_add hξx_le hxW
      _ = Real.sqrt (2 * C_b) * Real.sqrt (b * h) + C_b * b := by
          rw [show 2 * C_b * b * h = (2 * C_b) * (b * h) by ring, Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt (2 * C_b) * Real.sqrt (b * h) + C_b * (Real.sqrt (1 / c_h_lo) * Real.sqrt (b * h)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_le_bh (by linarith))
      _ = (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) * Real.sqrt (b * h) := by ring
  -- Locate crossing `s` with `|s| ≤ (2π / c_65) * d₀`.
  obtain ⟨ζ_m, hζ_m, θ₀, hζ_eq, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T t)
  have hθ₀_Icc : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
  have hC_d0_nn : 0 ≤ C_d0 := by dsimp only [C_d0]; positivity
  have hcr := crossing_exists_unique A P hr₁_lt hR hw_d hw_T hϕ hζ_m hζ_eq.symm hmarg
    (mem_sphere_zero_iff_norm.mpr hξ_n) (by
      rw [norm_sub_rev]
      have hsq_le : Real.sqrt b ≤ d_lim_target / (C_d0 + 1) := by
        have h1 : b ≤ (d_lim_target / (C_d0 + 1)) ^ 2 := hb_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (div_nonneg hd_lim_pos.le (by linarith))] at this
      have hbd : d₀ ≤ C_d0 * Real.sqrt b := by
        calc d₀ ≤ Real.sqrt (2 * C_b * b * h) + C_b * b := (norm_sub_le_norm_sub_add_norm_sub ξ x _).trans (add_le_add hξx_le hxW)
          _ ≤ Real.sqrt (2 * C_b * A.H_max) * Real.sqrt b + C_b * Real.sqrt b := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_b_ge hC_b_pos.le)
              rw [show 2 * C_b * b * h = (2 * C_b * h) * b by ring, Real.sqrt_mul (by positivity)]
              exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
          _ = C_d0 * Real.sqrt b := by dsimp only [C_d0]; ring
      calc d₀ ≤ C_d0 * Real.sqrt b := hbd
        _ ≤ (C_d0 + 1) * (d_lim_target / (C_d0 + 1)) := mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by linarith)
        _ = d_lim_target := by field_simp [(by linarith : C_d0 + 1 ≠ 0)]
        _ ≤ P.δ_gap := min_le_left _ _)
  obtain ⟨s, hs_Icc, hcross, hs_bd⟩ := hcr.2.2 (by
    rw [norm_sub_rev]
    have hsq_le : Real.sqrt b ≤ d_lim_target / (C_d0 + 1) := by
      have h1 : b ≤ (d_lim_target / (C_d0 + 1)) ^ 2 := hb_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (div_nonneg hd_lim_pos.le (by linarith))] at this
    have hbd : d₀ ≤ C_d0 * Real.sqrt b := by
      calc d₀ ≤ Real.sqrt (2 * C_b * b * h) + C_b * b := (norm_sub_le_norm_sub_add_norm_sub ξ x _).trans (add_le_add hξx_le hxW)
        _ ≤ Real.sqrt (2 * C_b * A.H_max) * Real.sqrt b + C_b * Real.sqrt b := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_b_ge hC_b_pos.le)
            rw [show 2 * C_b * b * h = (2 * C_b * h) * b by ring, Real.sqrt_mul (by positivity)]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
        _ = C_d0 * Real.sqrt b := by dsimp only [C_d0]; ring
    calc d₀ ≤ C_d0 * Real.sqrt b := hbd
      _ ≤ (C_d0 + 1) * (d_lim_target / (C_d0 + 1)) := mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by linarith)
      _ = d_lim_target := by field_simp [(by linarith : C_d0 + 1 ≠ 0)]
      _ ≤ (A.c_65 / (2 * Real.pi)) * P.r_arc_c := min_le_right _ _)
  -- Transport `(ξ, h)` from `t` to `t + s` to get a center with weight `a_j`.
  have htr := transport_cusp C hp hsep hc (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc) A.hH_max (exp_I_mul_mem_T t)
    (by rw [← hζ_eq]; exact A.hG_rc ζ_m hζ_m θ₀ hθ₀_Icc)
    (A.hh_bij_rc ζ_m hζ_m θ₀ hθ₀_Icc)
    (by rw [← hζ_eq]; exact A.hh_comm_rc ζ_m hζ_m θ₀ hθ₀_Icc)
    (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1)
    Hcusp ((abs_le.mpr hs_Icc).trans P.hr_arc_le_s2)
  obtain ⟨_, a_j, hcusp_j, hlog_j⟩ := htr
  dsimp only at hcross
  rw [show Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
    Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at hcusp_j
  rw [hcross] at hcusp_j
  -- Shift `t + s` modulo `2π` into `[0, 2π)`.
  let t_j : ℝ := (t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have ht_j_mem : t_j ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    dsimp only [t_j]
    have h1 := Int.floor_le ((t + s) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((t + s) / (2 * Real.pi))
    have h2p : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    constructor
    · linarith [(le_div_iff₀ h2p).mp h1]
    · linarith [(div_lt_iff₀ h2p).mp h2]
  have hcenter_j : IsCenter C w_ext ϕ t_j a_j := by
    unfold IsCenter
    have hexp_eq : Complex.exp (Complex.I * (t_j : ℂ)) = Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) := by
      dsimp only [t_j]
      rw [show Complex.I * (((t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * ((t + s : ℝ) : ℂ) + ((-⌊(t + s) / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hW_eq : W_phi w_ext ϕ t_j = W_phi w_ext ϕ (t + s) := by
      dsimp only [W_phi]; rw [hexp_eq]; congr 2
      have hper := hϕ.1.int_mul (-⌊(t + s) / (2 * Real.pi)⌋) (t + s)
      simpa [t_j, sub_eq_add_neg] using hper
    rw [hexp_eq, hW_eq]; exact hcusp_j
  have hcd_tj : circDist t t_j ≤ C_d * Real.sqrt (b * h) := by
    have hcd_eq : circDist t t_j = circDist t (t + s) := by
      dsimp only [circDist, t_j]
      rw [show Complex.I * (((t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * ((t + s : ℝ) : ℂ) + ((-⌊(t + s) / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hcd_eq]
    calc circDist t (t + s) ≤ |s| := by simpa using circDist_le_abs t (t + s)
      _ ≤ (2 * Real.pi / A.c_65) * d₀ := by rwa [norm_sub_rev] at hs_bd
      _ ≤ C_d * Real.sqrt (b * h) := by
          dsimp only [C_d]
          calc (2 * Real.pi / A.c_65) * d₀
              ≤ (2 * Real.pi / A.c_65) * ((Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) * Real.sqrt (b * h)) :=
                mul_le_mul_of_nonneg_left hd₀_le (div_nonneg (by linarith [Real.pi_pos]) A.hc_65.le)
            _ = (2 * Real.pi / A.c_65 * (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo))) * Real.sqrt (b * h) := by ring
            _ ≤ (2 * Real.pi / A.c_65 * (Real.sqrt (2 * C_b) + C_b * Real.sqrt (1 / c_h_lo)) + 1) * Real.sqrt (b * h) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hlog_bd : |Real.log (a_j / h)| ≤ 1 := by
    have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h) ≤ K_tr / (c_h_lo * b) := by
      have h1 : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h) ≤ K_tr / h := by
        rw [show A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h) =
          (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / h by ring]
        exact div_le_div_of_nonneg_right (le_max_left _ _) hh_pos.le
      exact h1.trans (div_le_div_of_nonneg_left hK_tr_pos.le (mul_pos hc_h_lo hb) hh_lo)
    have hlog_le : Real.log (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h)) ≤ Real.log (K_tr / (c_h_lo * b)) :=
      Real.log_le_log (div_pos (mul_pos (by linarith [A.hK₂]) (Real.sqrt_pos.mpr (by positivity))) (by linarith)) harg
    have hlog_pos : 0 < Real.log (K_tr / (c_h_lo * b)) := by
      apply Real.log_pos; rw [one_lt_div (mul_pos hc_h_lo hb)]
      linarith [hh_lo, hh_le, hK_tr_geH, A.hH_max]
    have hss : |s| ≤ C_s * Real.sqrt b := by
      calc |s| ≤ (2 * Real.pi / A.c_65) * d₀ := by rwa [norm_sub_rev] at hs_bd
        _ ≤ (2 * Real.pi / A.c_65) * (C_d0 * Real.sqrt b) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith [Real.pi_pos]) A.hc_65.le)
            calc d₀ ≤ Real.sqrt (2 * C_b * b * h) + C_b * b := (norm_sub_le_norm_sub_add_norm_sub ξ x _).trans (add_le_add hξx_le hxW)
              _ ≤ Real.sqrt (2 * C_b * A.H_max) * Real.sqrt b + C_b * Real.sqrt b := by
                  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_b_ge hC_b_pos.le)
                  rw [show 2 * C_b * b * h = (2 * C_b * h) * b by ring, Real.sqrt_mul (by positivity)]
                  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
              _ = C_d0 * Real.sqrt b := by dsimp only [C_d0]; ring
        _ = C_s * Real.sqrt b := by dsimp only [C_s]; ring
    calc |Real.log (a_j / h)| ≤ C_tr * |s| * Real.log (K_tr / (c_h_lo * b)) :=
          hlog_j.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      _ ≤ C_tr * C_s * Real.sqrt b * Real.log (K_tr / (c_h_lo * b)) := by
          have := mul_le_mul_of_nonneg_left hss hC_tr.le
          exact mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
      _ ≤ 1 := hb_l' b hb (hb_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haj_lo : Real.exp (-1) * h ≤ a_j := by
    have := (Real.exp_le_exp.mpr (abs_le.mp hlog_bd).1)
    rw [Real.exp_log (div_pos hcusp_j.2.1 hh_pos)] at this
    rwa [le_div_iff₀ hh_pos] at this
  have haj_hi : a_j ≤ Real.exp 1 * h := by
    have := (Real.exp_le_exp.mpr (abs_le.mp hlog_bd).2)
    rw [Real.exp_log (div_pos hcusp_j.2.1 hh_pos)] at this
    rwa [div_le_iff₀ hh_pos] at this
  refine ⟨t_j, a_j, ht_j_mem, hcenter_j,
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hh_pos.le).trans haj_lo,
    haj_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le),
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hb.le).trans hh_lo,
    hcd_tj, ?_⟩
  -- Prove eq. (6.8): `horoHeight ξ h x ≤ C_h * (a_j * b / (b + circDist t t_j)^2)`.
  have hY_eq : horoHeight ξ h x = h * (1 - ‖x‖ ^ 2) / ‖ξ - x‖ ^ 2 := rfl
  have hd_le_tri : circDist t t_j ≤ C_d * Real.sqrt (b * h) := hcd_tj
  have hnum_le : h * (1 - ‖x‖ ^ 2) ≤ 2 * C_b * C_a * (a_j * b) := by
    have hh_le_a : h ≤ C_a * a_j := by
      have h1 : h ≤ Real.exp 1 * a_j := by
        have := mul_le_mul_of_nonneg_left haj_lo (Real.exp_pos 1).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        exact this
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hcusp_j.2.1.le)
    calc h * (1 - ‖x‖ ^ 2) ≤ (C_a * a_j) * (2 * C_b * b) :=
          mul_le_mul hh_le_a h1mx2_hi (by linarith [h1mx2_lo, mul_pos hc_b hb]) (mul_nonneg hC_a_pos.le hcusp_j.2.1.le)
      _ = 2 * C_b * C_a * (a_j * b) := by ring
  have hden_le : b + circDist t t_j ≤ C_den * ‖ξ - x‖ := by
    have hb_le' : b ≤ (1 / c_b) * ‖ξ - x‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc_b]; linarith
    have hd₀_le' : d₀ ≤ (1 + C_b / c_b) * ‖ξ - x‖ := by
      calc d₀ ≤ ‖ξ - x‖ + ‖x - W_phi w_ext ϕ t‖ := norm_sub_le_norm_sub_add_norm_sub ξ x _
        _ ≤ ‖ξ - x‖ + C_b * b := add_le_add le_rfl hxW
        _ ≤ ‖ξ - x‖ + C_b * ((1 / c_b) * ‖ξ - x‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_le' (by linarith))
        _ = (1 + C_b / c_b) * ‖ξ - x‖ := by ring
    have hcd_le' : circDist t t_j ≤ (2 * Real.pi / A.c_65) * d₀ := by
      have hcd_eq : circDist t t_j = circDist t (t + s) := by
        dsimp only [circDist, t_j]
        rw [show Complex.I * (((t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * ((t + s : ℝ) : ℂ) + ((-⌊(t + s) / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hcd_eq]
      exact (circDist_le_abs t (t + s)).trans (by simpa [norm_sub_rev] using hs_bd)
    calc b + circDist t t_j
        ≤ (1 / c_b) * ‖ξ - x‖ + (2 * Real.pi / A.c_65) * ((1 + C_b / c_b) * ‖ξ - x‖) :=
          add_le_add hb_le' (hcd_le'.trans (mul_le_mul_of_nonneg_left hd₀_le' (div_nonneg (by linarith [Real.pi_pos]) A.hc_65.le)))
      _ = C_den * ‖ξ - x‖ := by dsimp only [C_den]; ring
  rw [hY_eq, div_le_iff₀ (sq_pos_of_pos hξx_pos)]
  have hden_sq : (b + circDist t t_j) ^ 2 ≤ C_den ^ 2 * ‖ξ - x‖ ^ 2 := by
    have := pow_le_pow_left₀ (by linarith [hb, circDist_nonneg t t_j]) hden_le 2; rwa [mul_pow] at this
  have hb_cd_pos : 0 < b + circDist t t_j := by linarith [circDist_nonneg t t_j]
  calc h * (1 - ‖x‖ ^ 2) ≤ 2 * C_b * C_a * (a_j * b) := hnum_le
    _ = C_h * (a_j * b / (b + circDist t t_j) ^ 2) * ((b + circDist t t_j) ^ 2 / C_den ^ 2) := by
        dsimp only [C_h]; field_simp [hb_cd_pos.ne', hC_den.ne']
    _ ≤ C_h * (a_j * b / (b + circDist t t_j) ^ 2) * ‖ξ - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hC_den)).mpr (by linarith [hden_sq]))
          (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hcusp_j.2.1.le hb.le) (sq_nonneg _)))

/-! ### 4. Corollary 6.3: good-angle set of normalized measure at least `3/4` -/

/-- **Corollary 6.3**: for sufficiently small `d > 0`, outside a subset of `[0, 2π)` of Lebesgue
measure at most `(1/4) * (2π)`, the point `x` from `A.h66` (phase `ϕ = 0`) satisfies
`sSup {horoHeight ... x} ≤ B_63`, and its projection `C.π (e^{it}) 0 x` stays uniformly bounded
and separated from every finite puncture. -/
theorem cor_6_3 {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T) :
    ∃ (d_63 B_63 M_63 : ℝ), 0 < d_63 ∧ 1 < B_63 ∧ 0 < M_63 ∧
      ∀ d : ℝ, 0 < d → d ≤ d_63 →
      ∃ bad : Set ℝ, bad ⊆ Ico (0 : ℝ) (2 * Real.pi) ∧
        volume bad ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) ∧
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ bad →
          ∃ ζ_m ∈ A.centers, ∃ θ ∈ Icc (-A.r_arc) A.r_arc,
            ζ_m * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) ∧
            let ζ := Complex.exp (Complex.I * (t : ℂ))
            let z := ((1 - d : ℝ) : ℂ) * ζ
            ∃ x ∈ U,
              A.F_rc ζ_m θ (angleParam (angleOf ζ z)) x = w_ext z ∧
              A.c_66 * d ≤ 1 - ‖x‖ ∧ 1 - ‖x‖ ≤ A.C_66 * d ∧ ‖x - w_ext ζ‖ ≤ A.C_66 * d ∧
              sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x} ≤ B_63 ∧
              ‖C.π ζ 0 x‖ ≤ M_63 ∧
              ∀ s ∈ punctureSet V c₀ i₀ ζ 0, M_63⁻¹ ≤ ‖C.π ζ 0 x - s‖ := by
  obtain ⟨c_67, hc_67, hsep67⟩ := center_separation A P hr₁_lt hR hw_d hw_T
  obtain ⟨b₀, c_a, C_a, C_h, C_d, hb₀, hc_a, hC_a, hC_h, hC_d, h68⟩ :=
    height_near_center A P hr₁_lt hR hw_d hw_T A.hc_66 A.hC_66
  let C_cnt : ℝ := 2 * Real.pi / c_67 + A.H_max
  have hC_cnt : 0 < C_cnt := by have := A.hH_max; positivity
  let C_shell : ℝ := 3 * Real.pi * C_cnt * Real.sqrt (2 * C_h)
  have hC_shell : 0 < C_shell := by positivity
  let C_tot : ℝ := 4 * C_shell * Real.sqrt C_h
  have hC_tot : 0 < C_tot := by positivity
  let B_63 : ℝ := max 2 (C_tot / ((1 / 4 : ℝ) * (2 * Real.pi)) + 1)
  have hB_gt1 : 1 < B_63 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let d_63 : ℝ := min A.d₀ b₀
  have hd_63 : 0 < d_63 := lt_min A.hd₀ hb₀
  let M_63 : ℝ := Real.exp (A.C_63 * (1 + B_63)) + 1
  have hM_63 : 0 < M_63 := by positivity
  refine ⟨d_63, B_63, M_63, hd_63, hB_gt1, hM_63, fun d hd hd_le => ?_⟩
  have hϕ0 := zero_isAllowedPhase (le_of_lt P.hκ₀)
  -- For every `t ∈ [0, 2π)`, choose a canonical chart and point `x_of t` from `A.h66`.
  have hx_ex : ∀ t : ℝ, ∃ (ζ_m : ℂ) (θ : ℝ) (x : ℂ),
      ζ_m ∈ A.centers ∧ θ ∈ Icc (-A.r_arc) A.r_arc ∧
      ζ_m * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) ∧
      x ∈ U ∧ A.F_rc ζ_m θ (angleParam (angleOf (Complex.exp (Complex.I * (t : ℂ)))
        (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) x =
        w_ext (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∧
      A.c_66 * d ≤ 1 - ‖x‖ ∧ 1 - ‖x‖ ≤ A.C_66 * d ∧ ‖x - w_ext (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ A.C_66 * d := by
    intro t
    obtain ⟨ζ_m, hζ_m, θ, hθ, heq⟩ := A.hcover _ (exp_I_mul_mem_T t)
    have hθI : θ ∈ Icc (-A.r_arc) A.r_arc := abs_le.mp hθ.le
    obtain ⟨x, hxU, hfx, hlo, hhi, hd_x⟩ := A.h66 ζ_m hζ_m θ hθI d hd (hd_le.trans (min_le_left _ _))
    rw [heq] at hfx hd_x
    exact ⟨ζ_m, θ, x, hζ_m, hθI, heq, hxU, hfx, hlo, hhi, hd_x⟩
  choose ζ_of θ_of x_of hζ_of hθ_of heq_of hxU_of hfx_of hlo_of hhi_of hd_of using hx_ex
  have hB_pos : 0 < B_63 := by linarith [hB_gt1]
  have hsq_inv_two_pow : ∀ k : ℕ, Real.sqrt (((2 : ℝ)⁻¹) ^ k) = (Real.sqrt 2)⁻¹ ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) k), ih, Real.sqrt_inv]
  -- Define `bad` as the set of `t ∈ [0, 2π)` where some primitive cusp has height `> B_63` at `x_of t`.
  let bad : Set ℝ := {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
    ∃ ξ h, IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t : ℂ))) 0) ξ h ∧ B_63 < horoHeight ξ h (x_of t)}
  refine ⟨bad, fun _ ht => ht.1, ?_, ?_⟩
  · -- Cover `bad` by finitely many dyadic shells of centers of weight `a_j ∈ [u_k, 2 * u_k)`.
    let u₀ : ℝ := B_63 * d / C_h
    have hu₀ : 0 < u₀ := by positivity
    let K_max : ℕ := ⌈A.H_max / u₀⌉₊ + 1
    let u_k : ℕ → ℝ := fun k => u₀ * (2 : ℝ) ^ k
    let shell : ℕ → Set ℝ := fun k =>
      {s ∈ Ico (0 : ℝ) (2 * Real.pi) | ∃ a, IsCenter C w_ext (fun _ => 0) s a ∧ u_k k ≤ a ∧ a < 2 * u_k k}
    have hshell_fin : ∀ k : ℕ, (shell k).Finite ∧ ((shell k).ncard : ℝ) ≤ C_cnt / u_k k := fun k =>
      center_shell_finite_and_card hc_67 A.hH_max (by positivity)
        (fun t _ a ha => (A.hhoroball _ (exp_I_mul_mem_T t)).2.1 _ _ ha)
        (fun hne h1 h2 => hsep67 hϕ0 hne h1 h2)
    let rad_k : ℕ → ℝ := fun k => (Real.pi / 2) * Real.sqrt (2 * C_h * u_k k * d / B_63)
    let cover_pt : ℝ → ℝ → Set ℝ := fun s r =>
      Icc (s - r) (s + r) ∪ Icc (s + 2 * Real.pi - r) (s + 2 * Real.pi + r) ∪
      Icc (s - 2 * Real.pi - r) (s - 2 * Real.pi + r)
    have hcover_meas : ∀ s r : ℝ, 0 ≤ r → volume (cover_pt s r) ≤ ENNReal.ofReal (6 * r) := fun s r hr => by
      have h1 : volume (Icc (s - r) (s + r)) = ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h2 : volume (Icc (s + 2 * Real.pi - r) (s + 2 * Real.pi + r)) = ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h3 : volume (Icc (s - 2 * Real.pi - r) (s - 2 * Real.pi + r)) = ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Icc]; congr 1; ring
      calc volume (cover_pt s r)
          ≤ volume (Icc (s - r) (s + r) ∪ Icc (s + 2 * Real.pi - r) (s + 2 * Real.pi + r)) +
            volume (Icc (s - 2 * Real.pi - r) (s - 2 * Real.pi + r)) := measure_union_le _ _
        _ ≤ volume (Icc (s - r) (s + r)) + volume (Icc (s + 2 * Real.pi - r) (s + 2 * Real.pi + r)) +
            volume (Icc (s - 2 * Real.pi - r) (s - 2 * Real.pi + r)) := add_le_add (measure_union_le _ _) le_rfl
        _ = ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r) := by rw [h1, h2, h3]
        _ = ENNReal.ofReal (6 * r) := by rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    have hbad_sub : bad ⊆ ⋃ k ∈ Finset.range K_max, ⋃ s ∈ (hshell_fin k).1.toFinset, cover_pt s (rad_k k) := by
      intro t ⟨htI, ξ, h, Hcusp, hY_gt⟩
      have hxW : ‖x_of t - W_phi w_ext (fun _ => 0) t‖ ≤ A.C_66 * d := by
        simpa [W_phi] using hd_of t
      obtain ⟨t_j, a_j, htjI, hcent, hca_lo, _, hcb_lo, _, hY_bd⟩ :=
        h68 hϕ0 hd (hd_le.trans (min_le_right _ _)) (hxU_of t) (hlo_of t) (hhi_of t) hxW Hcusp
          (hB_gt1.trans hY_gt)
      have haj_lo : u₀ ≤ a_j := by
        have hY_lt : B_63 < C_h * (a_j * d / (d + circDist t t_j) ^ 2) := hY_gt.trans_le hY_bd
        have hden_ge : d ^ 2 ≤ (d + circDist t t_j) ^ 2 :=
          pow_le_pow_left₀ hd.le (by linarith [circDist_nonneg t t_j]) 2
        have hfrac : a_j * d / (d + circDist t t_j) ^ 2 ≤ a_j / d := by
          calc a_j * d / (d + circDist t t_j) ^ 2
              ≤ a_j * d / d ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hcent.2.1.le hd.le) (sq_pos_of_pos hd) hden_ge
            _ = a_j / d := by field_simp [hd.ne']
        have hB_le : B_63 ≤ C_h * (a_j / d) := hY_lt.le.trans (mul_le_mul_of_nonneg_left hfrac hC_h.le)
        dsimp only [u₀]; rw [div_le_iff₀ hC_h]
        calc B_63 * d ≤ C_h * (a_j / d) * d := mul_le_mul_of_nonneg_right hB_le hd.le
          _ = a_j * C_h := by field_simp [hd.ne']
      -- Find dyadic index `k < K_max` with `u_k k ≤ a_j < 2 * u_k k`.
      let k : ℕ := Nat.log 2 ⌊a_j / u₀⌋₊
      have hfloor_pos : 1 ≤ ⌊a_j / u₀⌋₊ := Nat.one_le_floor_iff (a_j / u₀) |>.mpr ((one_le_div hu₀).mpr haj_lo)
      have huk_lo : u_k k ≤ a_j := by
        have hpow : (2 : ℕ) ^ k ≤ ⌊a_j / u₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
        have hpow_r : (2 : ℝ) ^ k ≤ a_j / u₀ :=
          (by exact_mod_cast hpow : (2 : ℝ) ^ k ≤ (⌊a_j / u₀⌋₊ : ℝ)).trans (Nat.floor_le (div_nonneg hcent.2.1.le hu₀.le))
        dsimp only [u_k]; rw [mul_comm]; exact (le_div_iff₀ hu₀).mp hpow_r
      have huk_hi : a_j < 2 * u_k k := by
        have hpow : ⌊a_j / u₀⌋₊ < (2 : ℕ) ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hlt_r : a_j / u₀ < (2 : ℝ) ^ (k + 1) :=
          (Nat.lt_floor_add_one (a_j / u₀)).trans_le (by exact_mod_cast hpow)
        dsimp only [u_k]; rw [pow_succ'] at hlt_r; linarith [(div_lt_iff₀ hu₀).mp hlt_r]
      have hk_lt : k < K_max := by
        have haj_H : a_j ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t_j)).2.1 _ _ hcent
        have hle_fl : ⌊a_j / u₀⌋₊ ≤ ⌈A.H_max / u₀⌉₊ := by
          exact_mod_cast (Nat.floor_le (div_nonneg hcent.2.1.le hu₀.le)).trans
            ((div_le_div_of_nonneg_right haj_H hu₀.le).trans (Nat.le_ceil _))
        have hlog_le : k ≤ ⌊a_j / u₀⌋₊ := Nat.log_le_self 2 _
        omega
      have hcd_le : circDist t t_j ≤ Real.sqrt (2 * C_h * u_k k * d / B_63) := by
        have h1 : B_63 < C_h * (a_j * d / (d + circDist t t_j) ^ 2) := hY_gt.trans_le hY_bd
        have h2 : circDist t t_j ^ 2 ≤ (d + circDist t t_j) ^ 2 :=
          pow_le_pow_left₀ (circDist_nonneg t t_j) (by linarith) 2
        have h3 : B_63 * circDist t t_j ^ 2 ≤ C_h * (a_j * d) := by
          have h1' : B_63 < C_h * (a_j * d) / (d + circDist t t_j) ^ 2 := by
            simpa only [mul_div_assoc] using h1
          have hmul := (lt_div_iff₀ (sq_pos_of_pos (by linarith [circDist_nonneg t t_j] : 0 < d + circDist t t_j))).mp h1'
          have hBpos : 0 < B_63 := by linarith [hB_gt1]
          exact (mul_le_mul_of_nonneg_left h2 hBpos.le).trans hmul.le
        have hBpos : 0 < B_63 := by linarith [hB_gt1]
        rw [Real.le_sqrt (circDist_nonneg t t_j) (by positivity), le_div_iff₀ hBpos]
        calc circDist t t_j ^ 2 * B_63 = B_63 * circDist t t_j ^ 2 := mul_comm _ _
          _ ≤ C_h * (a_j * d) := h3
          _ ≤ C_h * (2 * u_k k * d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huk_hi.le hd.le) hC_h.le
          _ = 2 * C_h * u_k k * d := by ring
      have hin_cov : t ∈ cover_pt t_j (rad_k k) := by
        have hdiff_bd : |t - t_j| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [htI.1, htjI.2], by linarith [htjI.1, htI.2]⟩
        dsimp only [cover_pt]
        by_cases h1 : |t - t_j| ≤ Real.pi
        · left; left
          have h := (abs_le_pi_div_two_mul_circDist h1).trans (mul_le_mul_of_nonneg_left hcd_le (by positivity))
          have habs : -rad_k k ≤ t - t_j ∧ t - t_j ≤ rad_k k := abs_le.mp h
          exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
        · push Not at h1
          rcases le_or_gt t t_j with hle | hgt
          · right
            have h' : |(t + 2 * Real.pi) - t_j| ≤ Real.pi := by
              rw [abs_le]; constructor
              · linarith [htI.1, htjI.2]
              · have hlt : -(t - t_j) > Real.pi := by rwa [abs_of_nonpos (sub_nonpos.mpr hle)] at h1
                linarith
            have hcd_eq : circDist (t + 2 * Real.pi) t_j = circDist t t_j := by
              dsimp only [circDist]; congr 2
              rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            have h := (abs_le_pi_div_two_mul_circDist h').trans (mul_le_mul_of_nonneg_left (hcd_eq ▸ hcd_le) (by positivity))
            have habs : -rad_k k ≤ t + 2 * Real.pi - t_j ∧ t + 2 * Real.pi - t_j ≤ rad_k k := abs_le.mp h
            exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
          · left; right
            have h' : |(t - 2 * Real.pi) - t_j| ≤ Real.pi := by
              rw [abs_le]; constructor
              · have hlt : t - t_j > Real.pi := by rwa [abs_of_pos (sub_pos.mpr hgt)] at h1
                linarith
              · linarith [htjI.1, htI.2]
            have hcd_eq : circDist (t - 2 * Real.pi) t_j = circDist t t_j := by
              dsimp only [circDist]; congr 2
              rw [show Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) - 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
            have h := (abs_le_pi_div_two_mul_circDist h').trans (mul_le_mul_of_nonneg_left (hcd_eq ▸ hcd_le) (by positivity))
            have habs : -rad_k k ≤ t - 2 * Real.pi - t_j ∧ t - 2 * Real.pi - t_j ≤ rad_k k := abs_le.mp h
            exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt,
        mem_iUnion₂.mpr ⟨t_j, (hshell_fin k).1.mem_toFinset.mpr ⟨htjI, a_j, hcent, huk_lo, huk_hi⟩, hin_cov⟩⟩
    -- Bound outer measure via `measure_biUnion_finset_le`.
    calc volume bad
        ≤ ∑ k ∈ Finset.range K_max, ∑ s ∈ (hshell_fin k).1.toFinset, volume (cover_pt s (rad_k k)) :=
          (measure_mono hbad_sub).trans ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _))
      _ ≤ ∑ k ∈ Finset.range K_max, ∑ _s ∈ (hshell_fin k).1.toFinset, ENNReal.ofReal (6 * rad_k k) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => hcover_meas s (rad_k k) (by positivity)
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ∑ k ∈ Finset.range K_max, ((hshell_fin k).1.toFinset.card : ENNReal) * ENNReal.ofReal (6 * rad_k k)
              = ENNReal.ofReal (∑ k ∈ Finset.range K_max, ((hshell_fin k).1.toFinset.card : ℝ) * (6 * rad_k k)) := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hterm : ∀ k : ℕ, ((hshell_fin k).1.toFinset.card : ℝ) * (6 * rad_k k) ≤
                    (C_shell * Real.sqrt C_h / B_63) * (Real.sqrt 2)⁻¹ ^ k := fun k => by
                  have hcard_le : ((hshell_fin k).1.toFinset.card : ℝ) ≤ C_cnt / u_k k := by
                    rw [← Set.ncard_eq_toFinset_card _ (hshell_fin k).1]; exact (hshell_fin k).2
                  have hrad_nn : 0 ≤ 6 * rad_k k := by
                    dsimp only [rad_k]
                    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num)) (Real.sqrt_nonneg _))
                  calc ((hshell_fin k).1.toFinset.card : ℝ) * (6 * rad_k k)
                      ≤ (C_cnt / u_k k) * (6 * rad_k k) := mul_le_mul_of_nonneg_right hcard_le hrad_nn
                    _ = C_shell * (Real.sqrt (u_k k * d / B_63) / u_k k) := by
                        dsimp only [rad_k, C_shell]
                        rw [show 2 * C_h * u_k k * d / B_63 = (2 * C_h) * (u_k k * d / B_63) by ring,
                          Real.sqrt_mul (by positivity)]
                        ring
                    _ = C_shell * Real.sqrt (d / (B_63 * u_k k)) := by
                        congr 1
                        have huk_pos : 0 < u_k k := by positivity
                        have hBpos : 0 < B_63 := by linarith [hB_gt1]
                        rw [Real.sqrt_div (by positivity), Real.sqrt_div hd.le,
                          Real.sqrt_mul (by positivity), Real.sqrt_mul hBpos.le]
                        field_simp [(Real.sqrt_pos.mpr huk_pos).ne', (Real.sqrt_pos.mpr hBpos).ne']
                        exact (Real.sq_sqrt huk_pos.le).symm ▸ by ring
                    _ = (C_shell * Real.sqrt C_h / B_63) * (Real.sqrt 2)⁻¹ ^ k := by
                        have hd_eq : d / (B_63 * u_k k) = (C_h / B_63 ^ 2) * ((2 : ℝ)⁻¹) ^ k := by
                          dsimp only [u_k, u₀]
                          rw [inv_pow]
                          field_simp [hC_h.ne', (by linarith [hB_gt1] : B_63 ≠ 0), hd.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
                        rw [hd_eq, Real.sqrt_mul (by positivity), Real.sqrt_div hC_h.le,
                          Real.sqrt_sq hB_pos.le, hsq_inv_two_pow k]; ring
                have hgeom : ∑ k ∈ Finset.range K_max, (Real.sqrt 2)⁻¹ ^ k ≤ 4 := by
                  let r : ℝ := (Real.sqrt 2)⁻¹
                  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
                  have hr_le : r ≤ 3 / 4 := by
                    dsimp only [r]
                    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
                    rw [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num, Real.le_sqrt (by norm_num) (by norm_num)]
                    norm_num
                  have hr_lt1 : r < 1 := by linarith
                  rw [geom_sum_eq hr_lt1.ne]
                  calc (r ^ K_max - 1) / (r - 1) = (1 - r ^ K_max) / (1 - r) := by
                        field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]; ring
                    _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K_max]) (by linarith)
                    _ ≤ 1 / (1 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
                    _ = 4 := by norm_num
                calc ∑ k ∈ Finset.range K_max, ((hshell_fin k).1.toFinset.card : ℝ) * (6 * rad_k k)
                    ≤ ∑ k ∈ Finset.range K_max, (C_shell * Real.sqrt C_h / B_63) * (Real.sqrt 2)⁻¹ ^ k :=
                      Finset.sum_le_sum fun k _ => hterm k
                  _ = (C_shell * Real.sqrt C_h / B_63) * ∑ k ∈ Finset.range K_max, (Real.sqrt 2)⁻¹ ^ k :=
                      (Finset.mul_sum _ _ _).symm
                  _ ≤ (C_shell * Real.sqrt C_h / B_63) * 4 :=
                      mul_le_mul_of_nonneg_left hgeom (by positivity)
                  _ = C_tot / B_63 := by dsimp only [C_tot]; ring
                  _ ≤ (1 / 4 : ℝ) * (2 * Real.pi) := by
                      have hB_ge : C_tot / ((1 / 4 : ℝ) * (2 * Real.pi)) ≤ B_63 :=
                        (by linarith : C_tot / ((1 / 4 : ℝ) * (2 * Real.pi)) ≤ C_tot / ((1 / 4 : ℝ) * (2 * Real.pi)) + 1).trans (le_max_right _ _)
                      rw [div_le_iff₀ (by linarith [hB_gt1] : 0 < B_63)]
                      have := (div_le_iff₀ (by positivity : 0 < (1 / 4 : ℝ) * (2 * Real.pi))).mp hB_ge
                      linarith
  · -- Good-angle pointwise consequence via `A.hhoroball` eq. (6.3).
    intro t htI hgood
    have hnot : ¬ ∃ ξ h, IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t : ℂ))) 0) ξ h ∧ B_63 < horoHeight ξ h (x_of t) :=
      fun h => hgood ⟨htI, h⟩
    have hsup_le : sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t : ℂ))) 0) ξ h ∧
        y = horoHeight ξ h (x_of t)} ≤ B_63 := by
      refine csSup_le ?_ ?_
      · obtain ⟨ξ, h, hc_⟩ := (A.hhoroball _ (exp_I_mul_mem_T t)).1
        exact ⟨horoHeight ξ h (x_of t), ξ, h, hc_, rfl⟩
      · rintro _ ⟨ξ, h, hc_, rfl⟩
        exact not_lt.mp fun hlt => hnot ⟨ξ, h, hc_, hlt⟩
    have h63 := (A.hhoroball _ (exp_I_mul_mem_T t)).2.2.2.2 (x_of t) (hxU_of t)
    have hlog_le : Real.log (2 + ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t)‖ +
        ∑ s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
          ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹) ≤ A.C_63 * (1 + B_63) :=
      h63.trans (mul_le_mul_of_nonneg_left (by linarith) A.hC_63.le)
    have hsum_le : 2 + ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t)‖ +
        ∑ s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
          ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹ ≤ Real.exp (A.C_63 * (1 + B_63)) := by
      have hpos : 0 < 2 + ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t)‖ +
          ∑ s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
            ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹ := by
        have hsnn : 0 ≤ ∑ s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
            ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹ :=
          Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
        linarith [norm_nonneg (C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t))]
      exact (Real.log_le_iff_le_exp hpos).mp hlog_le
    refine ⟨ζ_of t, hζ_of t, θ_of t, hθ_of t, heq_of t, x_of t, hxU_of t, hfx_of t,
      hlo_of t, hhi_of t, hd_of t, hsup_le, ?_, ?_⟩
    · have hsnn : 0 ≤ ∑ s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
          ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹ :=
        Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
      dsimp only [M_63]; linarith
    · intro s hs
      have hsm : s ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset :=
        (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.mem_toFinset.mpr hs
      have hle_s : ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖⁻¹ ≤ M_63 := by
        have h1 := Finset.single_le_sum (fun s' _ => inv_nonneg.mpr (norm_nonneg (C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s'))) hsm
        dsimp only [M_63]; linarith [norm_nonneg (C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t))]
      have hne_s : ‖C.π (Complex.exp (Complex.I * (t : ℂ))) 0 (x_of t) - s‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq =>
          (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).avoids (x_of t) (hxU_of t) (heq ▸ hs))
      exact (inv_le_comm₀ hM_63 (lt_of_le_of_ne (norm_nonneg _) hne_s.symm)).mpr hle_s

end Boundary12
