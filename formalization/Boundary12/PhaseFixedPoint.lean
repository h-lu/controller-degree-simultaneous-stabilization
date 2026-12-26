module

public import Boundary12.WidthBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 8.1 (Lemma 8.2, eqs. 8.6–8.7): Herglotz rational displacement `P`,
uniform disk, derivative, inner-disk, and outward-collar bounds, conjugation
symmetry for odd phases, contraction via subdivided linear phase interpolation,
and `C^1` fixed point `ϕ_*` together with the smooth even width `B_sm`. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

/-! ### 1. Herglotz rational function and elementary kernel estimates -/

/-- The Herglotz rational function of (8.6) with center angles `t_vec`. -/
def herglotzP {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (τ : ℝ) (t_vec : Fin W.n_c → ℝ) (z : ℂ) : ℂ :=
  (τ : ℂ) * ((η : ℂ) + ∑ j : Fin W.n_c, ((W.ℓ j : ℂ) ^ 2) *
    ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) /
     (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z)))

/-- The width function `B` of (8.2) evaluated at arbitrary center angles `t_vec`. -/
def herglotzB {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) : ℝ :=
  η + ∑ j : Fin W.n_c, (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2

private theorem norm_one_sub_damp_sq {w : ℂ} (hw : ‖w‖ = 1) (ℓ : ℝ) :
    ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖ ^ 2 = ℓ ^ 2 + (1 - ℓ) * ‖1 - w‖ ^ 2 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have h1 : ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖ ^ 2 = (1 - (1 - ℓ) * w.re) ^ 2 + ((1 - ℓ) * w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]; ring
  have h2 : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
  rw [h1, h2]; linear_combination -ℓ * (1 - ℓ) * hw2

private theorem norm_one_sub_damp_bounds {w : ℂ} (hw : ‖w‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ_h : ℓ ≤ 1 / 2) :
    (1 / 2 : ℝ) * (ℓ + ‖1 - w‖) ≤ ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖ ∧
    ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖ ≤ ℓ + ‖1 - w‖ := by
  constructor
  · have hsq : ((1 / 2 : ℝ) * (ℓ + ‖1 - w‖)) ^ 2 ≤ ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖ ^ 2 := by
      rw [norm_one_sub_damp_sq hw ℓ]
      nlinarith [sq_nonneg (ℓ - ‖1 - w‖), sq_nonneg ‖1 - w‖, hℓ, hℓ_h]
    nlinarith [norm_nonneg (1 - ((1 - ℓ : ℝ) : ℂ) * w), norm_nonneg (1 - w), hℓ]
  · calc ‖1 - ((1 - ℓ : ℝ) : ℂ) * w‖
        = ‖(ℓ : ℂ) + ((1 - ℓ : ℝ) : ℂ) * (1 - w)‖ := by congr 1; push_cast; ring
      _ ≤ ‖(ℓ : ℂ)‖ + ‖((1 - ℓ : ℝ) : ℂ) * (1 - w)‖ := norm_add_le _ _
      _ = ℓ + (1 - ℓ) * ‖1 - w‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hℓ.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ ℓ + ‖1 - w‖ := by nlinarith [norm_nonneg (1 - w), hℓ]

private theorem re_herglotz_kernel_bounds {w : ℂ} (hw : ‖w‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ_h : ℓ ≤ 1 / 2) :
    let u := ((1 - ℓ : ℝ) : ℂ) * w
    ℓ / (ℓ + ‖1 - w‖) ^ 2 ≤ ((1 + u) / (1 - u)).re ∧
    ((1 + u) / (1 - u)).re ≤ 8 * ℓ / (ℓ + ‖1 - w‖) ^ 2 := by
  intro u
  have hbd := norm_one_sub_damp_bounds hw hℓ hℓ_h
  have hne : 1 - u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hbd.1, norm_nonneg (1 - w)])
  have hre_eq : ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
    have h1 : (1 + u) / (1 - u) = ((1 + u) * conj (1 - u)) / (‖1 - u‖ ^ 2 : ℝ) := by
      rw [div_eq_div_iff hne (by exact_mod_cast (pow_pos (norm_pos_iff.mpr hne) 2).ne')]
      have hns : (1 - u) * conj (1 - u) = (‖1 - u‖ ^ 2 : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, mul_comm (conj (1 - u)) (1 - u), hns]
    rw [h1, Complex.div_ofReal_re]
    congr 1
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hnum : 1 - ‖u‖ ^ 2 = ℓ * (2 - ℓ) := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw, mul_one]; ring
  rw [hre_eq, hnum]
  have hden_pos : 0 < ‖1 - u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  have hD_pos : 0 < ℓ + ‖1 - w‖ := by linarith [norm_nonneg (1 - w)]
  constructor
  · calc ℓ / (ℓ + ‖1 - w‖) ^ 2
        ≤ (ℓ * (2 - ℓ)) / (ℓ + ‖1 - w‖) ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_pos_of_pos hD_pos).le
      _ ≤ (ℓ * (2 - ℓ)) / ‖1 - u‖ ^ 2 := div_le_div_of_nonneg_left (by nlinarith) hden_pos
          (pow_le_pow_left₀ (norm_nonneg _) hbd.2 2)
  · have hlo_sq : (ℓ + ‖1 - w‖) ^ 2 / 4 ≤ ‖1 - u‖ ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hbd.1 2; linarith
    calc (ℓ * (2 - ℓ)) / ‖1 - u‖ ^ 2
        ≤ (2 * ℓ) / ‖1 - u‖ ^ 2 := div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
      _ ≤ (2 * ℓ) / ((ℓ + ‖1 - w‖) ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo_sq
      _ = 8 * ℓ / (ℓ + ‖1 - w‖) ^ 2 := by field_simp [hD_pos.ne']; ring

private theorem norm_one_sub_conj_exp_mul (t s : ℝ) :
    ‖1 - conj (Complex.exp (Complex.I * (s : ℂ))) * Complex.exp (Complex.I * (t : ℂ))‖ = circDist t s := by
  have he : conj (Complex.exp (Complex.I * (s : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) / Complex.exp (Complex.I * (s : ℂ)) := by
    rw [div_eq_mul_inv, mul_comm]; congr 1
    rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [Complex.conj_I]
  rw [he, show 1 - Complex.exp (Complex.I * (t : ℂ)) / Complex.exp (Complex.I * (s : ℂ)) =
    (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) / Complex.exp (Complex.I * (s : ℂ)) by
      field_simp [Complex.exp_ne_zero], norm_div, norm_exp_I_mul, div_one, norm_sub_rev]
  rfl

private theorem norm_conj_exp_mul (s : ℝ) :
    ‖conj (Complex.exp (Complex.I * (s : ℂ)))‖ = 1 := by
  rw [Complex.norm_conj, norm_exp_I_mul]

private theorem norm_exp_conj_exp (t s : ℝ) :
    ‖conj (Complex.exp (Complex.I * (s : ℂ))) * Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [norm_mul, norm_conj_exp_mul, norm_exp_I_mul, mul_one]

private theorem ell_pos_of_width {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (j : Fin W.n_c) :
    0 < W.ℓ j ∧ η ≤ W.ℓ j := by
  have hT_ge1 : 1 ≤ W.T_val j := by
    rw [W.hT_def j, Real.le_sqrt (by norm_num) (div_nonneg (hη.le.trans (W.ha0_ge j)) hη.le), one_pow]
    exact (one_le_div hη).mpr (W.ha0_ge j)
  rw [W.hℓ_def j]
  exact ⟨mul_pos hη (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hT_ge1)),
    le_mul_of_one_le_right hη.le (Real.one_le_sqrt.mpr hT_ge1)⟩

private theorem ell_conj_eq {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) (j : Fin W.n_c) :
    W.ℓ (W.conj_perm j) = W.ℓ j := by
  rw [W.hℓ_def, W.hℓ_def, W.hT_def, W.hT_def, W.hconj_a]

private theorem ell_le_quarter_bound {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (j : Fin W.n_c) :
    W.ℓ j ≤ A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
  rw [W.hℓ_def j]
  have hT_hi : W.T_val j ≤ Real.sqrt (A.H_max / η) := by
    rw [W.hT_def j]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (W.ha0_le j) hη.le)
  have h1 : Real.sqrt (W.T_val j) ≤ (A.H_max / η) ^ ((1 : ℝ) / 4) := by
    have heq : Real.sqrt (Real.sqrt (A.H_max / η)) = (A.H_max / η) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg A.hH_max.le hη.le)]; norm_num
    exact (Real.sqrt_le_sqrt hT_hi).trans_eq heq
  calc η * Real.sqrt (W.T_val j) ≤ η * (A.H_max / η) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 hη.le
    _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
        rw [Real.div_rpow A.hH_max.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le]
        have hpow : η * η ^ (-((1 : ℝ) / 4)) = η ^ ((3 : ℝ) / 4) := by
          calc η * η ^ (-((1 : ℝ) / 4)) = η ^ (1 : ℝ) * η ^ (-((1 : ℝ) / 4)) := by rw [Real.rpow_one]
            _ = η ^ ((1 : ℝ) + -((1 : ℝ) / 4)) := (Real.rpow_add hη _ _).symm
            _ = η ^ ((3 : ℝ) / 4) := by norm_num
        calc η * (A.H_max ^ ((1 : ℝ) / 4) * η ^ (-((1 : ℝ) / 4)))
            = A.H_max ^ ((1 : ℝ) / 4) * (η * η ^ (-((1 : ℝ) / 4))) := by ring
          _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by rw [hpow]

/-! ### 2. Analytic properties, bounds, and conjugation symmetry of `herglotzP` -/

private theorem hasDerivAt_exp_I_mul (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) (Complex.I * ((1 : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  exact h1.cexp.congr_deriv (by simp [mul_comm])

private theorem tendsto_finset_sum_complex {n : ℕ} (s : Finset (Fin n))
    (f : ℕ → Fin n → ℂ) (g : Fin n → ℂ)
    (h : ∀ i ∈ s, Tendsto (fun k => f k i) atTop (𝓝 (g i))) :
    Tendsto (fun k => ∑ i ∈ s, f k i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

/-- Exact derivative formula for `herglotzP`. -/
theorem hasDerivAt_herglotzP {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (τ : ℝ) (t_vec : Fin W.n_c → ℝ) {z : ℂ}
    (hne : ∀ j : Fin W.n_c,
      1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z ≠ 0) :
    HasDerivAt (herglotzP W τ t_vec)
      ((τ : ℂ) * ∑ j : Fin W.n_c,
        (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) /
        (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) ^ 2) z := by
  have hterm : ∀ j : Fin W.n_c,
      HasDerivAt (fun w => ((W.ℓ j : ℂ) ^ 2) *
        ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * w) /
         (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * w)))
        ((2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) /
         (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) ^ 2) z := fun j => by
    let α : ℂ := ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))
    have hnum : HasDerivAt (fun w : ℂ => 1 + α * w) α z := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) + α * w) (0 + α * 1) z :=
        (hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).const_mul α)
      simpa only [zero_add, mul_one] using h1
    have hden : HasDerivAt (fun w : ℂ => 1 - α * w) (-α) z := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - α * w) (0 - α * 1) z :=
        (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul α)
      simpa only [zero_sub, mul_one] using h1
    have hq := (hnum.div hden (hne j)).const_mul ((W.ℓ j : ℂ) ^ 2)
    refine hq.congr_deriv ?_
    have hne' : 1 - α * z ≠ 0 := hne j
    have hq_alg : (α * (1 - α * z) - (1 + α * z) * (-α)) / (1 - α * z) ^ 2 = 2 * α / (1 - α * z) ^ 2 := by
      congr 1; ring
    rw [hq_alg, show ((W.ℓ j : ℂ) ^ 2) * (2 * α / (1 - α * z) ^ 2) =
      (2 * ((W.ℓ j : ℂ) ^ 2) * α) / (1 - α * z) ^ 2 by ring]
    dsimp only [α]; ring
  have hsum : HasDerivAt (fun w => ∑ j : Fin W.n_c, ((W.ℓ j : ℂ) ^ 2) *
      ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * w) /
       (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * w)))
      (∑ j : Fin W.n_c,
        (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) /
        (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) ^ 2) z := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    exact this
  have htot := ((hasDerivAt_const z (η : ℂ)).add hsum).const_mul (τ : ℂ)
  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

/-- Conjugation symmetry of `herglotzP` when `t_vec` is paired by `W.conj_perm`. -/
theorem herglotzP_conj {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (τ : ℝ) {t_vec : Fin W.n_c → ℝ}
    (hconj : ∀ j, Complex.exp (Complex.I * (t_vec (W.conj_perm j) : ℂ)) =
      conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) (z : ℂ) :
    herglotzP W τ t_vec (conj z) = conj (herglotzP W τ t_vec z) := by
  dsimp only [herglotzP]
  simp only [map_mul, map_add, map_sum, map_pow, map_div₀, map_sub, map_one,
    Complex.conj_ofReal, Complex.conj_conj]
  congr 1; congr 1
  refine (Equiv.sum_comp W.conj_perm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [ell_conj_eq W j, hconj j, Complex.conj_conj]

/-- Real part, disk norm, derivative, outward-collar, and inner-disk bounds (eq. 8.7). -/
theorem herglotzP_bounds {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (W : WidthData A P η) (hℓ_h : ∀ j, W.ℓ j ≤ 1 / 2)
    {τ : ℝ} (hτ : 0 < τ) {ϕ : ℝ → ℝ} (hϕ : IsAllowedPhase P.κ₀ ϕ) (hbd : ∀ t, |ϕ t| ≤ Real.sqrt η) :
    let t_vec := W.t_phi ϕ
    let P_fn := herglotzP W τ t_vec
    let B := herglotzB W t_vec
    let c_ext := W.c_D / 8
    let r_nb := W.c_D * η / 16
    let Ω : Set ℂ := ball 0 1 ∪ ⋃ (t : ℝ) (s ∈ Icc (0 : ℝ) (1 + c_ext * B t)),
      ball ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) r_nb
    IsOpen Ω ∧
    DifferentiableOn ℂ P_fn Ω ∧
    (∀ t : ℝ, τ * B t ≤ (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ∧
      (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ≤ 8 * τ * B t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, ‖P_fn z‖ ≤ τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4)) ∧
    (∀ z ∈ Ω, ‖deriv P_fn z‖ ≤ 32 * τ * W.C_sum2) ∧
    (∀ r_b : ℝ, 0 ≤ r_b → r_b < 1 → ∀ z ∈ closedBall (0 : ℂ) r_b,
      ‖P_fn z‖ ≤ τ * (1 + 2 * W.C_sum0 / (1 - r_b)) * η) := by
  intro t_vec P_fn B c_ext r_nb Ω
  have hB_spec := W.hB_bounds ϕ hϕ hbd
  have hℓ_p : ∀ j, 0 < W.ℓ j ∧ η ≤ W.ℓ j := fun j => ell_pos_of_width hη W j
  have hΩ_open : IsOpen Ω :=
    isOpen_ball.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)
  have hden_ne_Ω : ∀ z ∈ Ω, ∀ j : Fin W.n_c,
      1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z ≠ 0 := by
    intro z hz j
    rcases hz with hzD | hzC
    · refine norm_ne_zero_iff.mp (ne_of_gt ?_)
      have h1 : ‖((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
          norm_conj_exp_mul, mul_one]
        nlinarith [mem_ball_zero_iff.mp hzD, (hℓ_p j).1, hℓ_h j, norm_nonneg z]
      have htri := norm_sub_norm_le (1 : ℂ)
        (((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z)
      rw [norm_one] at htri; linarith
    · obtain ⟨t, s, ⟨hs0, hs1⟩, hz_b⟩ := by
        simpa only [mem_iUnion, exists_prop] using hzC
      let ζ := Complex.exp (Complex.I * (t : ℂ))
      let α := ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))
      have hα_le : ‖α‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
          norm_conj_exp_mul, mul_one]; linarith [(hℓ_p j).1]
      have hD_pos : 0 < W.ℓ j + circDist t (t_vec j) := by linarith [(hℓ_p j).1, circDist_nonneg t (t_vec j)]
      by_cases hle1 : s ≤ 1
      · have hdist : ‖z - (s : ℂ) * ζ‖ < r_nb := by simpa [mem_ball, dist_eq_norm] using hz_b
        have h1 : ‖α * ((s : ℂ) * ζ)‖ ≤ 1 - W.ℓ j := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
            norm_conj_exp_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0, norm_exp_I_mul, mul_one]
          nlinarith [(hℓ_p j).1, hℓ_h j]
        have hr_lt : r_nb < W.ℓ j := by
          dsimp only [r_nb]
          have h2 := hB_spec.2.1 (t_vec j) j
          rw [circDist_self, add_zero] at h2
          have h3 : W.c_D * η ≤ W.ℓ j :=
            (mul_le_mul_of_nonneg_left (hB_spec.1 (t_vec j)).1 W.hc_D.le).trans h2
          have hpos : 0 < W.c_D * η := mul_pos W.hc_D hη
          linarith
        have htri1 := norm_sub_norm_le (1 : ℂ) (α * z)
        have htri2 := norm_add_le (α * ((s : ℂ) * ζ)) (α * (z - (s : ℂ) * ζ))
        have hmul_eq : α * ((s : ℂ) * ζ) + α * (z - (s : ℂ) * ζ) = α * z := by ring
        rw [hmul_eq] at htri2
        have hnm : ‖α * (z - (s : ℂ) * ζ)‖ = ‖α‖ * ‖z - (s : ℂ) * ζ‖ := norm_mul _ _
        rw [norm_one] at htri1
        refine norm_ne_zero_iff.mp (ne_of_gt ?_)
        change 0 < ‖1 - α * z‖
        have hprod : ‖α‖ * ‖z - (s : ℂ) * ζ‖ ≤ ‖z - (s : ℂ) * ζ‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hα_le
        linarith
      · push Not at hle1
        have h1_ζ : (1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j)) ≤ ‖1 - α * ζ‖ := by
          rw [show α * ζ = ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * ζ) by
            dsimp only [α]; ring]
          have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).1
          rwa [norm_one_sub_conj_exp_mul] at this
        have hdz : ‖z - ζ‖ ≤ (3 / 16 : ℝ) * (W.ℓ j + circDist t (t_vec j)) := by
          have h1 : ‖z - (s : ℂ) * ζ‖ < r_nb := by simpa [mem_ball, dist_eq_norm] using hz_b
          have h2 : ‖(s : ℂ) * ζ - ζ‖ = s - 1 := by
            rw [show (s : ℂ) * ζ - ζ = ((s - 1 : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_exp_I_mul, mul_one]
          have h3 := norm_sub_le_norm_sub_add_norm_sub z ((s : ℂ) * ζ) ζ
          have hB_le : W.c_D * B t ≤ W.ℓ j + circDist t (t_vec j) := hB_spec.2.1 t j
          have hη_le_B : η ≤ B t := (hB_spec.1 t).1
          dsimp only [c_ext, r_nb] at hs1 h1 ⊢
          nlinarith [W.hc_D]
        have htri := norm_sub_norm_le (1 - α * ζ) (α * (z - ζ))
        rw [show (1 - α * ζ) - α * (z - ζ) = 1 - α * z by ring, norm_mul] at htri
        refine norm_ne_zero_iff.mp (ne_of_gt ?_)
        nlinarith [norm_nonneg (z - ζ)]
  have hP_diff : DifferentiableOn ℂ P_fn Ω := fun z hz => by
    exact (hasDerivAt_herglotzP W τ t_vec (hden_ne_Ω z hz)).differentiableAt.differentiableWithinAt
  have hP_re : ∀ t : ℝ, τ * B t ≤ (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ∧
      (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ≤ 8 * τ * B t := fun t => by
    have heq : (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re =
        τ * (η + ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 *
          ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * Complex.exp (Complex.I * (t : ℂ)))) /
           (1 - ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * Complex.exp (Complex.I * (t : ℂ))))).re) := by
      dsimp only [P_fn, herglotzP]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.ofReal_re, Complex.re_sum]
      congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((W.ℓ j : ℂ) ^ 2) = (((W.ℓ j) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [mul_assoc]
    rw [heq]
    constructor
    · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)) hτ.le
      have hk := (re_herglotz_kernel_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).1
      rw [norm_one_sub_conj_exp_mul] at hk
      calc (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2
          = (W.ℓ j) ^ 2 * (W.ℓ j / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    · rw [show 8 * τ * B t = τ * (8 * B t) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hτ.le
      dsimp only [B, herglotzB]
      rw [mul_add, Finset.mul_sum]
      refine add_le_add (by linarith) (Finset.sum_le_sum fun j _ => ?_)
      have hk := (re_herglotz_kernel_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).2
      rw [norm_one_sub_conj_exp_mul] at hk
      calc _ ≤ (W.ℓ j) ^ 2 * (8 * W.ℓ j / (W.ℓ j + circDist t (t_vec j)) ^ 2) :=
            mul_le_mul_of_nonneg_left hk (sq_nonneg _)
        _ = 8 * ((W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by ring
  have hP_T : ∀ z : ℂ, ‖z‖ = 1 → ‖P_fn z‖ ≤ τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4) := by
    intro z hz
    have hze : z = Complex.exp (Complex.I * (z.arg : ℂ)) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul, mul_comm] at this; exact this.symm
    rw [hze]
    let t := z.arg
    calc ‖P_fn (Complex.exp (Complex.I * (t : ℂ)))‖
        = τ * ‖(η : ℂ) + ∑ j : Fin W.n_c, ((W.ℓ j : ℂ) ^ 2) *
            ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * Complex.exp (Complex.I * (t : ℂ)))) /
             (1 - ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * Complex.exp (Complex.I * (t : ℂ)))))‖ := by
          dsimp only [P_fn, herglotzP]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
          simp only [mul_assoc]
      _ ≤ τ * (η + ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 * (4 / (W.ℓ j + circDist t (t_vec j)))) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hτ.le
          · rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hℓ_p j).1.le, norm_div]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hnum : ‖1 + ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) *
                Complex.exp (Complex.I * (t : ℂ)))‖ ≤ 2 := by
              calc _ ≤ ‖(1 : ℂ)‖ + ‖((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) *
                      Complex.exp (Complex.I * (t : ℂ)))‖ := norm_add_le _ _
                _ = 1 + (1 - W.ℓ j) := by
                    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
                      norm_exp_conj_exp, mul_one]
                _ ≤ 2 := by linarith [(hℓ_p j).1]
            have hden : (1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j)) ≤
                ‖1 - ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ)))‖ := by
              have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).1
              rwa [norm_one_sub_conj_exp_mul] at this
            have hDpos : 0 < W.ℓ j + circDist t (t_vec j) := by linarith [(hℓ_p j).1, circDist_nonneg t (t_vec j)]
            calc _ ≤ 2 / ((1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j))) :=
                  div_le_div₀ (by norm_num) hnum (by positivity) hden
              _ = 4 / (W.ℓ j + circDist t (t_vec j)) := by field_simp [hDpos.ne']; ring
      _ ≤ τ * (η ^ ((3 : ℝ) / 4) + 4 * (W.C_sum1 * η ^ ((3 : ℝ) / 4))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hτ.le
          · calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
              _ ≤ η ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_ge hη hη_le (by norm_num)
          · have h1 := W.hsum1 ϕ hϕ hbd t
            calc ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 * (4 / (W.ℓ j + circDist t (t_vec j)))
                = 4 * ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ ≤ 4 * (W.C_sum1 * η ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4) := by ring
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ Ω := fun z hz => by
    by_cases hlt : ‖z‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · have h1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt hlt)
      refine Or.inr ?_
      rw [mem_iUnion]; refine ⟨z.arg, ?_⟩
      rw [mem_iUnion]; refine ⟨1, ?_⟩
      have hBt : 0 ≤ B z.arg := hη.le.trans (hB_spec.1 z.arg).1
      rw [mem_iUnion]; refine ⟨⟨by norm_num, by dsimp only [c_ext]; linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩
      have hze : (1 : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rw [h1, Complex.ofReal_one, one_mul, mul_comm] at this
        simpa only [one_mul] using this
      rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num, hze]
      exact mem_ball_self (by have := W.hc_D; positivity)
  have hP_diff_cl : DiffContOnCl ℂ P_fn (closedBall (0 : ℂ) 1) :=
    ⟨hP_diff.mono hcb_sub, hP_diff.continuousOn.mono (by rwa [closure_closedBall])⟩
  have hP_disk : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P_fn z‖ ≤ τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4) :=
    fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hP_diff_cl
      (fun w hw => hP_T w (by rw [frontier_closedBall (0 : ℂ) (by norm_num)] at hw; simpa [mem_sphere_zero_iff_norm] using hw))
      (by rwa [closure_closedBall])
  have hdP_T : ∀ z : ℂ, ‖z‖ = 1 → ‖deriv P_fn z‖ ≤ 8 * τ * W.C_sum2 := by
    intro z hz
    have hzΩ : z ∈ Ω := hcb_sub (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hz))
    rw [(hasDerivAt_herglotzP W τ t_vec (hden_ne_Ω z hzΩ)).deriv]
    let t := z.arg
    have hze : z = Complex.exp (Complex.I * (t : ℂ)) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul, mul_comm] at this; exact this.symm
    rw [hze, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    calc τ * ‖∑ j : Fin W.n_c,
            (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) /
            (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) ^ 2‖
        ≤ τ * ∑ j : Fin W.n_c, 8 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) hτ.le
          rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (hℓ_p j).1.le,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
            norm_conj_exp_mul, mul_one, norm_pow]
          have hden : (1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j)) ≤
              ‖1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) *
                Complex.exp (Complex.I * (t : ℂ))‖ := by
            rw [mul_assoc]
            have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).1
            rwa [norm_one_sub_conj_exp_mul] at this
          have hDpos : 0 < W.ℓ j + circDist t (t_vec j) := by linarith [(hℓ_p j).1, circDist_nonneg t (t_vec j)]
          calc 2 * (W.ℓ j) ^ 2 * (1 - W.ℓ j) / ‖_‖ ^ 2
              ≤ 2 * (W.ℓ j) ^ 2 / ((1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j))) ^ 2 :=
                div_le_div₀ (by positivity) (by nlinarith [(hℓ_p j).1, sq_nonneg (W.ℓ j)])
                  (by positivity) (pow_le_pow_left₀ (by positivity) hden 2)
            _ = 8 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by field_simp [hDpos.ne']; ring
      _ = 8 * τ * ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 8 * τ * W.C_sum2 := mul_le_mul_of_nonneg_left (W.hsum2 ϕ hϕ hbd t) (by positivity)
  have hdP_Ω : ∀ z ∈ Ω, ‖deriv P_fn z‖ ≤ 32 * τ * W.C_sum2 := by
    intro z hz
    have hd_diff : DifferentiableOn ℂ (deriv P_fn) Ω :=
      (hP_diff.analyticOnNhd hΩ_open).deriv.differentiableOn
    by_cases hzD : z ∈ closedBall (0 : ℂ) 1
    · have hd_cl : DiffContOnCl ℂ (deriv P_fn) (closedBall (0 : ℂ) 1) :=
        ⟨hd_diff.mono hcb_sub, hd_diff.continuousOn.mono (by rwa [closure_closedBall])⟩
      have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd_cl
        (fun w hw => hdP_T w (by rw [frontier_closedBall (0 : ℂ) (by norm_num)] at hw; simpa [mem_sphere_zero_iff_norm] using hw))
        (by rwa [closure_closedBall])
      linarith [mul_nonneg hτ.le W.hC_sum2.le]
    · rcases hz with hball | hcol
      · exact absurd (ball_subset_closedBall hball) hzD
      · obtain ⟨t, s, ⟨hs0, hs1⟩, hz_b⟩ := by simpa only [mem_iUnion, exists_prop] using hcol
        let ζ := Complex.exp (Complex.I * (t : ℂ))
        have hdz_le : ‖z - ζ‖ ≤ (3 / 16 : ℝ) * W.c_D * B t := by
          have h1 : ‖z - (s : ℂ) * ζ‖ < r_nb := by simpa [mem_ball, dist_eq_norm] using hz_b
          have h3 := norm_sub_le_norm_sub_add_norm_sub z ((s : ℂ) * ζ) ζ
          have h2 : ‖(s : ℂ) * ζ - ζ‖ = |s - 1| := by
            rw [show (s : ℂ) * ζ - ζ = ((s - 1 : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul, mul_one]
          have hBt : η ≤ B t := (hB_spec.1 t).1
          have hcs : |s - 1| ≤ c_ext * B t := by
            rw [abs_le]
            constructor
            · have hz_norm : 1 < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hzD)
              have hs_n : ‖(s : ℂ) * ζ‖ = s := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_exp_I_mul, mul_one]
              have htri := norm_sub_norm_le z ((s : ℂ) * ζ)
              rw [hs_n] at htri
              have h1' : ‖z - (s : ℂ) * ζ‖ < W.c_D * η / 16 := h1
              have hcB : W.c_D * η ≤ W.c_D * B t := mul_le_mul_of_nonneg_left hBt W.hc_D.le
              have hcB_nn : 0 ≤ W.c_D * B t := (mul_pos W.hc_D hη).le.trans hcB
              dsimp only [c_ext, r_nb]
              linarith
            · linarith
          dsimp only [c_ext, r_nb] at hcs h1 ⊢
          linarith [mul_le_mul_of_nonneg_left hBt W.hc_D.le]
        rw [(hasDerivAt_herglotzP W τ t_vec (hden_ne_Ω z (Or.inr hcol))).deriv,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        calc τ * ‖∑ j : Fin W.n_c,
                (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) /
                (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) ^ 2‖
            ≤ τ * ∑ j : Fin W.n_c, 32 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) hτ.le
              let α := ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ)))
              have hα_le : ‖α‖ ≤ 1 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
                  norm_conj_exp_mul, mul_one]; linarith [(hℓ_p j).1]
              have h1_ζ : (1 / 2 : ℝ) * (W.ℓ j + circDist t (t_vec j)) ≤ ‖1 - α * ζ‖ := by
                rw [show α * ζ = ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * ζ) by
                  dsimp only [α]; ring]
                have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (t_vec j)) (hℓ_p j).1 (hℓ_h j)).1
                rwa [norm_one_sub_conj_exp_mul] at this
              have hDpos : 0 < W.ℓ j + circDist t (t_vec j) := by linarith [(hℓ_p j).1, circDist_nonneg t (t_vec j)]
              have hden : (1 / 4 : ℝ) * (W.ℓ j + circDist t (t_vec j)) ≤ ‖1 - α * z‖ := by
                have htri := norm_sub_norm_le (1 - α * ζ) (α * (z - ζ))
                rw [show (1 - α * ζ) - α * (z - ζ) = 1 - α * z by ring, norm_mul] at htri
                have hprod : ‖α‖ * ‖z - ζ‖ ≤ ‖z - ζ‖ := mul_le_of_le_one_left (norm_nonneg _) hα_le
                have hBj : W.c_D * B t ≤ W.ℓ j + circDist t (t_vec j) := hB_spec.2.1 t j
                linarith
              rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
                Complex.norm_real, Real.norm_of_nonneg (hℓ_p j).1.le,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
                norm_conj_exp_mul, mul_one, norm_pow]
              calc 2 * (W.ℓ j) ^ 2 * (1 - W.ℓ j) / ‖1 - α * z‖ ^ 2
                  ≤ 2 * (W.ℓ j) ^ 2 / ((1 / 4 : ℝ) * (W.ℓ j + circDist t (t_vec j))) ^ 2 :=
                    div_le_div₀ (by positivity) (by nlinarith [(hℓ_p j).1, sq_nonneg (W.ℓ j)])
                      (by positivity) (pow_le_pow_left₀ (by positivity) hden 2)
                _ = 32 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2) := by field_simp [hDpos.ne']; ring
          _ = 32 * τ * ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 / (W.ℓ j + circDist t (t_vec j)) ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 32 * τ * W.C_sum2 := mul_le_mul_of_nonneg_left (W.hsum2 ϕ hϕ hbd t) (by positivity)
  have hP_inner : ∀ r_b : ℝ, 0 ≤ r_b → r_b < 1 → ∀ z ∈ closedBall (0 : ℂ) r_b,
      ‖P_fn z‖ ≤ τ * (1 + 2 * W.C_sum0 / (1 - r_b)) * η := fun r_b hr0 hr1 z hz => by
    have hzr : ‖z‖ ≤ r_b := mem_closedBall_zero_iff.mp hz
    dsimp only [P_fn, herglotzP]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    calc τ * ‖(η : ℂ) + ∑ j : Fin W.n_c, ((W.ℓ j : ℂ) ^ 2) *
            ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z) /
             (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z))‖
        ≤ τ * (η + ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 * (2 / (1 - r_b))) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hτ.le
          · rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hℓ_p j).1.le, norm_div]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hαz : ‖((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z‖ ≤ r_b := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hℓ_p j).1, hℓ_h j]),
                norm_conj_exp_mul, mul_one]
              nlinarith [(hℓ_p j).1, norm_nonneg z]
            have hnum : ‖1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z‖ ≤ 2 := by
              have := norm_add_le (1 : ℂ) (((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z)
              rw [norm_one] at this; linarith
            have hden : 1 - r_b ≤ ‖1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z‖ := by
              have := norm_sub_norm_le (1 : ℂ) (((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_vec j : ℂ))) * z)
              rw [norm_one] at this; linarith
            exact div_le_div₀ (by norm_num) hnum (by linarith) hden
      _ = τ * (η + (2 / (1 - r_b)) * ∑ j : Fin W.n_c, (W.ℓ j) ^ 2) := by
          rw [Finset.mul_sum]; congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ τ * (η + (2 / (1 - r_b)) * (W.C_sum0 * η)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left W.hsum0 (by positivity))) hτ.le
      _ = τ * (1 + 2 * W.C_sum0 / (1 - r_b)) * η := by ring
  exact ⟨hΩ_open, hP_diff, hP_re, hP_disk, hdP_Ω, hP_inner⟩

/-! ### 3. Fixed-point bundle and Lemma 8.2 -/

/-- Output data of Lemma 8.2 (eqs. 8.6–8.7) at a fixed point `ϕ_*`. -/
structure PhaseData {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A) (η : ℝ) (W : WidthData A P η) (τ : ℝ) where
  ϕ_star : ℝ → ℝ
  P_fn : ℂ → ℂ
  B_sm : ℝ → ℝ
  c_ext : ℝ
  r_nb : ℝ
  Ω : Set ℂ
  hc_ext : 0 < c_ext
  hr_nb : 0 < r_nb
  hΩ_open : IsOpen Ω
  hΩ_sub : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + c_ext * herglotzB W (W.t_phi ϕ_star) t),
    ball ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) r_nb ⊆ Ω
  hD_sub : closedBall (0 : ℂ) 1 ⊆ Ω
  hϕ_allowed : IsAllowedPhase P.κ₀ ϕ_star
  hϕ_bound : ∀ t : ℝ, |ϕ_star t| ≤ Real.sqrt η
  hϕ_odd : ∀ t : ℝ, ϕ_star (-t) = -ϕ_star t
  hP_eq : P_fn = herglotzP W τ (W.t_phi ϕ_star)
  hP_diff : DifferentiableOn ℂ P_fn Ω
  hP_real : ∀ z : ℂ, P_fn (conj z) = conj (P_fn z)
  hP_im_eq : ∀ t : ℝ, (P_fn (Complex.exp (Complex.I * (t : ℂ)))).im = ϕ_star t
  hP_re_bounds : ∀ t : ℝ,
    τ * herglotzB W (W.t_phi ϕ_star) t ≤ (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ∧
    (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re ≤ 8 * τ * herglotzB W (W.t_phi ϕ_star) t
  hP_disk_bound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P_fn z‖ ≤ τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4)
  hP_deriv_bound : ∀ z ∈ Ω, ‖deriv P_fn z‖ ≤ 32 * τ * W.C_sum2
  hP_inner_bound : ∀ r_b : ℝ, 0 ≤ r_b → r_b < 1 → ∀ z ∈ closedBall (0 : ℂ) r_b,
    ‖P_fn z‖ ≤ τ * (1 + 2 * W.C_sum0 / (1 - r_b)) * η
  -- Smooth even `2π`-periodic width `B_sm(t) = (P_fn (e^{it})).re / τ`
  hB_sm_eq : ∀ t : ℝ, B_sm t = (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re / τ
  hB_sm_smooth : ContDiff ℝ 2 B_sm
  hB_sm_even : ∀ t : ℝ, B_sm (-t) = B_sm t
  hB_sm_per : Function.Periodic B_sm (2 * Real.pi)
  hB_sm_comp : ∀ t : ℝ,
    herglotzB W (W.t_phi ϕ_star) t ≤ B_sm t ∧ B_sm t ≤ 8 * herglotzB W (W.t_phi ϕ_star) t
  hB_sm_deriv : ∀ t : ℝ, |deriv B_sm t| ≤ 32 * W.C_sum2

/-- **Lemma 8.2 (eqs. 8.6–8.7)**: for every sufficiently small fixed `τ > 0` (depending only
on `A.c_65`, `P.κ₀`, `W.C_sum2`, independent of `η`) and all small `η > 0`, the map
`ϕ ↦ Im P_ϕ|_T` has an odd `2π`-periodic `C^1` fixed point `ϕ_*` satisfying all bounds. -/
theorem exists_phaseData {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    {η₀ c_sep_T C_sum0 C_sum1 C_sum2 L_B C_B c_D C_84 : ℝ}
    (hC_sum1 : 0 < C_sum1) (hC_sum2 : 0 < C_sum2)
    (hW_ex : ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ W : WidthData A P η,
        W.c_sep_T = c_sep_T ∧ W.C_sum0 = C_sum0 ∧ W.C_sum1 = C_sum1 ∧
        W.C_sum2 = C_sum2 ∧ W.L_B = L_B ∧ W.C_B = C_B ∧ W.c_D = c_D ∧ W.C_84 = C_84) :
    ∃ τ₀ η₁ : ℝ, 0 < τ₀ ∧ 0 < η₁ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ η : ℝ, 0 < η → η ≤ min η₀ η₁ →
      ∀ W : WidthData A P η,
        W.C_sum1 = C_sum1 → W.C_sum2 = C_sum2 →
        Nonempty (PhaseData A P η W τ) := by
  let τ₀ : ℝ := min (A.c_65 / (128 * C_sum2)) (P.κ₀ / (8 * C_sum2))
  have hτ₀ : 0 < τ₀ := lt_min (by have := A.hc_65; positivity) (by have := P.hκ₀; positivity)
  let η₁ : ℝ := min 1 (min (P.κ₀ ^ 2) (min ((2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ ^ 2)
    ((τ₀ * (1 + 4 * C_sum1) + 1)⁻¹ ^ 4)))
  have hη₁ : 0 < η₁ := by have := A.hH_max; have := P.hκ₀; positivity
  refine ⟨τ₀, η₁, hτ₀, hη₁, fun τ hτ hτ_le η hη hη_le W hWC1 hWC2 => ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt_η_κ : Real.sqrt η ≤ P.κ₀ := by
    have h := hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq P.hκ₀.le] at this
  have hℓ_h : ∀ j : Fin W.n_c, W.ℓ j ≤ 1 / 2 := fun j => by
    have h1 := ell_le_quarter_bound hη W j
    have h2 : η ≤ (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ ^ 2 :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h3 : η ^ ((3 : ℝ) / 4) ≤ Real.sqrt η := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
    have h4 : Real.sqrt η ≤ (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by have := A.hH_max; positivity)] at this
    calc W.ℓ j ≤ A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := h1
      _ ≤ (A.H_max ^ ((1 : ℝ) / 4) + 1) * (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ :=
          mul_le_mul (by linarith) (h3.trans h4) (Real.rpow_nonneg hη.le _) (by have := A.hH_max; positivity)
      _ = 1 / 2 := by
          have hne : A.H_max ^ ((1 : ℝ) / 4) + 1 ≠ 0 := by have := A.hH_max; positivity
          rw [mul_inv, show (A.H_max ^ ((1 : ℝ) / 4) + 1) * (2⁻¹ * (A.H_max ^ ((1 : ℝ) / 4) + 1)⁻¹) =
            2⁻¹ * ((A.H_max ^ ((1 : ℝ) / 4) + 1) * (A.H_max ^ ((1 : ℝ) / 4) + 1)⁻¹) by ring,
            mul_inv_cancel₀ hne]; norm_num
  have hτ_bd_sqrt : τ * (1 + 4 * W.C_sum1) * η ^ ((3 : ℝ) / 4) ≤ Real.sqrt η := by
    have h1 : η ≤ (τ₀ * (1 + 4 * C_sum1) + 1)⁻¹ ^ 4 :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hq : η ^ ((1 : ℝ) / 4) ≤ (τ₀ * (1 + 4 * C_sum1) + 1)⁻¹ := by
      have hp := Real.rpow_le_rpow hη.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      simpa using hp
    have hsplit : η ^ ((3 : ℝ) / 4) = η ^ ((1 : ℝ) / 4) * Real.sqrt η := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη]; norm_num
    rw [hsplit, hWC1]
    have hfac : τ * (1 + 4 * C_sum1) * η ^ ((1 : ℝ) / 4) ≤ 1 := by
      calc τ * (1 + 4 * C_sum1) * η ^ ((1 : ℝ) / 4)
          ≤ (τ₀ * (1 + 4 * C_sum1) + 1) * (τ₀ * (1 + 4 * C_sum1) + 1)⁻¹ :=
            mul_le_mul (by nlinarith [hτ_le, hC_sum1]) hq (Real.rpow_nonneg hη.le _) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    nlinarith [Real.sqrt_nonneg η]
  have hτ_κ : 8 * τ * W.C_sum2 ≤ P.κ₀ := by
    rw [hWC2]
    have := hτ_le.trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 8 * C_sum2)).mp this
    linarith
  have hτ_lip : τ * (64 / A.c_65) * W.C_sum2 ≤ 1 / 2 := by
    rw [hWC2]
    have h1 := hτ_le.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 128 * C_sum2)).mp h1
    rw [show τ * (64 / A.c_65) * C_sum2 = (64 * τ * C_sum2) / A.c_65 by ring,
      div_le_iff₀ A.hc_65]
    linarith
  -- Allowed odd phase class `K`.
  let K : Set (ℝ → ℝ) := {ϕ | IsAllowedPhase P.κ₀ ϕ ∧ (∀ t, |ϕ t| ≤ Real.sqrt η) ∧ (∀ t, ϕ (-t) = -ϕ t)}
  have h0_mem : (fun _ : ℝ => (0 : ℝ)) ∈ K :=
    ⟨zero_isAllowedPhase P.hκ₀.le, fun _ => by simp [Real.sqrt_nonneg], fun _ => by simp⟩
  let Φ : (ℝ → ℝ) → (ℝ → ℝ) := fun ϕ t => (herglotzP W τ (W.t_phi ϕ) (Complex.exp (Complex.I * (t : ℂ)))).im
  -- `Φ` maps `K` into `K`!
  have hΦ_maps : ∀ ϕ ∈ K, Φ ϕ ∈ K := fun ϕ ⟨hϕ, hbd, hodd⟩ => by
    have hb := herglotzP_bounds hη hη1 W hℓ_h hτ hϕ hbd
    have hconj := herglotzP_conj W τ (W.hconj_phi ϕ hϕ hbd hodd)
    have hper : Function.Periodic (Φ ϕ) (2 * Real.pi) := fun t => by
      dsimp only [Φ]
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hder_e : ∀ t : ℝ, HasDerivAt (Φ ϕ)
        ((deriv (herglotzP W τ (W.t_phi ϕ)) (Complex.exp (Complex.I * (t : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).im) t := fun t => by
      have hexp := hasDerivAt_exp_I_mul t
      have hmem : Complex.exp (Complex.I * (t : ℂ)) ∈ ball 0 1 ∪
          ⋃ (t' : ℝ) (s ∈ Icc (0 : ℝ) (1 + W.c_D / 8 * herglotzB W (W.t_phi ϕ) t')),
            ball ((s : ℂ) * Complex.exp (Complex.I * (t' : ℂ))) (W.c_D * η / 16) := by
        refine Or.inr ?_
        rw [mem_iUnion]; refine ⟨t, ?_⟩
        rw [mem_iUnion]; refine ⟨1, ?_⟩
        have hBt : 0 ≤ herglotzB W (W.t_phi ϕ) t := hη.le.trans ((W.hB_bounds ϕ hϕ hbd).1 t).1
        rw [mem_iUnion]; refine ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩
        rw [Complex.ofReal_one, one_mul]
        exact mem_ball_self (by have := W.hc_D; positivity)
      have hP := (hb.2.1.differentiableAt (hb.1.mem_nhds hmem)).hasDerivAt.scomp (𝕜 := ℝ) t hexp
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hP).congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hcont_d : Continuous (deriv (Φ ϕ)) := by
      have heq : deriv (Φ ϕ) = fun (t : ℝ) =>
          (deriv (herglotzP W τ (W.t_phi ϕ)) (Complex.exp (Complex.I * (t : ℂ))) *
            (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).im := funext fun t => (hder_e t).deriv
      rw [heq]
      have hd_an := (hb.2.1.analyticOnNhd hb.1).deriv.differentiableOn.continuousOn
      exact Complex.continuous_im.comp ((hd_an.comp_continuous
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) fun t => by
          refine Or.inr ?_
          rw [mem_iUnion]; refine ⟨t, ?_⟩
          rw [mem_iUnion]; refine ⟨1, ?_⟩
          have hBt : 0 ≤ herglotzB W (W.t_phi ϕ) t := hη.le.trans ((W.hB_bounds ϕ hϕ hbd).1 t).1
          rw [mem_iUnion]; refine ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩
          rw [Complex.ofReal_one, one_mul]
          exact mem_ball_self (by have := W.hc_D; positivity)).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
    have hder_bd : ∀ t : ℝ, |deriv (Φ ϕ) t| ≤ P.κ₀ := fun t => by
      rw [(hder_e t).deriv]
      have hmem : Complex.exp (Complex.I * (t : ℂ)) ∈ ball 0 1 ∪
          ⋃ (t' : ℝ) (s ∈ Icc (0 : ℝ) (1 + W.c_D / 8 * herglotzB W (W.t_phi ϕ) t')),
            ball ((s : ℂ) * Complex.exp (Complex.I * (t' : ℂ))) (W.c_D * η / 16) := by
        refine Or.inr ?_
        rw [mem_iUnion]; refine ⟨t, ?_⟩
        rw [mem_iUnion]; refine ⟨1, ?_⟩
        have hBt : 0 ≤ herglotzB W (W.t_phi ϕ) t := hη.le.trans ((W.hB_bounds ϕ hϕ hbd).1 t).1
        rw [mem_iUnion]; refine ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩
        rw [Complex.ofReal_one, one_mul]
        exact mem_ball_self (by have := W.hc_D; positivity)
      have h1 := Complex.abs_im_le_norm (deriv (herglotzP W τ (W.t_phi ϕ)) (Complex.exp (Complex.I * (t : ℂ))) *
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))))
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exp_I_mul, mul_one] at h1
      -- Actually tighten to `8 * τ * W.C_sum2` on `T`:
      have hden_ne : ∀ j, 1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ j : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun j => norm_ne_zero_iff.mp (by
        have hlo := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (W.t_phi ϕ j))
          (ell_pos_of_width hη W j).1 (hℓ_h j)).1
        rw [norm_one_sub_conj_exp_mul] at hlo
        rw [mul_assoc]; linarith [(ell_pos_of_width hη W j).1, circDist_nonneg t (W.t_phi ϕ j)])
      have h8 : ‖deriv (herglotzP W τ (W.t_phi ϕ)) (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ 8 * τ * W.C_sum2 := by
        rw [(hasDerivAt_herglotzP W τ (W.t_phi ϕ) hden_ne).deriv,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        calc τ * ‖∑ j : Fin W.n_c,
                (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ j : ℂ)))) /
                (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ))) ^ 2‖
            ≤ τ * ∑ j : Fin W.n_c, 8 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi ϕ j)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) hτ.le
              have hℓp := ell_pos_of_width hη W j
              rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
                Complex.norm_real, Real.norm_of_nonneg hℓp.1.le,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [hℓp.1, hℓ_h j]),
                norm_conj_exp_mul, mul_one, norm_pow]
              have hlo : (1 / 2 : ℝ) * (W.ℓ j + circDist t (W.t_phi ϕ j)) ≤
                  ‖1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))‖ := by
                rw [mul_assoc]
                have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (W.t_phi ϕ j)) hℓp.1 (hℓ_h j)).1
                rwa [norm_one_sub_conj_exp_mul] at this
              have hDpos : 0 < W.ℓ j + circDist t (W.t_phi ϕ j) := by linarith [hℓp.1, circDist_nonneg t (W.t_phi ϕ j)]
              calc 2 * (W.ℓ j) ^ 2 * (1 - W.ℓ j) /
                    ‖1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ j : ℂ))) *
                      Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
                  ≤ 2 * (W.ℓ j) ^ 2 / ((1 / 2 : ℝ) * (W.ℓ j + circDist t (W.t_phi ϕ j))) ^ 2 :=
                    div_le_div₀ (by positivity) (by nlinarith [hℓp.1, sq_nonneg (W.ℓ j)])
                      (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
                _ = 8 * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi ϕ j)) ^ 2) := by field_simp [hDpos.ne']; ring
          _ = 8 * τ * ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi ϕ j)) ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 8 * τ * W.C_sum2 := mul_le_mul_of_nonneg_left (W.hsum2 ϕ hϕ hbd t) (by positivity)
      exact h1.trans (h8.trans hτ_κ)
    have hbd_Φ : ∀ t : ℝ, |Φ ϕ t| ≤ Real.sqrt η := fun t =>
      (Complex.abs_im_le_norm _).trans ((hb.2.2.2.1 _ (by simp)).trans hτ_bd_sqrt)
    refine ⟨⟨hper, fun t => (hder_e t).differentiableAt, hcont_d,
      fun t => (hbd_Φ t).trans hsqrt_η_κ, hder_bd⟩, hbd_Φ,
      fun t => by
        dsimp only [Φ]
        rw [show Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) by
          rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I], hconj, Complex.conj_im]⟩
  -- Contraction of `Φ` on `K` via finite subdivision of the linear interpolation `ϕ_s`.
  have hΦ_contract : ∀ ϕ₁ ∈ K, ∀ ϕ₂ ∈ K, ∀ M : ℝ, (∀ t, |ϕ₁ t - ϕ₂ t| ≤ M) →
      ∀ t : ℝ, |Φ ϕ₁ t - Φ ϕ₂ t| ≤ (1 / 2 : ℝ) * M := by
    intro ϕ₁ h₁ ϕ₂ h₂ M hM t
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    let N_step : ℕ := ⌈(16 / (A.c_65 * η)) * M⌉₊ + 1
    have hN_pos : (0 : ℝ) < N_step := Nat.cast_pos.mpr (by dsimp only [N_step]; omega)
    have hstep_le : (4 / A.c_65) * (M / N_step) ≤ η / 4 := by
      have hceil : (16 / (A.c_65 * η)) * M ≤ N_step :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(16 / (A.c_65 * η)) * M⌉₊ ≤ N_step))
      have h1 : (16 / A.c_65) * M ≤ η * N_step := by
        have := mul_le_mul_of_nonneg_left hceil hη.le
        have heq : η * (16 / (A.c_65 * η) * M) = (16 / A.c_65) * M := by field_simp [A.hc_65.ne', hη.ne']
        linarith
      rw [show (4 / A.c_65) * (M / N_step) = ((16 / A.c_65) * M) / (4 * N_step) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    let ψ : ℕ → ℝ → ℝ := fun k r => (1 - (k : ℝ) / N_step) * ϕ₁ r + ((k : ℝ) / N_step) * ϕ₂ r
    have hψ_mem : ∀ k ≤ N_step, ψ k ∈ K := fun k hk => by
      have hs0 : (0 : ℝ) ≤ (k : ℝ) / N_step := div_nonneg (Nat.cast_nonneg k) hN_pos.le
      have hs1 : (k : ℝ) / N_step ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hbd_ψ : ∀ r, |ψ k r| ≤ Real.sqrt η := fun r => by
        dsimp only [ψ]
        calc _ ≤ (1 - (k : ℝ) / N_step) * |ϕ₁ r| + ((k : ℝ) / N_step) * |ϕ₂ r| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
          _ ≤ (1 - (k : ℝ) / N_step) * Real.sqrt η + ((k : ℝ) / N_step) * Real.sqrt η :=
              add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 r) (by linarith))
                (mul_le_mul_of_nonneg_left (h₂.2.1 r) hs0)
          _ = Real.sqrt η := by ring
      have hderiv_ψ : ∀ r, deriv (ψ k) r =
          (1 - (k : ℝ) / N_step) * deriv ϕ₁ r + ((k : ℝ) / N_step) * deriv ϕ₂ r := fun r =>
        (((h₁.1.2.1 r).hasDerivAt.const_mul _).add
          ((h₂.1.2.1 r).hasDerivAt.const_mul _)).deriv
      refine ⟨⟨fun r => by dsimp only [ψ]; rw [h₁.1.1 r, h₂.1.1 r],
        fun r => ((h₁.1.2.1 r).const_mul _).add ((h₂.1.2.1 r).const_mul _),
        by rw [funext hderiv_ψ]; exact (continuous_const.mul h₁.1.2.2.1).add (continuous_const.mul h₂.1.2.2.1),
        fun r => (hbd_ψ r).trans hsqrt_η_κ,
        fun r => by
          rw [hderiv_ψ r]
          calc _ ≤ |(1 - (k : ℝ) / N_step) * deriv ϕ₁ r| + |((k : ℝ) / N_step) * deriv ϕ₂ r| := abs_add_le _ _
            _ = (1 - (k : ℝ) / N_step) * |deriv ϕ₁ r| + ((k : ℝ) / N_step) * |deriv ϕ₂ r| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
            _ ≤ (1 - (k : ℝ) / N_step) * P.κ₀ + ((k : ℝ) / N_step) * P.κ₀ :=
                add_le_add (mul_le_mul_of_nonneg_left (h₁.1.2.2.2.2 r) (by linarith))
                  (mul_le_mul_of_nonneg_left (h₂.1.2.2.2.2 r) hs0)
            _ = P.κ₀ := by ring⟩,
        hbd_ψ,
        fun r => by dsimp only [ψ]; rw [h₁.2.2 r, h₂.2.2 r]; ring⟩
    have hψ_step : ∀ k, k < N_step → |Φ (ψ (k + 1)) t - Φ (ψ k) t| ≤ (1 / 2 : ℝ) * (M / N_step) := by
      intro k hk
      have hk1 := hψ_mem (k + 1) (by omega)
      have hk0 := hψ_mem k (by omega)
      have hdiff_ψ : ∀ r, |ψ (k + 1) r - ψ k r| ≤ M / N_step := fun r => by
        dsimp only [ψ]
        rw [show (1 - ((k + 1 : ℕ) : ℝ) / N_step) * ϕ₁ r + (((k + 1 : ℕ) : ℝ) / N_step) * ϕ₂ r -
            ((1 - (k : ℝ) / N_step) * ϕ₁ r + ((k : ℝ) / N_step) * ϕ₂ r) =
            (1 / (N_step : ℝ)) * (ϕ₂ r - ϕ₁ r) by push_cast; ring,
          abs_mul, abs_of_pos (div_pos one_pos hN_pos), abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (hM r) (by positivity)).trans_eq (by ring)
      have ht_step : ∀ j, |W.t_phi (ψ (k + 1)) j - W.t_phi (ψ k) j| ≤ (4 / A.c_65) * (M / N_step) :=
        fun j => W.ht_phi_lip _ _ hk1.1 hk1.2.1 hk0.1 hk0.2.1 _ hdiff_ψ j
      have hdiff_P : ‖herglotzP W τ (W.t_phi (ψ (k + 1))) (Complex.exp (Complex.I * (t : ℂ))) -
          herglotzP W τ (W.t_phi (ψ k)) (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ (1 / 2 : ℝ) * (M / N_step) := by
        dsimp only [herglotzP]
        rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        calc τ * ‖∑ j : Fin W.n_c, (((W.ℓ j : ℂ) ^ 2) *
                ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) /
                 (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ)))) -
                ((W.ℓ j : ℂ) ^ 2) *
                ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) /
                 (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ)))))‖
            ≤ τ * ∑ j : Fin W.n_c, ((64 / A.c_65) * (M / N_step)) *
                ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi (ψ k) j)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) hτ.le
              have hℓp := ell_pos_of_width hη W j
              let u1 : ℂ := ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                Complex.exp (Complex.I * (t : ℂ)))
              let u0 : ℂ := ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                Complex.exp (Complex.I * (t : ℂ)))
              have hDpos : 0 < W.ℓ j + circDist t (W.t_phi (ψ k) j) := by
                linarith [hℓp.1, circDist_nonneg t (W.t_phi (ψ k) j)]
              have h10 : (1 / 2 : ℝ) * (W.ℓ j + circDist t (W.t_phi (ψ k) j)) ≤ ‖1 - u0‖ := by
                have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (W.t_phi (ψ k) j)) hℓp.1 (hℓ_h j)).1
                rwa [norm_one_sub_conj_exp_mul] at this
              have hu_diff : ‖u1 - u0‖ ≤ |W.t_phi (ψ (k + 1)) j - W.t_phi (ψ k) j| := by
                dsimp only [u1, u0]
                rw [show ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) -
                  ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) =
                  ((1 - W.ℓ j : ℝ) : ℂ) * (conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ)) -
                    Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) * Complex.exp (Complex.I * (t : ℂ))) by
                      rw [map_sub]; ring,
                  norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hℓp.1, hℓ_h j]),
                  Complex.norm_conj, norm_exp_I_mul, mul_one]
                have hcd : ‖Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ)) -
                    Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))‖ ≤
                    |W.t_phi (ψ (k + 1)) j - W.t_phi (ψ k) j| := circDist_le_abs _ _
                nlinarith [hℓp.1, norm_nonneg (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ)) -
                  Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ)))]
              have h11 : (1 / 4 : ℝ) * (W.ℓ j + circDist t (W.t_phi (ψ k) j)) ≤ ‖1 - u1‖ := by
                have htri := norm_sub_norm_le (1 - u0) (u1 - u0)
                rw [show (1 - u0) - (u1 - u0) = 1 - u1 by ring] at htri
                have : ‖u1 - u0‖ ≤ W.ℓ j / 4 := hu_diff.trans ((ht_step j).trans (hstep_le.trans (by linarith [hℓp.2])))
                linarith [circDist_nonneg t (W.t_phi (ψ k) j)]
              have h0ne : 1 - u0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              have h1ne : 1 - u1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              have hker : (1 + u1) / (1 - u1) - (1 + u0) / (1 - u0) = 2 * (u1 - u0) / ((1 - u1) * (1 - u0)) := by
                field_simp [h0ne, h1ne]; ring
              have hrw : ((W.ℓ j : ℂ) ^ 2) * ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) /
                 (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ (k + 1)) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ)))) -
                ((W.ℓ j : ℂ) ^ 2) * ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ))) /
                 (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (ψ k) j : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ)))) =
                ((W.ℓ j : ℂ) ^ 2) * (2 * (u1 - u0) / ((1 - u1) * (1 - u0))) := by
                rw [← mul_sub, ← hker]; dsimp only [u1, u0]; simp only [mul_assoc]
              rw [hrw, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hℓp.1.le,
                norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
              calc (W.ℓ j) ^ 2 * (2 * ‖u1 - u0‖ / (‖1 - u1‖ * ‖1 - u0‖))
                  ≤ (W.ℓ j) ^ 2 * (2 * ((4 / A.c_65) * (M / N_step)) /
                      ((1 / 4 : ℝ) * (W.ℓ j + circDist t (W.t_phi (ψ k) j)) *
                       ((1 / 2 : ℝ) * (W.ℓ j + circDist t (W.t_phi (ψ k) j))))) :=
                    mul_le_mul_of_nonneg_left (div_le_div₀ (by have := A.hc_65; positivity)
                      (mul_le_mul_of_nonneg_left (hu_diff.trans (ht_step j)) (by norm_num))
                      (by positivity) (mul_le_mul h11 h10 (by positivity) (by linarith))) (sq_nonneg _)
                _ = ((64 / A.c_65) * (M / N_step)) * ((W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi (ψ k) j)) ^ 2) := by
                    field_simp [A.hc_65.ne', hDpos.ne', hN_pos.ne']; ring
          _ = τ * ((64 / A.c_65) * (M / N_step)) *
                ∑ j : Fin W.n_c, (W.ℓ j) ^ 2 / (W.ℓ j + circDist t (W.t_phi (ψ k) j)) ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ τ * ((64 / A.c_65) * (M / N_step)) * W.C_sum2 :=
              mul_le_mul_of_nonneg_left (W.hsum2 (ψ k) hk0.1 hk0.2.1 t) (by have := A.hc_65; positivity)
          _ = (τ * (64 / A.c_65) * W.C_sum2) * (M / N_step) := by ring
          _ ≤ (1 / 2 : ℝ) * (M / N_step) := mul_le_mul_of_nonneg_right hτ_lip (by positivity)
      exact (Complex.abs_im_le_norm _).trans hdiff_P
    -- Telescope from `0` to `N_step`.
    have hψ_0 : ψ 0 = ϕ₁ := funext fun r => by simp [ψ]
    have hψ_N : ψ N_step = ϕ₂ := funext fun r => by simp [ψ, hN_pos.ne']
    have htel : ∀ k ≤ N_step, |Φ (ψ k) t - Φ (ψ 0) t| ≤ (k : ℝ) * ((1 / 2 : ℝ) * (M / N_step)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ r ih =>
        have h1 := ih (by omega)
        have h2 := hψ_step r (by omega)
        have htri := abs_sub_le (Φ (ψ (r + 1)) t) (Φ (ψ r) t) (Φ (ψ 0) t)
        push_cast; linarith
    have hfin := htel N_step le_rfl
    rw [hψ_0, hψ_N, abs_sub_comm] at hfin
    exact hfin.trans_eq (by field_simp [hN_pos.ne'])
  -- Picard iteration from `0`.
  let φ : ℕ → ℝ → ℝ := fun n => Nat.recOn n (fun _ => 0) fun _ prev => Φ prev
  have hφ_mem : ∀ n, φ n ∈ K := fun n => by
    induction n with
    | zero => exact h0_mem
    | succ k ih => exact hΦ_maps _ ih
  have hφ_step : ∀ n t, |φ (n + 1) t - φ n t| ≤ (1 / 2 : ℝ) ^ n * (2 * Real.sqrt η) := by
    intro n
    induction n with
    | zero =>
      intro t
      have h1 := (hφ_mem 1).2.1 t
      have h0 : φ 0 t = 0 := rfl
      rw [zero_add, h0, sub_zero, pow_zero, one_mul]
      linarith [Real.sqrt_nonneg η]
    | succ k ih =>
      intro t
      calc |φ (k + 2) t - φ (k + 1) t|
          = |Φ (φ (k + 1)) t - Φ (φ k) t| := rfl
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (2 * Real.sqrt η)) :=
            hΦ_contract (φ (k + 1)) (hφ_mem (k + 1)) (φ k) (hφ_mem k) _ ih t
        _ = (1 / 2 : ℝ) ^ (k + 1) * (2 * Real.sqrt η) := by rw [pow_succ]; ring
  have hφ_cauchy : ∀ m n t, m ≤ n → |φ n t - φ m t| ≤ (1 / 2 : ℝ) ^ m * (4 * Real.sqrt η) := by
    intro m n t hmn
    have htel : ∀ d : ℕ, |φ (m + d) t - φ m t| ≤
        (1 / 2 : ℝ) ^ m * (2 - (1 / 2 : ℝ) ^ d * 2) * (2 * Real.sqrt η) := by
      intro d; induction d with
      | zero => simp
      | succ s ihs =>
        have hs := hφ_step (m + s) t
        have ht := abs_sub_le (φ (m + s + 1) t) (φ (m + s) t) (φ m t)
        rw [pow_add] at hs
        rw [show m + (s + 1) = m + s + 1 by omega, pow_succ]
        linarith
    have h := htel (n - m)
    rw [show m + (n - m) = n by omega] at h
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (n - m) * 2) * (2 * Real.sqrt η) := by positivity
    linarith
  -- Pointwise limit `ϕ_*` and uniform convergence on `ℝ`.
  have hφ_conv : ∀ t, ∃ y, Tendsto (fun n => φ n t) atTop (𝓝 y) := fun t => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith [Real.sqrt_pos.mpr hη] : 0 < 4 * Real.sqrt η))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hle | hge
    · calc |φ m t - φ n t| = |φ n t - φ m t| := abs_sub_comm _ _
        _ ≤ (1 / 2 : ℝ) ^ m * (4 * Real.sqrt η) := hφ_cauchy m n t hle
        _ ≤ (1 / 2 : ℝ) ^ N * (4 * Real.sqrt η) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
        _ < ε := (lt_div_iff₀ (by linarith [Real.sqrt_pos.mpr hη])).mp hN
    · calc |φ m t - φ n t| ≤ (1 / 2 : ℝ) ^ n * (4 * Real.sqrt η) := hφ_cauchy n m t hge
        _ ≤ (1 / 2 : ℝ) ^ N * (4 * Real.sqrt η) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity)
        _ < ε := (lt_div_iff₀ (by linarith [Real.sqrt_pos.mpr hη])).mp hN
  let ϕ_star : ℝ → ℝ := fun t => (hφ_conv t).choose
  have hφ_unif : ∀ n t, |ϕ_star t - φ n t| ≤ (1 / 2 : ℝ) ^ n * (4 * Real.sqrt η) := fun n t =>
    le_of_tendsto ((hφ_conv t).choose_spec.sub_const (φ n t)).abs
      ((eventually_ge_atTop n).mono fun m hm => hφ_cauchy n m t hm)
  have hϕ_bd : ∀ t, |ϕ_star t| ≤ Real.sqrt η := fun t =>
    le_of_tendsto (hφ_conv t).choose_spec.abs (Eventually.of_forall fun n => (hφ_mem n).2.1 t)
  have hϕ_odd : ∀ t, ϕ_star (-t) = -ϕ_star t := fun t =>
    tendsto_nhds_unique (hφ_conv (-t)).choose_spec
      ((hφ_conv t).choose_spec.neg.congr fun n => ((hφ_mem n).2.2 t).symm)
  have hϕ_per : Function.Periodic ϕ_star (2 * Real.pi) := fun t =>
    tendsto_nhds_unique (hφ_conv (t + 2 * Real.pi)).choose_spec
      ((hφ_conv t).choose_spec.congr fun n => ((hφ_mem n).1.1 t).symm)
  -- Center angles `t_j(φ n)` converge to `t_star j`.
  have ht_conv : ∀ j : Fin W.n_c, ∃ s, Tendsto (fun n => W.t_phi (φ n) j) atTop (𝓝 s) := fun j => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hK_pos : 0 < (4 / A.c_65) * (4 * Real.sqrt η) := by have := A.hc_65; positivity [Real.sqrt_pos.mpr hη]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hK_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbd_mn : ∀ r, |φ m r - φ n r| ≤ (1 / 2 : ℝ) ^ (min m n) * (4 * Real.sqrt η) := fun r => by
      rcases le_total m n with hle | hge
      · rw [min_eq_left hle, abs_sub_comm]; exact hφ_cauchy m n r hle
      · rw [min_eq_right hge]; exact hφ_cauchy n m r hge
    calc |W.t_phi (φ m) j - W.t_phi (φ n) j|
        ≤ (4 / A.c_65) * ((1 / 2 : ℝ) ^ (min m n) * (4 * Real.sqrt η)) :=
          W.ht_phi_lip _ _ (hφ_mem m).1 (hφ_mem m).2.1 (hφ_mem n).1 (hφ_mem n).2.1 _ hbd_mn j
      _ = (1 / 2 : ℝ) ^ (min m n) * ((4 / A.c_65) * (4 * Real.sqrt η)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ N * ((4 / A.c_65) * (4 * Real.sqrt η)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_min hm hn)) hK_pos.le
      _ < ε := (lt_div_iff₀ hK_pos).mp hN
  let t_star : Fin W.n_c → ℝ := fun j => (ht_conv j).choose
  -- Show `ϕ_star t = (herglotzP W τ t_star (e^{it})).im`, which is `C^1` (even `C^∞`)!
  let ψ_lim : ℝ → ℝ := fun t => (herglotzP W τ t_star (Complex.exp (Complex.I * (t : ℂ)))).im
  have hden_star : ∀ t : ℝ, ∀ j : Fin W.n_c,
      1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun t j => norm_ne_zero_iff.mp (by
    rw [mul_assoc]
    have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (t_star j))
      (ell_pos_of_width hη W j).1 (hℓ_h j)).1
    rw [norm_one_sub_conj_exp_mul] at this
    linarith [(ell_pos_of_width hη W j).1, circDist_nonneg t (t_star j)])
  have hϕ_eq_ψ : ∀ t, ϕ_star t = ψ_lim t := fun t => by
    have ht_P : Tendsto (fun n => Φ (φ n) t) atTop (𝓝 (ψ_lim t)) := by
      dsimp only [Φ, ψ_lim, herglotzP]
      refine Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_finset_sum_complex Finset.univ
            (fun n j => ((W.ℓ j : ℂ) ^ 2) *
              ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ))) /
               (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ)))))
            (fun j => ((W.ℓ j : ℂ) ^ 2) *
              ((1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ))) /
               (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
                  Complex.exp (Complex.I * (t : ℂ)))))
            fun j _ => ?_)))
      have hexp : Tendsto (fun n => conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ)))) atTop
          (𝓝 (conj (Complex.exp (Complex.I * (t_star j : ℂ))))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp
          (Complex.continuous_exp.continuousAt.tendsto.comp
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht_conv j).choose_spec).const_mul Complex.I))
      have hu := (hexp.const_mul ((1 - W.ℓ j : ℝ) : ℂ)).mul_const (Complex.exp (Complex.I * (t : ℂ)))
      exact ((hu.const_add 1).div (hu.const_sub 1) (hden_star t j)).const_mul ((W.ℓ j : ℂ) ^ 2)
    exact tendsto_nhds_unique ((hφ_conv t).choose_spec.comp (tendsto_add_atTop_nat 1)) ht_P
  have hψ_smooth : ContDiff ℝ 2 ψ_lim := by
    have hP_sm : ContDiff ℝ 2 (fun t : ℝ => herglotzP W τ t_star (Complex.exp (Complex.I * (t : ℂ)))) := by
      dsimp only [herglotzP]
      have hexp : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      refine contDiff_const.mul (contDiff_const.add (ContDiff.sum fun j _ => ?_))
      have hu : ContDiff ℝ 2 (fun t : ℝ => ((1 - W.ℓ j : ℝ) : ℂ) *
          conj (Complex.exp (Complex.I * (t_star j : ℂ))) * Complex.exp (Complex.I * (t : ℂ))) :=
        contDiff_const.mul hexp
      have hdiv : ContDiff ℝ 2 (fun t : ℝ =>
          (1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) *
          (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ)))⁻¹) :=
        (contDiff_const.add hu).mul ((contDiff_const.sub hu).inv fun t => hden_star t j)
      simpa only [div_eq_mul_inv] using contDiff_const.mul hdiv
    exact Complex.imCLM.contDiff.comp hP_sm
  have hϕ_der_bd : ∀ t, |deriv ϕ_star t| ≤ P.κ₀ := fun t => by
    have hder_eq : Tendsto (fun n => deriv (Φ (φ n)) t) atTop (𝓝 (deriv ψ_lim t)) := by
      have hhd_n : ∀ n, deriv (Φ (φ n)) t =
          (deriv (herglotzP W τ (W.t_phi (φ n))) (Complex.exp (Complex.I * (t : ℂ))) *
            (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).im := fun n => by
        have hden_n : ∀ j, 1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun j => norm_ne_zero_iff.mp (by
          rw [mul_assoc]
          have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (W.t_phi (φ n) j))
            (ell_pos_of_width hη W j).1 (hℓ_h j)).1
          rw [norm_one_sub_conj_exp_mul] at this
          linarith [(ell_pos_of_width hη W j).1, circDist_nonneg t (W.t_phi (φ n) j)])
        have hexp := hasDerivAt_exp_I_mul t
        have hcomp := (hasDerivAt_herglotzP W τ (W.t_phi (φ n)) hden_n).scomp (𝕜 := ℝ) t hexp
        exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).deriv.trans (by
          change ((Complex.I * Complex.exp (Complex.I * (t : ℂ))) * _).im = _
          rw [mul_comm, (hasDerivAt_herglotzP W τ (W.t_phi (φ n)) hden_n).deriv])
      have hhd_s : deriv ψ_lim t =
          (deriv (herglotzP W τ t_star) (Complex.exp (Complex.I * (t : ℂ))) *
            (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).im := by
        have hexp := hasDerivAt_exp_I_mul t
        have hcomp := (hasDerivAt_herglotzP W τ t_star (hden_star t)).scomp (𝕜 := ℝ) t hexp
        exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).deriv.trans (by
          change ((Complex.I * Complex.exp (Complex.I * (t : ℂ))) * _).im = _
          rw [mul_comm, (hasDerivAt_herglotzP W τ t_star (hden_star t)).deriv])
      simp_rw [hhd_n, hhd_s]
      have hd_n : ∀ n, deriv (herglotzP W τ (W.t_phi (φ n))) (Complex.exp (Complex.I * (t : ℂ))) =
          (τ : ℂ) * ∑ j : Fin W.n_c,
            (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ)))) /
            (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) ^ 2 := fun n =>
        (hasDerivAt_herglotzP W τ (W.t_phi (φ n)) fun j => norm_ne_zero_iff.mp (by
          rw [mul_assoc]
          have := (norm_one_sub_damp_bounds (norm_exp_conj_exp t (W.t_phi (φ n) j))
            (ell_pos_of_width hη W j).1 (hℓ_h j)).1
          rw [norm_one_sub_conj_exp_mul] at this
          linarith [(ell_pos_of_width hη W j).1, circDist_nonneg t (W.t_phi (φ n) j)])).deriv
      have hd_s : deriv (herglotzP W τ t_star) (Complex.exp (Complex.I * (t : ℂ))) =
          (τ : ℂ) * ∑ j : Fin W.n_c,
            (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ)))) /
            (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) ^ 2 := (hasDerivAt_herglotzP W τ t_star (hden_star t)).deriv
      simp_rw [hd_n, hd_s]
      refine Complex.continuous_im.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (tendsto_finset_sum_complex Finset.univ
          (fun n j =>
            (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ)))) /
            (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) ^ 2)
          (fun j =>
            (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ)))) /
            (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (t_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) ^ 2)
          fun j _ => ?_)).mul_const _)
      have hexp : Tendsto (fun n => conj (Complex.exp (Complex.I * (W.t_phi (φ n) j : ℂ)))) atTop
          (𝓝 (conj (Complex.exp (Complex.I * (t_star j : ℂ))))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp
          (Complex.continuous_exp.continuousAt.tendsto.comp
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht_conv j).choose_spec).const_mul Complex.I))
      have hnum := hexp.const_mul (2 * ((W.ℓ j : ℂ) ^ 2) * ((1 - W.ℓ j : ℝ) : ℂ))
      have hden := (((hexp.const_mul ((1 - W.ℓ j : ℝ) : ℂ)).mul_const (Complex.exp (Complex.I * (t : ℂ)))).const_sub 1).pow 2
      exact hnum.div hden (pow_ne_zero 2 (hden_star t j))
    rw [funext hϕ_eq_ψ]
    exact le_of_tendsto hder_eq.abs (Eventually.of_forall fun n => (hΦ_maps _ (hφ_mem n)).1.2.2.2.2 t)
  have hϕ_allowed : IsAllowedPhase P.κ₀ ϕ_star :=
    ⟨hϕ_per,
     by rw [funext hϕ_eq_ψ]; exact hψ_smooth.differentiable (by norm_num),
     by rw [funext hϕ_eq_ψ]; exact hψ_smooth.continuous_deriv (by norm_num),
     fun t => (hϕ_bd t).trans hsqrt_η_κ,
     hϕ_der_bd⟩
  -- Hence `W.t_phi ϕ_star = t_star`, so `ϕ_star` is an exact fixed point!
  have ht_eq_star : ∀ j, W.t_phi ϕ_star j = t_star j := fun j => by
    have hlim : Tendsto (fun n => W.t_phi (φ n) j) atTop (𝓝 (W.t_phi ϕ_star j)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hK_pos : 0 < (4 / A.c_65) * (4 * Real.sqrt η) := by have := A.hc_65; positivity [Real.sqrt_pos.mpr hη]
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hK_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      calc |W.t_phi ϕ_star j - W.t_phi (φ n) j|
          ≤ (4 / A.c_65) * ((1 / 2 : ℝ) ^ n * (4 * Real.sqrt η)) :=
            W.ht_phi_lip _ _ hϕ_allowed hϕ_bd (hφ_mem n).1 (hφ_mem n).2.1 _ (hφ_unif n) j
        _ = (1 / 2 : ℝ) ^ n * ((4 / A.c_65) * (4 * Real.sqrt η)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ N * ((4 / A.c_65) * (4 * Real.sqrt η)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hK_pos.le
        _ < ε := (lt_div_iff₀ hK_pos).mp hN
    exact tendsto_nhds_unique hlim (ht_conv j).choose_spec
  have hP_bds := herglotzP_bounds hη hη1 W hℓ_h hτ hϕ_allowed hϕ_bd
  have hP_fn_eq : herglotzP W τ (W.t_phi ϕ_star) = herglotzP W τ t_star := by
    funext z; dsimp only [herglotzP]; simp_rw [ht_eq_star]
  let P_fn := herglotzP W τ (W.t_phi ϕ_star)
  let B_sm : ℝ → ℝ := fun t => (P_fn (Complex.exp (Complex.I * (t : ℂ)))).re / τ
  have hB_sm_sm : ContDiff ℝ 2 B_sm := by
    have hP_sm : ContDiff ℝ 2 (fun t : ℝ => P_fn (Complex.exp (Complex.I * (t : ℂ)))) := by
      dsimp only [P_fn, herglotzP]
      have hexp : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      refine contDiff_const.mul (contDiff_const.add (ContDiff.sum fun j _ => ?_))
      have hu : ContDiff ℝ 2 (fun t : ℝ => ((1 - W.ℓ j : ℝ) : ℂ) *
          conj (Complex.exp (Complex.I * (W.t_phi ϕ_star j : ℂ))) * Complex.exp (Complex.I * (t : ℂ))) :=
        contDiff_const.mul hexp
      have hdiv : ContDiff ℝ 2 (fun t : ℝ =>
          (1 + ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ))) *
          (1 - ((1 - W.ℓ j : ℝ) : ℂ) * conj (Complex.exp (Complex.I * (W.t_phi ϕ_star j : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ)))⁻¹) :=
        (contDiff_const.add hu).mul ((contDiff_const.sub hu).inv fun t => by
          rw [ht_eq_star j]; exact hden_star t j)
      simpa only [div_eq_mul_inv] using contDiff_const.mul hdiv
    exact (Complex.reCLM.contDiff.comp hP_sm).div_const τ
  have hP_conj := herglotzP_conj W τ (W.hconj_phi ϕ_star hϕ_allowed hϕ_bd hϕ_odd)
  refine ⟨{
    ϕ_star := ϕ_star
    P_fn := P_fn
    B_sm := B_sm
    c_ext := W.c_D / 8
    r_nb := W.c_D * η / 16
    Ω := ball 0 1 ∪ ⋃ (t : ℝ) (s ∈ Icc (0 : ℝ) (1 + W.c_D / 8 * herglotzB W (W.t_phi ϕ_star) t)),
      ball ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) (W.c_D * η / 16)
    hc_ext := by have := W.hc_D; positivity
    hr_nb := by have := W.hc_D; positivity
    hΩ_open := hP_bds.1
    hΩ_sub := fun t s hs z hz => Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, hz⟩⟩⟩)
    hD_sub := fun z hz => by
      by_cases hlt : ‖z‖ < 1
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · have h1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt hlt)
        have hBt : 0 ≤ herglotzB W (W.t_phi ϕ_star) z.arg :=
          hη.le.trans ((W.hB_bounds ϕ_star hϕ_allowed hϕ_bd).1 z.arg).1
        refine Or.inr (mem_iUnion.mpr ⟨z.arg, mem_iUnion.mpr ⟨1, mem_iUnion.mpr
          ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩⟩⟩)
        have hze : ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
          have := Complex.norm_mul_exp_arg_mul_I z
          rw [h1, Complex.ofReal_one, one_mul, mul_comm] at this; simpa using this
        rw [hze]; exact mem_ball_self (by have := W.hc_D; positivity)
    hϕ_allowed := hϕ_allowed
    hϕ_bound := hϕ_bd
    hϕ_odd := hϕ_odd
    hP_eq := rfl
    hP_diff := hP_bds.2.1
    hP_real := hP_conj
    hP_im_eq := fun t => by dsimp only [P_fn]; rw [hP_fn_eq]; exact (hϕ_eq_ψ t).symm
    hP_re_bounds := hP_bds.2.2.1
    hP_disk_bound := hP_bds.2.2.2.1
    hP_deriv_bound := hP_bds.2.2.2.2.1
    hP_inner_bound := hP_bds.2.2.2.2.2
    hB_sm_eq := fun _ => rfl
    hB_sm_smooth := hB_sm_sm
    hB_sm_even := fun t => by
      dsimp only [B_sm, P_fn]
      rw [show Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I], hP_conj, Complex.conj_re]
    hB_sm_per := fun t => by
      dsimp only [B_sm]
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    hB_sm_comp := fun t => by
      dsimp only [B_sm]
      exact ⟨(le_div_iff₀ hτ).mpr (by linarith [(hP_bds.2.2.1 t).1]),
             (div_le_iff₀ hτ).mpr (by linarith [(hP_bds.2.2.1 t).2])⟩
    hB_sm_deriv := fun t => by
      have hexp := hasDerivAt_exp_I_mul t
      have hBt : 0 ≤ herglotzB W (W.t_phi ϕ_star) t :=
        hη.le.trans ((W.hB_bounds ϕ_star hϕ_allowed hϕ_bd).1 t).1
      have hmem : Complex.exp (Complex.I * (t : ℂ)) ∈ ball 0 1 ∪
          ⋃ (t' : ℝ) (s ∈ Icc (0 : ℝ) (1 + W.c_D / 8 * herglotzB W (W.t_phi ϕ_star) t')),
            ball ((s : ℂ) * Complex.exp (Complex.I * (t' : ℂ))) (W.c_D * η / 16) := by
        refine Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨1, mem_iUnion.mpr
          ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) hBt]⟩, ?_⟩⟩⟩)
        rw [Complex.ofReal_one, one_mul]
        exact mem_ball_self (by have := W.hc_D; positivity)
      have hcomp := (hP_bds.2.1.differentiableAt (hP_bds.1.mem_nhds hmem)).hasDerivAt.scomp (𝕜 := ℝ) t hexp
      have hhd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp).div_const τ
      have hder_eq : deriv B_sm t = (deriv P_fn (Complex.exp (Complex.I * (t : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).re / τ :=
        hhd.deriv.trans (by
          change ((Complex.I * Complex.exp (Complex.I * (t : ℂ))) * _).re / τ = _
          rw [mul_comm])
      rw [hder_eq, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      calc _ ≤ ‖deriv P_fn (Complex.exp (Complex.I * (t : ℂ))) *
              (Complex.I * Complex.exp (Complex.I * (t : ℂ)))‖ := Complex.abs_re_le_norm _
        _ = ‖deriv P_fn (Complex.exp (Complex.I * (t : ℂ)))‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exp_I_mul, mul_one]
        _ ≤ 32 * τ * W.C_sum2 := hP_bds.2.2.2.2.1 _ hmem
        _ = 32 * W.C_sum2 * τ := by ring
  }⟩

end Boundary12
