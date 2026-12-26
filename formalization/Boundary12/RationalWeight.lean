module

public import Boundary12.ArcSubdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 9.2 (Lemma 9.1, eqs. 9.4–9.5): explicit real rational weight `D_* = P_* / Q_*`
of degree `O_A(η⁻¹)` separating the unit circle `T` and the deformed curve `Γ`, with
`|log |Q_*(e^{it})|| ≤ C_A / η`. -/

@[expose] public section

open Metric Set Filter Polynomial DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

noncomputable section

namespace Boundary12

/-! ### 1. Real quadratic factors and root parameters `b_±` -/

/-- Real quadratic `1 - 2 r cos θ · X + r² X² = (1 - r e^{-iθ} X)(1 - r e^{iθ} X)`. -/
def qQuad (r θ : ℝ) : Polynomial ℝ :=
  C 1 - C (2 * r * Real.cos θ) * X + C (r ^ 2) * X ^ 2

/-- Real quadratic `r² - 2 r cos θ · X + X² = (e^{-iθ} X - r)(e^{iθ} X - r)`. -/
def jQuad (r θ : ℝ) : Polynomial ℝ :=
  C (r ^ 2) - C (2 * r * Real.cos θ) * X + X ^ 2

theorem qQuad_natDegree_le (r θ : ℝ) : (qQuad r θ).natDegree ≤ 2 := by
  dsimp only [qQuad]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem jQuad_natDegree_le (r θ : ℝ) : (jQuad r θ).natDegree ≤ 2 := by
  dsimp only [jQuad]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

theorem atC_qQuad (r θ : ℝ) (x : ℂ) :
    atC (qQuad r θ) x =
      (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * x) *
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * x) := by
  have hsum : Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring
  have hprod : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  dsimp only [atC, qQuad]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, Complex.coe_algebraMap]
  push_cast
  rw [← Complex.ofReal_cos]
  calc (1 : ℂ) - 2 * (r : ℂ) * (Real.cos θ : ℂ) * x + (r : ℂ) ^ 2 * x ^ 2
      = 1 - (r : ℂ) * ((2 * Real.cos θ : ℝ) : ℂ) * x +
          (r : ℂ) ^ 2 * 1 * x ^ 2 := by push_cast; ring
    _ = 1 - (r : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ))) * x +
          (r : ℂ) ^ 2 * (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * x ^ 2 := by
        rw [hsum, hprod]
    _ = _ := by ring

theorem atC_jQuad (r θ : ℝ) (x : ℂ) :
    atC (jQuad r θ) x =
      (Complex.exp (-Complex.I * (θ : ℂ)) * x - (r : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) * x - (r : ℂ)) := by
  have hsum : Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring
  have hprod : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  dsimp only [atC, jQuad]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, Complex.coe_algebraMap]
  push_cast
  rw [← Complex.ofReal_cos]
  calc (r : ℂ) ^ 2 - 2 * (r : ℂ) * (Real.cos θ : ℂ) * x + x ^ 2
      = (r : ℂ) ^ 2 - (r : ℂ) * ((2 * Real.cos θ : ℝ) : ℂ) * x + 1 * x ^ 2 := by push_cast; ring
    _ = (r : ℂ) ^ 2 - (r : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ))) * x +
          (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * x ^ 2 := by
        rw [hsum, hprod]
    _ = _ := by ring

private theorem atC_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℂ) :
    atC (∏ k ∈ s, f k) z = ∏ k ∈ s, atC (f k) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atC]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, atC, eval₂_mul, ← atC, ← atC, ih]

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Root parameter `r(α) = 1 + α/2 - √(α + α²/4)` solving `(1 - r)² / r = α`. -/
def rootParam (α : ℝ) : ℝ := 1 + α / 2 - Real.sqrt (α + α ^ 2 / 4)

def bPlus (h : ℝ) : ℝ := rootParam ((3 / 2 : ℝ) * h ^ 2 / (1 - h))
def bMinus (h : ℝ) : ℝ := rootParam ((1 / 2 : ℝ) * h ^ 2 / (1 - h))

private theorem rootParam_props {α : ℝ} (hα : 0 < α) (hα_hi : α ≤ 1 / 8) :
    let r := rootParam α
    0 < r ∧ r < 1 ∧ (1 - r) ^ 2 / r = α ∧
    (3 / 4 : ℝ) * Real.sqrt α ≤ 1 - r ∧ 1 - r ≤ Real.sqrt 2 * Real.sqrt α := by
  intro r
  have hrad_pos : 0 < α + α ^ 2 / 4 := by positivity
  have hsq : Real.sqrt (α + α ^ 2 / 4) ^ 2 = α + α ^ 2 / 4 := Real.sq_sqrt hrad_pos.le
  have hrt_gt : α / 2 < Real.sqrt (α + α ^ 2 / 4) := by
    nlinarith [Real.sqrt_nonneg (α + α ^ 2 / 4)]
  have hrt_lt : Real.sqrt (α + α ^ 2 / 4) < 1 + α / 2 := by
    nlinarith [Real.sqrt_nonneg (α + α ^ 2 / 4)]
  have hr_pos : 0 < r := by dsimp only [r, rootParam]; linarith
  have hr_lt1 : r < 1 := by dsimp only [r, rootParam]; linarith
  have heq : (1 - r) ^ 2 / r = α := by
    rw [div_eq_iff hr_pos.ne']
    dsimp only [r, rootParam]
    nlinarith [hsq]
  have hrt_lo : Real.sqrt α ≤ Real.sqrt (α + α ^ 2 / 4) := Real.sqrt_le_sqrt (by nlinarith)
  have hrt_hi : Real.sqrt (α + α ^ 2 / 4) ≤ Real.sqrt 2 * Real.sqrt α := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hhalf_le : α / 2 ≤ (1 / 4 : ℝ) * Real.sqrt α := by
    have hrt_le : Real.sqrt α ≤ 1 / 2 := by
      have h1 := Real.sqrt_le_sqrt (show α ≤ 1 / 4 by linarith)
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      linarith
    have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    calc α / 2 = Real.sqrt α * Real.sqrt α / 2 := by rw [hsqα]
      _ ≤ (1 / 2) * Real.sqrt α / 2 := by nlinarith [Real.sqrt_nonneg α, hrt_le]
      _ = (1 / 4 : ℝ) * Real.sqrt α := by ring
  exact ⟨hr_pos, hr_lt1, heq, by dsimp only [r, rootParam]; linarith, by dsimp only [r, rootParam]; linarith⟩

theorem bPlus_bMinus_props {h : ℝ} (hh : 0 < h) (hh_hi : h ≤ 1 / 4) :
    let b := 1 - h
    let bp := bPlus h
    let bm := bMinus h
    0 < bp ∧ bp < 1 ∧ 0 < bm ∧ bm < 1 ∧
    (1 - bp) ^ 2 / bp = (3 / 2 : ℝ) * h ^ 2 / b ∧
    (1 - bm) ^ 2 / bm = (1 / 2 : ℝ) * h ^ 2 / b ∧
    h / 2 ≤ 1 - bp ∧ 1 - bp ≤ 2 * h ∧
    h / 2 ≤ 1 - bm ∧ 1 - bm ≤ 2 * h ∧
    |b - bp| ≤ h ∧ |b - bm| ≤ h := by
  intro b bp bm
  have hb_lo : 3 / 4 ≤ b := by dsimp only [b]; linarith
  have hb_hi : b < 1 := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  let αp : ℝ := (3 / 2 : ℝ) * h ^ 2 / b
  let αm : ℝ := (1 / 2 : ℝ) * h ^ 2 / b
  have hαp_pos : 0 < αp := by positivity
  have hαm_pos : 0 < αm := by positivity
  have hαp_hi : αp ≤ 2 * h ^ 2 := by dsimp only [αp]; rw [div_le_iff₀ hb_pos]; nlinarith
  have hαm_hi : αm ≤ h ^ 2 := by dsimp only [αm]; rw [div_le_iff₀ hb_pos]; nlinarith
  have hαp_lo : h ^ 2 ≤ αp := by dsimp only [αp]; rw [le_div_iff₀ hb_pos]; nlinarith
  have hαm_lo : h ^ 2 / 2 ≤ αm := by dsimp only [αm]; rw [le_div_iff₀ hb_pos]; nlinarith
  have hp := rootParam_props hαp_pos (by nlinarith)
  have hm := rootParam_props hαm_pos (by nlinarith)
  dsimp only at hp hm
  have hrt_p_lo : h ≤ Real.sqrt αp := by
    have := Real.sqrt_le_sqrt hαp_lo; rwa [Real.sqrt_sq hh.le] at this
  have hrt_p_hi : Real.sqrt αp ≤ Real.sqrt 2 * h := by
    have := Real.sqrt_le_sqrt hαp_hi; rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hh.le] at this
  have hrt_m_lo : h / Real.sqrt 2 ≤ Real.sqrt αm := by
    have := Real.sqrt_le_sqrt hαm_lo
    rwa [Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh.le] at this
  have hrt_m_hi : Real.sqrt αm ≤ h := by
    have := Real.sqrt_le_sqrt hαm_hi; rwa [Real.sqrt_sq hh.le] at this
  have hbp_eq : bp = rootParam αp := rfl
  have hbm_eq : bm = rootParam αm := rfl
  rw [← hbp_eq] at hp
  rw [← hbm_eq] at hm
  have h1mbp_lo : h / 2 ≤ 1 - bp := by linarith [hp.2.2.2.1, hrt_p_lo]
  have h1mbp_hi : 1 - bp ≤ 2 * h := by
    calc 1 - bp ≤ Real.sqrt 2 * Real.sqrt αp := hp.2.2.2.2
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * h) := mul_le_mul_of_nonneg_left hrt_p_hi (Real.sqrt_nonneg _)
      _ = 2 * h := by nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1mbm_lo : h / 2 ≤ 1 - bm := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hge : h / 2 ≤ (3 / 4 : ℝ) * (h / Real.sqrt 2) := by
      rw [show (3 / 4 : ℝ) * (h / Real.sqrt 2) = 3 * h / (4 * Real.sqrt 2) by ring,
        le_div_iff₀ (by positivity)]; nlinarith
    exact hge.trans (by linarith [hm.2.2.2.1, mul_le_mul_of_nonneg_left hrt_m_lo (by norm_num : (0 : ℝ) ≤ 3 / 4)])
  have h1mbm_hi : 1 - bm ≤ 2 * h := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hm.2.2.2.2.trans (by nlinarith [hrt_m_hi, hh])
  refine ⟨hp.1, hp.2.1, hm.1, hm.2.1, hp.2.2.1, hm.2.2.1, h1mbp_lo, h1mbp_hi, h1mbm_lo, h1mbm_hi,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 2. Single-factor estimates on `T` and `Γ` (pure algebra) -/

private theorem log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -2 * u ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have hp : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hp]⟩
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h1
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hp.ne']; ring
  rw [heq] at h1
  have h2 : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ hp]; nlinarith
  linarith

private theorem log_one_add_ge_half {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v / 2 ≤ Real.log (1 + v) := by
  have hp : 0 < 1 + v := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h1
  have heq : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp [hp.ne']; ring
  have h2 : v / 2 ≤ v / (1 + v) := div_le_div_of_nonneg_left hv0 hp (by linarith)
  linarith

private theorem norm_one_sub_lin_bounds {r h s d : ℝ} {y₀ : ℂ}
    (hr0 : 0 < r) (hr1 : r < 1) (h1mr_lo : h / 2 ≤ 1 - r) (h1mr_hi : 1 - r ≤ 2 * h)
    (hh : 0 < h) (hy₀ : ‖y₀‖ = 1) (hd_eq : d = ‖y₀ - 1‖)
    (hs_lo : 1 ≤ s) (hs_hi : s - 1 ≤ (1 / 16 : ℝ) * (h + d)) :
    (1 / 10 : ℝ) * (h + d) ≤ ‖1 - (r : ℂ) * (s : ℂ) * y₀‖ ∧
    ‖1 - (r : ℂ) * (s : ℂ) * y₀‖ ≤ 3 * (h + d) ∧
    (1 / 6 : ℝ) * (h + d) ≤ ‖1 - (r : ℂ) * y₀‖ ∧
    ‖1 - (r : ℂ) * y₀‖ ≤ 2 * (h + d) := by
  have hd_nn : 0 ≤ d := hd_eq ▸ norm_nonneg _
  have h0_lo1 : 1 - r ≤ ‖1 - (r : ℂ) * y₀‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * y₀)
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hy₀, mul_one] at htri
  have h0_lo2 : d - (1 - r) ≤ ‖1 - (r : ℂ) * y₀‖ := by
    have htri := norm_sub_norm_le (1 - y₀) (((r - 1 : ℝ) : ℂ) * y₀)
    rw [show (1 - y₀) - ((r - 1 : ℝ) : ℂ) * y₀ = 1 - (r : ℂ) * y₀ by push_cast; ring,
      norm_sub_rev (1 : ℂ) y₀, ← hd_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith), hy₀, mul_one] at htri
    linarith
  have h0_lo : (1 / 6 : ℝ) * (h + d) ≤ ‖1 - (r : ℂ) * y₀‖ := by linarith
  have h0_hi : ‖1 - (r : ℂ) * y₀‖ ≤ 2 * (h + d) := by
    rw [show 1 - (r : ℂ) * y₀ = ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - y₀) by push_cast; ring]
    calc _ ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - y₀)‖ := norm_add_le _ _
      _ = (1 - r) + r * d := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_sub_rev, ← hd_eq]
      _ ≤ 2 * (h + d) := by nlinarith
  have hdiff : ‖(1 - (r : ℂ) * (s : ℂ) * y₀) - (1 - (r : ℂ) * y₀)‖ ≤ (1 / 16 : ℝ) * (h + d) := by
    rw [show (1 - (r : ℂ) * (s : ℂ) * y₀) - (1 - (r : ℂ) * y₀) = -((r : ℂ) * ((s - 1 : ℝ) : ℂ) * y₀) by
      push_cast; ring, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), hy₀, mul_one]
    nlinarith
  have hs_lo' : (1 / 10 : ℝ) * (h + d) ≤ ‖1 - (r : ℂ) * (s : ℂ) * y₀‖ := by
    have htri := norm_sub_norm_le (1 - (r : ℂ) * y₀) ((1 - (r : ℂ) * y₀) - (1 - (r : ℂ) * (s : ℂ) * y₀))
    rw [sub_sub_cancel, norm_sub_rev (1 - (r : ℂ) * y₀)] at htri
    linarith
  have hs_hi' : ‖1 - (r : ℂ) * (s : ℂ) * y₀‖ ≤ 3 * (h + d) := by
    have htri := norm_add_le (1 - (r : ℂ) * y₀) ((1 - (r : ℂ) * (s : ℂ) * y₀) - (1 - (r : ℂ) * y₀))
    rw [add_sub_cancel] at htri
    linarith
  exact ⟨hs_lo', hs_hi', h0_lo, h0_hi⟩

private theorem norm_sq_one_sub_mul_unit {r : ℝ} {y₀ : ℂ} (hy₀ : ‖y₀‖ = 1) :
    ‖1 - (r : ℂ) * y₀‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - y₀.re) := by
  have hy_ns : y₀.re ^ 2 + y₀.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hy₀
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
  have heq : (1 - r * y₀.re) * (1 - r * y₀.re) + -(r * y₀.im) * -(r * y₀.im) =
      (1 - r) ^ 2 + 2 * r * (1 - y₀.re) + r ^ 2 * (y₀.re ^ 2 + y₀.im ^ 2 - 1) := by ring
  rw [heq, hy_ns]; ring

private theorem norm_blaschke_sq_sub_one {r s : ℝ} {y₀ : ℂ} (hy₀ : ‖y₀‖ = 1) :
    ‖(s : ℂ) * y₀ - (r : ℂ)‖ ^ 2 - ‖1 - (r : ℂ) * (s : ℂ) * y₀‖ ^ 2 =
      (s ^ 2 - 1) * (1 - r ^ 2) := by
  have hy_ns : y₀.re ^ 2 + y₀.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hy₀
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h; linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [hy_ns]

/-- Single-factor log estimates for `J` and `R` on `T` and `Γ`. -/
private theorem single_factor_estimates {h s d : ℝ} {y₀ : ℂ}
    (hh : 0 < h) (hh_hi : h ≤ 1 / 4) (hy₀ : ‖y₀‖ = 1) (hd_eq : d = ‖y₀ - 1‖)
    (hs_lo : 1 ≤ s) (hs_hi : s - 1 ≤ (1 / 16 : ℝ) * (h + d))
    (hE_hi : (s - 1) * h / (h + d) ^ 2 ≤ 1 / 120) :
    let b := 1 - h
    let bp := bPlus h
    let bm := bMinus h
    let J_0 := ‖y₀ - (b : ℂ)‖ / ‖1 - (b : ℂ) * y₀‖
    let J_s := ‖(s : ℂ) * y₀ - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖
    let R_0 := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y₀‖ * ‖1 - (bm : ℂ) * y₀‖) / ‖1 - (b : ℂ) * y₀‖ ^ 2
    let R_s := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y₀‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y₀‖) / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ ^ 2
    let L := h / (h + d)
    let E := (s - 1) * h / (h + d) ^ 2
    J_0 = 1 ∧
    (1 / 18 : ℝ) * E ≤ Real.log J_s ∧
    Real.log R_0 ≤ -(1 / 128 : ℝ) * L ^ 4 ∧
    -324 * L ^ 4 ≤ Real.log R_0 ∧
    -324 * L ^ 4 - 240 * E ≤ Real.log R_s := by
  intro b bp bm J_0 J_s R_0 R_s L E
  obtain ⟨hbp0, hbp1, hbm0, hbm1, heqp, heqm, h1bp_lo, h1bp_hi, h1bm_lo, h1bm_hi, hdbp, hdbm⟩ :=
    bPlus_bMinus_props hh hh_hi
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hd_nn : 0 ≤ d := hd_eq ▸ norm_nonneg _
  have hhd_pos : 0 < h + d := by linarith
  have hnb := norm_one_sub_lin_bounds hb0 hb1 (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
    hh hy₀ hd_eq hs_lo hs_hi
  have hnp := norm_one_sub_lin_bounds hbp0 hbp1 h1bp_lo h1bp_hi hh hy₀ hd_eq hs_lo hs_hi
  have hnm := norm_one_sub_lin_bounds hbm0 hbm1 h1bm_lo h1bm_hi hh hy₀ hd_eq hs_lo hs_hi
  have hJ0 : J_0 = 1 := by
    have hsq := norm_blaschke_sq_sub_one (r := b) (s := 1) hy₀
    simp only [Complex.ofReal_one, one_mul, mul_one, one_pow, sub_self, zero_mul] at hsq
    have heq : ‖y₀ - (b : ℂ)‖ = ‖1 - (b : ℂ) * y₀‖ := by
      have : ‖y₀ - (b : ℂ)‖ ^ 2 = ‖1 - (b : ℂ) * y₀‖ ^ 2 := by linarith only [hsq]
      nlinarith only [this, norm_nonneg (y₀ - (b : ℂ)), norm_nonneg (1 - (b : ℂ) * y₀)]
    dsimp only [J_0]; rw [heq, div_self (by linarith only [hnb.2.2.1, hhd_pos])]
  have hJs_ge : (1 / 18 : ℝ) * E ≤ Real.log J_s := by
    have hden_p : 0 < ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ := by linarith only [hnb.1, hhd_pos]
    have hsq := norm_blaschke_sq_sub_one (r := b) (s := s) hy₀
    have hdiff_ge : 2 * (s - 1) * h ≤ (s ^ 2 - 1) * (1 - b ^ 2) := by
      have hs1 : 2 * (s - 1) ≤ s ^ 2 - 1 := by nlinarith only [hs_lo]
      have hb1' : h ≤ 1 - b ^ 2 := by dsimp only [b]; nlinarith only [hh, hh_hi]
      nlinarith only [hs1, hb1', hs_lo, hh]
    have hnum_ge : (2 / 9 : ℝ) * E ≤ ((s ^ 2 - 1) * (1 - b ^ 2)) / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ ^ 2 := by
      calc (2 / 9 : ℝ) * E = (2 * (s - 1) * h) / (3 * (h + d)) ^ 2 := by
              dsimp only [E]; field_simp [hhd_pos.ne']; ring
        _ ≤ ((s ^ 2 - 1) * (1 - b ^ 2)) / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ ^ 2 :=
            div_le_div₀ (mul_nonneg (by nlinarith only [hs_lo]) (by dsimp only [b]; nlinarith only [hh, hh_hi]))
              hdiff_ge (sq_pos_of_pos hden_p)
              (pow_le_pow_left₀ hden_p.le hnb.2.1 2)
    have hJsq_eq : J_s ^ 2 = 1 + ((s ^ 2 - 1) * (1 - b ^ 2)) / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ ^ 2 := by
      have hsq' : ‖(s : ℂ) * y₀ - (b : ℂ)‖ ^ 2 =
          ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ ^ 2 + (s ^ 2 - 1) * (1 - b ^ 2) := by linarith only [hsq]
      dsimp only [J_s]; rw [div_pow, hsq', add_div, div_self (sq_pos_of_pos hden_p).ne']
    have hlog_eq : Real.log J_s = (1 / 2 : ℝ) * Real.log (J_s ^ 2) := by rw [Real.log_pow]; push_cast; ring
    have hlog_lo : (1 / 9 : ℝ) * E ≤ Real.log (1 + (2 / 9 : ℝ) * E) := by
      have hE0 : 0 ≤ (2 / 9 : ℝ) * E := by dsimp only [E]; exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) hh.le) (sq_nonneg _))
      have h := log_one_add_ge_half hE0 (by linarith [hE_hi])
      linarith
    have hmono : Real.log (1 + (2 / 9 : ℝ) * E) ≤ Real.log (J_s ^ 2) :=
      Real.log_le_log (by
        have : 0 ≤ E := div_nonneg (mul_nonneg (by linarith) hh.le) (sq_nonneg _)
        linarith) (by linarith [hJsq_eq, hnum_ge])
    linarith [hlog_eq, hlog_lo, hmono]
  -- Exact identity for `R_0 ^ 2 = 1 - h^4 / (4 * ‖1 - b * y₀‖^4)`.
  have hR0_sq : R_0 ^ 2 = 1 - h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4) := by
    have hbp_id : (b / bp) * ‖1 - (bp : ℂ) * y₀‖ ^ 2 = ‖1 - (b : ℂ) * y₀‖ ^ 2 + h ^ 2 / 2 := by
      rw [norm_sq_one_sub_mul_unit hy₀, norm_sq_one_sub_mul_unit hy₀]
      have h1 : (b / bp) * (1 - bp) ^ 2 = (3 / 2 : ℝ) * h ^ 2 := by
        rw [show (b / bp) * (1 - bp) ^ 2 = b * ((1 - bp) ^ 2 / bp) by ring, heqp]
        dsimp only [b] at hb0 ⊢; field_simp [hb0.ne']
      have h2 : (1 - b) ^ 2 = h ^ 2 := by dsimp only [b]; ring
      have h3 : (b / bp) * ((1 - bp) ^ 2 + 2 * bp * (1 - y₀.re)) =
          (b / bp) * (1 - bp) ^ 2 + 2 * b * (1 - y₀.re) := by
        calc (b / bp) * ((1 - bp) ^ 2 + 2 * bp * (1 - y₀.re))
            = (b / bp) * (1 - bp) ^ 2 + 2 * (b * (bp / bp)) * (1 - y₀.re) := by ring
          _ = (b / bp) * (1 - bp) ^ 2 + 2 * b * (1 - y₀.re) := by rw [div_self hbp0.ne', mul_one]
      linarith only [h1, h2, h3]
    have hbm_id : (b / bm) * ‖1 - (bm : ℂ) * y₀‖ ^ 2 = ‖1 - (b : ℂ) * y₀‖ ^ 2 - h ^ 2 / 2 := by
      rw [norm_sq_one_sub_mul_unit hy₀, norm_sq_one_sub_mul_unit hy₀]
      have h1 : (b / bm) * (1 - bm) ^ 2 = (1 / 2 : ℝ) * h ^ 2 := by
        rw [show (b / bm) * (1 - bm) ^ 2 = b * ((1 - bm) ^ 2 / bm) by ring, heqm]
        dsimp only [b] at hb0 ⊢; field_simp [hb0.ne']
      have h2 : (1 - b) ^ 2 = h ^ 2 := by dsimp only [b]; ring
      have h3 : (b / bm) * ((1 - bm) ^ 2 + 2 * bm * (1 - y₀.re)) =
          (b / bm) * (1 - bm) ^ 2 + 2 * b * (1 - y₀.re) := by
        calc (b / bm) * ((1 - bm) ^ 2 + 2 * bm * (1 - y₀.re))
            = (b / bm) * (1 - bm) ^ 2 + 2 * (b * (bm / bm)) * (1 - y₀.re) := by ring
          _ = (b / bm) * (1 - bm) ^ 2 + 2 * b * (1 - y₀.re) := by rw [div_self hbm0.ne', mul_one]
      linarith only [h1, h2, h3]
    have hprod_id : (b ^ 2 / (bp * bm)) * (‖1 - (bp : ℂ) * y₀‖ ^ 2 * ‖1 - (bm : ℂ) * y₀‖ ^ 2) =
        ‖1 - (b : ℂ) * y₀‖ ^ 4 - h ^ 4 / 4 := by
      have hm := congrArg₂ (· * ·) hbp_id hbm_id
      have hl : (b / bp) * ‖1 - (bp : ℂ) * y₀‖ ^ 2 * ((b / bm) * ‖1 - (bm : ℂ) * y₀‖ ^ 2) =
          (b ^ 2 / (bp * bm)) * (‖1 - (bp : ℂ) * y₀‖ ^ 2 * ‖1 - (bm : ℂ) * y₀‖ ^ 2) := by ring
      have hr : (‖1 - (b : ℂ) * y₀‖ ^ 2 + h ^ 2 / 2) * (‖1 - (b : ℂ) * y₀‖ ^ 2 - h ^ 2 / 2) =
          ‖1 - (b : ℂ) * y₀‖ ^ 4 - h ^ 4 / 4 := by ring
      linarith only [hm, hl, hr]
    have hden_ne : ‖1 - (b : ℂ) * y₀‖ ≠ 0 := by linarith [hnb.2.2.1]
    have hsq_rt : Real.sqrt (bp * bm) ^ 2 = bp * bm := Real.sq_sqrt (mul_pos hbp0 hbm0).le
    dsimp only [R_0]
    rw [div_pow, mul_pow, div_pow, hsq_rt, mul_pow, ← pow_mul]
    rw [show (2 * 2 : ℕ) = 4 by norm_num, hprod_id]
    field_simp [hden_ne]
  have hu_lo : L ^ 4 / 64 ≤ h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4) := by
    have hden_p : 0 < ‖1 - (b : ℂ) * y₀‖ := by linarith only [hnb.2.2.1, hhd_pos]
    calc L ^ 4 / 64 = h ^ 4 / (4 * (2 * (h + d)) ^ 4) := by
            dsimp only [L]; field_simp [hhd_pos.ne']; ring
      _ ≤ h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4) :=
          div_le_div_of_nonneg_left (pow_nonneg hh.le 4) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hden_p.le hnb.2.2.2 4) (by norm_num))
  have hu_hi : h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4) ≤ 324 * L ^ 4 := by
    have hden_p : 0 < ‖1 - (b : ℂ) * y₀‖ := by linarith only [hnb.2.2.1, hhd_pos]
    calc h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4)
        ≤ h ^ 4 / (4 * ((1 / 6 : ℝ) * (h + d)) ^ 4) :=
          div_le_div_of_nonneg_left (pow_nonneg hh.le 4) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnb.2.2.1 4) (by norm_num))
      _ = 324 * L ^ 4 := by dsimp only [L]; field_simp [hhd_pos.ne']; ring
  have hu_half : h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4) ≤ 1 / 2 := by
    have hge_h : h ≤ ‖1 - (b : ℂ) * y₀‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((b : ℂ) * y₀)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, hy₀, mul_one] at htri
      dsimp only [b] at htri; linarith
    have : h ^ 4 ≤ ‖1 - (b : ℂ) * y₀‖ ^ 4 := pow_le_pow_left₀ hh.le hge_h 4
    have hden_pos : 0 < 4 * ‖1 - (b : ℂ) * y₀‖ ^ 4 := by
      have hp : 0 < ‖1 - (b : ℂ) * y₀‖ := by linarith only [hh, hge_h]
      positivity
    rw [div_le_iff₀ hden_pos]; linarith
  have hlog_R0_eq : Real.log R_0 = (1 / 2 : ℝ) * Real.log (R_0 ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  have hlog_R0_bds := log_one_sub_bounds (u := h ^ 4 / (4 * ‖1 - (b : ℂ) * y₀‖ ^ 4))
    (by positivity) hu_half
  have hR0_hi : Real.log R_0 ≤ -(1 / 128 : ℝ) * L ^ 4 := by
    rw [hlog_R0_eq, hR0_sq]; linarith [hlog_R0_bds.2, hu_lo]
  have hR0_lo : -324 * L ^ 4 ≤ Real.log R_0 := by
    rw [hlog_R0_eq, hR0_sq]; linarith [hlog_R0_bds.1, hu_hi]
  -- Ratio bound for `w_±(s y₀) / w_±(y₀)` where `w_±(z) = (1 - r z) / (1 - b z)`.
  have hratio_ge : ∀ (r : ℝ), 0 < r → |b - r| ≤ h →
      (1 / 10 : ℝ) * (h + d) ≤ ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ →
      (1 / 6 : ℝ) * (h + d) ≤ ‖1 - (r : ℂ) * y₀‖ →
      -120 * E ≤ Real.log (‖1 - (r : ℂ) * (s : ℂ) * y₀‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖) -
        Real.log (‖1 - (r : ℂ) * y₀‖ / ‖1 - (b : ℂ) * y₀‖) := fun r hr0 hbr hden1 hden2 => by
    let w_s : ℂ := (1 - (r : ℂ) * (s : ℂ) * y₀) / (1 - (b : ℂ) * (s : ℂ) * y₀)
    let w_0 : ℂ := (1 - (r : ℂ) * y₀) / (1 - (b : ℂ) * y₀)
    have h1_ne : 1 - (b : ℂ) * (s : ℂ) * y₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h2_ne : 1 - (r : ℂ) * y₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h3_ne : 1 - (b : ℂ) * y₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hnb.2.2.1])
    have hw0_ne : w_0 ≠ 0 := div_ne_zero h2_ne h3_ne
    have hdiff_id : w_s / w_0 - 1 =
        ((b - r : ℝ) : ℂ) * ((s - 1 : ℝ) : ℂ) * y₀ /
        ((1 - (b : ℂ) * (s : ℂ) * y₀) * (1 - (r : ℂ) * y₀)) := by
      dsimp only [w_s, w_0]
      rw [div_div_div_eq, div_sub_one (mul_ne_zero h1_ne h2_ne)]
      congr 1; push_cast; ring
    have hdiff_n : ‖w_s / w_0 - 1‖ ≤ 60 * E := by
      rw [hdiff_id, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), hy₀, mul_one, norm_mul]
      calc |b - r| * (s - 1) / (‖1 - (b : ℂ) * (s : ℂ) * y₀‖ * ‖1 - (r : ℂ) * y₀‖)
          ≤ (h * (s - 1)) / (((1 / 10 : ℝ) * (h + d)) * ((1 / 6 : ℝ) * (h + d))) :=
            div_le_div₀ (mul_nonneg hh.le (by linarith))
              (mul_le_mul_of_nonneg_right hbr (by linarith))
              (by positivity) (mul_le_mul hden1 hden2 (by positivity) (by linarith))
        _ = 60 * E := by
            dsimp only [E]
            have hhd_ne : h + d ≠ 0 := hhd_pos.ne'
            field_simp [hhd_ne]; ring
    have hrat_lo : 1 - 60 * E ≤ ‖w_s / w_0‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (1 - w_s / w_0)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri; linarith
    have h60E_half : 60 * E ≤ 1 / 2 := by linarith [hE_hi]
    have hlog_ge : -120 * E ≤ Real.log ‖w_s / w_0‖ := by
      have h1 := (log_one_sub_bounds (u := 60 * E) (by dsimp only [E]; positivity) h60E_half).1
      have h2 := Real.log_le_log (by linarith) hrat_lo
      linarith
    have hws_pos : 0 < ‖w_s‖ := by
      have : 0 < ‖w_s / w_0‖ := by linarith
      rw [norm_div] at this; exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr hw0_ne)).mp this
    have hw_eq : Real.log ‖w_s / w_0‖ = Real.log ‖w_s‖ - Real.log ‖w_0‖ := by
      rw [norm_div, Real.log_div hws_pos.ne' (norm_pos_iff.mpr hw0_ne).ne']
    rw [hw_eq] at hlog_ge
    simpa only [w_s, w_0, norm_div] using hlog_ge
  have hRp := hratio_ge bp hbp0 hdbp hnb.1 hnp.2.2.1
  have hRm := hratio_ge bm hbm0 hdbm hnb.1 hnm.2.2.1
  have hRs_split : Real.log R_s - Real.log R_0 =
      (Real.log (‖1 - (bp : ℂ) * (s : ℂ) * y₀‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖) -
        Real.log (‖1 - (bp : ℂ) * y₀‖ / ‖1 - (b : ℂ) * y₀‖)) +
      (Real.log (‖1 - (bm : ℂ) * (s : ℂ) * y₀‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖) -
        Real.log (‖1 - (bm : ℂ) * y₀‖ / ‖1 - (b : ℂ) * y₀‖)) := by
    have hbp_s : 0 < ‖1 - (bp : ℂ) * (s : ℂ) * y₀‖ := by linarith [hnp.1]
    have hbm_s : 0 < ‖1 - (bm : ℂ) * (s : ℂ) * y₀‖ := by linarith [hnm.1]
    have hb_s : 0 < ‖1 - (b : ℂ) * (s : ℂ) * y₀‖ := by linarith [hnb.1]
    have hbp_0 : 0 < ‖1 - (bp : ℂ) * y₀‖ := by linarith [hnp.2.2.1]
    have hbm_0 : 0 < ‖1 - (bm : ℂ) * y₀‖ := by linarith [hnm.2.2.1]
    have hb_0 : 0 < ‖1 - (b : ℂ) * y₀‖ := by linarith [hnb.2.2.1]
    have hc_p : 0 < b / Real.sqrt (bp * bm) := div_pos hb0 (Real.sqrt_pos.mpr (mul_pos hbp0 hbm0))
    have hRs_eq : R_s = (b / Real.sqrt (bp * bm)) *
        ((‖1 - (bp : ℂ) * (s : ℂ) * y₀‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖) *
         (‖1 - (bm : ℂ) * (s : ℂ) * y₀‖ / ‖1 - (b : ℂ) * (s : ℂ) * y₀‖)) := by dsimp only [R_s]; ring
    have hR0_eq : R_0 = (b / Real.sqrt (bp * bm)) *
        ((‖1 - (bp : ℂ) * y₀‖ / ‖1 - (b : ℂ) * y₀‖) *
         (‖1 - (bm : ℂ) * y₀‖ / ‖1 - (b : ℂ) * y₀‖)) := by dsimp only [R_0]; ring
    rw [hRs_eq, hR0_eq,
      Real.log_mul hc_p.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc_p.ne' (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  exact ⟨hJ0, hJs_ge, hR0_hi, hR0_lo, by linarith [hR0_lo, hRs_split, hRp, hRm]⟩

/-! ### 3. Lemma 9.1 (eqs. 9.4–9.5): the real rational weight `D_* = P_* / Q_*` -/

/-- Output data of Lemma 9.1: real polynomials `P_star, Q_star` with degree `O_A(η⁻¹)`,
`Q_star` zero-free on and inside `Γ`, separating `T` and `Γ` by `exp (±A_w H(t))`,
and `|log |Q_star(e^{it})|| ≤ C_Q / η`. -/
structure RationalWeightData (P_star Q_star : Polynomial ℝ) (H : ℝ → ℝ) (Δ : ℝ → ℝ)
    (η A_w C_deg C_Q : ℝ) : Prop where
  hdeg : ((max P_star.natDegree Q_star.natDegree : ℕ) : ℝ) ≤ C_deg / η
  hQ_ne : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + Δ t),
    atC Q_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0
  hP_ne_gamma : ∀ t : ℝ,
    atC P_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0
  h94_T : ∀ t : ℝ,
    ‖atC P_star (Complex.exp (Complex.I * (t : ℂ)))‖ ≤
      Real.exp (-A_w * H t) * ‖atC Q_star (Complex.exp (Complex.I * (t : ℂ)))‖
  h94_gamma : ∀ t : ℝ,
    Real.exp (A_w * H t) * ‖atC Q_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
      ‖atC P_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
  h95 : ∀ t : ℝ, |Real.log ‖atC Q_star (Complex.exp (Complex.I * (t : ℂ)))‖| ≤ C_Q / η

/-- **Lemma 9.1 (eqs. 9.4–9.5)**: choose `β_max > 0` depending only on `(L_B, C_Δ)`.
Then for any `β₀ ∈ (0, β_max]` and any `A_w > 0`, there exist `C_deg, C_Q > 0`
(independent of `η` and the particular curve `Δ`) such that for every `ArcPartition`
and every `Δ(t) ∈ [c_Δ β₀ B(t), C_Δ β₀ B(t)]`, a real rational weight `P_star / Q_star`
satisfies eqs. (9.4)–(9.5). -/
theorem exists_rational_weight {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    {L_B κ C_92 C_93 C_H c_Δ C_Δ : ℝ}
    (hL_B : 0 < L_B) (hκ : 0 < κ) (hC_92 : 0 < C_92) (hC_93 : 0 < C_93)
    (hc_Δ : 0 < c_Δ) (hC_Δ : 0 < C_Δ) :
    let β_max : ℝ := 1 / (120 * C_Δ * max 1 L_B)
    0 < β_max ∧
    ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ β_max →
    ∀ A_w : ℝ, 0 < A_w →
    ∃ C_deg C_Q : ℝ, 0 < C_deg ∧ 0 < C_Q ∧
    ∀ η : ℝ, 0 < η →
    ∀ W : WidthData A P η, W.L_B = L_B →
    ∀ τ : ℝ, ∀ PD : PhaseData A P η W τ,
    ∀ AP : ArcPartition A P η W τ PD κ C_92 C_93 C_H,
    ∀ Δ : ℝ → ℝ,
      (∀ t : ℝ, c_Δ * β₀ * herglotzB W (W.t_phi PD.ϕ_star) t ≤ Δ t ∧
        Δ t ≤ C_Δ * β₀ * herglotzB W (W.t_phi PD.ϕ_star) t) →
    ∃ P_star Q_star : Polynomial ℝ,
      RationalWeightData P_star Q_star (herglotzH W (W.t_phi PD.ϕ_star)) Δ η A_w C_deg C_Q := by
  intro β_max
  have hM_L : 1 ≤ max 1 L_B := le_max_left _ _
  have hβ_max_pos : 0 < β_max := by positivity
  refine ⟨hβ_max_pos, fun β₀ hβ₀ hβ₀_le A_w hA_w => ?_⟩
  let k_exp : ℕ := ⌈18 * (240 + 32 * (324 * C_93 + 1) / (c_Δ * β₀))⌉₊
  let N : ℕ := ⌈4096 * A_w⌉₊
  have hk_exp_ge : 8 * (324 * C_93 + 1) ≤ ((k_exp : ℝ) / 18 - 240) * (c_Δ * β₀ / 4) := by
    have h1 := Nat.le_ceil (18 * (240 + 32 * (324 * C_93 + 1) / (c_Δ * β₀)))
    have h2 : 32 * (324 * C_93 + 1) / (c_Δ * β₀) ≤ (k_exp : ℝ) / 18 - 240 := by linarith
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ c_Δ * β₀ / 4)
    have hcancel : (32 * (324 * C_93 + 1) / (c_Δ * β₀)) * (c_Δ * β₀ / 4) = 8 * (324 * C_93 + 1) := by
      field_simp [hc_Δ.ne', hβ₀.ne']; ring
    linarith
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.le_ceil (4096 * A_w)
    rw [show ⌈4096 * A_w⌉₊ = 0 from h0, Nat.cast_zero] at this; linarith
  have hN_ge : 4096 * A_w ≤ (N : ℝ) := Nat.le_ceil _
  let C_deg : ℝ := ((2 + k_exp) * N : ℕ) * (2 * C_92)
  let C_Q : ℝ := ((2 + k_exp) * N : ℕ) * (2 * C_92)
  refine ⟨C_deg, C_Q, by positivity, by positivity, fun η hη W hWL τ PD AP Δ hΔ => ?_⟩
  let B := herglotzB W (W.t_phi PD.ϕ_star)
  let H := herglotzH W (W.t_phi PD.ϕ_star)
  have hB_bds := W.hB_bounds PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound
  have hB_lip : ∀ t₁ t₂, |B t₁ - B t₂| ≤ L_B * circDist t₁ t₂ := fun t₁ t₂ => hWL ▸ hB_bds.2.2 t₁ t₂
  let Q_fac : Fin AP.N_half → Polynomial ℝ := fun k =>
    qQuad (1 - AP.h k) (AP.θ k) ^ ((2 + k_exp) * N * AP.m k)
  let P_fac : Fin AP.N_half → Polynomial ℝ := fun k =>
    (Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
      qQuad (bPlus (AP.h k)) (AP.θ k) * qQuad (bMinus (AP.h k)) (AP.θ k) *
      jQuad (1 - AP.h k) (AP.θ k) ^ k_exp) ^ (N * AP.m k)
  let Q_star : Polynomial ℝ := ∏ k : Fin AP.N_half, Q_fac k
  let P_star : Polynomial ℝ := ∏ k : Fin AP.N_half, P_fac k
  -- Helper: smallness of `Δ t` relative to `h_k + circDist t (±θ_k)`.
  have hΔ_rel : ∀ t : ℝ, ∀ k : Fin AP.N_half, ∀ sgn : ℝ, |sgn| = 1 →
      Δ t ≤ (1 / 120 : ℝ) * (AP.h k + circDist t (sgn * AP.θ k)) ∧
      Δ t * AP.h k / (AP.h k + circDist t (sgn * AP.θ k)) ^ 2 ≤ 1 / 120 := fun t k sgn hsgn => by
    let d := circDist t (sgn * AP.θ k)
    have hB_eq : B (sgn * AP.θ k) = AP.h k := by
      rw [AP.hh_eq k]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
      · simp [B]
      · simp only [neg_one_mul]
        exact herglotzB_even W (W.hconj_phi PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound PD.hϕ_odd) (AP.θ k)
    have hBt_le : B t ≤ max 1 L_B * (AP.h k + d) := by
      have hl := hB_lip t (sgn * AP.θ k)
      have h1 : B t ≤ AP.h k + L_B * d := by linarith [(abs_le.mp hl).2, hB_eq]
      have hd_nn : 0 ≤ d := circDist_nonneg t (sgn * AP.θ k)
      have hh_pos := AP.hh_pos k
      have hm1 : 1 * AP.h k ≤ max 1 L_B * AP.h k := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
      have hm2 : L_B * d ≤ max 1 L_B * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn
      linarith only [h1, hm1, hm2]
    have hprod_le : C_Δ * β₀ * max 1 L_B ≤ 1 / 120 := by
      have h1 := mul_le_mul_of_nonneg_left hβ₀_le (by positivity : 0 ≤ C_Δ * max 1 L_B)
      have hcancel : C_Δ * max 1 L_B * β_max = 1 / 120 := by
        dsimp only [β_max]; field_simp [hC_Δ.ne', (show max 1 L_B ≠ 0 by linarith)]
      linarith
    have h1 : Δ t ≤ (1 / 120 : ℝ) * (AP.h k + d) := by
      calc Δ t ≤ C_Δ * β₀ * B t := (hΔ t).2
        _ ≤ C_Δ * β₀ * (max 1 L_B * (AP.h k + d)) := mul_le_mul_of_nonneg_left hBt_le (by positivity)
        _ = (C_Δ * β₀ * max 1 L_B) * (AP.h k + d) := by ring
        _ ≤ (1 / 120 : ℝ) * (AP.h k + d) :=
            mul_le_mul_of_nonneg_right hprod_le (by linarith [AP.hh_pos k, circDist_nonneg t (sgn * AP.θ k)])
    have h2 : Δ t * AP.h k / (AP.h k + d) ^ 2 ≤ 1 / 120 := by
      have hhd : 0 < AP.h k + d := by linarith [AP.hh_pos k, circDist_nonneg t (sgn * AP.θ k)]
      have hh_le : AP.h k ≤ AP.h k + d := by linarith [circDist_nonneg t (sgn * AP.θ k)]
      rw [div_le_iff₀ (sq_pos_of_pos hhd)]
      nlinarith [h1, hh_le, AP.hh_pos k]
    exact ⟨h1, h2⟩
  -- Degree bound.
  have hdeg : ((max P_star.natDegree Q_star.natDegree : ℕ) : ℝ) ≤ C_deg / η := by
    have hQ_deg : Q_star.natDegree ≤ ∑ k : Fin AP.N_half, 2 * ((2 + k_exp) * N * AP.m k) := by
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h1 := natDegree_pow_le (p := qQuad (1 - AP.h k) (AP.θ k)) (n := (2 + k_exp) * N * AP.m k)
      have h2 := qQuad_natDegree_le (1 - AP.h k) (AP.θ k)
      dsimp only [Q_fac]
      exact h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq (by ring))
    have hP_deg : P_star.natDegree ≤ ∑ k : Fin AP.N_half, (4 + 2 * k_exp) * (N * AP.m k) := by
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hp_pow := natDegree_pow_le
        (p := Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
          qQuad (bPlus (AP.h k)) (AP.θ k) * qQuad (bMinus (AP.h k)) (AP.θ k) *
          jQuad (1 - AP.h k) (AP.θ k) ^ k_exp) (n := N * AP.m k)
      have hbase : (Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
          qQuad (bPlus (AP.h k)) (AP.θ k) * qQuad (bMinus (AP.h k)) (AP.θ k) *
          jQuad (1 - AP.h k) (AP.θ k) ^ k_exp).natDegree ≤ 4 + 2 * k_exp := by
        have h1 : (Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
            qQuad (bPlus (AP.h k)) (AP.θ k)).natDegree ≤ 2 :=
          (natDegree_C_mul_le _ _).trans (qQuad_natDegree_le _ _)
        have h2 := qQuad_natDegree_le (bMinus (AP.h k)) (AP.θ k)
        have h3 : (jQuad (1 - AP.h k) (AP.θ k) ^ k_exp).natDegree ≤ 2 * k_exp := by
          have hp := natDegree_pow_le (p := jQuad (1 - AP.h k) (AP.θ k)) (n := k_exp)
          have hd := jQuad_natDegree_le (1 - AP.h k) (AP.θ k); nlinarith only [hp, hd]
        have ha := natDegree_mul_le (p := Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
            qQuad (bPlus (AP.h k)) (AP.θ k)) (q := qQuad (bMinus (AP.h k)) (AP.θ k))
        have hb := natDegree_mul_le (p := Polynomial.C ((1 - AP.h k) ^ 2 / (bPlus (AP.h k) * bMinus (AP.h k))) *
            qQuad (bPlus (AP.h k)) (AP.θ k) * qQuad (bMinus (AP.h k)) (AP.θ k))
          (q := jQuad (1 - AP.h k) (AP.θ k) ^ k_exp)
        omega
      dsimp only [P_fac]
      exact hp_pow.trans ((Nat.mul_le_mul_left _ hbase).trans_eq (by ring))
    have hmax_nat : max P_star.natDegree Q_star.natDegree ≤ 2 * ((2 + k_exp) * N) * ∑ k : Fin AP.N_half, AP.m k := by
      have heq1 : ∑ k : Fin AP.N_half, 2 * ((2 + k_exp) * N * AP.m k) =
          2 * ((2 + k_exp) * N) * ∑ k : Fin AP.N_half, AP.m k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have heq2 : ∑ k : Fin AP.N_half, (4 + 2 * k_exp) * (N * AP.m k) =
          2 * ((2 + k_exp) * N) * ∑ k : Fin AP.N_half, AP.m k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      exact max_le (hP_deg.trans_eq heq2) (hQ_deg.trans_eq heq1)
    calc ((max P_star.natDegree Q_star.natDegree : ℕ) : ℝ)
        ≤ (2 * ((2 + k_exp) * N) : ℕ) * ∑ k : Fin AP.N_half, (AP.m k : ℝ) := by exact_mod_cast hmax_nat
      _ ≤ (2 * ((2 + k_exp) * N) : ℕ) * (C_92 / η) := mul_le_mul_of_nonneg_left AP.h92a (Nat.cast_nonneg _)
      _ = C_deg / η := by dsimp only [C_deg]; push_cast; ring
  -- Helper: chord distance between `e^{i(t - θ)}` and `1` equals `circDist t θ`.
  have hchord_pos : ∀ t θ : ℝ, ‖Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) - 1‖ =
      circDist t θ := fun t θ => by
    dsimp only [circDist]
    have hmul : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) - 1 =
        Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero]
    rw [hmul, norm_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hchord_neg : ∀ t θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) - 1‖ =
      circDist t (-θ) := fun t θ => by
    have h := hchord_pos t (-θ)
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h
  -- Nonvanishing of `Q_star` on `[0, 1 + Δ t]`.
  have hQ_ne : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + Δ t),
      atC Q_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := fun t s hs => by
    dsimp only [Q_star]; rw [atC_finset_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    dsimp only [Q_fac, atC]; rw [eval₂_pow]; refine pow_ne_zero _ ?_
    change atC (qQuad (1 - AP.h k) (AP.θ k)) _ ≠ 0
    rw [atC_qQuad]
    have hb0 : 0 < 1 - AP.h k := by linarith [AP.hh_le_quarter k]
    have hb1 : 1 - AP.h k < 1 := by linarith [AP.hh_pos k]
    have hne_lin : ∀ sgn : ℝ, |sgn| = 1 →
        1 - ((1 - AP.h k : ℝ) : ℂ) * Complex.exp ((sgn : ℂ) * Complex.I * (AP.θ k : ℂ)) *
          ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := fun sgn hsgn => by
      let y₀ : ℂ := Complex.exp ((sgn : ℂ) * Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
      have hy₀ : ‖y₀‖ = 1 := by
        dsimp only [y₀]; rw [norm_mul, norm_exp_I_mul, mul_one,
          show (sgn : ℂ) * Complex.I * (AP.θ k : ℂ) = ((sgn * AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hreord : ((1 - AP.h k : ℝ) : ℂ) * Complex.exp ((sgn : ℂ) * Complex.I * (AP.θ k : ℂ)) *
          ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) = ((1 - AP.h k : ℝ) : ℂ) * (s : ℂ) * y₀ := by
        dsimp only [y₀]; ring
      rw [hreord]
      by_cases hs1 : s ≤ 1
      · refine norm_ne_zero_iff.mp (ne_of_gt ?_)
        have htri := norm_sub_norm_le (1 : ℂ) (((1 - AP.h k : ℝ) : ℂ) * (s : ℂ) * y₀)
        rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le,
          Complex.norm_real, Real.norm_of_nonneg hs.1, hy₀, mul_one] at htri
        nlinarith [hs.1, hs1, hb0, hb1]
      · push Not at hs1
        have hhd : 0 < AP.h k + circDist t ((-sgn) * AP.θ k) := by
          linarith [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)]
        have hd_eq : circDist t ((-sgn) * AP.θ k) = ‖y₀ - 1‖ := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
          · simpa [y₀, mul_assoc] using (hchord_neg t (AP.θ k)).symm
          · simpa [y₀, mul_assoc] using (hchord_pos t (AP.θ k)).symm
        have hrel := (hΔ_rel t k (-sgn) (by rw [abs_neg, hsgn])).1
        have hlo := (norm_one_sub_lin_bounds hb0 hb1 (by linarith) (by linarith) (AP.hh_pos k) hy₀ hd_eq
          hs1.le (by linarith [hs.2])).1
        exact norm_ne_zero_iff.mp (by linarith)
    refine mul_ne_zero ?_ ?_
    · have h := hne_lin (-1) (by norm_num)
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h
    · have h := hne_lin 1 (by norm_num)
      simpa only [Complex.ofReal_one, one_mul] using h
  -- Helper: evaluate `‖atC (P_fac k) z‖ / ‖atC (Q_fac k) z‖` at `z = s * exp(I * t)`.
  have hfac_log : ∀ t : ℝ, ∀ s : ℝ, 1 ≤ s → s ≤ 1 + Δ t → ∀ k : Fin AP.N_half,
      let z := (s : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      let b := 1 - AP.h k
      let bp := bPlus (AP.h k)
      let bm := bMinus (AP.h k)
      let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
      let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
      let J_p := ‖(s : ℂ) * y_p - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖
      let J_m := ‖(s : ℂ) * y_m - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖
      let R_p := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_p‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2
      let R_m := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2
      0 < J_p ∧ 0 < J_m ∧ 0 < R_p ∧ 0 < R_m ∧
      ‖atC (P_fac k) z‖ = ((R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp)) ^ (N * AP.m k) * ‖atC (Q_fac k) z‖ := fun t s hs1 hs2 k => by
    intro z b bp bm y_p y_m J_p J_m R_p R_m
    obtain ⟨hbp0, hbp1, hbm0, hbm1, _, _, h1bp_lo, h1bp_hi, h1bm_lo, h1bm_hi, _, _⟩ :=
      bPlus_bMinus_props (AP.hh_pos k) (AP.hh_le_quarter k)
    have hb0 : 0 < b := by dsimp only [b]; linarith [AP.hh_le_quarter k]
    have hb1 : b < 1 := by dsimp only [b]; linarith [AP.hh_pos k]
    have hyp : ‖y_p‖ = 1 := by
      dsimp only [y_p]; rw [norm_mul, norm_exp_I_mul, mul_one,
        show -Complex.I * (AP.θ k : ℂ) = ((-AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hym : ‖y_m‖ = 1 := by dsimp only [y_m]; rw [norm_mul, norm_exp_I_mul, norm_exp_I_mul, mul_one]
    have hdp := hchord_pos t (AP.θ k)
    have hdm := hchord_neg t (AP.θ k)
    have hrel_p := (hΔ_rel t k 1 (by norm_num)).1
    have hrel_m := (hΔ_rel t k (-1) (by norm_num)).1
    simp only [one_mul, neg_one_mul] at hrel_p hrel_m
    have h1 := norm_one_sub_lin_bounds hb0 hb1 (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
      (AP.hh_pos k) hyp hdp.symm hs1 (by linarith)
    have h2 := norm_one_sub_lin_bounds hbp0 hbp1 h1bp_lo h1bp_hi (AP.hh_pos k) hyp hdp.symm hs1 (by linarith)
    have h3 := norm_one_sub_lin_bounds hbm0 hbm1 h1bm_lo h1bm_hi (AP.hh_pos k) hyp hdp.symm hs1 (by linarith)
    have h4 := norm_one_sub_lin_bounds hb0 hb1 (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
      (AP.hh_pos k) hym hdm.symm hs1 (by linarith)
    have h5 := norm_one_sub_lin_bounds hbp0 hbp1 h1bp_lo h1bp_hi (AP.hh_pos k) hym hdm.symm hs1 (by linarith)
    have h6 := norm_one_sub_lin_bounds hbm0 hbm1 h1bm_lo h1bm_hi (AP.hh_pos k) hym hdm.symm hs1 (by linarith)
    have hJp_pos : 0 < J_p := by
      have hsq := norm_blaschke_sq_sub_one (r := b) (s := s) hyp
      have hden_p : 0 < ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ := by
        linarith only [h1.1, AP.hh_pos k, circDist_nonneg t (AP.θ k)]
      have hnn : 0 ≤ (s ^ 2 - 1) * (1 - b ^ 2) :=
        mul_nonneg (by nlinarith only [hs1]) (by nlinarith only [hb0, hb1])
      have hnum_sq : 0 < ‖(s : ℂ) * y_p - (b : ℂ)‖ ^ 2 := by
        linarith only [hsq, sq_pos_of_pos hden_p, hnn]
      have hnum_p : 0 < ‖(s : ℂ) * y_p - (b : ℂ)‖ := by
        by_contra hle; push Not at hle
        have : ‖(s : ℂ) * y_p - (b : ℂ)‖ ^ 2 = 0 := by rw [le_antisymm hle (norm_nonneg _)]; norm_num
        linarith only [hnum_sq, this]
      exact div_pos hnum_p hden_p
    have hJm_pos : 0 < J_m := by
      have hsq := norm_blaschke_sq_sub_one (r := b) (s := s) hym
      have hden_p : 0 < ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ := by
        linarith only [h4.1, AP.hh_pos k, circDist_nonneg t (-AP.θ k)]
      have hnn : 0 ≤ (s ^ 2 - 1) * (1 - b ^ 2) :=
        mul_nonneg (by nlinarith only [hs1]) (by nlinarith only [hb0, hb1])
      have hnum_sq : 0 < ‖(s : ℂ) * y_m - (b : ℂ)‖ ^ 2 := by
        linarith only [hsq, sq_pos_of_pos hden_p, hnn]
      have hnum_p : 0 < ‖(s : ℂ) * y_m - (b : ℂ)‖ := by
        by_contra hle; push Not at hle
        have : ‖(s : ℂ) * y_m - (b : ℂ)‖ ^ 2 = 0 := by rw [le_antisymm hle (norm_nonneg _)]; norm_num
        linarith only [hnum_sq, this]
      exact div_pos hnum_p hden_p
    have hRp_pos : 0 < R_p := div_pos (mul_pos (div_pos hb0 (Real.sqrt_pos.mpr (mul_pos hbp0 hbm0)))
      (mul_pos (by linarith [h2.1, AP.hh_pos k, circDist_nonneg t (AP.θ k)])
               (by linarith [h3.1, AP.hh_pos k, circDist_nonneg t (AP.θ k)])))
      (sq_pos_of_pos (by linarith [h1.1, AP.hh_pos k, circDist_nonneg t (AP.θ k)]))
    have hRm_pos : 0 < R_m := div_pos (mul_pos (div_pos hb0 (Real.sqrt_pos.mpr (mul_pos hbp0 hbm0)))
      (mul_pos (by linarith [h5.1, AP.hh_pos k, circDist_nonneg t (-AP.θ k)])
               (by linarith [h6.1, AP.hh_pos k, circDist_nonneg t (-AP.θ k)])))
      (sq_pos_of_pos (by linarith [h4.1, AP.hh_pos k, circDist_nonneg t (-AP.θ k)]))
    refine ⟨hJp_pos, hJm_pos, hRp_pos, hRm_pos, ?_⟩
    have hbase : ‖atC (Polynomial.C (b ^ 2 / (bp * bm)) * qQuad bp (AP.θ k) * qQuad bm (AP.θ k) *
        jQuad b (AP.θ k) ^ k_exp) z‖ =
        (R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp) * ‖atC (qQuad b (AP.θ k)) z‖ ^ (2 + k_exp) := by
      have hre1 : ∀ r : ℝ, atC (qQuad r (AP.θ k)) z =
          (1 - (r : ℂ) * (s : ℂ) * y_p) * (1 - (r : ℂ) * (s : ℂ) * y_m) := fun r => by
        rw [atC_qQuad]; dsimp only [z, y_p, y_m]; ring
      have hre2 : atC (jQuad b (AP.θ k)) z =
          ((s : ℂ) * y_p - (b : ℂ)) * ((s : ℂ) * y_m - (b : ℂ)) := by
        rw [atC_jQuad]; dsimp only [z, y_p, y_m]; ring
      have hC_eval : atC (Polynomial.C (b ^ 2 / (bp * bm))) z = ((b ^ 2 / (bp * bm) : ℝ) : ℂ) := by
        simp [atC, Complex.coe_algebraMap]
      have hmul_eval : atC (Polynomial.C (b ^ 2 / (bp * bm)) * qQuad bp (AP.θ k) * qQuad bm (AP.θ k) *
          jQuad b (AP.θ k) ^ k_exp) z =
          atC (Polynomial.C (b ^ 2 / (bp * bm))) z * atC (qQuad bp (AP.θ k)) z *
          atC (qQuad bm (AP.θ k)) z * atC (jQuad b (AP.θ k)) z ^ k_exp := by
        simp [atC, eval₂_mul, eval₂_pow]
      rw [hmul_eval, norm_mul, norm_mul, norm_mul, norm_pow, hC_eval, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), hre1 bp, hre1 bm, hre1 b, hre2,
        norm_mul, norm_mul, norm_mul, norm_mul]
      have hrt : (b / Real.sqrt (bp * bm)) * (b / Real.sqrt (bp * bm)) = b ^ 2 / (bp * bm) := by
        have := Real.sq_sqrt (mul_pos hbp0 hbm0).le
        rw [div_mul_div_comm, ← sq, ← sq, this]
      have hdp_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ≠ 0 := by linarith [h1.1, AP.hh_pos k, circDist_nonneg t (AP.θ k)]
      have hdm_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ≠ 0 := by linarith [h4.1, AP.hh_pos k, circDist_nonneg t (-AP.θ k)]
      dsimp only [R_p, R_m, J_p, J_m]
      have hdp_sq_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdp_ne
      have hdm_sq_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdm_ne
      have hdp_k_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ k_exp ≠ 0 := pow_ne_zero k_exp hdp_ne
      have hdm_k_ne : ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ k_exp ≠ 0 := pow_ne_zero k_exp hdm_ne
      simp only [mul_pow, div_pow, pow_add]
      calc (b ^ 2 / (bp * bm)) *
            (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bp : ℂ) * (s : ℂ) * y_m‖) *
            (‖1 - (bm : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) *
            (‖(s : ℂ) * y_p - (b : ℂ)‖ ^ k_exp * ‖(s : ℂ) * y_m - (b : ℂ)‖ ^ k_exp)
          = (b / Real.sqrt (bp * bm) * (b / Real.sqrt (bp * bm))) *
            (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_p‖) *
            (‖1 - (bp : ℂ) * (s : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) *
            (‖(s : ℂ) * y_p - (b : ℂ)‖ ^ k_exp * ‖(s : ℂ) * y_m - (b : ℂ)‖ ^ k_exp) := by rw [hrt]; ring
        _ = (b / Real.sqrt (bp * bm) * (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_p‖) /
              ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2 *
              (‖(s : ℂ) * y_p - (b : ℂ)‖ ^ k_exp / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ k_exp) *
            (b / Real.sqrt (bp * bm) * (‖1 - (bp : ℂ) * (s : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) /
              ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2 *
              (‖(s : ℂ) * y_m - (b : ℂ)‖ ^ k_exp / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ k_exp))) *
            (‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2 * ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2 *
              (‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ k_exp * ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ k_exp)) := by
            have hcancel : ∀ (c₁ c₂ p₁ p₂ q₁ q₂ d₁ d₂ e₁ e₂ : ℝ),
                d₁ ≠ 0 → d₂ ≠ 0 → e₁ ≠ 0 → e₂ ≠ 0 →
                (c₁ * c₂) * p₁ * p₂ * (q₁ * q₂) =
                (c₁ * p₁ / d₁ * (q₁ / e₁) * (c₂ * p₂ / d₂ * (q₂ / e₂))) * (d₁ * d₂ * (e₁ * e₂)) := by
              intro c₁ c₂ p₁ p₂ q₁ q₂ d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂
              field_simp [hd₁, hd₂, he₁, he₂]
            exact hcancel _ _ _ _ _ _ _ _ _ _ hdp_sq_ne hdm_sq_ne hdp_k_ne hdm_k_ne
    dsimp only [P_fac, Q_fac, atC]
    rw [eval₂_pow, eval₂_pow, norm_pow, norm_pow]
    change ‖atC _ z‖ ^ (N * AP.m k) = _ * ‖atC (qQuad b (AP.θ k)) z‖ ^ ((2 + k_exp) * N * AP.m k)
    rw [hbase, mul_pow, ← pow_mul, show (2 + k_exp) * (N * AP.m k) = (2 + k_exp) * N * AP.m k by ring]
  -- Eq. (9.4a): on `T`.
  have h94_T : ∀ t : ℝ, ‖atC P_star (Complex.exp (Complex.I * (t : ℂ)))‖ ≤
      Real.exp (-A_w * H t) * ‖atC Q_star (Complex.exp (Complex.I * (t : ℂ)))‖ := fun t => by
    obtain ⟨k0, hk0_d, _, _, _, _, hk0_m, _⟩ := AP.hcover t
    have hfac_T : ∀ k : Fin AP.N_half,
        let z := Complex.exp (Complex.I * (t : ℂ))
        let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z
        let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * z
        let b := 1 - AP.h k
        let bp := bPlus (AP.h k)
        let bm := bMinus (AP.h k)
        let R_p := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * y_p‖) / ‖1 - (b : ℂ) * y_p‖ ^ 2
        let R_m := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * y_m‖) / ‖1 - (b : ℂ) * y_m‖ ^ 2
        0 < R_p ∧ 0 < R_m ∧
        Real.log R_p ≤ -(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 ∧
        Real.log R_m ≤ -(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4 ∧
        ‖atC (P_fac k) z‖ = (R_p * R_m) ^ (N * AP.m k) * ‖atC (Q_fac k) z‖ := fun k => by
      have hB_nn : 0 ≤ B t := hη.le.trans (hB_bds.1 t).1
      have hΔ_nn : 0 ≤ Δ t := (mul_nonneg (mul_nonneg hc_Δ.le hβ₀.le) hB_nn).trans (hΔ t).1
      have hf := hfac_log t 1 le_rfl (by linarith only [hΔ_nn]) k
      simp only [Complex.ofReal_one, one_mul, mul_one] at hf
      have hep := single_factor_estimates (s := 1) (AP.hh_pos k) (AP.hh_le_quarter k)
        (by rw [norm_mul, norm_exp_I_mul, mul_one,
          show -Complex.I * (AP.θ k : ℂ) = ((-AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
        (hchord_pos t (AP.θ k)).symm le_rfl (by linarith [AP.hh_pos k, circDist_nonneg t (AP.θ k)])
        (by simp)
      have hem := single_factor_estimates (s := 1) (AP.hh_pos k) (AP.hh_le_quarter k)
        (by rw [norm_mul, norm_exp_I_mul, norm_exp_I_mul, mul_one])
        (hchord_neg t (AP.θ k)).symm le_rfl (by linarith [AP.hh_pos k, circDist_nonneg t (-AP.θ k)])
        (by simp)
      have heq := hf.2.2.2.2; rw [hep.1, hem.1, one_pow, mul_one, mul_one] at heq
      exact ⟨hf.2.2.1, hf.2.2.2.1, hep.2.2.1, hem.2.2.1, heq⟩
    have hprod_eq : ‖atC P_star (Complex.exp (Complex.I * (t : ℂ)))‖ =
        (∏ k : Fin AP.N_half,
          let z := Complex.exp (Complex.I * (t : ℂ))
          let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z
          let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * z
          let b := 1 - AP.h k
          let bp := bPlus (AP.h k)
          let bm := bMinus (AP.h k)
          (((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * y_p‖) / ‖1 - (b : ℂ) * y_p‖ ^ 2) *
           ((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * y_m‖) / ‖1 - (b : ℂ) * y_m‖ ^ 2)) ^ (N * AP.m k)) *
        ‖atC Q_star (Complex.exp (Complex.I * (t : ℂ)))‖ := by
      dsimp only [P_star, Q_star]
      rw [atC_finset_prod, atC_finset_prod, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => (hfac_T k).2.2.2.2
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hle_single : ∀ k : Fin AP.N_half,
        let z := Complex.exp (Complex.I * (t : ℂ))
        let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z
        let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * z
        let b := 1 - AP.h k
        let bp := bPlus (AP.h k)
        let bm := bMinus (AP.h k)
        (((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * y_p‖) / ‖1 - (b : ℂ) * y_p‖ ^ 2) *
         ((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * y_m‖) / ‖1 - (b : ℂ) * y_m‖ ^ 2)) ^ (N * AP.m k) ≤
        Real.exp (-((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
          ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := fun k => by
      intro z y_p y_m b bp bm
      have ⟨hRp_p, hRm_p, hlog_p, hlog_m, _⟩ := hfac_T k
      let R_p := b / Real.sqrt (bp * bm) * (‖1 - (bp : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * y_p‖) / ‖1 - (b : ℂ) * y_p‖ ^ 2
      let R_m := b / Real.sqrt (bp * bm) * (‖1 - (bp : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * y_m‖) / ‖1 - (b : ℂ) * y_m‖ ^ 2
      have h1 : R_p ≤ Real.exp (-(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4) :=
        (Real.exp_log hRp_p).symm.trans_le (Real.exp_le_exp.mpr hlog_p)
      have h2 : R_m ≤ Real.exp (-(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) :=
        (Real.exp_log hRm_p).symm.trans_le (Real.exp_le_exp.mpr hlog_m)
      have hprod : R_p * R_m ≤ Real.exp (-(1 / 128 : ℝ) * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
          (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
        calc R_p * R_m
            ≤ Real.exp (-(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4) *
              Real.exp (-(1 / 128 : ℝ) * (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) :=
              mul_le_mul h1 h2 hRm_p.le (Real.exp_pos _).le
          _ = Real.exp (-(1 / 128 : ℝ) * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
                (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
              rw [← Real.exp_add]; congr 1; ring
      have hpow : (R_p * R_m) ^ (N * AP.m k) ≤
          (Real.exp (-(1 / 128 : ℝ) * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
            (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) ^ (N * AP.m k) :=
        pow_le_pow_left₀ (mul_pos hRp_p hRm_p).le hprod (N * AP.m k)
      calc (R_p * R_m) ^ (N * AP.m k)
          ≤ (Real.exp (-(1 / 128 : ℝ) * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
              (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) ^ (N * AP.m k) := hpow
        _ = Real.exp (-((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_ge : A_w * H t ≤ (N : ℝ) * (AP.m k0 : ℝ) * (1 / 128 : ℝ) *
        ((AP.h k0 / (AP.h k0 + circDist t (AP.θ k0))) ^ 4 + (AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0))) ^ 4) := by
      have hL4_ge : (1 / 4 : ℝ) ≤
          (AP.h k0 / (AP.h k0 + circDist t (AP.θ k0))) ^ 4 + (AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0))) ^ 4 := by
        have hκ_8 : κ ≤ 1 / 8 := AP.hκ_le
        rcases hk0_d with hd | hd
        · have h1 : (4 / 5 : ℝ) ≤ AP.h k0 / (AP.h k0 + circDist t (AP.θ k0)) := by
            rw [le_div_iff₀ (by linarith [AP.hh_pos k0, circDist_nonneg t (AP.θ k0)])]; nlinarith [AP.hh_pos k0]
          have h2 : (1 / 4 : ℝ) ≤ (4 / 5 : ℝ) ^ 4 := by norm_num
          linarith [pow_le_pow_left₀ (by norm_num) h1 4, show 0 ≤ (AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0))) ^ 4 by positivity]
        · have h1 : (4 / 5 : ℝ) ≤ AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0)) := by
            rw [le_div_iff₀ (by linarith [AP.hh_pos k0, circDist_nonneg t (-AP.θ k0)])]; nlinarith [AP.hh_pos k0]
          have h2 : (1 / 4 : ℝ) ≤ (4 / 5 : ℝ) ^ 4 := by norm_num
          linarith [pow_le_pow_left₀ (by norm_num) h1 4, show 0 ≤ (AP.h k0 / (AP.h k0 + circDist t (AP.θ k0))) ^ 4 by positivity]
      have hH_nn : 0 ≤ H t := by linarith [one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t]
      calc A_w * H t = (4096 * A_w) * (1 / 8 * H t) * (1 / 128) * (1 / 4) := by ring
        _ ≤ (N : ℝ) * (AP.m k0 : ℝ) * (1 / 128) *
              ((AP.h k0 / (AP.h k0 + circDist t (AP.θ k0))) ^ 4 + (AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0))) ^ 4) := by
            have h1 : 4096 * A_w ≤ (N : ℝ) := hN_ge
            have h2 : (4096 * A_w) * (1 / 8 * H t) ≤ (N : ℝ) * (AP.m k0 : ℝ) :=
              mul_le_mul h1 hk0_m (by linarith only [hH_nn]) (Nat.cast_nonneg N)
            have h3 : (4096 * A_w) * (1 / 8 * H t) * (1 / 128) ≤ (N : ℝ) * (AP.m k0 : ℝ) * (1 / 128) :=
              mul_le_mul_of_nonneg_right h2 (by norm_num)
            exact mul_le_mul h3 hL4_ge (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg _)) (by norm_num))
    have hprod_bound : ∏ k : Fin AP.N_half,
          (let z := Complex.exp (Complex.I * (t : ℂ))
           let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z
           let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * z
           let b := 1 - AP.h k
           let bp := bPlus (AP.h k)
           let bm := bMinus (AP.h k)
           (((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * y_p‖) / ‖1 - (b : ℂ) * y_p‖ ^ 2) *
            ((b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * y_m‖) / ‖1 - (b : ℂ) * y_m‖ ^ 2)) ^ (N * AP.m k)) ≤
        ∏ k : Fin AP.N_half, Real.exp (-((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
            ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) :=
      finset_prod_le_prod Finset.univ (fun k _ => pow_nonneg (mul_pos (hfac_T k).1 (hfac_T k).2.1).le _) (fun k _ => hle_single k)
    calc ∏ k : Fin AP.N_half, _
        ≤ ∏ k : Fin AP.N_half, Real.exp (-((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
            ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) :=
          hprod_bound
      _ = Real.exp (∑ k : Fin AP.N_half, -((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
            ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-A_w * H t) := by
          apply Real.exp_le_exp.mpr
          have hsingle := Finset.single_le_sum (s := Finset.univ)
            (f := fun k : Fin AP.N_half => ((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))
            (fun k _ => by positivity) (Finset.mem_univ k0)
          simp only [Nat.cast_mul] at hsingle
          have hneg : ∑ k : Fin AP.N_half, -((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) =
              -(∑ k : Fin AP.N_half, ((N * AP.m k : ℕ) : ℝ) * (1 / 128 : ℝ) *
                ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 + (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hneg]; simp only [Nat.cast_mul] at hsum_ge ⊢; linarith
  -- Eq. (9.4b) and `P_star ≠ 0` on `Γ`.
  have hgamma_both : ∀ t : ℝ,
      atC P_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 ∧
      Real.exp (A_w * H t) * ‖atC Q_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        ‖atC P_star (((1 + Δ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ := fun t => by
    let s : ℝ := 1 + Δ t
    have hB_nn : 0 ≤ B t := hη.le.trans (hB_bds.1 t).1
    have hΔ_nn : 0 ≤ Δ t := (mul_nonneg (mul_nonneg hc_Δ.le hβ₀.le) hB_nn).trans (hΔ t).1
    have hs1 : 1 ≤ s := by dsimp only [s]; linarith only [hΔ_nn]
    let z := (s : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hprod_eq : ‖atC P_star z‖ =
        (∏ k : Fin AP.N_half,
          let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
          let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
          let b := 1 - AP.h k
          let bp := bPlus (AP.h k)
          let bm := bMinus (AP.h k)
          let J_p := ‖(s : ℂ) * y_p - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖
          let J_m := ‖(s : ℂ) * y_m - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖
          let R_p := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_p‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2
          let R_m := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2
          ((R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp)) ^ (N * AP.m k)) * ‖atC Q_star z‖ := by
      dsimp only [P_star, Q_star]
      rw [atC_finset_prod, atC_finset_prod, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => (hfac_log t s hs1 le_rfl k).2.2.2.2
    have hcoeff_ge : ∀ k : Fin AP.N_half,
        let y_p := Complex.exp (-Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
        let y_m := Complex.exp (Complex.I * (AP.θ k : ℂ)) * Complex.exp (Complex.I * (t : ℂ))
        let b := 1 - AP.h k
        let bp := bPlus (AP.h k)
        let bm := bMinus (AP.h k)
        let J_p := ‖(s : ℂ) * y_p - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖
        let J_m := ‖(s : ℂ) * y_m - (b : ℂ)‖ / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖
        let R_p := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_p‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_p‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_p‖ ^ 2
        let R_m := (b / Real.sqrt (bp * bm)) * (‖1 - (bp : ℂ) * (s : ℂ) * y_m‖ * ‖1 - (bm : ℂ) * (s : ℂ) * y_m‖) / ‖1 - (b : ℂ) * (s : ℂ) * y_m‖ ^ 2
        let Lp := AP.h k / (AP.h k + circDist t (AP.θ k))
        let Lm := AP.h k / (AP.h k + circDist t (-AP.θ k))
        let Ep := Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2
        let Em := Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2
        Real.exp (((N * AP.m k : ℕ) : ℝ) * (((k_exp : ℝ) / 18 - 240) * (Ep + Em) - 324 * (Lp ^ 4 + Lm ^ 4))) ≤
          ((R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp)) ^ (N * AP.m k) := fun k => by
      intro y_p y_m b bp bm J_p J_m R_p R_m Lp Lm Ep Em
      have hf := hfac_log t s hs1 le_rfl k
      have hrel_p := hΔ_rel t k 1 (by norm_num)
      have hrel_m := hΔ_rel t k (-1) (by norm_num)
      simp only [one_mul, neg_one_mul] at hrel_p hrel_m
      have hhd_p_nn : 0 ≤ AP.h k + circDist t (AP.θ k) := by
        linarith only [AP.hh_pos k, circDist_nonneg t (AP.θ k)]
      have hhd_m_nn : 0 ≤ AP.h k + circDist t (-AP.θ k) := by
        linarith only [AP.hh_pos k, circDist_nonneg t (-AP.θ k)]
      have hep := single_factor_estimates (s := s) (AP.hh_pos k) (AP.hh_le_quarter k)
        (by rw [norm_mul, norm_exp_I_mul, mul_one,
          show -Complex.I * (AP.θ k : ℂ) = ((-AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
        (hchord_pos t (AP.θ k)).symm hs1 (by dsimp only [s]; linarith only [hrel_p.1, hhd_p_nn])
        (by dsimp only [s]; rw [add_sub_cancel_left]; exact hrel_p.2)
      have hem := single_factor_estimates (s := s) (AP.hh_pos k) (AP.hh_le_quarter k)
        (by rw [norm_mul, norm_exp_I_mul, norm_exp_I_mul, mul_one])
        (hchord_neg t (AP.θ k)).symm hs1 (by dsimp only [s]; linarith only [hrel_m.1, hhd_m_nn])
        (by dsimp only [s]; rw [add_sub_cancel_left]; exact hrel_m.2)
      have hlog_RJp : ((k_exp : ℝ) / 18 - 240) * Ep - 324 * Lp ^ 4 ≤ Real.log (R_p * J_p ^ k_exp) := by
        rw [Real.log_mul hf.2.2.1.ne' (pow_pos hf.1 _).ne', Real.log_pow]
        have hJ := mul_le_mul_of_nonneg_left hep.2.1 (Nat.cast_nonneg k_exp)
        have hEp_eq : (s - 1) * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 = Ep := by
          dsimp only [s, Ep]; rw [add_sub_cancel_left]
        rw [hEp_eq] at hJ hep
        linarith only [hep.2.2.2.2, hJ]
      have hlog_RJm : ((k_exp : ℝ) / 18 - 240) * Em - 324 * Lm ^ 4 ≤ Real.log (R_m * J_m ^ k_exp) := by
        rw [Real.log_mul hf.2.2.2.1.ne' (pow_pos hf.2.1 _).ne', Real.log_pow]
        have hJ := mul_le_mul_of_nonneg_left hem.2.1 (Nat.cast_nonneg k_exp)
        have hEm_eq : (s - 1) * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2 = Em := by
          dsimp only [s, Em]; rw [add_sub_cancel_left]
        rw [hEm_eq] at hJ hem
        linarith only [hem.2.2.2.2, hJ]
      have hpos_prod : 0 < (R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp) :=
        mul_pos (mul_pos hf.2.2.1 (pow_pos hf.1 _)) (mul_pos hf.2.2.2.1 (pow_pos hf.2.1 _))
      have hsum_log : ((k_exp : ℝ) / 18 - 240) * (Ep + Em) - 324 * (Lp ^ 4 + Lm ^ 4) ≤
          Real.log ((R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp)) := by
        rw [Real.log_mul (mul_pos hf.2.2.1 (pow_pos hf.1 _)).ne' (mul_pos hf.2.2.2.1 (pow_pos hf.2.1 _)).ne']
        linarith [hlog_RJp, hlog_RJm]
      have hbase_exp : Real.exp (((k_exp : ℝ) / 18 - 240) * (Ep + Em) - 324 * (Lp ^ 4 + Lm ^ 4)) ≤
          (R_p * J_p ^ k_exp) * (R_m * J_m ^ k_exp) := by
        rw [← Real.exp_log hpos_prod]; exact Real.exp_le_exp.mpr hsum_log
      exact (by rw [← Real.exp_nat_mul] : Real.exp (((N * AP.m k : ℕ) : ℝ) * _) = _).trans_le
        (pow_le_pow_left₀ (Real.exp_pos _).le hbase_exp (N * AP.m k))
    have hP_ne_g : atC P_star z ≠ 0 := by
      dsimp only [P_star]; rw [atC_finset_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      have hf := hfac_log t s hs1 le_rfl k
      have hQ_k : atC (Q_fac k) z ≠ 0 := by
        have hQt : atC Q_star z ≠ 0 := hQ_ne t s ⟨by linarith, le_rfl⟩
        dsimp only [Q_star] at hQt; rw [atC_finset_prod] at hQt
        exact Finset.prod_ne_zero_iff.mp hQt k (Finset.mem_univ k)
      have hpos_p : 0 < ‖atC (P_fac k) z‖ := by
        rw [hf.2.2.2.2]
        exact mul_pos (pow_pos (mul_pos (mul_pos hf.2.2.1 (pow_pos hf.1 _)) (mul_pos hf.2.2.2.1 (pow_pos hf.2.1 _))) _)
          (norm_pos_iff.mpr hQ_k)
      exact norm_pos_iff.mp hpos_p
    refine ⟨hP_ne_g, ?_⟩
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨k0, hk0_d, hk0_B_lo, _, _, _, hk0_m, _⟩ := AP.hcover t
    have hk_pos : 0 < (k_exp : ℝ) / 18 - 240 := by
      have h1 := Nat.le_ceil (18 * (240 + 32 * (324 * C_93 + 1) / (c_Δ * β₀)))
      have : 0 < 32 * (324 * C_93 + 1) / (c_Δ * β₀) := by positivity
      linarith
    have hE0_ge : c_Δ * β₀ / 4 ≤
        Δ t * AP.h k0 / (AP.h k0 + circDist t (AP.θ k0)) ^ 2 +
        Δ t * AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0)) ^ 2 := by
      have hκ_8 : κ ≤ 1 / 8 := AP.hκ_le
      have hΔ_lo : c_Δ * β₀ * (AP.h k0 / 2) ≤ Δ t := by
        have h1 := (hΔ t).1; nlinarith [hk0_B_lo, hc_Δ, hβ₀]
      rcases hk0_d with hd | hd
      · have hden_le : AP.h k0 + circDist t (AP.θ k0) ≤ (5 / 4 : ℝ) * AP.h k0 := by nlinarith [AP.hh_pos k0]
        have h1 : c_Δ * β₀ / 4 ≤ Δ t * AP.h k0 / (AP.h k0 + circDist t (AP.θ k0)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (by linarith [AP.hh_pos k0, circDist_nonneg t (AP.θ k0)]))]
          have hsq : (AP.h k0 + circDist t (AP.θ k0)) ^ 2 ≤ (25 / 16 : ℝ) * (AP.h k0) ^ 2 := by
            nlinarith [AP.hh_pos k0, circDist_nonneg t (AP.θ k0)]
          nlinarith [hΔ_lo, hsq, AP.hh_pos k0, hc_Δ, hβ₀]
        linarith [div_nonneg (mul_nonneg hΔ_nn (AP.hh_pos k0).le) (sq_nonneg (AP.h k0 + circDist t (-AP.θ k0)))]
      · have hden_le : AP.h k0 + circDist t (-AP.θ k0) ≤ (5 / 4 : ℝ) * AP.h k0 := by nlinarith [AP.hh_pos k0]
        have h1 : c_Δ * β₀ / 4 ≤ Δ t * AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (by linarith [AP.hh_pos k0, circDist_nonneg t (-AP.θ k0)]))]
          have hsq : (AP.h k0 + circDist t (-AP.θ k0)) ^ 2 ≤ (25 / 16 : ℝ) * (AP.h k0) ^ 2 := by
            nlinarith [AP.hh_pos k0, circDist_nonneg t (-AP.θ k0)]
          nlinarith [hΔ_lo, hsq, AP.hh_pos k0, hc_Δ, hβ₀]
        linarith [div_nonneg (mul_nonneg hΔ_nn (AP.hh_pos k0).le) (sq_nonneg (AP.h k0 + circDist t (AP.θ k0)))]
    have hE_sum_ge : (324 * C_93 + 1) * H t ≤
        ∑ k : Fin AP.N_half, (AP.m k : ℝ) * ((k_exp : ℝ) / 18 - 240) *
          (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
           Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2) := by
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun k : Fin AP.N_half => (AP.m k : ℝ) * ((k_exp : ℝ) / 18 - 240) *
          (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
           Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2))
        (fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk_pos.le)
          (add_nonneg (div_nonneg (mul_nonneg hΔ_nn (AP.hh_pos k).le) (sq_nonneg _))
            (div_nonneg (mul_nonneg hΔ_nn (AP.hh_pos k).le) (sq_nonneg _)))) (Finset.mem_univ k0)
      have hlow : (324 * C_93 + 1) * H t ≤ (AP.m k0 : ℝ) * ((k_exp : ℝ) / 18 - 240) *
          (Δ t * AP.h k0 / (AP.h k0 + circDist t (AP.θ k0)) ^ 2 +
           Δ t * AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0)) ^ 2) := by
        have hH_nn : 0 ≤ H t := by linarith [one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t]
        have h1 := mul_le_mul_of_nonneg_left hE0_ge hk_pos.le
        have h2 : 8 * (324 * C_93 + 1) ≤ ((k_exp : ℝ) / 18 - 240) *
            (Δ t * AP.h k0 / (AP.h k0 + circDist t (AP.θ k0)) ^ 2 +
             Δ t * AP.h k0 / (AP.h k0 + circDist t (-AP.θ k0)) ^ 2) := hk_exp_ge.trans h1
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (AP.m k0))
        nlinarith [hk0_m, h3, hC_93]
      exact hlow.trans hsingle
    have hL_sum_le : ∑ k : Fin AP.N_half, (AP.m k : ℝ) * 324 *
          ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
           (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) ≤ 324 * C_93 * H t := by
      have heq : ∑ k : Fin AP.N_half, (AP.m k : ℝ) * 324 *
            ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
             (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) =
          324 * ∑ k : Fin AP.N_half, (AP.m k : ℝ) *
            ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
             (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]; linarith [AP.h93 t]
    have htot_exp : A_w * H t ≤ ∑ k : Fin AP.N_half, ((N * AP.m k : ℕ) : ℝ) *
        (((k_exp : ℝ) / 18 - 240) *
          (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
           Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2) -
         324 * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
           (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
      have hfactor : ∑ k : Fin AP.N_half, ((N * AP.m k : ℕ) : ℝ) *
          (((k_exp : ℝ) / 18 - 240) *
            (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
             Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2) -
           324 * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
             (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) =
          (N : ℝ) * ((∑ k : Fin AP.N_half, (AP.m k : ℝ) * ((k_exp : ℝ) / 18 - 240) *
              (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
               Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2)) -
            (∑ k : Fin AP.N_half, (AP.m k : ℝ) * 324 *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
               (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hfactor]
      have hdiff_ge : (1 / 8 : ℝ) * H t ≤
          (∑ k : Fin AP.N_half, (AP.m k : ℝ) * ((k_exp : ℝ) / 18 - 240) *
              (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
               Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2)) -
            (∑ k : Fin AP.N_half, (AP.m k : ℝ) * 324 *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
               (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4)) := by
        linarith [hE_sum_ge, hL_sum_le, show 0 ≤ C_93 * H t by
          have := one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t; positivity]
      have hH_nn : 0 ≤ H t := by linarith only [one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t]
      calc A_w * H t ≤ (4096 * A_w) * ((1 / 8 : ℝ) * H t) := by
              have : 0 ≤ A_w * H t := mul_nonneg hA_w.le hH_nn
              linarith only [this]
        _ ≤ (N : ℝ) * ((∑ k : Fin AP.N_half, (AP.m k : ℝ) * ((k_exp : ℝ) / 18 - 240) *
              (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
               Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2)) -
            (∑ k : Fin AP.N_half, (AP.m k : ℝ) * 324 *
              ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
               (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) :=
            mul_le_mul hN_ge hdiff_ge (by linarith only [hH_nn]) (Nat.cast_nonneg N)
    calc Real.exp (A_w * H t)
        ≤ Real.exp (∑ k : Fin AP.N_half, ((N * AP.m k : ℕ) : ℝ) *
            (((k_exp : ℝ) / 18 - 240) *
              (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
               Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2) -
             324 * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
               (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) := Real.exp_le_exp.mpr htot_exp
      _ = ∏ k : Fin AP.N_half, Real.exp (((N * AP.m k : ℕ) : ℝ) *
            (((k_exp : ℝ) / 18 - 240) *
              (Δ t * AP.h k / (AP.h k + circDist t (AP.θ k)) ^ 2 +
               Δ t * AP.h k / (AP.h k + circDist t (-AP.θ k)) ^ 2) -
             324 * ((AP.h k / (AP.h k + circDist t (AP.θ k))) ^ 4 +
               (AP.h k / (AP.h k + circDist t (-AP.θ k))) ^ 4))) := Real.exp_sum _ _
      _ ≤ ∏ k : Fin AP.N_half, _ :=
          finset_prod_le_prod Finset.univ (fun _ _ => (Real.exp_pos _).le) (fun k _ => hcoeff_ge k)
  -- Eq. (9.5): `|log ‖atC Q_star (e^{it})‖| ≤ C_Q / η`.
  have h95 : ∀ t : ℝ, |Real.log ‖atC Q_star (Complex.exp (Complex.I * (t : ℂ)))‖| ≤ C_Q / η := fun t => by
    let z := Complex.exp (Complex.I * (t : ℂ))
    have hB_nn : 0 ≤ B t := hη.le.trans (hB_bds.1 t).1
    have hΔ_nn : 0 ≤ Δ t := (mul_nonneg (mul_nonneg hc_Δ.le hβ₀.le) hB_nn).trans (hΔ t).1
    have hlog_sum : Real.log ‖atC Q_star z‖ =
        ∑ k : Fin AP.N_half, ((2 + k_exp) * N * AP.m k : ℕ) *
          (Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)‖ +
           Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)‖) := by
      dsimp only [Q_star]; rw [atC_finset_prod, norm_prod]
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Q_fac, atC]; rw [eval₂_pow, norm_pow, Real.log_pow]
        change _ * Real.log ‖atC (qQuad (1 - AP.h k) (AP.θ k)) z‖ = _
        rw [atC_qQuad, show (1 - ((1 - AP.h k : ℝ) : ℂ) * Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z) *
            (1 - ((1 - AP.h k : ℝ) : ℂ) * Complex.exp (Complex.I * (AP.θ k : ℂ)) * z) =
            (1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)) *
            (1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)) by ring, norm_mul]
        have hp_pos : 0 < ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)‖ := by
          have hb0 : 0 < 1 - AP.h k := by linarith only [AP.hh_le_quarter k]
          have hb1 : 1 - AP.h k < 1 := by linarith only [AP.hh_pos k]
          have hnorm_e : ‖Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z‖ = 1 := by
            rw [norm_mul, norm_exp_I_mul, mul_one,
              show -Complex.I * (AP.θ k : ℂ) = ((-AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          have htri := norm_sub_norm_le (1 : ℂ) (((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z))
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, hnorm_e, mul_one] at htri
          linarith only [htri, hb1]
        have hm_pos : 0 < ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)‖ := by
          have hb0 : 0 < 1 - AP.h k := by linarith only [AP.hh_le_quarter k]
          have hb1 : 1 - AP.h k < 1 := by linarith only [AP.hh_pos k]
          have htri := norm_sub_norm_le (1 : ℂ) (((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z))
          rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, norm_exp_I_mul, norm_exp_I_mul,
            mul_one, mul_one] at htri; linarith only [htri, hb1]
        rw [Real.log_mul hp_pos.ne' hm_pos.ne']
      · intro k _
        have hQt : atC Q_star z ≠ 0 := by
          simpa only [Complex.ofReal_one, one_mul] using hQ_ne t 1 (by refine ⟨by norm_num, ?_⟩; linarith only [hΔ_nn])
        dsimp only [Q_star] at hQt; rw [atC_finset_prod] at hQt
        exact norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hQt k (Finset.mem_univ k))
    have hlog_abs : ∀ k : Fin AP.N_half, ∀ sgn : ℝ, |sgn| = 1 →
        |Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp ((sgn : ℂ) * Complex.I * (AP.θ k : ℂ)) * z)‖| ≤
        2 * Real.log (8 / (AP.h k + circDist t ((-sgn) * AP.θ k))) := fun k sgn hsgn => by
      let y₀ : ℂ := Complex.exp ((sgn : ℂ) * Complex.I * (AP.θ k : ℂ)) * z
      have hy₀ : ‖y₀‖ = 1 := by
        dsimp only [y₀, z]; rw [norm_mul, norm_exp_I_mul, mul_one,
          show (sgn : ℂ) * Complex.I * (AP.θ k : ℂ) = ((sgn * AP.θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hd_eq : circDist t ((-sgn) * AP.θ k) = ‖y₀ - 1‖ := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
        · simpa [y₀, z, mul_assoc] using (hchord_neg t (AP.θ k)).symm
        · simpa [y₀, z, mul_assoc] using (hchord_pos t (AP.θ k)).symm
      have hb0 : 0 < 1 - AP.h k := by linarith [AP.hh_le_quarter k]
      have hb1 : 1 - AP.h k < 1 := by linarith [AP.hh_pos k]
      have hnb := norm_one_sub_lin_bounds hb0 hb1 (by linarith) (by linarith) (AP.hh_pos k) hy₀ hd_eq
        le_rfl (by linarith [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)])
      let d := circDist t ((-sgn) * AP.θ k)
      have hd_le2 : d ≤ 2 := by
        calc d = ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (((-sgn) * AP.θ k : ℝ) : ℂ))‖ := rfl
          _ ≤ 1 + 1 := (norm_sub_le _ _).trans (by rw [norm_exp_I_mul, norm_exp_I_mul])
          _ = 2 := by norm_num
      have hhi_2 : ‖1 - ((1 - AP.h k : ℝ) : ℂ) * y₀‖ ≤ 2 := by
        have htri := norm_sub_le (1 : ℂ) (((1 - AP.h k : ℝ) : ℂ) * y₀)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, hy₀, mul_one] at htri
        linarith only [htri, hb1]
      have hlog_hi : Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * y₀‖ ≤ Real.log (8 / (AP.h k + d)) :=
        Real.log_le_log (by linarith only [hnb.2.2.1, AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)])
          (hhi_2.trans (by rw [le_div_iff₀ (by linarith only [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)])]; linarith only [AP.hh_le_quarter k, hd_le2]))
      have hlog_lo : -2 * Real.log (8 / (AP.h k + d)) ≤ Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * y₀‖ := by
        have h1 : (AP.h k + d) / 6 ≤ ‖1 - ((1 - AP.h k : ℝ) : ℂ) * y₀‖ := by linarith [hnb.2.2.1]
        have h2 : Real.log ((AP.h k + d) / 6) ≤ Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * y₀‖ :=
          Real.log_le_log (by linarith [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)]) h1
        have h3 : Real.log ((AP.h k + d) / 6) = -Real.log (6 / (AP.h k + d)) := by
          rw [← Real.log_inv, inv_div]
        have h4 : Real.log (6 / (AP.h k + d)) ≤ Real.log (8 / (AP.h k + d)) :=
          Real.log_le_log (div_pos (by norm_num) (by linarith [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)]))
            (div_le_div_of_nonneg_right (by norm_num) (by linarith [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)]))
        have h5 : 0 ≤ Real.log (8 / (AP.h k + d)) :=
          Real.log_nonneg (by rw [one_le_div (by linarith only [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)])]; linarith only [AP.hh_le_quarter k, hd_le2])
        linarith only [h2, h3, h4, h5]
      have hlog_nn : 0 ≤ Real.log (8 / (AP.h k + d)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith only [AP.hh_pos k, circDist_nonneg t ((-sgn) * AP.θ k)])]; linarith only [AP.hh_le_quarter k, hd_le2])
      exact abs_le.mpr ⟨by linarith only [hlog_lo], by linarith only [hlog_hi, hlog_nn]⟩
    rw [hlog_sum]
    calc |∑ k : Fin AP.N_half, _|
        ≤ ∑ k : Fin AP.N_half, (((2 + k_exp) * N * AP.m k : ℕ) : ℝ) *
            (|Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)‖| +
             |Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)‖|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ k : Fin AP.N_half, ((2 + k_exp) * N : ℕ) * (2 : ℝ) *
            ((AP.m k : ℝ) * (Real.log (8 / (AP.h k + circDist t (AP.θ k))) +
              Real.log (8 / (AP.h k + circDist t (-AP.θ k))))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := hlog_abs k (-1) (by norm_num)
          have h2 := hlog_abs k 1 (by norm_num)
          simp only [Complex.ofReal_neg, neg_mul, one_mul, neg_neg, Complex.ofReal_one] at h1 h2
          rw [← neg_mul] at h1
          have hsum_le : |Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)‖| +
              |Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)‖| ≤
              2 * (Real.log (8 / (AP.h k + circDist t (AP.θ k))) +
                Real.log (8 / (AP.h k + circDist t (-AP.θ k)))) := by linarith only [h1, h2]
          push_cast
          have hcast_eq : (1 - (AP.h k : ℂ)) = ((1 - AP.h k : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast_eq]
          calc (2 + (k_exp : ℝ)) * (N : ℝ) * (AP.m k : ℝ) *
                  (|Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (-Complex.I * (AP.θ k : ℂ)) * z)‖| +
                   |Real.log ‖1 - ((1 - AP.h k : ℝ) : ℂ) * (Complex.exp (Complex.I * (AP.θ k : ℂ)) * z)‖|)
              ≤ (2 + (k_exp : ℝ)) * (N : ℝ) * (AP.m k : ℝ) *
                  (2 * (Real.log (8 / (AP.h k + circDist t (AP.θ k))) +
                    Real.log (8 / (AP.h k + circDist t (-AP.θ k))))) :=
                mul_le_mul_of_nonneg_left hsum_le
                  (mul_nonneg (mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k_exp]) (Nat.cast_nonneg N)) (Nat.cast_nonneg _))
            _ = (2 + (k_exp : ℝ)) * (N : ℝ) * 2 *
                  ((AP.m k : ℝ) * (Real.log (8 / (AP.h k + circDist t (AP.θ k))) +
                    Real.log (8 / (AP.h k + circDist t (-AP.θ k))))) := by ring
      _ = ((2 + k_exp) * N : ℕ) * 2 * ∑ k : Fin AP.N_half,
            (AP.m k : ℝ) * (Real.log (8 / (AP.h k + circDist t (AP.θ k))) +
              Real.log (8 / (AP.h k + circDist t (-AP.θ k)))) := by rw [← Finset.mul_sum]
      _ ≤ ((2 + k_exp) * N : ℕ) * 2 * (C_92 / η) :=
            mul_le_mul_of_nonneg_left (AP.h92b t) (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      _ = C_Q / η := by dsimp only [C_Q]; push_cast; ring
  exact ⟨P_star, Q_star, {
    hdeg := hdeg
    hQ_ne := hQ_ne
    hP_ne_gamma := fun t => (hgamma_both t).1
    h94_T := h94_T
    h94_gamma := fun t => (hgamma_both t).2
    h95 := h95
  }⟩

end Boundary12
