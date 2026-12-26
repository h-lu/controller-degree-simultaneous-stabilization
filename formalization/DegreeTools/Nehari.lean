module

public import DegreeTools.WienerAlgebra
public import DegreeTools.WienerMatching
public import DegreeTools.LogLift
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nehari Dichotomy for Real Holomorphic Functions on an Inner Annulus

Given `g` holomorphic and real on `{z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}` with boundary bound
`lim sup_{‖z‖ ↑ 1} ‖g z‖ ≤ 1`, this module proves `Nehari.dichotomy`:
either
1. there exists a real holomorphic function `h` on `ball 0 1` and `Λ < 1` with `‖g z + h z‖ ≤ Λ`
   on an inner annulus `r₁ < ‖z‖ < 1`; or
2. `g` continues holomorphically and nonvanishingly across `T` to an annulus `r₁ < ‖z‖ < R`
   (`R > 1`), real-symmetric, unimodular on `T`, with strictly negative winding number `m < 0`.

The proof is measure-light: it uses the probability measure
`circleProb := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))` on `ℝ`, the
Hilbert–Schmidt Hankel operator `H_g` on `ℓ²(ℕ, ℂ)`, Hahn–Banach on `Lp ℂ 1 circleProb` with
the Poisson kernel for `‖H_g‖ < 1`, and compactness + analytic order cancellation for `‖H_g‖ = 1`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Metric
open scoped Real Topology BigOperators ENNReal ComplexConjugate InnerProductSpace

namespace Nehari

abbrev L2N := lp (fun _ : ℕ => ℂ) 2

/-! ### 1. Probability measure on `[0, 2π]` and Fourier Parseval -/

/-- Normalized Lebesgue measure `(2π)⁻¹ dθ` on `(0, 2π]`. -/
def circleProb : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure circleProb := by
  constructor
  simp only [circleProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem integral_circleProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ θ, f θ ∂circleProb = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
  rw [circleProb, integral_smul_measure,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]

theorem integral_finset_sum_circleProb {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) circleProb) :
    ∫ θ, ∑ i ∈ s, f i θ ∂circleProb = ∑ i ∈ s, ∫ θ, f i θ ∂circleProb := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : Integrable (fun θ => ∑ i ∈ s, f i θ) circleProb := by
      have hf' : ∀ i ∈ s, Integrable (f i) circleProb := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ih ha hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hf' b (Finset.mem_insert_self b t)).add
          (iht fun i hi => hf' i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → ℕ → E} {a : ι → E} (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem integrable_circleProb_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f circleProb := by
  rw [circleProb]
  exact ((hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).smul_measure
    (by simp)

/-- Fourier character `θ ↦ exp (i k θ)`. -/
def eChar (k : ℤ) (θ : ℝ) : ℂ := exp (I * (k : ℂ) * (θ : ℂ))

theorem norm_eChar (k : ℤ) (θ : ℝ) : ‖eChar k θ‖ = 1 := by
  dsimp only [eChar]
  rw [show I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_eChar (k : ℤ) : Continuous (eChar k) := by
  unfold eChar; fun_prop

theorem eChar_add (k m : ℤ) (θ : ℝ) : eChar (k + m) θ = eChar k θ * eChar m θ := by
  dsimp only [eChar]; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem conj_eChar (k : ℤ) (θ : ℝ) : conj (eChar k θ) = eChar (-k) θ := by
  dsimp only [eChar]; rw [← exp_conj]; congr 1; simp [mul_comm]

theorem eChar_zero (θ : ℝ) : eChar 0 θ = 1 := by simp [eChar]

theorem eChar_nat (n : ℕ) (θ : ℝ) : eChar n θ = (exp (I * (θ : ℂ))) ^ n := by
  dsimp only [eChar]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem eChar_neg_nat (n : ℕ) (θ : ℝ) : eChar (-(n : ℤ)) θ = (exp (I * (θ : ℂ))) ^ (-(n : ℤ)) := by
  dsimp only [eChar]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem integral_eChar (k : ℤ) : ∫ θ, eChar k θ ∂circleProb = if k = 0 then 1 else 0 := by
  rw [integral_circleProb]
  split_ifs with hk
  · subst hk
    simp only [eChar_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; field_simp [Real.pi_ne_zero]
  · have hne : I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => exp (I * (k : ℂ) * (t : ℂ)) / (I * (k : ℂ))) (eChar k θ) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => I * (k : ℂ) * (t : ℂ)) (I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (k : ℂ))
      have h2 := h1.cexp.div_const (I * (k : ℂ))
      convert h2 using 1; dsimp only [eChar]; field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_eChar k).intervalIntegrable _ _)]
    have hper : exp (I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hper]; simp

/-- Finite Fourier Parseval identity on `circleProb`. -/
theorem parseval_finset (s : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ, ‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 ∂circleProb = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have hc : (∫ θ, ((‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 : ℝ) : ℂ) ∂circleProb) =
      ((∑ k ∈ s, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : ∀ θ : ℝ, ((‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ s, ∑ m ∈ s, (a k * conj (a m)) * eChar (k - m) θ := fun θ => by
      rw [show ((‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 : ℝ) : ℂ) =
        (∑ k ∈ s, a k * eChar k θ) * conj (∑ m ∈ s, a m * eChar m θ) by
          rw [mul_comm, Complex.conj_mul']; norm_cast]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, conj_eChar, sub_eq_add_neg, eChar_add]; ring
    simp_rw [hrew]
    rw [integral_finset_sum_circleProb s (fun k θ => ∑ m ∈ s, (a k * conj (a m)) * eChar (k - m) θ) fun k _ =>
      integrable_circleProb_of_continuous (by fun_prop)]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum_circleProb s (fun m θ => (a k * conj (a m)) * eChar (k - m) θ) fun m _ =>
      integrable_circleProb_of_continuous (by fun_prop)]
    calc ∑ m ∈ s, ∫ θ, (a k * conj (a m)) * eChar (k - m) θ ∂circleProb
        = ∑ m ∈ s, (a k * conj (a m)) * (if k - m = 0 then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, integral_eChar]
      _ = a k * conj (a k) := by
          simp [sub_eq_zero, Finset.sum_ite_eq, hk]
      _ = (‖a k‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.conj_mul']
  have hre : ((∫ θ, ‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 ∂circleProb : ℝ) : ℂ) =
      ∫ θ, ((‖∑ k ∈ s, a k * eChar k θ‖ ^ 2 : ℝ) : ℂ) ∂circleProb := (integral_ofReal).symm
  exact Complex.ofReal_injective (hre.trans hc)

/-- Parseval identity for an `ℓ¹`-summable Fourier series on `circleProb`. -/
theorem parseval_tsum {a : ℤ → ℂ} (ha : Summable (fun k : ℤ => ‖a k‖)) :
    ∫ θ, ‖∑' k : ℤ, a k * eChar k θ‖ ^ 2 ∂circleProb = ∑' k : ℤ, ‖a k‖ ^ 2 := by
  let B : ℝ := ∑' k : ℤ, ‖a k‖
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hsum2 : Summable (fun k : ℤ => ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (ha.le_tsum k fun _ _ => norm_nonneg _) (norm_nonneg (a k)))
      (ha.mul_right B)
  have hpt : ∀ θ : ℝ, Tendsto (fun N : ℕ => ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k * eChar k θ‖ ^ 2)
      atTop (𝓝 (‖∑' k : ℤ, a k * eChar k θ‖ ^ 2)) := fun θ => by
    have hsumθ : Summable (fun k : ℤ => a k * eChar k θ) := by
      have hnb : ∀ k : ℤ, ‖a k * eChar k θ‖ = ‖a k‖ := fun k => by rw [norm_mul, norm_eChar, mul_one]
      have ha' : Summable (fun k : ℤ => ‖a k * eChar k θ‖) := by simpa only [hnb] using ha
      exact ha'.of_norm (f := fun k : ℤ => a k * eChar k θ)
    have ht : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k * eChar k θ)
        atTop (𝓝 (∑' k : ℤ, a k * eChar k θ)) := by
      have hcov : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) N) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s => by
          let N : ℕ := s.sup Int.natAbs
          refine ⟨N, fun n hn k hk => Finset.mem_Icc.mpr ?_⟩
          have habs : k.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hk).trans hn
          omega
      exact hsumθ.hasSum.comp hcov
    exact (ht.norm).pow 2
  have hlhs : Tendsto (fun N : ℕ => ∫ θ, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k * eChar k θ‖ ^ 2 ∂circleProb)
      atTop (𝓝 (∫ θ, ‖∑' k : ℤ, a k * eChar k θ‖ ^ 2 ∂circleProb)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun N => (show Continuous fun θ => ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k * eChar k θ‖ ^ 2 by
        have := fun k : ℤ => continuous_const (y := a k).mul (continuous_eChar k)
        fun_prop).aestronglyMeasurable)
      (integrable_const _)
      (fun N => Eventually.of_forall fun θ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        calc ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k * eChar k θ‖
            ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k * eChar k θ‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ := by simp [norm_eChar]
          _ ≤ B := ha.sum_le_tsum _ fun _ _ => norm_nonneg _)
      (Eventually.of_forall hpt)
  have hrhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2)
      atTop (𝓝 (∑' k : ℤ, ‖a k‖ ^ 2)) := by
    have hcov : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun s => by
        let N := s.sup Int.natAbs
        refine ⟨N, fun n hn k hk => Finset.mem_Icc.mpr ?_⟩
        have habs : k.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hk).trans hn
        omega
    exact hsum2.hasSum.comp hcov
  simp_rw [parseval_finset] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- A nonnegative continuous function with zero `circleProb` integral vanishes on `(0, 2π)`. -/
theorem eq_zero_of_integral_circleProb_eq_zero {f : ℝ → ℝ}
    (hc : Continuous f) (hnn : ∀ θ : ℝ, 0 ≤ f θ)
    (hint : ∫ θ, f θ ∂circleProb = 0) :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), f θ = 0 := by
  intro θ₀ hθ₀
  by_contra hne
  have hpos : 0 < f θ₀ := lt_of_le_of_ne (hnn θ₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuous_iff.mp hc θ₀ (f θ₀ / 2) (half_pos hpos)
  let δ' := min δ (min θ₀ (2 * Real.pi - θ₀)) / 2
  have hδ' : 0 < δ' := by
    have : 0 < min δ (min θ₀ (2 * Real.pi - θ₀)) := lt_min hδ (lt_min hθ₀.1 (sub_pos.mpr hθ₀.2))
    dsimp only [δ']; linarith
  have hsub : Ioc (θ₀ - δ') (θ₀ + δ') ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun x hx => by
    have h1 : δ' ≤ θ₀ / 2 := by
      dsimp only [δ']; linarith [min_le_right δ (min θ₀ (2 * Real.pi - θ₀)), min_le_left θ₀ (2 * Real.pi - θ₀)]
    have h2 : δ' ≤ (2 * Real.pi - θ₀) / 2 := by
      dsimp only [δ']; linarith [min_le_right δ (min θ₀ (2 * Real.pi - θ₀)), min_le_right θ₀ (2 * Real.pi - θ₀)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hge : ∀ x ∈ Ioc (θ₀ - δ') (θ₀ + δ'), f θ₀ / 2 ≤ f x := fun x hx => by
    have hd : dist x θ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ' ≤ δ / 2 := by dsimp only [δ']; linarith [min_le_left δ (min θ₀ (2 * Real.pi - θ₀))]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := hδ_le x hd
    rw [Real.dist_eq, abs_lt] at this; linarith
  have hI_int : IntegrableOn f (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlow : (2 * Real.pi)⁻¹ * ((f θ₀ / 2) * (2 * δ')) ≤ ∫ θ, f θ ∂circleProb := by
    rw [circleProb, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (f θ₀ / 2) * (2 * δ')
        = ∫ _ in Ioc (θ₀ - δ') (θ₀ + δ'), (f θ₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
      _ ≤ ∫ θ in Ioc (θ₀ - δ') (θ₀ + δ'), f θ :=
            setIntegral_mono_on (integrableOn_const (by simp)) (hI_int.mono_set hsub)
              measurableSet_Ioc hge
      _ ≤ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ :=
            setIntegral_mono_set hI_int (Eventually.of_forall hnn) (Eventually.of_forall hsub)
  have hpos_l : 0 < (2 * Real.pi)⁻¹ * ((f θ₀ / 2) * (2 * δ')) := by positivity
  linarith

/-- Helper: `L²` norm squared of `x : L2N` as `∑' n, ‖x n‖^2`. -/
theorem norm_sq_L2N (x : L2N) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  simpa [Real.rpow_two] using h

/-- Helper: membership in `L2N` from `Summable (fun n => ‖f n‖^2)`. -/
theorem memℓp_two_of_summable_sq {f : ℕ → ℂ} (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) :
    Memℓp f 2 := by
  refine memℓp_gen ?_
  simpa [Real.rpow_two] using hf

/-- Construct an element of `L2N` from a square-summable sequence. -/
def mkL2 (f : ℕ → ℂ) (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) : L2N :=
  ⟨f, memℓp_two_of_summable_sq hf⟩

@[simp] theorem mkL2_apply (f : ℕ → ℂ) (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) (n : ℕ) :
    mkL2 f hf n = f n := rfl

theorem inner_L2N (x y : L2N) : ⟪x, y⟫_ℂ = ∑' n : ℕ, conj (x n) * y n := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp [Complex.inner, mul_comm]

/-! ### 2. Unscaled Laurent coefficients on an inner annulus `r₀ < ‖z‖ < 1` -/

/-- Unscaled Laurent coefficient computed on circle `‖w‖ = r`. -/
def uCoeff (r : ℝ) (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), w ^ (-k - 1) * g w)

theorem uCoeff_eq_laurentCoeff {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) (k : ℤ) :
    uCoeff r g k = WienerAlgebra.laurentCoeff r g k * (r : ℂ) ^ (-k) := by
  dsimp only [uCoeff, WienerAlgebra.laurentCoeff]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [mul_assoc ((2 * Real.pi * I)⁻¹ * _), ← zpow_add₀ hrc, add_neg_cancel, zpow_zero, mul_one]

theorem uCoeff_indep {r₀ r s : ℝ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hr1 : r₀ < r) (hr2 : r < 1) (hs1 : r₀ < s) (hs2 : s < 1)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}) (k : ℤ) :
    uCoeff r g k = uCoeff s g k := by
  dsimp only [uCoeff]; congr 1
  have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (-k - 1) * g w) {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-k - 1)) {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} from
      fun w hw => (hasDerivAt_zpow (-k - 1) w (Or.inl (norm_pos_iff.mp (hr₀.trans hw.1)))).differentiableAt.differentiableWithinAt).mul hg
  rcases le_total r s with h | h
  · exact WienerAlgebra.circleIntegral_eq_of_annulus hr₀.le hr1 h hs2 hd
  · exact (WienerAlgebra.circleIntegral_eq_of_annulus hr₀.le hs1 h hr2 hd).symm

theorem uCoeff_conj {r₀ r : ℝ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hr1 : r₀ < r) (hr2 : r < 1)
    (hgr : ∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 → g (conj z) = conj (g z)) (k : ℤ) :
    conj (uCoeff r g k) = uCoeff r g k := by
  have hr : 0 < r := hr₀.trans hr1
  have h1 := WienerAlgebra.isReal_laurentCoeff hr (fun z hz => hgr z (hz.symm ▸ hr1) (hz.symm ▸ hr2)) k
  rw [uCoeff_eq_laurentCoeff hr, map_mul, Complex.conj_eq_iff_im.mpr h1, map_zpow₀, Complex.conj_ofReal]

theorem uCoeff_bounds {r₀ q₁ q₂ : ℝ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hq1_lo : r₀ < q₁) (hq1_hi : q₁ < 1) (hq2_lo : r₀ < q₂) (hq2_hi : q₂ < 1)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}) :
    ∃ B ≥ 0,
      (∀ n : ℕ, ‖uCoeff ((r₀ + 1) / 2) g n‖ ≤ B / q₂ ^ n) ∧
      (∀ n : ℕ, ‖uCoeff ((r₀ + 1) / 2) g (-(n : ℤ) - 1)‖ ≤ B * q₁ ^ (n + 1)) := by
  let rm := (r₀ + 1) / 2
  have hrm1 : r₀ < rm := by dsimp only [rm]; linarith
  have hrm2 : rm < 1 := by dsimp only [rm]; linarith
  let s₁ := (r₀ + min q₁ rm) / 2
  let s₂ := (max q₂ rm + 1) / 2
  let r₁ := (min q₁ rm + q₁) / 2
  let r₂ := (max q₂ rm + q₂) / 2
  -- Simpler: bound directly on circles `s = q₁` and `s = q₂`!
  have hpi : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hK : IsCompact {w : ℂ | min q₁ q₂ ≤ ‖w‖ ∧ ‖w‖ ≤ max q₁ q₂} :=
    (isCompact_closedBall (0 : ℂ) (max q₁ q₂)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn
    (hg.continuousOn.mono fun w hw => ⟨(lt_min hq1_lo hq2_lo).trans_le hw.1, hw.2.trans_lt (max_lt hq1_hi hq2_hi)⟩)
  refine ⟨max B₀ 0, le_max_right _ _, fun n => ?_, fun n => ?_⟩
  · have hq2_pos : 0 < q₂ := hr₀.trans hq2_lo
    rw [uCoeff_indep hr₀ hrm1 hrm2 hq2_lo hq2_hi hg n]
    dsimp only [uCoeff]; rw [norm_mul, hpi]
    have hci := WienerAlgebra.norm_circleIntegral_le
      (f := fun w : ℂ => w ^ (-(n : ℤ) - 1) * g w) hq2_pos.le (M := q₂ ^ (-(n : ℤ) - 1) * max B₀ 0) fun w hw => by
        have hwn : ‖w‖ = q₂ := mem_sphere_zero_iff_norm.mp hw
        rw [norm_mul, norm_zpow, hwn]
        exact mul_le_mul_of_nonneg_left ((hB₀ w ⟨hwn.symm ▸ min_le_right _ _, hwn.symm ▸ le_max_right _ _⟩).trans
          (le_max_left _ _)) (zpow_nonneg hq2_pos.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, q₂), w ^ (-(n : ℤ) - 1) * g w‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * q₂ * (q₂ ^ (-(n : ℤ) - 1) * max B₀ 0)) := by gcongr
      _ = max B₀ 0 / q₂ ^ n := by
          rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_succ']
          field_simp [Real.pi_ne_zero, hq2_pos.ne', (pow_pos hq2_pos n).ne']
  · have hq1_pos : 0 < q₁ := hr₀.trans hq1_lo
    rw [uCoeff_indep hr₀ hrm1 hrm2 hq1_lo hq1_hi hg (-(n : ℤ) - 1)]
    dsimp only [uCoeff]; rw [norm_mul, hpi]
    have hci := WienerAlgebra.norm_circleIntegral_le
      (f := fun w : ℂ => w ^ (-(-(n : ℤ) - 1) - 1) * g w) hq1_pos.le (M := q₁ ^ (n : ℕ) * max B₀ 0) fun w hw => by
        have hwn : ‖w‖ = q₁ := mem_sphere_zero_iff_norm.mp hw
        rw [norm_mul, norm_zpow, hwn, show -(-(n : ℤ) - 1) - 1 = (n : ℤ) by ring, zpow_natCast]
        exact mul_le_mul_of_nonneg_left ((hB₀ w ⟨hwn.symm ▸ min_le_left _ _, hwn.symm ▸ le_max_left _ _⟩).trans
          (le_max_left _ _)) (pow_nonneg hq1_pos.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, q₁), w ^ (-(-(n : ℤ) - 1) - 1) * g w‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * q₁ * (q₁ ^ n * max B₀ 0)) := by gcongr
      _ = max B₀ 0 * q₁ ^ (n + 1) := by
          rw [pow_succ']; field_simp [Real.pi_ne_zero]

/-- On `r₀ < ‖z‖ < 1`, `g(z)` splits as `g_pos(z) + g_neg(z)` where `g_pos` is holomorphic on `ball 0 1`
and `g_neg(z) = ∑' n, c(-n-1) z^{-(n+1)}` is holomorphic on `{z | r₀ < ‖z‖}`. -/
theorem laurent_split {r₀ : ℝ} {g : ℂ → ℂ} (hr₀ : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}) :
    let c := uCoeff ((r₀ + 1) / 2) g
    let g_pos : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n
    let g_neg : ℂ → ℂ := fun z => ∑' n : ℕ, c (-(n : ℤ) - 1) * z ^ (-(n : ℤ) - 1)
    DifferentiableOn ℂ g_pos (ball 0 1) ∧
    DifferentiableOn ℂ g_neg {z : ℂ | r₀ < ‖z‖} ∧
    (∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 → g z = g_pos z + g_neg z) := by
  intro c g_pos g_neg
  have hgp : DifferentiableOn ℂ g_pos (ball 0 1) := fun z hz => by
    let q := (max r₀ ‖z‖ + 1) / 2
    have hq_lo : r₀ < q := by dsimp only [q]; linarith [le_max_left r₀ ‖z‖, max_lt hr₀_lt (mem_ball_zero_iff.mp hz)]
    have hq_hi : q < 1 := by dsimp only [q]; linarith [max_lt hr₀_lt (mem_ball_zero_iff.mp hz)]
    have hzq : ‖z‖ < q := by dsimp only [q]; linarith [le_max_right r₀ ‖z‖, max_lt hr₀_lt (mem_ball_zero_iff.mp hz)]
    have hq_pos : 0 < q := hr₀.trans hq_lo
    let s := (q + 1) / 2
    have hs_lo : r₀ < s := by dsimp only [s]; linarith
    have hs_hi : s < 1 := by dsimp only [s]; linarith
    have hqs : q < s := by dsimp only [s]; linarith
    obtain ⟨B, hB, hpos, _⟩ := uCoeff_bounds hr₀ hq_lo hq_hi hs_lo hs_hi hg
    have hsum : Summable (fun n : ℕ => ‖c n * (q : ℂ) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
        calc ‖c n‖ * q ^ n ≤ (B / s ^ n) * q ^ n := mul_le_mul_of_nonneg_right (hpos n) (by positivity)
          _ = B * (q / s) ^ n := by rw [div_pow q s n]; ring)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one (hq_pos.trans hqs)).mpr hqs)).mul_left B)
    have hd := WienerAlgebra.differentiableOn_powerSeries hq_pos hsum
    have heq : EqOn (fun w => ∑' n : ℕ, (c n * (q : ℂ) ^ n) * (w / (q : ℂ)) ^ n) g_pos (ball 0 q) := fun w _ => by
      refine tsum_congr fun n => ?_
      rw [div_pow]; have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      field_simp [pow_ne_zero n hqc]
    exact ((hd.congr fun w hw => (heq hw).symm).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzq))).differentiableWithinAt
  have hgn : DifferentiableOn ℂ g_neg {z : ℂ | r₀ < ‖z‖} := fun z hz => by
    let q := (r₀ + min ‖z‖ 1) / 2
    have hq_lo : r₀ < q := by dsimp only [q]; linarith [lt_min hz hr₀_lt]
    have hq_hi : q < 1 := by dsimp only [q]; linarith [min_le_right ‖z‖ 1, lt_min hz hr₀_lt]
    have hqz : q < ‖z‖ := by dsimp only [q]; linarith [min_le_left ‖z‖ 1, lt_min hz hr₀_lt]
    have hq_pos : 0 < q := hr₀.trans hq_lo
    let s := (r₀ + q) / 2
    have hs_lo : r₀ < s := by dsimp only [s]; linarith
    have hs_hi : s < 1 := by dsimp only [s]; linarith
    have hsq : s < q := by dsimp only [s]; linarith
    obtain ⟨B, hB, _, hneg⟩ := uCoeff_bounds hr₀ hs_lo hs_hi hq_lo hq_hi hg
    have hsum : Summable (fun n : ℕ => ‖c (-(n : ℤ) - 1) * (q : ℂ) ^ (-(n : ℤ) - 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le,
          show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * (q ^ (n + 1))⁻¹
            ≤ (B * s ^ (n + 1)) * (q ^ (n + 1))⁻¹ :=
              mul_le_mul_of_nonneg_right (by simpa [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] using hneg n) (by positivity)
          _ = B * (s / q) ^ (n + 1) := by rw [div_pow s q (n + 1)]; ring)
        (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hq_pos).mpr hsq)).comp_injective
          Nat.succ_injective).mul_left B)
    let a : ℕ → ℂ := fun n => match n with
      | 0 => 0
      | m + 1 => c (-(m : ℤ) - 1) * (q : ℂ) ^ (-(m : ℤ) - 1)
    have hsuma : Summable (fun n : ℕ => ‖a n‖) := by
      rw [← summable_nat_add_iff 1]; simpa [a] using hsum
    have hd := WienerAlgebra.differentiableOn_powerSeries (r := q⁻¹) (inv_pos.mpr hq_pos) hsuma
    have hz_inv : z⁻¹ ∈ ball (0 : ℂ) q⁻¹ := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hq_pos hqz
    have hcomp := (hd.differentiableAt (isOpen_ball.mem_nhds hz_inv)).comp z
      (differentiableAt_inv (norm_pos_iff.mp (hr₀.trans hz)))
    refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hqz] with w hw
    dsimp only [Function.comp_apply, g_neg]
    have hwn : q < ‖w‖ := hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (hq_pos.trans hwn)
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hterm : ∀ n : ℕ, c (-(n : ℤ) - 1) * w ^ (-(n : ℤ) - 1) =
        a (n + 1) * (w⁻¹ / (q⁻¹ : ℂ)) ^ (n + 1) := fun n => by
      dsimp only [a]
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        zpow_neg, zpow_natCast, div_pow, inv_pow, inv_pow, div_inv_eq_mul, mul_assoc]
      have hqq : ((q : ℂ) ^ (n + 1))⁻¹ * (q : ℂ) ^ (n + 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hqc)
      rw [show ((q : ℂ) ^ (n + 1))⁻¹ * ((w ^ (n + 1))⁻¹ * (q : ℂ) ^ (n + 1)) = (w ^ (n + 1))⁻¹ by
        rw [← mul_assoc, mul_comm _ (w ^ (n + 1))⁻¹, mul_assoc, hqq, mul_one]]
    have hsum_w : Summable (fun n : ℕ => a n * (w⁻¹ / (q⁻¹ : ℂ)) ^ n) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow, norm_div, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
        have hle1 : (‖w‖⁻¹ / q⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by
          rw [div_inv_eq_mul]
          exact (inv_mul_le_iff₀ (hq_pos.trans hwn)).mpr (by linarith))
        exact mul_le_of_le_one_right (norm_nonneg _) hle1) hsuma)
    simp only [Complex.ofReal_inv]
    rw [hsum_w.tsum_eq_zero_add]
    simp only [a, zero_mul, zero_add]
    exact tsum_congr hterm
  refine ⟨hgp, hgn, fun z hlo hhi => ?_⟩
  let s₁ := (r₀ + min ‖z‖ ((r₀ + 1) / 2)) / 2
  let s₂ := (max ‖z‖ ((r₀ + 1) / 2) + 1) / 2
  let rm := (r₀ + 1) / 2
  have hs₁ : r₀ < s₁ := by dsimp only [s₁]; linarith [lt_min hlo (show r₀ < rm by dsimp only [rm]; linarith)]
  have hs₂ : s₂ < 1 := by dsimp only [s₂]; linarith [max_lt hhi (show rm < 1 by dsimp only [rm]; linarith)]
  have hrms₁ : s₁ < rm := by dsimp only [s₁, rm]; linarith [min_le_right ‖z‖ ((r₀ + 1) / 2)]
  have hrms₂ : rm < s₂ := by dsimp only [s₂, rm]; linarith [le_max_right ‖z‖ ((r₀ + 1) / 2)]
  have hz₁ : s₁ < ‖z‖ := by dsimp only [s₁]; linarith [min_le_left ‖z‖ ((r₀ + 1) / 2)]
  have hz₂ : ‖z‖ < s₂ := by dsimp only [s₂]; linarith [le_max_left ‖z‖ ((r₀ + 1) / 2)]
  have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hg.continuousOn.mono fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩)
  have hrm_pos : 0 < rm := hr₀.trans (by dsimp only [rm]; linarith)
  have hrmc : (rm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrm_pos.ne'
  have hev := WienerAlgebra.evalA_laurentSeq hr₀ hs₁ hrms₁ hrms₂ hs₂ (le_max_right B 0) hg
    (fun w a b => (hB w ⟨a, b⟩).trans (le_max_left B 0)) hz₁ hz₂
  obtain ⟨hpos, hneg, _⟩ := WienerAlgebra.laurentCoeff_bounds hr₀ hs₁ hrms₁ hrms₂ hs₂ (le_max_right B 0) hg
    (fun w a b => (hB w ⟨a, b⟩).trans (le_max_left B 0))
  have hs_pos : Summable (fun n : ℕ => WienerAlgebra.laurentCoeff rm g n * (z / (rm : ℂ)) ^ (n : ℤ)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul, norm_zpow, zpow_natCast, norm_div, Complex.norm_real, Real.norm_of_nonneg hrm_pos.le]
      calc ‖WienerAlgebra.laurentCoeff rm g n‖ * (‖z‖ / rm) ^ n
          ≤ (max B 0 * (rm / s₂) ^ n) * (‖z‖ / rm) ^ n := mul_le_mul_of_nonneg_right (hpos n) (by positivity)
        _ = max B 0 * (‖z‖ / s₂) ^ n := by
            rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hrm_pos.ne'])
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) (hrm_pos.trans hrms₂).le)
        ((div_lt_one (hrm_pos.trans hrms₂)).mpr hz₂)).mul_left _))
  have hs_neg : Summable (fun n : ℕ => WienerAlgebra.laurentCoeff rm g (-((n : ℤ) + 1)) * (z / (rm : ℂ)) ^ (-((n : ℤ) + 1))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hrm_pos.le,
        show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      have hn := hneg n; rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hn
      calc ‖WienerAlgebra.laurentCoeff rm g (-((n + 1 : ℕ) : ℤ))‖ * (rm / ‖z‖) ^ (n + 1)
          ≤ (max B 0 * (s₁ / rm) ^ (n + 1)) * (rm / ‖z‖) ^ (n + 1) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = max B 0 * (s₁ / ‖z‖) ^ (n + 1) := by
            rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hrm_pos.ne'])
      (((summable_geometric_of_lt_one (div_nonneg (hr₀.trans hs₁).le (hr₀.trans (hs₁.trans hz₁)).le)
        ((div_lt_one (hr₀.trans (hs₁.trans hz₁))).mpr hz₁)).comp_injective
        Nat.succ_injective).mul_left _))
  rw [← hev, WienerAlgebra.evalA]
  simp only [WienerAlgebra.laurentSeq_apply]
  rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => WienerAlgebra.laurentCoeff rm g m * (z / (rm : ℂ)) ^ m) hs_pos hs_neg]
  dsimp only [g_pos, g_neg, c]
  congr 1
  · refine tsum_congr fun n => ?_
    rw [uCoeff_eq_laurentCoeff hrm_pos, zpow_natCast, div_pow, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n hrmc]
  · refine tsum_congr fun n => ?_
    rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, uCoeff_eq_laurentCoeff hrm_pos, div_zpow]
    have hrz : (rm : ℂ) ^ (-(n : ℤ) - 1) * (rm : ℂ) ^ (-(-(n : ℤ) - 1)) = 1 := by
      rw [← zpow_add₀ hrmc, add_neg_cancel, zpow_zero]
    field_simp [zpow_ne_zero _ hrmc]
    rw [mul_assoc, mul_assoc, hrz, mul_one]

/-! ### 3. Hankel operator on `ℓ²(ℕ, ℂ)` -/

/-- Cauchy–Schwarz for `ℓ²` series: `‖∑' n, a n * b n‖ ^ 2 ≤ (∑' n, ‖a n‖ ^ 2) * (∑' n, ‖b n‖ ^ 2)`. -/
theorem norm_tsum_mul_sq_le {a b : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖ ^ 2)) (hb : Summable (fun n : ℕ => ‖b n‖ ^ 2)) :
    Summable (fun n : ℕ => a n * b n) ∧
    ‖∑' n : ℕ, a n * b n‖ ^ 2 ≤ (∑' n : ℕ, ‖a n‖ ^ 2) * (∑' n : ℕ, ‖b n‖ ^ 2) := by
  have hnorm : Summable (fun n : ℕ => ‖a n‖ * ‖b n‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => by nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)])
      ((ha.add hb).div_const 2)
  have hab : Summable (fun n : ℕ => a n * b n) :=
    Summable.of_norm (by simpa [norm_mul] using hnorm)
  refine ⟨hab, ?_⟩
  let A : L2N := mkL2 (fun n => conj (a n)) (by simpa using ha)
  let B : L2N := mkL2 b hb
  have hin : ⟪A, B⟫_ℂ = ∑' n : ℕ, a n * b n := by
    rw [inner_L2N]; refine tsum_congr fun n => ?_; simp [A, B]
  have hcs : ‖⟪A, B⟫_ℂ‖ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm A B
  rw [hin] at hcs
  calc ‖∑' n : ℕ, a n * b n‖ ^ 2
      ≤ (‖A‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := mul_pow _ _ 2
    _ = (∑' n : ℕ, ‖a n‖ ^ 2) * (∑' n : ℕ, ‖b n‖ ^ 2) := by
        rw [norm_sq_L2N A, norm_sq_L2N B]; simp [A, B]

/-- For a geometrically decaying sequence `c(-j-ℓ-1)`, the Hankel matrix is Hilbert–Schmidt
and induces a bounded linear operator `op : L2N →L[ℂ] L2N` satisfying compactness
(coordinatewise convergence on bounded sets implies norm convergence of images). -/
theorem hankel_hs_setup {c : ℤ → ℂ} {B q : ℝ}
    (hB : 0 ≤ B) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hc_bd : ∀ n : ℕ, ‖c (-(n : ℤ) - 1)‖ ≤ B * q ^ (n + 1)) :
    let H := fun (x : L2N) (j : ℕ) => ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ
    (∀ j : ℕ, Summable (fun ℓ : ℕ => ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2)) ∧
    Summable (fun j : ℕ => ∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) ∧
    (∃ op : L2N →L[ℂ] L2N,
      (∀ (x : L2N) (j : ℕ), op x j = H x j) ∧
      (∀ (x : ℕ → L2N) (x₀ : L2N),
        (∀ m : ℕ, ‖x m‖ ≤ 1) →
        (∀ ℓ : ℕ, Tendsto (fun m : ℕ => x m ℓ) atTop (𝓝 (x₀ ℓ))) →
        Tendsto (fun m : ℕ => op (x m)) atTop (𝓝 (op x₀)))) := by
  intro H
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hrow_bd : ∀ j ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2 ≤ B ^ 2 * q ^ 2 * (q ^ 2) ^ j * (q ^ 2) ^ ℓ :=
    fun j ℓ => by
      have h := hc_bd (j + ℓ)
      rw [show -((j + ℓ : ℕ) : ℤ) - 1 = -(j : ℤ) - (ℓ : ℤ) - 1 by push_cast; ring] at h
      calc ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2
          ≤ (B * q ^ (j + ℓ + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = B ^ 2 * q ^ 2 * (q ^ 2) ^ j * (q ^ 2) ^ ℓ := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
  have hrow_sum : ∀ j : ℕ, Summable (fun ℓ : ℕ => ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) := fun j =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hrow_bd j)
      ((summable_geometric_of_lt_one hq2_nn hq2_lt).mul_left _)
  have hHS_row : ∀ j : ℕ, ∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2 ≤
      (B ^ 2 * q ^ 2 / (1 - q ^ 2)) * (q ^ 2) ^ j := fun j => by
    have h := Summable.tsum_le_tsum (hrow_bd j) (hrow_sum j)
      ((summable_geometric_of_lt_one hq2_nn hq2_lt).mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq2_nn hq2_lt] at h
    exact h.trans_eq (by ring)
  have hHS_sum : Summable (fun j : ℕ => ∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun _ => sq_nonneg _) hHS_row
      ((summable_geometric_of_lt_one hq2_nn hq2_lt).mul_left _)
  let HS : ℝ := ∑' j : ℕ, ∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2
  have hHS_nn : 0 ≤ HS := tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _
  have hx_sq : ∀ x : L2N, Summable (fun ℓ : ℕ => ‖x ℓ‖ ^ 2) := fun x => by
    have h := lp.memℓp x
    simpa [Real.rpow_two] using h.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hH_sq : ∀ (x : L2N) (j : ℕ), ‖H x j‖ ^ 2 ≤ (∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * ‖x‖ ^ 2 :=
    fun x j => by
      have := (norm_tsum_mul_sq_le (hrow_sum j) (hx_sq x)).2
      rwa [← norm_sq_L2N x] at this
  have hH_mem : ∀ x : L2N, Summable (fun j : ℕ => ‖H x j‖ ^ 2) := fun x =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hH_sq x) (hHS_sum.mul_right (‖x‖ ^ 2))
  let opL : L2N →ₗ[ℂ] L2N :=
    { toFun := fun x => mkL2 (H x) (hH_mem x)
      map_add' := fun x y => by
        ext j; dsimp only [mkL2_apply, H]
        change ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x ℓ + y ℓ) =
          (∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ) + ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * y ℓ
        have hx := (norm_tsum_mul_sq_le (hrow_sum j) (hx_sq x)).1
        have hy := (norm_tsum_mul_sq_le (hrow_sum j) (hx_sq y)).1
        simp_rw [mul_add]
        exact hx.tsum_add hy
      map_smul' := fun a x => by
        ext j; dsimp only [mkL2_apply, H, RingHom.id_apply]
        change ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (a * x ℓ) =
          a * ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ
        rw [← tsum_mul_left]; refine tsum_congr fun ℓ => by ring }
  let op : L2N →L[ℂ] L2N :=
    LinearMap.mkContinuous opL (Real.sqrt HS) fun x => by
      have hsq : ‖opL x‖ ^ 2 ≤ (Real.sqrt HS * ‖x‖) ^ 2 := by
        rw [norm_sq_L2N, mul_pow, Real.sq_sqrt hHS_nn]
        calc ∑' j : ℕ, ‖H x j‖ ^ 2
            ≤ ∑' j : ℕ, (∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * ‖x‖ ^ 2 :=
              Summable.tsum_le_tsum (hH_sq x) (hH_mem x) (hHS_sum.mul_right _)
          _ = HS * ‖x‖ ^ 2 := tsum_mul_right
      exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨hrow_sum, hHS_sum, op, fun _ _ => rfl, fun x x₀ hx_bd hx_lim => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx₀_bd : ‖x₀‖ ≤ 1 := by
    have hsq : ‖x₀‖ ^ 2 ≤ 1 := by
      rw [norm_sq_L2N]
      refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
      have hlim_s : Tendsto (fun m : ℕ => ∑ ℓ ∈ s, ‖x m ℓ‖ ^ 2) atTop (𝓝 (∑ ℓ ∈ s, ‖x₀ ℓ‖ ^ 2)) :=
        tendsto_sum_finset s fun ℓ _ => (hx_lim ℓ).norm.pow 2
      refine le_of_tendsto hlim_s (Eventually.of_forall fun m => ?_)
      calc ∑ ℓ ∈ s, ‖x m ℓ‖ ^ 2
          ≤ ∑' ℓ : ℕ, ‖x m ℓ‖ ^ 2 := (hx_sq (x m)).sum_le_tsum s fun _ _ => sq_nonneg _
        _ = ‖x m‖ ^ 2 := (norm_sq_L2N (x m)).symm
        _ ≤ 1 := by nlinarith [hx_bd m, norm_nonneg (x m)]
    nlinarith [norm_nonneg x₀]
  have hdiff_bd : ∀ m : ℕ, ‖x m - x₀‖ ≤ 2 := fun m =>
    (norm_sub_le _ _).trans (by linarith [hx_bd m, hx₀_bd])
  have htail_j : Tendsto (fun N : ℕ => ∑' j : ℕ, ∑' ℓ : ℕ, ‖c (-((j + N : ℕ) : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2)
      atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add (fun j : ℕ => ∑' ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2)
    simpa only [Nat.cast_add] using h
  obtain ⟨N₁, hN₁⟩ := (htail_j.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 16))).exists
  have htail_ℓ : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range N₁,
      ∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + M : ℕ) : ℤ) - 1)‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_sum_finset (Finset.range N₁) fun j _ =>
      tendsto_sum_nat_add (fun ℓ : ℕ => ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2)
    simpa only [Finset.sum_const_zero] using h
  obtain ⟨N₂, hN₂⟩ := (htail_ℓ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 32))).exists
  have hbox_lim : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range N₁,
      ‖∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_sum_finset (Finset.range N₁) fun j _ =>
      ((tendsto_sum_finset (Finset.range N₂) fun ℓ _ => by
        simpa [sub_self] using ((hx_lim ℓ).sub_const (x₀ ℓ)).const_mul (c (-(j : ℤ) - (ℓ : ℤ) - 1))).norm).pow 2
    simpa only [Finset.sum_const_zero, norm_zero, zero_pow two_ne_zero] using h
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hbox_lim (ε ^ 2 / 8) (by positivity)
  refine ⟨m₀, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖op (x m) - op x₀‖ ^ 2 < ε ^ 2 := by
    rw [← map_sub, norm_sq_L2N]
    have hsub_sum := hH_mem (x m - x₀)
    have hpart2 : ∑' j : ℕ, ‖H (x m - x₀) (j + N₁)‖ ^ 2 ≤
        (∑' j : ℕ, ∑' ℓ : ℕ, ‖c (-((j + N₁ : ℕ) : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * 4 := by
      calc ∑' j : ℕ, ‖H (x m - x₀) (j + N₁)‖ ^ 2
          ≤ ∑' j : ℕ, (∑' ℓ : ℕ, ‖c (-((j + N₁ : ℕ) : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * ‖x m - x₀‖ ^ 2 :=
            Summable.tsum_le_tsum (fun j => hH_sq (x m - x₀) (j + N₁))
              (hsub_sum.comp_injective (add_left_injective N₁))
              ((hHS_sum.comp_injective (add_left_injective N₁)).mul_right _)
        _ = (∑' j : ℕ, ∑' ℓ : ℕ, ‖c (-((j + N₁ : ℕ) : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * ‖x m - x₀‖ ^ 2 :=
            tsum_mul_right
        _ ≤ (∑' j : ℕ, ∑' ℓ : ℕ, ‖c (-((j + N₁ : ℕ) : ℤ) - (ℓ : ℤ) - 1)‖ ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left (by nlinarith [hdiff_bd m, norm_nonneg (x m - x₀)])
              (tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)
    have hpart1 : ∑ j ∈ Finset.range N₁, ‖H (x m - x₀) j‖ ^ 2 ≤
        2 * (∑ j ∈ Finset.range N₁, ‖∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)‖ ^ 2) +
        8 * (∑ j ∈ Finset.range N₁, ∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2) := by
      have hterm : ∀ j : ℕ, ‖H (x m - x₀) j‖ ^ 2 ≤
          2 * ‖∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)‖ ^ 2 +
          8 * ∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2 := fun j => by
        have hsj := (norm_tsum_mul_sq_le (hrow_sum j) (hx_sq (x m - x₀))).1
        have hsp : H (x m - x₀) j =
            (∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)) +
            ∑' ℓ : ℕ, c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1) * (x m (ℓ + N₂) - x₀ (ℓ + N₂)) := by
          dsimp only [H]
          have := hsj.sum_add_tsum_nat_add N₂
          simpa [lp.coeFn_sub, Pi.sub_apply] using this.symm
        rw [hsp]
        set u1 := ∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)
        set u2 := ∑' ℓ : ℕ, c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1) * (x m (ℓ + N₂) - x₀ (ℓ + N₂))
        have htri : ‖u1 + u2‖ ^ 2 ≤ 2 * ‖u1‖ ^ 2 + 2 * ‖u2‖ ^ 2 := by
          have := norm_add_le u1 u2
          nlinarith [sq_nonneg (‖u1‖ - ‖u2‖), norm_nonneg u1, norm_nonneg u2, norm_nonneg (u1 + u2)]
        have hcs_t : ‖u2‖ ^ 2 ≤
            (∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2) * 4 := by
          have := (norm_tsum_mul_sq_le
            ((hrow_sum j).comp_injective (add_left_injective N₂))
            ((hx_sq (x m - x₀)).comp_injective (add_left_injective N₂))).2
          have hsub_le : ∑' ℓ : ℕ, ‖(x m - x₀) (ℓ + N₂)‖ ^ 2 ≤ 4 := by
            calc ∑' ℓ : ℕ, ‖(x m - x₀) (ℓ + N₂)‖ ^ 2
                ≤ ∑' ℓ : ℕ, ‖(x m - x₀) ℓ‖ ^ 2 := by
                  have hsp' := (hx_sq (x m - x₀)).sum_add_tsum_nat_add N₂
                  have hnn : 0 ≤ ∑ ℓ ∈ Finset.range N₂, ‖(x m - x₀) ℓ‖ ^ 2 :=
                    Finset.sum_nonneg fun _ _ => sq_nonneg _
                  linarith
              _ = ‖x m - x₀‖ ^ 2 := (norm_sq_L2N _).symm
              _ ≤ 4 := by nlinarith [hdiff_bd m, norm_nonneg (x m - x₀)]
          calc ‖u2‖ ^ 2 ≤ (∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2) *
                  ∑' ℓ : ℕ, ‖(x m - x₀) (ℓ + N₂)‖ ^ 2 := by
                simpa [u2, lp.coeFn_sub, Pi.sub_apply] using this
            _ ≤ (∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2) * 4 :=
                mul_le_mul_of_nonneg_left hsub_le (tsum_nonneg fun _ => sq_nonneg _)
        linarith
      calc ∑ j ∈ Finset.range N₁, ‖H (x m - x₀) j‖ ^ 2
          ≤ ∑ j ∈ Finset.range N₁,
              (2 * ‖∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)‖ ^ 2 +
               8 * ∑' ℓ : ℕ, ‖c (-(j : ℤ) - ((ℓ + N₂ : ℕ) : ℤ) - 1)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hbox_lt : ∑ j ∈ Finset.range N₁,
        ‖∑ ℓ ∈ Finset.range N₂, c (-(j : ℤ) - (ℓ : ℤ) - 1) * (x m ℓ - x₀ ℓ)‖ ^ 2 < ε ^ 2 / 8 := by
      have := hm₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      exact this
    have heq_op : ∀ j : ℕ, op (x m - x₀) j = H (x m - x₀) j := fun _ => rfl
    simp_rw [heq_op]
    rw [← hsub_sum.sum_add_tsum_nat_add N₁]
    nlinarith [hpart1, hpart2, hN₁, hN₂, hbox_lt]
  nlinarith [norm_nonneg (op (x m) - op x₀), hε]

/-! ### 4. Finite Blaschke factorization for polynomials zero-free on `T` -/

/-- Factor a nonzero complex polynomial with no zeros on `sphere 0 1` as `P(z) = B(z) * Q(z)`
with `B, Q` holomorphic on `ball 0 R` (`R > 1`), `Q` zero-free on `ball 0 R`, and `‖B‖ = 1` on `T`. -/
theorem blaschke_factor_poly (P : Polynomial ℂ) (hP : P ≠ 0)
    (hT : ∀ z ∈ sphere (0 : ℂ) 1, P.eval z ≠ 0) :
    ∃ (B Q : ℂ → ℂ) (R : ℝ), 1 < R ∧
      DifferentiableOn ℂ B (ball 0 R) ∧
      DifferentiableOn ℂ Q (ball 0 R) ∧
      (∀ z ∈ ball 0 R, Q z ≠ 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖B z‖ = 1) ∧
      (∀ z ∈ ball 0 R, P.eval z = B z * Q z) := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod : ∀ z : ℂ, P.eval z = P.leadingCoeff * (P.roots.map fun a => z - a).prod := fun z => by
    have h := hsplit.eq_prod_roots
    have := congrArg (Polynomial.eval z) h
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def] using this
  have hroots_ne : ∀ a ∈ P.roots, ‖a‖ ≠ 1 := fun a ha hnorm =>
    hT a (mem_sphere_zero_iff_norm.mpr hnorm) ((Polynomial.mem_roots hP).mp ha)
  have haux : ∀ L : Multiset ℂ, (∀ a ∈ L, ‖a‖ ≠ 1) →
      ∃ (B Q : ℂ → ℂ) (R : ℝ), 1 < R ∧
        DifferentiableOn ℂ B (ball 0 R) ∧
        DifferentiableOn ℂ Q (ball 0 R) ∧
        (∀ z ∈ ball 0 R, Q z ≠ 0) ∧
        (∀ z ∈ sphere (0 : ℂ) 1, ‖B z‖ = 1) ∧
        (∀ z ∈ ball 0 R, (L.map fun a => z - a).prod = B z * Q z) := by
    intro L; induction L using Multiset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 1, fun _ => 1, 2, by norm_num, differentiableOn_const 1,
        differentiableOn_const 1, fun _ _ => one_ne_zero, fun _ _ => norm_one, fun _ _ => by simp⟩
    | @cons a L ih =>
      intro hL
      have ha : ‖a‖ ≠ 1 := hL a (Multiset.mem_cons_self a L)
      obtain ⟨B, Q, R, hR, hBd, hQd, hQne, hB1, hBQ⟩ := ih fun b hb => hL b (Multiset.mem_cons_of_mem hb)
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · let R' := min R (if a = 0 then 2 else (1 + ‖a‖⁻¹) / 2)
        have hR'_gt : 1 < R' := by
          refine lt_min hR ?_
          split_ifs with ha0
          · norm_num
          · have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr ha0)).mpr hlt
            linarith
        have hden_ne : ∀ z ∈ ball (0 : ℂ) R', 1 - conj a * z ≠ 0 := fun z hz h0 => by
          have h1 : conj a * z = 1 := by linear_combination -h0
          have hnorm := congrArg norm h1
          rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
          by_cases ha0 : a = 0
          · simp [ha0] at hnorm
          · have hlt' : ‖z‖ < ‖a‖⁻¹ := by
              have hzn : ‖z‖ < R' := mem_ball_zero_iff.mp hz
              have hR'le : R' ≤ (1 + ‖a‖⁻¹) / 2 := by
                have hmin : R' ≤ (if a = 0 then (2 : ℝ) else (1 + ‖a‖⁻¹) / 2) := min_le_right _ _
                rwa [if_neg ha0] at hmin
              have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr ha0)).mpr hlt
              linarith
            have hlt1 : ‖a‖ * ‖z‖ < 1 := by
              calc ‖a‖ * ‖z‖ < ‖a‖ * ‖a‖⁻¹ := mul_lt_mul_of_pos_left hlt' (norm_pos_iff.mpr ha0)
                _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0)
            linarith
        refine ⟨fun z => ((z - a) / (1 - conj a * z)) * B z,
                fun z => (1 - conj a * z) * Q z, R', hR'_gt,
                (((differentiableOn_id.sub_const a).div
                  ((differentiableOn_const 1).sub ((differentiableOn_const (conj a)).mul differentiableOn_id))
                  hden_ne)).mul (hBd.mono (ball_subset_ball (min_le_left _ _))),
                ((differentiableOn_const 1).sub ((differentiableOn_const (conj a)).mul differentiableOn_id)).mul
                  (hQd.mono (ball_subset_ball (min_le_left _ _))),
                fun z hz => mul_ne_zero (hden_ne z hz) (hQne z (ball_subset_ball (min_le_left _ _) hz)),
                fun z hz => by
                  rw [norm_mul, norm_div, hB1 z hz, mul_one]
                  have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
                  have hzc : conj z * z = 1 := by rw [Complex.conj_mul', hzn]; norm_num
                  have heq : ‖1 - conj a * z‖ = ‖z - a‖ := by
                    calc ‖1 - conj a * z‖ = ‖conj z * z - conj a * z‖ := by rw [hzc]
                      _ = ‖(conj z - conj a) * z‖ := by ring_nf
                      _ = ‖conj (z - a)‖ * ‖z‖ := by rw [norm_mul, map_sub]
                      _ = ‖z - a‖ := by rw [Complex.norm_conj, hzn, mul_one]
                  rw [heq, div_self]
                  intro h0; have := norm_eq_zero.mp h0; rw [sub_eq_zero] at this; rw [this] at hzn; exact ha hzn,
                fun z hz => by
                  simp only [Multiset.map_cons, Multiset.prod_cons, hBQ z (ball_subset_ball (min_le_left _ _) hz)]
                  have hd := hden_ne z hz
                  have halg : (z - a) * (B z * Q z) = (z - a) / (1 - conj a * z) * B z * ((1 - conj a * z) * Q z) := by
                    field_simp [hd]
                    rw [mul_div_cancel_right₀ _ (by simpa [mul_comm] using hd)]
                  exact halg⟩
      · let R' := min R ((1 + ‖a‖) / 2)
        have hR'_gt : 1 < R' := lt_min hR (by linarith)
        have hsub_ne : ∀ z ∈ ball (0 : ℂ) R', z - a ≠ 0 := fun z hz h0 => by
          have : z = a := sub_eq_zero.mp h0
          have hzn : ‖z‖ < R' := mem_ball_zero_iff.mp hz
          rw [this] at hzn; linarith [min_le_right R ((1 + ‖a‖) / 2)]
        refine ⟨B, fun z => (z - a) * Q z, R', hR'_gt,
                hBd.mono (ball_subset_ball (min_le_left _ _)),
                (differentiableOn_id.sub_const a).mul (hQd.mono (ball_subset_ball (min_le_left _ _))),
                fun z hz => mul_ne_zero (hsub_ne z hz) (hQne z (ball_subset_ball (min_le_left _ _) hz)),
                hB1,
                fun z hz => by
                  simp only [Multiset.map_cons, Multiset.prod_cons, hBQ z (ball_subset_ball (min_le_left _ _) hz)]
                  ring⟩
  obtain ⟨B, Q, R, hR, hBd, hQd, hQne, hB1, hBQ⟩ := haux P.roots hroots_ne
  exact ⟨B, fun z => P.leadingCoeff * Q z, R, hR, hBd,
    (differentiableOn_const _).mul hQd,
    fun z hz => mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (hQne z hz),
    hB1, fun z hz => by rw [hprod z, hBQ z hz]; ring⟩

/-! ### 5. Argument principle on a disk via `dslope` induction -/

/-- A function holomorphic and zero-free on `closedBall 0 ρ` has zero logarithmic derivative integral on `C(0, ρ)`. -/
theorem winding_zero_of_ball_nonzero {R ρ : ℝ} {f : ℂ → ℂ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hne : ∀ z ∈ closedBall (0 : ℂ) ρ, f z ≠ 0) :
    (2 * Real.pi * I)⁻¹ * (∮ z in C(0, ρ), deriv f z / f z) = 0 := by
  have hK : IsCompact (closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  have hcont : ContinuousOn f (ball 0 R) := hf.continuousOn
  have hpos_min : ∃ δ > 0, ρ + δ < R ∧ ∀ z ∈ closedBall (0 : ℂ) (ρ + δ), f z ≠ 0 := by
    let S := {z ∈ closedBall (0 : ℂ) ((ρ + R) / 2) | f z = 0}
    have hS_closed : IsClosed S := by
      have hc : ContinuousOn f (closedBall (0 : ℂ) ((ρ + R) / 2)) :=
        hcont.mono (closedBall_subset_ball (by linarith))
      exact hc.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := (0 : ℂ)))
    have hdisj : Disjoint (closedBall (0 : ℂ) ρ) S :=
      Set.disjoint_left.mpr fun z hz hs => hne z hz hs.2
    obtain ⟨d, hd, hthick⟩ := hK.exists_thickening_subset_open hS_closed.isOpen_compl hdisj.subset_compl_right
    let δ := min (d / 2) ((R - ρ) / 4)
    refine ⟨δ, lt_min (half_pos hd) (by linarith), by linarith [min_le_right (d / 2) ((R - ρ) / 4)],
      fun z hz hf0 => ?_⟩
    have hzin : z ∈ S := ⟨closedBall_subset_closedBall (by linarith [min_le_right (d / 2) ((R - ρ) / 4)]) hz, hf0⟩
    by_cases hzρ : ‖z‖ ≤ ρ
    · exact hne z (mem_closedBall_zero_iff.mpr hzρ) hf0
    · push Not at hzρ
      let w : ℂ := ((ρ / ‖z‖ : ℝ) : ℂ) * z
      have hwn : ‖w‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      have hdw : dist w z < d := by
        rw [dist_eq_norm, show w - z = (((ρ / ‖z‖ - 1 : ℝ) : ℂ) * z) by dsimp only [w]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ρ / ‖z‖ - 1 = -(‖z‖ - ρ) / ‖z‖ by field_simp [show ‖z‖ ≠ 0 by linarith]; ring,
          abs_div, abs_neg, abs_of_pos (sub_pos.mpr hzρ), abs_of_pos (by linarith : 0 < ‖z‖),
          div_mul_cancel₀ _ (by linarith)]
        have h1 : ‖z‖ ≤ ρ + δ := mem_closedBall_zero_iff.mp hz
        linarith [min_le_left (d / 2) ((R - ρ) / 4)]
      have hz_compl : z ∈ Sᶜ := hthick (mem_thickening_iff.mpr ⟨w, mem_closedBall_zero_iff.mpr hwn.le, by rwa [dist_comm]⟩)
      exact hz_compl hzin
  obtain ⟨δ, hδ, hρδR, hfne⟩ := hpos_min
  have hd_log : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 (ρ + δ)) :=
    ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.mono (ball_subset_ball hρδR.le)).div
      (hf.mono (ball_subset_ball hρδR.le))
      (fun z hz => hfne z (ball_subset_closedBall hz))
  have hz := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
    (s := ∅) countable_empty (hd_log.continuousOn.mono (closedBall_subset_ball (by linarith)))
    (fun z hz => hd_log.differentiableAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith) (ball_subset_closedBall hz.1))))
  rw [hz, mul_zero]

/-- **Argument principle on a disk (nonnegativity)**: for `f` holomorphic on `ball 0 R`, not
identically zero, and zero-free on `sphere 0 ρ` (`0 < ρ < R`), `(2πi)⁻¹ ∮_{C(0,ρ)} f'/f` is a
natural number `k`, with `k ≥ 1` whenever `f 0 = 0`. -/
theorem arg_principle_disk {R ρ : ℝ} {f : ℂ → ℂ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hf_ne : ∃ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hsph : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ k : ℕ, (2 * Real.pi * I)⁻¹ * (∮ z in C(0, ρ), deriv f z / f z) = (k : ℂ) ∧
      (f 0 = 0 → 1 ≤ k) := by
  have hZ_fin : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 R) →
      (∃ z ∈ ball (0 : ℂ) R, g z ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) ρ, g z ≠ 0) →
      {z ∈ closedBall (0 : ℂ) ρ | g z = 0}.Finite := fun g hg hne _ => by
    have hana : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
    by_contra hinf
    let seq := (Set.Infinite.natEmbedding {z ∈ closedBall (0 : ℂ) ρ | g z = 0} hinf)
    obtain ⟨w, hw, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).isSeqCompact (fun n => (seq n).2.1)
    have hw_b : w ∈ ball (0 : ℂ) R := closedBall_subset_ball hρR hw
    have hsub_inj : Function.Injective (fun n : ℕ => (seq (φ n)).1) := fun i j hij =>
      hφ_mono.injective (seq.injective (Subtype.ext hij))
    have hev_ne_w : ∀ᶠ n : ℕ in atTop, (seq (φ n)).1 ≠ w := by
      by_cases hex : ∃ n₀ : ℕ, (seq (φ n₀)).1 = w
      · obtain ⟨n₀, hn₀⟩ := hex
        exact Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn h => by
          have := hsub_inj (h.trans hn₀.symm); omega⟩
      · push Not at hex; exact Eventually.of_forall hex
    have hlim_ne : Tendsto (fun n : ℕ => (seq (φ n)).1) atTop (𝓝[≠] w) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim hev_ne_w
    rcases (hana w hw_b).eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
    · obtain ⟨z₀, hz₀, hgz₀⟩ := hne
      exact hgz₀ (hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 R).isPreconnected hw_b heq0 hz₀)
    · obtain ⟨n, hn⟩ := (hlim_ne.eventually hne0).exists
      exact hn (seq (φ n)).2.2
  have hind : ∀ (N : ℕ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball 0 R) →
      (∃ z ∈ ball (0 : ℂ) R, g z ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) ρ, g z ≠ 0) →
      (hZ : {z ∈ closedBall (0 : ℂ) ρ | g z = 0}.Finite) →
      (∑ a ∈ hZ.toFinset, analyticOrderNatAt g a) = N →
      ∃ k : ℕ, (2 * Real.pi * I)⁻¹ * (∮ z in C(0, ρ), deriv g z / g z) = (k : ℂ) ∧
        (g 0 = 0 → 1 ≤ k) := by
    intro N; induction N with
    | zero =>
      intro g hg _ hgsph hZ hsum
      have hne : ∀ z ∈ closedBall (0 : ℂ) ρ, g z ≠ 0 := fun z hz hg0 => by
        have hmem : z ∈ hZ.toFinset := hZ.mem_toFinset.mpr ⟨hz, hg0⟩
        have h0 : analyticOrderNatAt g z = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum) z hmem
        have hana := hg.analyticOnNhd isOpen_ball
        have htop : analyticOrderAt g z ≠ ⊤ := by
          intro ht
          have hev := analyticOrderAt_eq_top.mp ht
          have hball_eq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball 0 R).isPreconnected (closedBall_subset_ball hρR hz) hev
          exact hgsph (ρ : ℂ) (by simp [abs_of_pos hρ])
            (hball_eq (by rw [mem_ball_zero_iff]; simpa [abs_of_pos hρ] using hρR))
        have h1 : analyticOrderAt g z = 0 := by
          rw [← ENat.natCast_toNat htop, show (analyticOrderAt g z).toNat = 0 from h0]; rfl
        have hor := analyticOrderAt_eq_zero.mp h1
        rcases hor with hnot | hne0
        · exact (hnot (hana z (closedBall_subset_ball hρR hz))).elim
        · exact hne0 hg0
      exact ⟨0, by simpa using winding_zero_of_ball_nonzero hρ hρR hg hne,
        fun h0 => (hne 0 (mem_closedBall_self hρ.le) h0).elim⟩
    | succ N ih =>
      intro g hg hg_ne hgsph hZ hsum
      have hne_Z : hZ.toFinset.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he] at hsum; simp at hsum
      obtain ⟨a, ha⟩ := hne_Z
      have ⟨ha_cl, hga⟩ := hZ.mem_toFinset.mp ha
      have ha_lt : ‖a‖ < ρ := lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha_cl) fun heq =>
        hgsph a (mem_sphere_zero_iff_norm.mpr heq) hga
      have ha_ball : a ∈ ball (0 : ℂ) R := closedBall_subset_ball hρR ha_cl
      let g₁ : ℂ → ℂ := dslope g a
      have hfac : ∀ z : ℂ, g z = (z - a) * g₁ z := fun z => by
        have := sub_smul_dslope g a z; rw [hga, sub_zero, smul_eq_mul] at this; exact this.symm
      have hg₁_d : DifferentiableOn ℂ g₁ (ball 0 R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hg
      have hg₁_ne : ∃ z ∈ ball (0 : ℂ) R, g₁ z ≠ 0 := by
        obtain ⟨z, hz, hgz⟩ := hg_ne
        exact ⟨z, hz, fun h0 => hgz (by rw [hfac z, h0, mul_zero])⟩
      have hg₁_sph : ∀ z ∈ sphere (0 : ℂ) ρ, g₁ z ≠ 0 := fun z hz h0 =>
        hgsph z hz (by rw [hfac z, h0, mul_zero])
      have hZ₁ := hZ_fin g₁ hg₁_d hg₁_ne hg₁_sph
      have hana_g := hg.analyticOnNhd isOpen_ball
      have hana_g₁ := hg₁_d.analyticOnNhd isOpen_ball
      have hord_rel : ∀ z ∈ ball (0 : ℂ) R,
          analyticOrderNatAt g z = (if z = a then 1 else 0) + analyticOrderNatAt g₁ z := fun z hz => by
        have htop_g₁ : analyticOrderAt g₁ z ≠ ⊤ := by
          obtain ⟨z₀, hz₀, hgz₀⟩ := hg₁_ne
          exact hana_g₁.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R).isPreconnected hz₀ hz
            (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hgz₀)]; exact ENat.zero_ne_top)
        have hmul := analyticOrderAt_mul (f := fun w => w - a) (g := g₁)
          (analyticAt_id.sub analyticAt_const) (hana_g₁ z hz)
        have heq_fn : ((fun w => w - a) * g₁) = g := funext fun w => (hfac w).symm
        rw [heq_fn] at hmul
        split_ifs with hza
        · subst hza
          rw [analyticOrderAt_id_sub_const_self] at hmul
          have := congrArg ENat.toNat hmul
          simpa [analyticOrderNatAt, ENat.toNat_add (by norm_num : (1 : ENat) ≠ ⊤) htop_g₁] using this
        · rw [analyticOrderAt_id_sub_const_of_ne hza, zero_add] at hmul
          have := congrArg ENat.toNat hmul
          simpa [analyticOrderNatAt] using this
      have hsub_Z : hZ₁.toFinset ⊆ hZ.toFinset := fun z hz => by
        obtain ⟨hzcl, hg₁0⟩ := hZ₁.mem_toFinset.mp hz
        exact hZ.mem_toFinset.mpr ⟨hzcl, by rw [hfac z, hg₁0, mul_zero]⟩
      have hsum₁ : ∑ z ∈ hZ₁.toFinset, analyticOrderNatAt g₁ z = N := by
        have h1 : ∑ z ∈ hZ.toFinset, analyticOrderNatAt g z =
            1 + ∑ z ∈ hZ.toFinset, analyticOrderNatAt g₁ z := by
          calc ∑ z ∈ hZ.toFinset, analyticOrderNatAt g z
              = ∑ z ∈ hZ.toFinset, ((if z = a then 1 else 0) + analyticOrderNatAt g₁ z) :=
                Finset.sum_congr rfl fun z hz =>
                  hord_rel z (closedBall_subset_ball hρR (hZ.mem_toFinset.mp hz).1)
            _ = 1 + ∑ z ∈ hZ.toFinset, analyticOrderNatAt g₁ z := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha]
        have h2 : ∑ z ∈ hZ.toFinset, analyticOrderNatAt g₁ z = ∑ z ∈ hZ₁.toFinset, analyticOrderNatAt g₁ z := by
          symm
          refine Finset.sum_subset hsub_Z fun z hz hz1 => ?_
          have hne0 : g₁ z ≠ 0 := fun h0 => hz1 (hZ₁.mem_toFinset.mpr ⟨(hZ.mem_toFinset.mp hz).1, h0⟩)
          dsimp only [analyticOrderNatAt]
          rw [analyticOrderAt_eq_zero.mpr (Or.inr hne0)]; rfl
        omega
      obtain ⟨k₁, hk₁, _⟩ := ih g₁ hg₁_d hg₁_ne hg₁_sph hZ₁ hsum₁
      have hlog_eq : ∀ z ∈ sphere (0 : ℂ) ρ, deriv g z / g z = (z - a)⁻¹ + deriv g₁ z / g₁ z := fun z hz => by
        have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h => by
          rw [h] at hz; exact ha_lt.ne (mem_sphere_zero_iff_norm.mp hz)
        have hgz₁ : g₁ z ≠ 0 := hg₁_sph z hz
        have hder : deriv g z = g₁ z + (z - a) * deriv g₁ z := by
          have hd := (hasDerivAt_id z |>.sub_const a).mul
            (hg₁_d.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρR (sphere_subset_closedBall hz)))).hasDerivAt
          have heq_f : ((fun x => id x - a) * g₁) = g := funext fun w => (hfac w).symm
          rw [heq_f] at hd; simpa [one_mul] using hd.deriv
        rw [hder, hfac z]; field_simp [hza, hgz₁]
      have hci1 : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 ρ :=
        (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz h => by
          have : z = a := sub_eq_zero.mp h
          rw [this] at hz; exact ha_lt.ne (by simpa [abs_of_pos hρ] using mem_sphere_zero_iff_norm.mp hz)) |>.circleIntegrable hρ.le
      have hci2 : CircleIntegrable (fun z : ℂ => deriv g₁ z / g₁ z) 0 ρ :=
        ((hana_g₁.deriv.continuousOn.mono fun z hz => by
            have hzn : ‖z‖ = ρ := by simpa [abs_of_pos hρ] using mem_sphere_zero_iff_norm.mp hz
            exact mem_ball_zero_iff.mpr (by linarith)).div
          (hana_g₁.continuousOn.mono fun z hz => by
            have hzn : ‖z‖ = ρ := by simpa [abs_of_pos hρ] using mem_sphere_zero_iff_norm.mp hz
            exact mem_ball_zero_iff.mpr (by linarith))
          fun z hz => hg₁_sph z (by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ] using hz)).circleIntegrable hρ.le
      have hsplit_int : (2 * Real.pi * I)⁻¹ * (∮ z in C(0, ρ), deriv g z / g z) =
          1 + (k₁ : ℂ) := by
        rw [circleIntegral.integral_congr hρ.le hlog_eq, circleIntegral.integral_add hci1 hci2,
          mul_add, hk₁]
        congr 1
        have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (f := fun _ => (1 : ℂ)) (s := ∅) countable_empty (mem_ball_zero_iff.mpr ha_lt)
          continuousOn_const (fun _ _ => differentiableAt_const 1)
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        simp only [smul_eq_mul, mul_one] at hc
        rw [hc, inv_mul_cancel₀ hpi]
      refine ⟨k₁ + 1, by rw [hsplit_int]; push_cast; ring, fun _ => Nat.succ_pos _⟩
  exact hind _ f hf hf_ne hsph (hZ_fin f hf hf_ne hsph) rfl

/-! ### 6. Poisson kernel identity in `Lp ℂ 1 circleProb` -/

/-- Poisson kernel `p_z(θ) = (1 - ‖z‖^2) / ‖e^{iθ} - z‖^2`. -/
def poisson (z : ℂ) (θ : ℝ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖exp (I * (θ : ℂ)) - z‖ ^ 2

theorem poisson_nonneg {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) : 0 ≤ poisson z θ := by
  dsimp only [poisson]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)

theorem poisson_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    ((poisson z θ : ℝ) : ℂ) =
      (∑' k : ℕ, z ^ k * eChar (-(k : ℤ)) θ) +
      (∑' n : ℕ, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) := by
  let ζ := exp (I * (θ : ℂ))
  have hζn : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring]; exact Complex.norm_exp_ofReal_mul_I θ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζn]; norm_num)
  have hζc : conj ζ * ζ = 1 := by rw [Complex.conj_mul', hζn]; norm_num
  have hden_ne : ζ - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hζn; linarith
  have h1 : (1 - z * conj ζ) ≠ 0 := fun h => by
    have := congrArg (· * ζ) h; rw [zero_mul, sub_mul, one_mul, mul_assoc, hζc, mul_one] at this
    exact hden_ne this
  have h2 : (1 - conj z * ζ) ≠ 0 := fun h => by
    have := congrArg conj h; simp only [map_sub, map_one, map_mul, Complex.conj_conj, map_zero] at this
    exact h1 this
  have halg : ((poisson z θ : ℝ) : ℂ) =
      (1 - z * conj ζ)⁻¹ + (conj z * ζ) * (1 - conj z * ζ)⁻¹ := by
    dsimp only [poisson]
    rw [Complex.ofReal_div,
      show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * conj z by rw [mul_comm, Complex.conj_mul']; norm_cast,
      show ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) = (ζ - z) * (conj ζ - conj z) by
        rw [← map_sub, mul_comm, Complex.conj_mul']; norm_cast]
    have hinv : conj ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left hζc
    field_simp [hden_ne, h1, h2]
    rw [hinv]; field_simp [hζ_ne]; ring
  rw [halg]
  have hs1 := hasSum_geometric_of_norm_lt_one (ξ := z * conj ζ) (by rw [norm_mul, Complex.norm_conj, hζn, mul_one]; exact hz)
  have hs2 := (hasSum_geometric_of_norm_lt_one (ξ := conj z * ζ) (by rw [norm_mul, Complex.norm_conj, hζn, mul_one]; exact hz)).mul_left (conj z * ζ)
  rw [← hs1.tsum_eq, ← hs2.tsum_eq]
  congr 1
  · refine tsum_congr fun k => ?_
    rw [mul_pow, show conj ζ ^ k = eChar (-(k : ℤ)) θ by
      rw [← map_pow, show ζ ^ k = eChar (k : ℤ) θ from (eChar_nat k θ).symm, conj_eChar]]
  · refine tsum_congr fun n => ?_
    rw [← pow_succ', mul_pow, show ζ ^ (n + 1) = eChar ((n : ℤ) + 1) θ by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, eChar_nat]]

theorem integral_poisson {z : ℂ} (hz : ‖z‖ < 1) : ∫ θ, poisson z θ ∂circleProb = 1 := by
  have hsum1 : Summable (fun k : ℕ => ‖z‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg _) hz
  have hsum2 : Summable (fun n : ℕ => ‖z‖ ^ (n + 1)) := hsum1.comp_injective Nat.succ_injective
  have hc1 : ∫ θ, (∑' k : ℕ, z ^ k * eChar (-(k : ℤ)) θ) ∂circleProb = 1 := by
    have hs := hasSum_integral_of_dominated_convergence (μ := circleProb)
      (F := fun (k : ℕ) θ => z ^ k * eChar (-(k : ℤ)) θ)
      (bound := fun (k : ℕ) _ => ‖z‖ ^ k)
      (fun k => (continuous_const.mul (continuous_eChar _)).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun θ => by rw [norm_mul, norm_pow, norm_eChar, mul_one])
      (Eventually.of_forall fun _ => hsum1)
      (integrable_const _)
      (Eventually.of_forall fun θ => (Summable.of_norm (by simpa [norm_eChar] using hsum1)).hasSum)
    rw [← hs.tsum_eq]
    have hterm : ∀ k : ℕ, ∫ θ, z ^ k * eChar (-(k : ℤ)) θ ∂circleProb = if k = 0 then 1 else 0 := fun k => by
      rw [integral_const_mul, integral_eChar]; split_ifs with hk <;> simp_all
    simp_rw [hterm, tsum_ite_eq]
  have hc2 : ∫ θ, (∑' n : ℕ, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) ∂circleProb = 0 := by
    have hs := hasSum_integral_of_dominated_convergence (μ := circleProb)
      (F := fun (n : ℕ) θ => conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ)
      (bound := fun (n : ℕ) _ => ‖z‖ ^ (n + 1))
      (fun n => (continuous_const.mul (continuous_eChar _)).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun θ => by rw [norm_mul, norm_pow, Complex.norm_conj, norm_eChar, mul_one])
      (Eventually.of_forall fun _ => hsum2)
      (integrable_const _)
      (Eventually.of_forall fun θ => (Summable.of_norm (by simpa [norm_eChar] using hsum2)).hasSum)
    rw [← hs.tsum_eq]
    have hterm : ∀ n : ℕ, ∫ θ, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ ∂circleProb = 0 := fun n => by
      rw [integral_const_mul, integral_eChar]; simp [show (n : ℤ) + 1 ≠ 0 by omega]
    simp_rw [hterm, tsum_zero]
  have hint_c : ∫ θ, ((poisson z θ : ℝ) : ℂ) ∂circleProb = 1 := by
    simp_rw [poisson_eq_tsum hz]
    have hcont1 : Continuous (fun θ => ∑' k : ℕ, z ^ k * eChar (-(k : ℤ)) θ) :=
      continuous_tsum (fun k => continuous_const.mul (continuous_eChar _)) hsum1
        fun k θ => by rw [norm_mul, norm_pow, norm_eChar, mul_one]
    have hcont2 : Continuous (fun θ => ∑' n : ℕ, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) :=
      continuous_tsum (fun n => continuous_const.mul (continuous_eChar _)) hsum2
        fun n θ => by rw [norm_mul, norm_pow, Complex.norm_conj, norm_eChar, mul_one]
    rw [integral_add (integrable_circleProb_of_continuous hcont1) (integrable_circleProb_of_continuous hcont2),
      hc1, hc2, add_zero]
  exact Complex.ofReal_injective (by
    rw [show ((∫ θ, poisson z θ ∂circleProb : ℝ) : ℂ) = ∫ θ, ((poisson z θ : ℝ) : ℂ) ∂circleProb from integral_ofReal.symm]
    exact hint_c)

/-! ### 6b. Local helpers for finset sums, zero finiteness, and Schwarz reflection -/

private theorem differentiableOn_sum_finset {ι : Type*} {U : Set ℂ}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiableOn_const (0 : ℂ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem circleIntegral_sum_finset {ι : Type*} {c : ℂ} {r : ℝ}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c, r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, r), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    have hsum_ci : CircleIntegrable (fun z => ∑ i ∈ s, f i z) c r := by
      have hf' : ∀ i ∈ s, CircleIntegrable (f i) c r := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ih ha hf
      induction s using Finset.induction_on with
      | empty =>
        simpa using (continuousOn_const (c := (0 : ℂ))).circleIntegrable (abs_nonneg r)
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hf' b (Finset.mem_insert_self b t)).add
          (iht fun i hi => hf' i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hsum_ci,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem summable_int_of_nat_neg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hpos : Summable (fun n : ℕ => f n))
    (hneg : Summable (fun n : ℕ => f (-(n : ℤ) - 1))) :
    Summable f := by
  have h1 : Summable (fun n : ℕ => f (Int.ofNat n)) := hpos
  have h2 : Summable (fun n : ℕ => f (Int.negSucc n)) := by
    refine hneg.congr fun n => ?_
    congr 1; omega
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨h1, by
    have h2' : Summable (fun n : ℕ => f (-(n : ℤ))) := by
      rw [← summable_nat_add_iff 1]
      refine hneg.congr fun n => ?_
      congr 1; push_cast; ring
    exact h2'⟩

private theorem finite_zeros_on_closedBall {R ρ : ℝ} {g : ℂ → ℂ}
    (hρR : ρ < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∃ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    {z ∈ closedBall (0 : ℂ) ρ | g z = 0}.Finite := by
  have hana : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  by_contra hinf
  let f := Set.Infinite.natEmbedding {z ∈ closedBall (0 : ℂ) ρ | g z = 0} hinf
  obtain ⟨w, hw, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ).isSeqCompact (fun n => (f n).2.1)
  have hw_b : w ∈ ball (0 : ℂ) R := closedBall_subset_ball hρR hw
  have hsub_inj : Function.Injective (fun n : ℕ => (f (φ n)).1) := fun i j hij =>
    hφ_mono.injective (f.injective (Subtype.ext hij))
  have hev_ne_w : ∀ᶠ n : ℕ in atTop, (f (φ n)).1 ≠ w := by
    by_cases hex : ∃ n₀ : ℕ, (f (φ n₀)).1 = w
    · obtain ⟨n₀, hn₀⟩ := hex
      exact Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn h => by
        have := hsub_inj (h.trans hn₀.symm); omega⟩
    · push Not at hex; exact Eventually.of_forall hex
  have hlim_ne : Tendsto (fun n : ℕ => (f (φ n)).1) atTop (𝓝[≠] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim hev_ne_w
  rcases (hana w hw_b).eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hne
    exact hgz₀ (hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 R).isPreconnected hw_b heq0 hz₀)
  · obtain ⟨n, hn⟩ := (hlim_ne.eventually hne0).exists
    exact hn (f (φ n)).2.2

private theorem differentiableAt_conj_comp {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hcz : conj z ∈ U) :
    DifferentiableAt ℂ (fun w => conj (f (conj w))) z := by
  have hd : HasDerivAt f (deriv f (conj z)) (conj z) :=
    (hf.differentiableAt (hU.mem_nhds hcz)).hasDerivAt
  have hslope : Tendsto (fun t : ℂ => t⁻¹ • (f (conj z + t) - f (conj z)))
      (𝓝[≠] 0) (𝓝 (deriv f (conj z))) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hconj_lim : Tendsto (fun t : ℂ => conj t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_conj.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  have hcomp : Tendsto (fun t : ℂ => t⁻¹ • (conj (f (conj (z + t))) - conj (f (conj z))))
      (𝓝[≠] 0) (𝓝 (conj (deriv f (conj z)))) := by
    refine ((Complex.continuous_conj.continuousAt.tendsto.comp hslope).comp hconj_lim).congr fun t => ?_
    simp [Function.comp_def, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hcomp).differentiableAt

/-! ### 7. Main theorem: The Nehari dichotomy -/

/-- **Nehari dichotomy** for a real holomorphic function `g` on `r₀ < ‖z‖ < 1` with
`lim sup_{‖z‖ ↑ 1} ‖g z‖ ≤ 1`. -/
theorem dichotomy {r₀ : ℝ} {g : ℂ → ℂ} (hr₀ : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1})
    (hgr : ∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 → g (conj z) = conj (g z))
    (hgb : ∀ ε > 0, ∃ s ∈ Ioo r₀ 1, ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖g z‖ ≤ 1 + ε) :
    (∃ (h : ℂ → ℂ) (r₁ Λ : ℝ), r₀ < r₁ ∧ r₁ < 1 ∧ 0 < Λ ∧ Λ < 1 ∧
      DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, h (conj z) = conj (h z)) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → ‖g z + h z‖ ≤ Λ)) ∨
    (∃ (G : ℂ → ℂ) (r₁ R : ℝ) (m : ℤ), r₀ < r₁ ∧ r₁ < 1 ∧ 1 < R ∧ m < 0 ∧
      DifferentiableOn ℂ G {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → G z = g z) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < R → G (conj z) = conj (G z)) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖G ζ‖ = 1) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < R → G z ≠ 0) ∧
      (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, 1), deriv G ζ / G ζ) = m) := by
  let rm := (r₀ + 1) / 2
  have hrm1 : r₀ < rm := by dsimp only [rm]; linarith
  have hrm2 : rm < 1 := by dsimp only [rm]; linarith
  let c : ℤ → ℂ := uCoeff rm g
  let g_pos : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n
  let g_neg : ℂ → ℂ := fun z => ∑' n : ℕ, c (-(n : ℤ) - 1) * z ^ (-(n : ℤ) - 1)
  obtain ⟨hgp_d, hgn_d, hg_split⟩ := laurent_split hr₀ hr₀_lt hg
  have hc_real : ∀ k : ℤ, conj (c k) = c k := uCoeff_conj hr₀ hrm1 hrm2 hgr
  obtain ⟨B_neg, hB_neg_nn, _, hc_neg_bd⟩ := uCoeff_bounds hr₀ hrm1 hrm2 hrm1 hrm2 hg
  have hrm_pos : 0 < rm := hr₀.trans hrm1
  obtain ⟨hrow_sum, hHS_sum, H, hH_apply, hH_compact⟩ :=
    hankel_hs_setup hB_neg_nn hrm_pos.le hrm2 hc_neg_bd
  -- Parseval energy bound for finite truncations.
  have hparseval_fin : ∀ (N : ℕ) (x : ℕ → ℂ) (J K : ℕ),
      (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2) +
      (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2) ≤
      ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2 := by
    intro N x J K
    have hε_bound : ∀ ε > 0,
        (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2) +
        (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2) ≤
        (1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2 := fun ε hε => by
      obtain ⟨s, ⟨hs1, hs2⟩, hs_bd⟩ := hgb ε hε
      have hr_ineq : ∀ r ∈ Ioo s 1,
          (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2 * r ^ (2 * (-(j : ℤ) - 1))) +
          (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * (k : ℤ))) ≤
          (1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2 * r ^ (2 * ℓ) := fun r ⟨hrs, hr1⟩ => by
        have hr_pos : 0 < r := (hr₀.trans hs1).trans hrs
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        let p : ℂ → ℂ := fun z => ∑ ℓ ∈ Finset.range N, x ℓ * z ^ ℓ
        let f : ℂ → ℂ := fun z => g z * p z
        have hf_d : DifferentiableOn ℂ f {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
          hg.mul (differentiableOn_sum_finset _ _ fun ℓ _ => (differentiableOn_const _).mul (differentiableOn_id.pow ℓ))
        let a : ℤ → ℂ := fun m => WienerAlgebra.laurentCoeff r f m
        have ha_eq : ∀ m : ℤ, a m = (∑ ℓ ∈ Finset.range N, c (m - (ℓ : ℤ)) * x ℓ) * (r : ℂ) ^ m := fun m => by
          dsimp only [a, WienerAlgebra.laurentCoeff]
          congr 1; dsimp only [f, p]
          have hrew : ∀ w ∈ sphere (0 : ℂ) r,
              w ^ (-m - 1) * (g w * ∑ ℓ ∈ Finset.range N, x ℓ * w ^ ℓ) =
              ∑ ℓ ∈ Finset.range N, x ℓ * (w ^ (-(m - (ℓ : ℤ)) - 1) * g w) := fun w hw => by
            have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_pos)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [show -(m - (ℓ : ℤ)) - 1 = (-m - 1) + (ℓ : ℤ) by ring, zpow_add₀ hw_ne, zpow_natCast]; ring
          rw [circleIntegral.integral_congr hr_pos.le hrew, circleIntegral_sum_finset]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [circleIntegral.integral_const_mul,
              show (2 * (Real.pi : ℂ) * I)⁻¹ * (x ℓ * ∮ w in C(0, r), w ^ (-(m - (ℓ : ℤ)) - 1) * g w) =
                uCoeff r g (m - (ℓ : ℤ)) * x ℓ by dsimp only [uCoeff]; ring,
              uCoeff_indep hr₀ (hs1.trans hrs) hr1 hrm1 hrm2 hg (m - (ℓ : ℤ))]
          · intro ℓ _
            exact ((show DifferentiableOn ℂ (fun w : ℂ => x ℓ * (w ^ (-(m - (ℓ : ℤ)) - 1) * g w))
              {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} from
              (differentiableOn_const _).mul
                (DifferentiableOn.mul
                  (fun w hw => (hasDerivAt_zpow (-(m - (ℓ : ℤ)) - 1) w
                    (Or.inl (norm_pos_iff.mp (hr₀.trans hw.1)))).differentiableAt.differentiableWithinAt)
                  hg)).continuousOn.mono
              fun w hw => by
                have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
                exact ⟨hwn.symm ▸ (hs1.trans hrs), hwn.symm ▸ hr1⟩).circleIntegrable hr_pos.le
        let s₁' := (r₀ + r) / 2; let s₂' := (r + 1) / 2
        have hs₁_gt' : r₀ < s₁' := by dsimp only [s₁']; linarith [hs1.trans hrs]
        have hs₁_lt' : s₁' < r := by dsimp only [s₁']; linarith [hs1.trans hrs]
        have hs₂_gt' : r < s₂' := by dsimp only [s₂']; linarith [hr1]
        have hs₂_lt' : s₂' < 1 := by dsimp only [s₂']; linarith [hr1]
        have hK' : IsCompact {w : ℂ | s₁' ≤ ‖w‖ ∧ ‖w‖ ≤ s₂'} :=
          (isCompact_closedBall (0 : ℂ) s₂').of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
            (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
        obtain ⟨Bf, hBf⟩ := hK'.exists_bound_of_continuousOn
          (hf_d.continuousOn.mono fun w hw => ⟨hs₁_gt'.trans_le hw.1, hw.2.trans_lt hs₂_lt'⟩)
        have hsum_a : Summable (fun m : ℤ => ‖a m‖) :=
          (WienerAlgebra.laurentCoeff_bounds hr₀ (s₁ := s₁') (s₂ := s₂') (r := r) (B := max Bf 0)
            hs₁_gt' hs₁_lt' hs₂_gt' hs₂_lt' (le_max_right Bf 0) hf_d
            (fun w h1 h2 => (hBf w ⟨h1, h2⟩).trans (le_max_left Bf 0))).2.2
        have hfeq : ∀ θ : ℝ, f ((r : ℂ) * eChar 1 θ) = ∑' m : ℤ, a m * eChar m θ := fun θ => by
          let z := (r : ℂ) * eChar 1 θ
          have hzn : ‖z‖ = r := by
            dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_eChar, mul_one]
          have hev := WienerAlgebra.evalA_laurentSeq (r₁ := r₀) (r₂ := 1) (s₁ := s₁') (s₂ := s₂')
            (r := r) (B := max Bf 0) hr₀ hs₁_gt' hs₁_lt' hs₂_gt' hs₂_lt' (le_max_right Bf 0) hf_d
            (fun w h1 h2 => (hBf w ⟨h1, h2⟩).trans (le_max_left Bf 0))
            (hzn.symm ▸ hs₁_lt') (hzn.symm ▸ hs₂_gt')
          rw [← hev, WienerAlgebra.evalA]; refine tsum_congr fun m => ?_
          simp only [WienerAlgebra.laurentSeq_apply, a, z, mul_div_cancel_left₀ _ hrc]
          congr 1; dsimp only [eChar]; simp only [Int.cast_one, mul_one]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
        have hP_f : ∫ θ, ‖f ((r : ℂ) * eChar 1 θ)‖ ^ 2 ∂circleProb = ∑' m : ℤ, ‖a m‖ ^ 2 := by
          simp_rw [hfeq]; exact parseval_tsum hsum_a
        have hP_p : ∫ θ, ‖p ((r : ℂ) * eChar 1 θ)‖ ^ 2 ∂circleProb = ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2 * r ^ (2 * ℓ) := by
          have hp_eq : ∀ θ : ℝ, p ((r : ℂ) * eChar 1 θ) = ∑ k ∈ Finset.image (fun ℓ : ℕ => (ℓ : ℤ)) (Finset.range N),
              (x k.toNat * (r : ℂ) ^ k.toNat) * eChar k θ := fun θ => by
            rw [Finset.sum_image (g := fun ℓ : ℕ => (ℓ : ℤ)) (fun i _ j _ h => Int.ofNat.inj h)]
            dsimp only [p]; refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hepow : eChar 1 θ ^ ℓ = eChar (ℓ : ℤ) θ := by
              dsimp only [eChar]; simp only [Int.cast_one, one_mul]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            rw [Int.toNat_natCast, mul_pow, hepow]; ring
          simp_rw [hp_eq]
          rw [parseval_finset, Finset.sum_image (g := fun ℓ : ℕ => (ℓ : ℤ)) (fun i _ j _ h => Int.ofNat.inj h)]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp only [Int.toNat_natCast, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            mul_pow, ← pow_mul, mul_comm ℓ 2]
        have hpt_bd : ∀ θ : ℝ, ‖f ((r : ℂ) * eChar 1 θ)‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖p ((r : ℂ) * eChar 1 θ)‖ ^ 2 := fun θ => by
          dsimp only [f]; rw [norm_mul, mul_pow]
          have hzn : ‖(r : ℂ) * eChar 1 θ‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_eChar, mul_one]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hs_bd _ (hzn.symm ▸ hrs) (hzn.symm ▸ hr1)) 2) (sq_nonneg _)
        have hsum_f_sq : Summable (fun m : ℤ => ‖a m‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
            (fun m => by
              rw [sq]
              exact mul_le_mul_of_nonneg_left (hsum_a.le_tsum m fun _ _ => norm_nonneg _) (norm_nonneg (a m)))
            (hsum_a.mul_right (∑' i : ℤ, ‖a i‖))
        have hfin_le : ∑ m ∈ (Finset.image (fun j : ℕ => -(j : ℤ) - 1) (Finset.range J) ∪
            Finset.image (fun k : ℕ => (k : ℤ)) (Finset.range K)), ‖a m‖ ^ 2 ≤ ∑' m : ℤ, ‖a m‖ ^ 2 :=
          hsum_f_sq.sum_le_tsum _ fun _ _ => sq_nonneg _
        have hdisj : Disjoint (Finset.image (fun j : ℕ => -(j : ℤ) - 1) (Finset.range J))
            (Finset.image (fun k : ℕ => (k : ℤ)) (Finset.range K)) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm1
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm2
          omega
        rw [Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h => by omega),
          Finset.sum_image (fun i _ j _ h => by omega)] at hfin_le
        have hnorm_a : ∀ m : ℤ, ‖a m‖ ^ 2 = ‖∑ ℓ ∈ Finset.range N, c (m - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * m) := fun m => by
          rw [ha_eq m, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            mul_pow, ← zpow_natCast (r ^ m) 2, ← zpow_mul]
          congr 2; push_cast; ring
        simp_rw [hnorm_a] at hfin_le
        have hint_le : ∫ θ, ‖f ((r : ℂ) * eChar 1 θ)‖ ^ 2 ∂circleProb ≤
            (1 + ε) ^ 2 * ∫ θ, ‖p ((r : ℂ) * eChar 1 θ)‖ ^ 2 ∂circleProb := by
          rw [← integral_const_mul]
          have hcf : Continuous (fun θ : ℝ => ‖f ((r : ℂ) * eChar 1 θ)‖ ^ 2) :=
            ((hf_d.continuousOn.comp_continuous (continuous_const.mul (continuous_eChar 1)) fun θ => by
              have hzn : ‖(r : ℂ) * eChar 1 θ‖ = r := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_eChar, mul_one]
              exact ⟨hzn.symm ▸ (hs1.trans hrs), hzn.symm ▸ hr1⟩).norm).pow 2
          have hcp : Continuous (fun θ : ℝ => (1 + ε) ^ 2 * ‖p ((r : ℂ) * eChar 1 θ)‖ ^ 2) := by
            have := fun ℓ : ℕ => continuous_const (y := x ℓ).mul ((continuous_const (y := (r : ℂ)).mul (continuous_eChar 1)).pow ℓ)
            dsimp only [p]; fun_prop
          exact integral_mono (integrable_circleProb_of_continuous hcf)
            (integrable_circleProb_of_continuous hcp) hpt_bd
        rw [hP_f, hP_p] at hint_le
        have hfin_eq : (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2 * r ^ (2 * (-(j : ℤ) - 1))) +
            (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * (k : ℤ))) =
            (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - 1 - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * (-(j : ℤ) - 1))) +
            (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * (k : ℤ))) := by
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          congr 3; refine Finset.sum_congr rfl fun ℓ _ => ?_; congr 2; ring
        rw [hfin_eq]
        exact hfin_le.trans (by
          rw [show (∑' m : ℤ, ‖∑ ℓ ∈ Finset.range N, c (m - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * m)) = ∑' m : ℤ, ‖a m‖ ^ 2 from
            tsum_congr fun m => (hnorm_a m).symm]
          exact hint_le)
      let lhsF : ℝ → ℝ := fun r =>
        (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2 * r ^ (2 * (-(j : ℤ) - 1))) +
        (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2 * r ^ (2 * (k : ℤ)))
      let rhsF : ℝ → ℝ := fun r => (1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2 * r ^ (2 * ℓ)
      have hl_lim : Tendsto lhsF (𝓝[<] 1) (𝓝
          ((∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2) +
           (∑ k ∈ Finset.range K, ‖∑ ℓ ∈ Finset.range N, c ((k : ℤ) - (ℓ : ℤ)) * x ℓ‖ ^ 2))) := by
        have hc : ContinuousAt lhsF 1 :=
          (continuousAt_sum_finset _ _ fun j _ => continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero))).add
            (continuousAt_sum_finset _ _ fun k _ => continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero)))
        simpa [lhsF] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hr_lim : Tendsto rhsF (𝓝[<] 1) (𝓝 ((1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2)) := by
        have hc : ContinuousAt rhsF 1 :=
          continuousAt_const.mul (continuousAt_sum_finset _ _ fun ℓ _ => continuousAt_const.mul (continuousAt_id.pow _))
        simpa [rhsF] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hl_lim hr_lim
        (by filter_upwards [Ioo_mem_nhdsLT hs2] with r hr; exact hr_ineq r hr)
    have hε0 : Tendsto (fun ε : ℝ => (1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2)
        (𝓝[>] 0) (𝓝 (∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2)) := by
      have hc : ContinuousAt (fun ε : ℝ => (1 + ε) ^ 2 * ∑ ℓ ∈ Finset.range N, ‖x ℓ‖ ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hε0 (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hε_bound ε hε)
  have hH_norm_le_one : ‖H‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound H zero_le_one fun x => ?_
    rw [one_mul]
    have hx_sq : Summable (fun ℓ : ℕ => ‖x ℓ‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hsq : ‖H x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_L2N]
      refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
      let J := s.sup id + 1
      have hsub : s ⊆ Finset.range J := fun j hj => Finset.mem_range.mpr (by
        have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
        omega)
      have hfin_lim : Tendsto (fun N : ℕ =>
          ∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ‖ ^ 2)
          atTop (𝓝 (∑ j ∈ Finset.range J, ‖H x j‖ ^ 2)) :=
        tendsto_sum_finset _ fun j _ => by
          have hlim := ((norm_tsum_mul_sq_le (hrow_sum j) hx_sq).1.hasSum.tendsto_sum_nat.norm).pow 2
          have heq_j : H x j = ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x ℓ := hH_apply x j
          rw [heq_j]; exact hlim
      have hle_J : ∑ j ∈ Finset.range J, ‖H x j‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        le_of_tendsto hfin_lim (Eventually.of_forall fun N => by
          have h1 := hparseval_fin N x J 0
          simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h1
          exact h1.trans (by rw [norm_sq_L2N]; exact hx_sq.sum_le_tsum _ fun _ _ => sq_nonneg _))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans hle_J
    nlinarith [norm_nonneg (H x), norm_nonneg x]
  by_cases hlt1 : ‖H‖ < 1
  · /- #### CASE 1: `‖H‖ < 1` (Hahn–Banach on `Lp ℂ 1 circleProb` + Poisson kernel) #### -/
    left
    let E : ℤ → Lp ℂ 1 circleProb := fun k =>
      (MeasureTheory.memLp_one_iff_integrable.mpr (integrable_circleProb_of_continuous (continuous_eChar k))).toLp (eChar k)
    have hE_norm : ∀ k : ℤ, ‖E k‖ = 1 := fun k => by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
        eLpNorm_one_eq_lintegral_eNorm (continuous_eChar k).aestronglyMeasurable]
      have : ∫⁻ θ, ‖eChar k θ‖ₑ ∂circleProb = 1 := by
        have h1 : ∀ θ : ℝ, ‖eChar k θ‖ₑ = 1 := fun θ => by
          rw [← ofReal_norm, norm_eChar, ENNReal.ofReal_one]
        simp_rw [h1]; simp
      simp [this]
    let V₀ : Subspace ℂ (Lp ℂ 1 circleProb) :=
      Submodule.span ℂ (Set.range fun n : ℕ => E ((n : ℤ) + 1))
    have hgn_T_cont : Continuous (fun θ : ℝ => g_neg (eChar 1 θ)) :=
      hgn_d.continuousOn.comp_continuous (continuous_eChar 1) fun θ => by
        show r₀ < ‖eChar 1 θ‖; rw [norm_eChar]; exact hr₀_lt
    obtain ⟨M_gn, hM_gn⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
      (hgn_d.continuousOn.mono fun z hz => by
        show r₀ < ‖z‖; rw [mem_sphere_zero_iff_norm.mp hz]; exact hr₀_lt)
    let φ_raw : Lp ℂ 1 circleProb →ₗ[ℂ] ℂ :=
      { toFun := fun u => ∫ θ, g_neg (eChar 1 θ) * (u : ℝ → ℂ) θ ∂circleProb
        map_add' := fun u v => by
          have hae : (fun θ => g_neg (eChar 1 θ) * ((u + v : Lp ℂ 1 circleProb) : ℝ → ℂ) θ) =ᵐ[circleProb]
              fun θ => g_neg (eChar 1 θ) * (u : ℝ → ℂ) θ + g_neg (eChar 1 θ) * (v : ℝ → ℂ) θ := by
            filter_upwards [Lp.coeFn_add u v] with θ hθ; simp only [hθ, Pi.add_apply, mul_add]
          rw [integral_congr_ae hae]
          have hiu : Integrable (fun θ => g_neg (eChar 1 θ) * (u : ℝ → ℂ) θ) circleProb :=
            (MemLp.integrable le_rfl (Lp.memLp u)).bdd_mul hgn_T_cont.aestronglyMeasurable
              (Eventually.of_forall fun θ => hM_gn _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ)))
          have hiv : Integrable (fun θ => g_neg (eChar 1 θ) * (v : ℝ → ℂ) θ) circleProb :=
            (MemLp.integrable le_rfl (Lp.memLp v)).bdd_mul hgn_T_cont.aestronglyMeasurable
              (Eventually.of_forall fun θ => hM_gn _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ)))
          exact integral_add hiu hiv
        map_smul' := fun a u => by
          have hae : (fun θ => g_neg (eChar 1 θ) * ((a • u : Lp ℂ 1 circleProb) : ℝ → ℂ) θ) =ᵐ[circleProb]
              fun θ => a * (g_neg (eChar 1 θ) * (u : ℝ → ℂ) θ) := by
            filter_upwards [Lp.coeFn_smul a u] with θ hθ; simp [hθ]; ring
          rw [integral_congr_ae hae, integral_const_mul]; rfl }
    have hφ_E : ∀ n : ℕ, ∫ θ, g_neg (eChar 1 θ) * eChar ((n : ℤ) + 1) θ ∂circleProb = c (-(n : ℤ) - 1) := fun n => by
      have heq_fn : ∀ θ : ℝ, g_neg (eChar 1 θ) * eChar ((n : ℤ) + 1) θ =
          ∑' m : ℕ, c (-(m : ℤ) - 1) * eChar (-(m : ℤ) - 1 + ((n : ℤ) + 1)) θ := fun θ => by
        have hsum_neg : Summable (fun m : ℕ => B_neg * rm ^ (m + 1)) :=
          ((summable_geometric_of_lt_one hrm_pos.le hrm2).comp_injective Nat.succ_injective).mul_left B_neg
        have hg_eq : g_neg (eChar 1 θ) = ∑' m : ℕ, c (-(m : ℤ) - 1) * eChar (-(m : ℤ) - 1) θ := by
          dsimp only [g_neg]; refine tsum_congr fun m => ?_
          congr 1; dsimp only [eChar]; simp only [Int.cast_one, mul_one]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
        rw [hg_eq, ← tsum_mul_right]; refine tsum_congr fun m => ?_
        rw [mul_assoc, ← eChar_add]
      simp_rw [heq_fn]
      have hsum_neg : Summable (fun m : ℕ => B_neg * rm ^ (m + 1)) :=
        ((summable_geometric_of_lt_one hrm_pos.le hrm2).comp_injective Nat.succ_injective).mul_left B_neg
      have hs := hasSum_integral_of_dominated_convergence (μ := circleProb)
        (F := fun (m : ℕ) θ => c (-(m : ℤ) - 1) * eChar (-(m : ℤ) - 1 + ((n : ℤ) + 1)) θ)
        (bound := fun (m : ℕ) _ => B_neg * rm ^ (m + 1))
        (fun m => (continuous_const.mul (continuous_eChar _)).aestronglyMeasurable)
        (fun m => Eventually.of_forall fun θ => by rw [norm_mul, norm_eChar, mul_one]; exact hc_neg_bd m)
        (Eventually.of_forall fun _ => hsum_neg)
        (integrable_const _)
        (Eventually.of_forall fun θ => (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => by rw [norm_mul, norm_eChar, mul_one]; exact hc_neg_bd m) hsum_neg)).hasSum)
      rw [← hs.tsum_eq]
      have hterm : ∀ m : ℕ, ∫ θ, c (-(m : ℤ) - 1) * eChar (-(m : ℤ) - 1 + ((n : ℤ) + 1)) θ ∂circleProb =
          if m = n then c (-(n : ℤ) - 1) else 0 := fun m => by
        rw [integral_const_mul, integral_eChar]
        split_ifs with h1 h2
        · subst h2; simp
        · omega
        · omega
        · simp
      simp_rw [hterm, tsum_ite_eq]
    have hφ_E_Lp : ∀ n : ℕ, φ_raw (E ((n : ℤ) + 1)) = c (-(n : ℤ) - 1) := fun n => by
      dsimp only [φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
      have hae : (fun θ => g_neg (eChar 1 θ) * ((E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) : ℝ → ℂ) θ) =ᵐ[circleProb]
          fun θ => g_neg (eChar 1 θ) * eChar ((n : ℤ) + 1) θ := by
        filter_upwards [(MeasureTheory.memLp_one_iff_integrable.mpr
          (integrable_circleProb_of_continuous (continuous_eChar ((n : ℤ) + 1)))).coeFn_toLp] with θ hθ
        change g_neg (eChar 1 θ) * _ = _; rw [hθ]
      rw [integral_congr_ae hae]; exact hφ_E n
    have hφ_bd : ∀ v ∈ V₀, ‖φ_raw v‖ ≤ ‖H‖ * ‖v‖ := fun v hv => by
      have hv_rep : ∃ (N : ℕ) (a : ℕ → ℂ), v = ∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨n, rfl⟩
          exact ⟨n + 1, fun k => if k = n then 1 else 0, by simp [Finset.sum_ite_eq']⟩
        · exact ⟨0, 0, by simp⟩
        · rintro x y _ _ ⟨N₁, a₁, rfl⟩ ⟨N₂, a₂, rfl⟩
          refine ⟨max N₁ N₂, fun k => (if k < N₁ then a₁ k else 0) + (if k < N₂ then a₂ k else 0), ?_⟩
          simp_rw [add_smul]; rw [Finset.sum_add_distrib]
          congr 1
          · have hsub : Finset.range N₁ ⊆ Finset.range (max N₁ N₂) :=
              Finset.range_mono (le_max_left _ _)
            symm
            calc ∑ k ∈ Finset.range (max N₁ N₂), (if k < N₁ then a₁ k else 0) • E ((k : ℤ) + 1)
                = ∑ k ∈ Finset.range (max N₁ N₂), if k < N₁ then a₁ k • E ((k : ℤ) + 1) else 0 :=
                  Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
              _ = ∑ k ∈ (Finset.range (max N₁ N₂)).filter (· < N₁), a₁ k • E ((k : ℤ) + 1) := by
                  rw [Finset.sum_filter]
              _ = ∑ k ∈ Finset.range N₁, a₁ k • E ((k : ℤ) + 1) := by
                  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          · symm
            calc ∑ k ∈ Finset.range (max N₁ N₂), (if k < N₂ then a₂ k else 0) • E ((k : ℤ) + 1)
                = ∑ k ∈ Finset.range (max N₁ N₂), if k < N₂ then a₂ k • E ((k : ℤ) + 1) else 0 :=
                  Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
              _ = ∑ k ∈ (Finset.range (max N₁ N₂)).filter (· < N₂), a₂ k • E ((k : ℤ) + 1) := by
                  rw [Finset.sum_filter]
              _ = ∑ k ∈ Finset.range N₂, a₂ k • E ((k : ℤ) + 1) := by
                  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        · rintro c₀ x _ ⟨N, a, rfl⟩
          exact ⟨N, fun k => c₀ * a k, by rw [Finset.smul_sum]; simp_rw [smul_smul]⟩
      obtain ⟨N, a, rfl⟩ := hv_rep
      let P : Polynomial ℂ := ∑ n ∈ Finset.range N, Polynomial.C (a n) * Polynomial.X ^ n
      have hP_eval : ∀ z : ℂ, P.eval z = ∑ n ∈ Finset.range N, a n * z ^ n := fun z => by
        dsimp only [P]
        have haux : ∀ M : ℕ, (∑ n ∈ Finset.range M, Polynomial.C (a n) * Polynomial.X ^ n).eval z =
            ∑ n ∈ Finset.range M, a n * z ^ n := fun M => by
          induction M with
          | zero => simp
          | succ M ih => simp [Finset.sum_range_succ, Polynomial.eval_add, ih]
        exact haux N
      by_cases hP0 : P = 0
      · have ha0 : ∀ n ∈ Finset.range N, a n = 0 := fun n hn => by
          have hp0 : ∑ k ∈ Finset.image (fun ℓ : ℕ => (ℓ : ℤ)) (Finset.range N),
              ‖a k.toNat‖ ^ 2 = 0 := by
            rw [← parseval_finset]
            have hfn : ∀ θ : ℝ, ∑ k ∈ Finset.image (fun ℓ : ℕ => (ℓ : ℤ)) (Finset.range N),
                a k.toNat * eChar k θ = 0 := fun θ => by
              rw [Finset.sum_image (g := fun ℓ : ℕ => (ℓ : ℤ)) (fun i _ j _ h => Int.ofNat.inj h)]
              have := hP0 ▸ hP_eval (eChar 1 θ)
              simp only [Polynomial.eval_zero] at this
              refine (Finset.sum_congr rfl fun ℓ _ => ?_).trans this.symm
              simp only [Int.toNat_natCast, eChar_nat, eChar, Int.cast_one, mul_one]
              rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
            simp_rw [hfn, norm_zero, zero_pow two_ne_zero, integral_zero]
          have hmem : (n : ℤ) ∈ Finset.image (fun ℓ : ℕ => (ℓ : ℤ)) (Finset.range N) :=
            Finset.mem_image.mpr ⟨n, hn, rfl⟩
          have hsq0 : ‖a n‖ ^ 2 = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hp0 (n : ℤ) hmem
            simpa using this
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hzero : (∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1)) = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [ha0 n hn]
        simp [hzero]
      · have hs_bd : ∀ s : ℝ, 0 < s → s < 1 → (∀ z ∈ sphere (0 : ℂ) s, P.eval z ≠ 0) →
            ‖∑ n ∈ Finset.range N, a n * (s : ℂ) ^ n * c (-(n : ℤ) - 1)‖ ≤
            ‖H‖ * ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb := fun s hs0 hs1 hsT => by
          let Ps : Polynomial ℂ := P.comp (Polynomial.C (s : ℂ) * Polynomial.X)
          have hPs_eval : ∀ z : ℂ, Ps.eval z = P.eval ((s : ℂ) * z) := fun z => by simp [Ps]
          have hPs_ne : Ps ≠ 0 := fun h0 => by
            have := h0 ▸ hPs_eval 1
            have : P.eval (s : ℂ) = 0 := by simpa using this.symm
            exact hsT (s : ℂ) (by simp [abs_of_pos hs0]) this
          have hPs_T : ∀ z ∈ sphere (0 : ℂ) 1, Ps.eval z ≠ 0 := fun z hz => by
            rw [hPs_eval]; exact hsT ((s : ℂ) * z) (by
              rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
                mem_sphere_zero_iff_norm.mp hz, mul_one])
          obtain ⟨B, Q, R, hR, hBd, hQd, hQne, hB1, hBQ⟩ := blaschke_factor_poly Ps hPs_ne hPs_T
          obtain ⟨u, hu_d, hu_sq⟩ := DiskBounds.sqrt_lift (by linarith : 0 < R) hQd hQne
          let f₁ : ℂ → ℂ := u
          let f₂ : ℂ → ℂ := fun z => B z * u z
          have hf₁_d : DifferentiableOn ℂ f₁ (ball 0 R) := hu_d
          have hf₂_d : DifferentiableOn ℂ f₂ (ball 0 R) := hBd.mul hu_d
          let R' := (1 + R) / 2
          have hR'_gt : 1 < R' := by dsimp only [R']; linarith
          have hR'_lt : R' < R := by dsimp only [R']; linarith
          obtain ⟨Bf₁, hBf₁⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
            (hf₁_d.continuousOn.mono (closedBall_subset_ball hR'_lt))
          obtain ⟨Bf₂, hBf₂⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
            (hf₂_d.continuousOn.mono (closedBall_subset_ball hR'_lt))
          let xSeq : ℕ → ℂ := fun ℓ => uCoeff 1 f₁ ℓ
          let ySeq : ℕ → ℂ := fun j => uCoeff 1 f₂ j
          have hx_bd : ∀ ℓ : ℕ, ‖xSeq ℓ‖ ≤ max Bf₁ 0 / R' ^ ℓ := fun ℓ => by
            have h1 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
              rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            have heq := WienerAlgebra.circleIntegral_eq_of_annulus
              (r₁ := 1 / 2) (r₂ := R) (s₁ := 1) (s₂ := R') (by norm_num) (by norm_num) hR'_gt.le hR'_lt
              (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-(ℓ : ℤ) - 1) * f₁ w) {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < R} from
                DifferentiableOn.mul
                  (fun w hw => (hasDerivAt_zpow _ w (Or.inl (norm_pos_iff.mp (by linarith [hw.1])))).differentiableAt.differentiableWithinAt)
                  (hf₁_d.mono fun _ hw => mem_ball_zero_iff.mpr hw.2))
            dsimp only [xSeq, uCoeff]; rw [heq, norm_mul, h1]
            have hci := WienerAlgebra.norm_circleIntegral_le (by linarith : 0 ≤ R')
              (M := R' ^ (-(ℓ : ℤ) - 1) * max Bf₁ 0) fun w hw => by
                have hwn : ‖w‖ = R' := mem_sphere_zero_iff_norm.mp hw
                calc ‖w ^ (-(ℓ : ℤ) - 1) * f₁ w‖ = R' ^ (-(ℓ : ℤ) - 1) * ‖f₁ w‖ := by
                      rw [norm_mul, norm_zpow, hwn]
                  _ ≤ R' ^ (-(ℓ : ℤ) - 1) * max Bf₁ 0 :=
                      mul_le_mul_of_nonneg_left
                        ((hBf₁ w (mem_closedBall_zero_iff.mpr hwn.le)).trans (le_max_left Bf₁ 0))
                        (zpow_nonneg (by linarith) _)
            calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, R'), w ^ (-(ℓ : ℤ) - 1) * f₁ w‖
                ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R' * (R' ^ (-(ℓ : ℤ) - 1) * max Bf₁ 0)) := by gcongr
              _ = max Bf₁ 0 / R' ^ ℓ := by
                  rw [show -(ℓ : ℤ) - 1 = -((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_succ']
                  have hR'ne : R' ≠ 0 := by linarith
                  have hR'pne : R' ^ ℓ ≠ 0 := (pow_pos (by linarith : 0 < R') ℓ).ne'
                  field_simp [Real.pi_ne_zero, hR'ne, hR'pne]
          have hy_bd : ∀ j : ℕ, ‖ySeq j‖ ≤ max Bf₂ 0 / R' ^ j := fun j => by
            have h1 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
              rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            have heq := WienerAlgebra.circleIntegral_eq_of_annulus
              (r₁ := 1 / 2) (r₂ := R) (s₁ := 1) (s₂ := R') (by norm_num) (by norm_num) hR'_gt.le hR'_lt
              (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-(j : ℤ) - 1) * f₂ w) {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < R} from
                DifferentiableOn.mul
                  (fun w hw => (hasDerivAt_zpow _ w (Or.inl (norm_pos_iff.mp (by linarith [hw.1])))).differentiableAt.differentiableWithinAt)
                  (hf₂_d.mono fun _ hw => mem_ball_zero_iff.mpr hw.2))
            dsimp only [ySeq, uCoeff]; rw [heq, norm_mul, h1]
            have hci := WienerAlgebra.norm_circleIntegral_le (by linarith : 0 ≤ R')
              (M := R' ^ (-(j : ℤ) - 1) * max Bf₂ 0) fun w hw => by
                have hwn : ‖w‖ = R' := mem_sphere_zero_iff_norm.mp hw
                calc ‖w ^ (-(j : ℤ) - 1) * f₂ w‖ = R' ^ (-(j : ℤ) - 1) * ‖f₂ w‖ := by
                      rw [norm_mul, norm_zpow, hwn]
                  _ ≤ R' ^ (-(j : ℤ) - 1) * max Bf₂ 0 :=
                      mul_le_mul_of_nonneg_left
                        ((hBf₂ w (mem_closedBall_zero_iff.mpr hwn.le)).trans (le_max_left Bf₂ 0))
                        (zpow_nonneg (by linarith) _)
            calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, R'), w ^ (-(j : ℤ) - 1) * f₂ w‖
                ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R' * (R' ^ (-(j : ℤ) - 1) * max Bf₂ 0)) := by gcongr
              _ = max Bf₂ 0 / R' ^ j := by
                  rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_succ']
                  have hR'ne : R' ≠ 0 := by linarith
                  have hR'pne : R' ^ j ≠ 0 := (pow_pos (by linarith : 0 < R') j).ne'
                  field_simp [Real.pi_ne_zero, hR'ne, hR'pne]
          have hx_l1 : Summable (fun ℓ : ℕ => ‖xSeq ℓ‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx_bd
              (by simpa [div_eq_mul_inv, inv_pow] using
                (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hR'_gt)).mul_left (max Bf₁ 0))
          have hy_l1 : Summable (fun j : ℕ => ‖ySeq j‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hy_bd
              (by simpa [div_eq_mul_inv, inv_pow] using
                (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hR'_gt)).mul_left (max Bf₂ 0))
          have hx_l2 : Summable (fun ℓ : ℕ => ‖xSeq ℓ‖ ^ 2) :=
            Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
              (fun ℓ => by
                rw [sq]
                exact mul_le_mul_of_nonneg_left (hx_l1.le_tsum ℓ fun _ _ => norm_nonneg _) (norm_nonneg (xSeq ℓ)))
              (hx_l1.mul_right (∑' i : ℕ, ‖xSeq i‖))
          have hy_l2 : Summable (fun j : ℕ => ‖ySeq j‖ ^ 2) :=
            Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
              (fun j => by
                rw [sq]
                exact mul_le_mul_of_nonneg_left (hy_l1.le_tsum j fun _ _ => norm_nonneg _) (norm_nonneg (ySeq j)))
              (hy_l1.mul_right (∑' i : ℕ, ‖ySeq i‖))
          let xL : L2N := mkL2 xSeq hx_l2
          let yL : L2N := mkL2 (fun j => conj (ySeq j)) (by simpa using hy_l2)
          have hf₁_eq : ∀ θ : ℝ, f₁ (eChar 1 θ) = ∑' ℓ : ℕ, xSeq ℓ * eChar ℓ θ := fun θ => by
            let a1 : ℤ → ℂ := fun k => WienerAlgebra.laurentCoeff 1 f₁ k
            have h1_neg : ∀ n : ℕ, a1 (-((n : ℤ) + 1)) = 0 := fun n => by
              dsimp only [a1, WienerAlgebra.laurentCoeff]; simp only [Complex.ofReal_one, one_zpow, mul_one]
              have hcongr : (∮ w in C(0, 1), w ^ (-(-((n : ℤ) + 1)) - 1) * f₁ w) = ∮ w in C(0, 1), w ^ n * f₁ w :=
                circleIntegral.integral_congr zero_le_one fun w _ => by
                  rw [show -(-((n : ℤ) + 1)) - 1 = (n : ℤ) by ring, zpow_natCast]
              rw [hcongr, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (f := fun w : ℂ => w ^ n * f₁ w) zero_le_one
                (s := ∅) countable_empty (((differentiableOn_id.pow n).mul hf₁_d).continuousOn.mono
                  (closedBall_subset_ball hR))
                (fun w hw => ((differentiableOn_id.pow n).mul hf₁_d).differentiableAt
                  (isOpen_ball.mem_nhds (closedBall_subset_ball hR (ball_subset_closedBall hw.1))))]; simp
            have h1_d : DifferentiableOn ℂ f₁ {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < R} :=
              hf₁_d.mono fun _ hw => mem_ball_zero_iff.mpr hw.2
            have hev := WienerAlgebra.evalA_laurentSeq (r₁ := 1 / 2) (r₂ := R) (s₁ := 3 / 4) (s₂ := R') (r := 1)
              (B := max Bf₁ 0) (z := eChar 1 θ) (by norm_num) (by norm_num) (by norm_num) hR'_gt hR'_lt (le_max_right _ _)
              h1_d
              (fun w _ hb => (hBf₁ w (mem_closedBall_zero_iff.mpr hb)).trans (le_max_left _ _))
              (by rw [norm_eChar]; norm_num) (by rw [norm_eChar]; exact hR'_gt)
            have hsum_a1 : Summable (fun k : ℤ => ‖a1 k‖) :=
              (WienerAlgebra.laurentCoeff_bounds (r₁ := 1 / 2) (r₂ := R) (s₁ := 3 / 4) (s₂ := R') (r := 1)
                (B := max Bf₁ 0) (by norm_num) (by norm_num) (by norm_num) hR'_gt hR'_lt (le_max_right _ _)
                h1_d
                (fun w _ hb => (hBf₁ w (mem_closedBall_zero_iff.mpr hb)).trans (le_max_left _ _))).2.2
            rw [← hev, WienerAlgebra.evalA]; simp only [WienerAlgebra.laurentSeq_apply, Complex.ofReal_one, div_one]
            have ha1_eq : ∀ ℓ : ℕ, a1 (ℓ : ℤ) = xSeq ℓ := fun ℓ => by
              have := uCoeff_eq_laurentCoeff one_pos f₁ (ℓ : ℤ)
              simp only [Complex.ofReal_one, one_zpow, mul_one] at this
              exact this.symm
            have hneg0 : ∑' n : ℕ, a1 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1)) = 0 := by
              have h0 : ∀ n : ℕ, a1 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1)) = 0 := fun n => by
                rw [h1_neg n, zero_mul]
              simp_rw [h0]; exact tsum_zero
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => a1 k * (eChar 1 θ) ^ k)
              (Summable.of_norm (by
                have hpos1 : Summable (fun n : ℕ => ‖a1 (n : ℤ)‖) := hsum_a1.comp_injective Nat.cast_injective
                refine hpos1.congr fun n => ?_
                rw [norm_mul, norm_zpow, norm_eChar, one_zpow, mul_one]))
              (Summable.of_norm (by
                have h0 : ∀ n : ℕ, ‖a1 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1))‖ = 0 := fun n => by
                  rw [h1_neg n, zero_mul, norm_zero]
                simp_rw [h0]; exact summable_zero))]
            rw [hneg0, add_zero]
            refine tsum_congr fun ℓ => ?_
            rw [ha1_eq ℓ, zpow_natCast, eChar_nat, show eChar 1 θ = exp (I * (θ : ℂ)) by simp [eChar]]
          have hf₂_eq : ∀ θ : ℝ, f₂ (eChar 1 θ) = ∑' j : ℕ, ySeq j * eChar j θ := fun θ => by
            let a2 : ℤ → ℂ := fun k => WienerAlgebra.laurentCoeff 1 f₂ k
            have h2_neg : ∀ n : ℕ, a2 (-((n : ℤ) + 1)) = 0 := fun n => by
              dsimp only [a2, WienerAlgebra.laurentCoeff]; simp only [Complex.ofReal_one, one_zpow, mul_one]
              have hcongr : (∮ w in C(0, 1), w ^ (-(-((n : ℤ) + 1)) - 1) * f₂ w) = ∮ w in C(0, 1), w ^ n * f₂ w :=
                circleIntegral.integral_congr zero_le_one fun w _ => by
                  rw [show -(-((n : ℤ) + 1)) - 1 = (n : ℤ) by ring, zpow_natCast]
              rw [hcongr, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (f := fun w : ℂ => w ^ n * f₂ w) zero_le_one
                (s := ∅) countable_empty (((differentiableOn_id.pow n).mul hf₂_d).continuousOn.mono
                  (closedBall_subset_ball hR))
                (fun w hw => ((differentiableOn_id.pow n).mul hf₂_d).differentiableAt
                  (isOpen_ball.mem_nhds (closedBall_subset_ball hR (ball_subset_closedBall hw.1))))]; simp
            have h2_d : DifferentiableOn ℂ f₂ {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < R} :=
              hf₂_d.mono fun _ hw => mem_ball_zero_iff.mpr hw.2
            have hev := WienerAlgebra.evalA_laurentSeq (r₁ := 1 / 2) (r₂ := R) (s₁ := 3 / 4) (s₂ := R') (r := 1)
              (B := max Bf₂ 0) (z := eChar 1 θ) (by norm_num) (by norm_num) (by norm_num) hR'_gt hR'_lt (le_max_right _ _)
              h2_d
              (fun w _ hb => (hBf₂ w (mem_closedBall_zero_iff.mpr hb)).trans (le_max_left _ _))
              (by rw [norm_eChar]; norm_num) (by rw [norm_eChar]; exact hR'_gt)
            have hsum_a2 : Summable (fun k : ℤ => ‖a2 k‖) :=
              (WienerAlgebra.laurentCoeff_bounds (r₁ := 1 / 2) (r₂ := R) (s₁ := 3 / 4) (s₂ := R') (r := 1)
                (B := max Bf₂ 0) (by norm_num) (by norm_num) (by norm_num) hR'_gt hR'_lt (le_max_right _ _)
                h2_d
                (fun w _ hb => (hBf₂ w (mem_closedBall_zero_iff.mpr hb)).trans (le_max_left _ _))).2.2
            rw [← hev, WienerAlgebra.evalA]; simp only [WienerAlgebra.laurentSeq_apply, Complex.ofReal_one, div_one]
            have ha2_eq : ∀ j : ℕ, a2 (j : ℤ) = ySeq j := fun j => by
              have := uCoeff_eq_laurentCoeff one_pos f₂ (j : ℤ)
              simp only [Complex.ofReal_one, one_zpow, mul_one] at this
              exact this.symm
            have hneg0 : ∑' n : ℕ, a2 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1)) = 0 := by
              have h0 : ∀ n : ℕ, a2 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1)) = 0 := fun n => by
                rw [h2_neg n, zero_mul]
              simp_rw [h0]; exact tsum_zero
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => a2 k * (eChar 1 θ) ^ k)
              (Summable.of_norm (by
                have hpos2 : Summable (fun n : ℕ => ‖a2 (n : ℤ)‖) := hsum_a2.comp_injective Nat.cast_injective
                refine hpos2.congr fun n => ?_
                rw [norm_mul, norm_zpow, norm_eChar, one_zpow, mul_one]))
              (Summable.of_norm (by
                have h0 : ∀ n : ℕ, ‖a2 (-((n : ℤ) + 1)) * (eChar 1 θ) ^ (-((n : ℤ) + 1))‖ = 0 := fun n => by
                  rw [h2_neg n, zero_mul, norm_zero]
                simp_rw [h0]; exact summable_zero))]
            rw [hneg0, add_zero]
            refine tsum_congr fun j => ?_
            rw [ha2_eq j, zpow_natCast, eChar_nat, show eChar 1 θ = exp (I * (θ : ℂ)) by simp [eChar]]
          have hnorm_x : ‖xL‖ ^ 2 = ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb := by
            let az : ℤ → ℂ := fun k => match k with | Int.ofNat ℓ => xSeq ℓ | Int.negSucc _ => 0
            have haz : Summable (fun k : ℤ => ‖az k‖) :=
              summable_int_of_nat_neg (fun _ => norm_nonneg _) hx_l1 (by
                have : ∀ n : ℕ, ‖az (-(n : ℤ) - 1)‖ = 0 := fun n => by
                  rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]; simp [az]
                simp_rw [this]; exact summable_zero)
            have h1 := parseval_tsum haz
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2) hx_l2 (by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact summable_zero)] at h1
            have hneg0 : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact tsum_zero
            rw [hneg0, add_zero] at h1
            rw [norm_sq_L2N]; simp only [xL, mkL2_apply]; rw [← h1]
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            have heq : ∑' k : ℤ, az k * eChar k θ = f₁ (eChar 1 θ) := by
              rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
                (Summable.of_norm (by simpa [az, norm_eChar] using hx_l1))
                (by
                  have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                    rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                  simp_rw [this]; exact summable_zero)]
              have hneg0 : ∑' n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := by
                have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                  rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                simp_rw [this]; exact tsum_zero
              rw [hneg0, add_zero]; simp [az, hf₁_eq θ]
            dsimp only
            rw [heq, ← hPs_eval, hBQ _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR)),
              norm_mul, hB1 _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ)), one_mul,
              ← hu_sq _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR)), norm_pow]
          have hnorm_y : ‖yL‖ ^ 2 = ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb := by
            let az : ℤ → ℂ := fun k => match k with | Int.ofNat j => ySeq j | Int.negSucc _ => 0
            have haz : Summable (fun k : ℤ => ‖az k‖) :=
              summable_int_of_nat_neg (fun _ => norm_nonneg _) hy_l1 (by
                have : ∀ n : ℕ, ‖az (-(n : ℤ) - 1)‖ = 0 := fun n => by
                  rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]; simp [az]
                simp_rw [this]; exact summable_zero)
            have h1 := parseval_tsum haz
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2) hy_l2 (by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact summable_zero)] at h1
            have hneg0 : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact tsum_zero
            rw [hneg0, add_zero] at h1
            rw [norm_sq_L2N]; simp only [yL, mkL2_apply, Complex.norm_conj]; rw [← h1]
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            have heq : ∑' k : ℤ, az k * eChar k θ = f₂ (eChar 1 θ) := by
              rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
                (Summable.of_norm (by simpa [az, norm_eChar] using hy_l1))
                (by
                  have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                    rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                  simp_rw [this]; exact summable_zero)]
              have hneg0 : ∑' n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := by
                have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                  rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                simp_rw [this]; exact tsum_zero
              rw [hneg0, add_zero]; simp [az, hf₂_eq θ]
            dsimp only
            rw [heq, ← hPs_eval, hBQ _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR)),
              norm_mul, hB1 _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ)), one_mul,
              ← hu_sq _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR))]
            rw [norm_mul, hB1 _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ)), one_mul, norm_pow]
          -- Compute `∫ θ, g_neg(e^{iθ}) e^{iθ} f₁(e^{iθ}) f₂(e^{iθ}) ∂circleProb` two ways.
          have hinner_eq : ⟪yL, H xL⟫_ℂ = ∑ n ∈ Finset.range N, a n * (s : ℂ) ^ n * c (-(n : ℤ) - 1) := by
            let I_val := ∫ θ, g_neg (eChar 1 θ) * eChar 1 θ * (f₁ (eChar 1 θ) * f₂ (eChar 1 θ)) ∂circleProb
            have hway1 : I_val = ∑ n ∈ Finset.range N, a n * (s : ℂ) ^ n * c (-(n : ℤ) - 1) := by
              have hfp : ∀ θ : ℝ, g_neg (eChar 1 θ) * eChar 1 θ * (f₁ (eChar 1 θ) * f₂ (eChar 1 θ)) =
                  ∑ n ∈ Finset.range N, (a n * (s : ℂ) ^ n) * (g_neg (eChar 1 θ) * eChar ((n : ℤ) + 1) θ) := fun θ => by
                dsimp only [f₁, f₂]
                rw [show u (eChar 1 θ) * (B (eChar 1 θ) * u (eChar 1 θ)) = B (eChar 1 θ) * u (eChar 1 θ) ^ 2 by ring,
                  hu_sq _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR)),
                  ← hBQ _ (mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact hR)),
                  hPs_eval, hP_eval, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                have hepow : eChar 1 θ ^ n = eChar (n : ℤ) θ := by
                  dsimp only [eChar]; simp only [Int.cast_one, mul_one]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
                rw [mul_pow, hepow, add_comm (n : ℤ) 1, eChar_add]; ring
              dsimp only [I_val]; simp_rw [hfp]
              rw [integral_finset_sum_circleProb (Finset.range N)
                (fun n θ => a n * (s : ℂ) ^ n * (g_neg (eChar 1 θ) * eChar ((n : ℤ) + 1) θ)) fun n _ =>
                integrable_circleProb_of_continuous (continuous_const.mul (hgn_T_cont.mul (continuous_eChar _)))]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [integral_const_mul, hφ_E n]
            have hsum_prod : Summable (fun p : ℕ × ℕ => max M_gn 0 * (‖ySeq p.1‖ * ‖xSeq p.2‖)) :=
              (hy_l1.mul_of_nonneg hx_l1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left _
            have hway2 : I_val = ⟪yL, H xL⟫_ℂ := by
              have hs_int := hasSum_integral_of_dominated_convergence (μ := circleProb)
                (F := fun (p : ℕ × ℕ) θ =>
                  (ySeq p.1 * xSeq p.2) * (g_neg (eChar 1 θ) * eChar (((p.1 + p.2 : ℕ) : ℤ) + 1) θ))
                (bound := fun (p : ℕ × ℕ) _ => max M_gn 0 * (‖ySeq p.1‖ * ‖xSeq p.2‖))
                (fun p => (continuous_const.mul (hgn_T_cont.mul (continuous_eChar _))).aestronglyMeasurable)
                (fun p => Eventually.of_forall fun θ => by
                  rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one]
                  have hgbd : ‖g_neg (eChar 1 θ)‖ ≤ max M_gn 0 :=
                    (hM_gn _ (mem_sphere_zero_iff_norm.mpr (norm_eChar 1 θ))).trans (le_max_left _ _)
                  calc ‖ySeq p.1‖ * ‖xSeq p.2‖ * ‖g_neg (eChar 1 θ)‖
                      ≤ ‖ySeq p.1‖ * ‖xSeq p.2‖ * max M_gn 0 := by gcongr
                    _ = max M_gn 0 * (‖ySeq p.1‖ * ‖xSeq p.2‖) := by ring)
                (Eventually.of_forall fun _ => hsum_prod)
                (integrable_const _)
                (Eventually.of_forall fun θ => by
                  have hyθ : Summable (fun j : ℕ => ySeq j * eChar j θ) :=
                    Summable.of_norm (by simpa [norm_eChar] using hy_l1)
                  have hxθ : Summable (fun ℓ : ℕ => xSeq ℓ * eChar ℓ θ) :=
                    Summable.of_norm (by simpa [norm_eChar] using hx_l1)
                  have hp_sum : HasSum (fun p : ℕ × ℕ => (ySeq p.1 * eChar p.1 θ) * (xSeq p.2 * eChar p.2 θ))
                      ((∑' j : ℕ, ySeq j * eChar j θ) * (∑' ℓ : ℕ, xSeq ℓ * eChar ℓ θ)) := by
                    have hps : Summable (fun p : ℕ × ℕ => (ySeq p.1 * eChar p.1 θ) * (xSeq p.2 * eChar p.2 θ)) :=
                      Summable.of_norm (by simpa [norm_mul, norm_eChar] using
                        hy_l1.mul_of_nonneg hx_l1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
                    rw [tsum_mul_tsum_of_summable_norm (by simpa [norm_eChar] using hy_l1)
                      (by simpa [norm_eChar] using hx_l1)]
                    exact hps.hasSum
                  have hmul := hp_sum.mul_left (g_neg (eChar 1 θ) * eChar 1 θ)
                  rw [← hf₂_eq θ, ← hf₁_eq θ, mul_comm (f₂ (eChar 1 θ)) (f₁ (eChar 1 θ))] at hmul
                  refine hmul.congr_fun fun p => ?_
                  push_cast; rw [eChar_add, eChar_add]; ring)
              have hI_eq : I_val = ∑' p : ℕ × ℕ, ySeq p.1 * xSeq p.2 * c (-((p.1 + p.2 : ℕ) : ℤ) - 1) := by
                rw [show I_val = _ from hs_int.tsum_eq.symm]
                refine tsum_congr fun p => ?_
                rw [integral_const_mul, hφ_E (p.1 + p.2)]
              have hsum_dbl : Summable (fun p : ℕ × ℕ => ySeq p.1 * xSeq p.2 * c (-((p.1 + p.2 : ℕ) : ℤ) - 1)) := by
                refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
                  ((hy_l1.mul_of_nonneg hx_l1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right B_neg))
                rw [norm_mul, norm_mul]
                have hc1 := (hc_neg_bd (p.1 + p.2)).trans (mul_le_of_le_one_right hB_neg_nn (pow_le_one₀ hrm_pos.le hrm2.le))
                exact mul_le_mul_of_nonneg_left hc1 (by positivity)
              rw [hI_eq, hsum_dbl.tsum_prod, inner_L2N]
              refine tsum_congr fun j => ?_
              simp only [yL, mkL2_apply, Complex.conj_conj, hH_apply, xL]
              rw [← tsum_mul_left]; refine tsum_congr fun ℓ => ?_
              rw [show -((j + ℓ : ℕ) : ℤ) - 1 = -(j : ℤ) - (ℓ : ℤ) - 1 by push_cast; ring]; ring
            exact hway2.symm.trans hway1
          have hcs : ‖⟪yL, H xL⟫_ℂ‖ ≤ ‖yL‖ * ‖H xL‖ := norm_inner_le_norm yL (H xL)
          rw [hinner_eq] at hcs
          have hbound : ‖yL‖ * ‖H xL‖ ≤ ‖H‖ * ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb := by
            calc ‖yL‖ * ‖H xL‖ ≤ ‖yL‖ * (‖H‖ * ‖xL‖) :=
                  mul_le_mul_of_nonneg_left (H.le_opNorm xL) (norm_nonneg _)
              _ = ‖H‖ * (‖yL‖ * ‖xL‖) := by ring
              _ = ‖H‖ * ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb := by
                  congr 1
                  have hnn : 0 ≤ ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb :=
                    integral_nonneg fun _ => norm_nonneg _
                  exact (sq_eq_sq₀ (by positivity) hnn).mp (by rw [mul_pow, hnorm_x, hnorm_y, sq])
          exact hcs.trans hbound
        have hfin_avoid : ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo s₀ 1, ∀ z ∈ sphere (0 : ℂ) s, P.eval z ≠ 0 := by
          let bad : Finset ℝ := (P.roots.toFinset.image norm).filter (· < 1)
          by_cases hne : bad.Nonempty
          · let r₀' := bad.max' hne
            have hr₀' : r₀' ∈ bad := Finset.max'_mem bad hne
            have hr₀'_lt : r₀' < 1 := (Finset.mem_filter.mp hr₀').2
            refine ⟨max r₀' (1 / 2), ⟨by positivity, max_lt hr₀'_lt (by norm_num)⟩, fun s hs z hz h0 => ?_⟩
            have hmem : ‖z‖ ∈ bad := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0), rfl⟩,
                by rw [mem_sphere_zero_iff_norm.mp hz]; exact hs.2⟩
            have hle : ‖z‖ ≤ r₀' := Finset.le_max' bad ‖z‖ hmem
            rw [mem_sphere_zero_iff_norm.mp hz] at hle; linarith [hs.1, le_max_left r₀' (1 / 2)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs z hz h0 => ?_⟩
            have hmem : ‖z‖ ∈ bad := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0), rfl⟩,
                by rw [mem_sphere_zero_iff_norm.mp hz]; exact hs.2⟩
            simp [hne] at hmem
        obtain ⟨s₀, ⟨_, hs₀_lt⟩, hs_avoid⟩ := hfin_avoid
        have hlhs_lim : Tendsto (fun s : ℝ => ‖∑ n ∈ Finset.range N, a n * (s : ℂ) ^ n * c (-(n : ℤ) - 1)‖)
            (𝓝[<] 1) (𝓝 ‖φ_raw (∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1))‖) := by
          have heq : φ_raw (∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1)) =
              ∑ n ∈ Finset.range N, a n * c (-(n : ℤ) - 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_; rw [map_smul, hφ_E_Lp n, smul_eq_mul]
          rw [heq]
          have hc : ContinuousAt (fun s : ℝ => ‖∑ n ∈ Finset.range N, a n * (s : ℂ) ^ n * c (-(n : ℤ) - 1)‖) 1 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hrhs_lim : Tendsto (fun s : ℝ => ‖H‖ * ∫ θ, ‖P.eval ((s : ℂ) * eChar 1 θ)‖ ∂circleProb)
            (𝓝[<] 1) (𝓝 (‖H‖ * ‖∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1)‖)) := by
          have hnorm_v : ‖∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1)‖ =
              ∫ θ, ‖P.eval (eChar 1 θ)‖ ∂circleProb := by
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
            have hae : ((∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) : ℝ → ℂ) =ᵐ[circleProb]
                fun θ => eChar 1 θ * P.eval (eChar 1 θ) := by
              have hsum_ae : ∀ k : ℕ, ((∑ n ∈ Finset.range k, a n • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) : ℝ → ℂ) =ᵐ[circleProb]
                  fun θ => ∑ n ∈ Finset.range k, a n * eChar ((n : ℤ) + 1) θ := fun k => by
                induction k with
                | zero =>
                  filter_upwards [Lp.coeFn_zero ℂ 1 circleProb] with θ hθ
                  simp [hθ]
                | succ k ih =>
                  have hadd_lp : (∑ n ∈ Finset.range (k + 1), a n • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) =
                      (∑ n ∈ Finset.range k, a n • E ((n : ℤ) + 1)) + a k • E ((k : ℤ) + 1) :=
                    Finset.sum_range_succ _ k
                  rw [hadd_lp]
                  filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range k, a n • E ((n : ℤ) + 1)) (a k • E ((k : ℤ) + 1)),
                    Lp.coeFn_smul (a k) (E ((k : ℤ) + 1)),
                    (MeasureTheory.memLp_one_iff_integrable.mpr
                      (integrable_circleProb_of_continuous (continuous_eChar ((k : ℤ) + 1)))).coeFn_toLp, ih] with θ h1 h2 h3 h4
                  simp only [Finset.sum_range_succ, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, E, h3]
              filter_upwards [hsum_ae N] with θ hθ
              rw [hθ, hP_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
              rw [eChar_add, eChar_nat]; simp [eChar]; ring
            have hlin : ∫⁻ θ, ‖((∑ n ∈ Finset.range N, a n • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) : ℝ → ℂ) θ‖ₑ ∂circleProb =
                ENNReal.ofReal (∫ θ, ‖P.eval (eChar 1 θ)‖ ∂circleProb) := by
              rw [ofReal_integral_eq_lintegral_ofReal (integrable_circleProb_of_continuous
                (by simp_rw [hP_eval]; fun_prop)) (Eventually.of_forall fun _ => norm_nonneg _)]
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with θ hθ
              rw [hθ, ← ofReal_norm, norm_mul, norm_eChar, one_mul]
            rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
          rw [hnorm_v]
          apply Tendsto.const_mul
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑ n ∈ Finset.range N, ‖a n‖)
            (Eventually.of_forall fun s => (by simp_rw [hP_eval]; fun_prop : Continuous fun θ => ‖P.eval ((s : ℂ) * eChar 1 θ)‖).aestronglyMeasurable)
            (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s ⟨hs0', hs1'⟩
                refine Eventually.of_forall fun θ => ?_
                rw [Real.norm_of_nonneg (norm_nonneg _), hP_eval]
                calc ‖∑ n ∈ Finset.range N, a n * ((s : ℂ) * eChar 1 θ) ^ n‖
                    ≤ ∑ n ∈ Finset.range N, ‖a n * ((s : ℂ) * eChar 1 θ) ^ n‖ := norm_sum_le _ _
                  _ ≤ ∑ n ∈ Finset.range N, ‖a n‖ := Finset.sum_le_sum fun n _ => by
                      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0'.le,
                        norm_eChar, mul_one]
                      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs0'.le hs1'.le))
            (integrable_const _)
            (Eventually.of_forall fun θ => by
              have hc : ContinuousAt (fun s : ℝ => ‖P.eval ((s : ℂ) * eChar 1 θ)‖) 1 := by
                simp_rw [hP_eval]; fun_prop
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
        exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
          (by filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
              exact hs_bd s (by linarith [hs.1]) hs.2 (hs_avoid s hs))
    let φ₀ : StrongDual ℂ V₀ :=
      LinearMap.mkContinuous (φ_raw.comp V₀.subtype) ‖H‖ fun x => hφ_bd x.1 x.2
    obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq V₀ φ₀
    have hΦ_le : ‖Φ‖ ≤ ‖H‖ := hΦ_norm.trans_le (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
    have hΦ_pos : ∀ n : ℕ, Φ (E ((n : ℤ) + 1)) = c (-(n : ℤ) - 1) := fun n => by
      have hm : E ((n : ℤ) + 1) ∈ V₀ := Submodule.subset_span ⟨n, rfl⟩
      rw [hΦ_ext ⟨E ((n : ℤ) + 1), hm⟩]; exact hφ_E_Lp n
    let Fp : ℂ → ℂ := fun z => ∑' k : ℕ, Φ (E (-(k : ℤ))) * z ^ k
    have hFp_d : DifferentiableOn ℂ Fp (ball 0 1) := fun z hz => by
      let r := (‖z‖ + 1) / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
      have hr_lt : r < 1 := by dsimp only [r]; linarith [mem_ball_zero_iff.mp hz]
      have hzr : ‖z‖ < r := by dsimp only [r]; linarith [mem_ball_zero_iff.mp hz]
      have hsum : Summable (fun k : ℕ => ‖Φ (E (-(k : ℤ))) * (r : ℂ) ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact mul_le_mul_of_nonneg_right ((Φ.le_opNorm _).trans (by rw [hE_norm, mul_one]; exact hΦ_le)) (by positivity))
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left ‖H‖)
      have hd := WienerAlgebra.differentiableOn_powerSeries hr_pos hsum
      refine ((hd.congr fun w _ => ?_).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr))).differentiableWithinAt
      dsimp only [Fp]; refine tsum_congr fun k => ?_
      rw [div_pow]; field_simp [pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    have hP_bd : ∀ z ∈ ball (0 : ℂ) 1,
        ‖Fp z + ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1)‖ ≤ ‖H‖ := fun z hz => by
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hp_cont : Continuous (fun θ : ℝ => ((poisson z θ : ℝ) : ℂ)) := by
        dsimp only [poisson]; refine Complex.continuous_ofReal.comp (Continuous.div continuous_const ?_ fun θ => ?_)
        · fun_prop
        · have : ‖exp (I * (θ : ℂ))‖ = 1 := by
            rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring]; exact Complex.norm_exp_ofReal_mul_I θ
          have hne : exp (I * (θ : ℂ)) - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at this; linarith
          positivity
      let pzL : Lp ℂ 1 circleProb :=
        (MeasureTheory.memLp_one_iff_integrable.mpr (integrable_circleProb_of_continuous hp_cont)).toLp
          (fun θ => ((poisson z θ : ℝ) : ℂ))
      have hpz_norm : ‖pzL‖ = 1 := by
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
          eLpNorm_one_eq_lintegral_eNorm hp_cont.aestronglyMeasurable]
        have hp_r_cont : Continuous (poisson z) := by
          unfold poisson; refine Continuous.div continuous_const ?_ fun θ => ?_
          · fun_prop
          · have : ‖exp (I * (θ : ℂ))‖ = 1 := by
              rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring]; exact Complex.norm_exp_ofReal_mul_I θ
            have hne : exp (I * (θ : ℂ)) - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at this; linarith
            positivity
        have hlin_eq : ∫⁻ θ, ‖((poisson z θ : ℝ) : ℂ)‖ₑ ∂circleProb =
            ∫⁻ θ, ENNReal.ofReal (poisson z θ) ∂circleProb := by
          refine lintegral_congr_ae (Eventually.of_forall fun θ => ?_)
          dsimp only
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (poisson_nonneg hzn θ)]
        have heq : ∫⁻ θ, ‖((poisson z θ : ℝ) : ℂ)‖ₑ ∂circleProb = ENNReal.ofReal (∫ θ, poisson z θ ∂circleProb) := by
          rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_circleProb_of_continuous hp_r_cont)
            (Eventually.of_forall (poisson_nonneg hzn))]
        rw [heq, integral_poisson hzn, ENNReal.ofReal_one, ENNReal.toReal_one]
      have hsum_neg : Summable (fun n : ℕ => ‖z‖ ^ (n + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hzn).comp_injective Nat.succ_injective
      have hsum_pos : Summable (fun k : ℕ => ‖z‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg _) hzn
      have hΦ_pz : Φ pzL = Fp z + ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1) := by
        let S : ℕ → Lp ℂ 1 circleProb := fun N =>
          (∑ k ∈ Finset.range N, z ^ k • E (-(k : ℤ))) +
          (∑ n ∈ Finset.range N, conj z ^ (n + 1) • E ((n : ℤ) + 1))
        have hS_lim : Tendsto S atTop (𝓝 pzL) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          have ht1 : Tendsto (fun N : ℕ => ∑' k : ℕ, ‖z‖ ^ (k + N)) atTop (𝓝 0) :=
            tendsto_sum_nat_add (fun k : ℕ => ‖z‖ ^ k)
          have ht2 : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖z‖ ^ (n + N + 1)) atTop (𝓝 0) := by
            simpa only [add_assoc] using tendsto_sum_nat_add (fun n : ℕ => ‖z‖ ^ (n + 1))
          obtain ⟨N, hN1, hN2⟩ := ((ht1.eventually (gt_mem_nhds (half_pos hε))).and
            (ht2.eventually (gt_mem_nhds (half_pos hε)))).exists
          refine ⟨N, fun m hm => ?_⟩
          rw [dist_eq_norm]
          have hbd_m : ‖S m - pzL‖ ≤ (∑' k : ℕ, ‖z‖ ^ (k + m)) + (∑' n : ℕ, ‖z‖ ^ (n + m + 1)) := by
            set C_m := (∑' k : ℕ, ‖z‖ ^ (k + m)) + (∑' n : ℕ, ‖z‖ ^ (n + m + 1))
            have hC_nn : 0 ≤ C_m := add_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)
            have hS_ae : ((S m : Lp ℂ 1 circleProb) : ℝ → ℂ) =ᵐ[circleProb] fun θ =>
                (∑ k ∈ Finset.range m, z ^ k * eChar (-(k : ℤ)) θ) +
                (∑ n ∈ Finset.range m, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) := by
              have hs_a : ∀ M : ℕ, ((∑ k ∈ Finset.range M, z ^ k • E (-(k : ℤ)) : Lp ℂ 1 circleProb) : ℝ → ℂ) =ᵐ[circleProb]
                  fun θ => ∑ k ∈ Finset.range M, z ^ k * eChar (-(k : ℤ)) θ := fun M => by
                induction M with
                | zero =>
                  filter_upwards [Lp.coeFn_zero ℂ 1 circleProb] with θ hθ
                  simp [hθ]
                | succ M ih =>
                  have hadd_lp : (∑ k ∈ Finset.range (M + 1), z ^ k • E (-(k : ℤ)) : Lp ℂ 1 circleProb) =
                      (∑ k ∈ Finset.range M, z ^ k • E (-(k : ℤ))) + z ^ M • E (-(M : ℤ)) :=
                    Finset.sum_range_succ _ M
                  rw [hadd_lp]
                  filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range M, z ^ k • E (-(k : ℤ))) (z ^ M • E (-(M : ℤ))),
                    Lp.coeFn_smul (z ^ M) (E (-(M : ℤ))),
                    (MeasureTheory.memLp_one_iff_integrable.mpr
                      (integrable_circleProb_of_continuous (continuous_eChar (-(M : ℤ))))).coeFn_toLp, ih] with θ h1 h2 h3 h4
                  simp only [Finset.sum_range_succ, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, E, h3]
              have hs_b : ∀ M : ℕ, ((∑ n ∈ Finset.range M, conj z ^ (n + 1) • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) : ℝ → ℂ) =ᵐ[circleProb]
                  fun θ => ∑ n ∈ Finset.range M, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ := fun M => by
                induction M with
                | zero =>
                  filter_upwards [Lp.coeFn_zero ℂ 1 circleProb] with θ hθ
                  simp [hθ]
                | succ M ih =>
                  have hadd_lp : (∑ n ∈ Finset.range (M + 1), conj z ^ (n + 1) • E ((n : ℤ) + 1) : Lp ℂ 1 circleProb) =
                      (∑ n ∈ Finset.range M, conj z ^ (n + 1) • E ((n : ℤ) + 1)) + conj z ^ (M + 1) • E ((M : ℤ) + 1) :=
                    Finset.sum_range_succ _ M
                  rw [hadd_lp]
                  filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range M, conj z ^ (n + 1) • E ((n : ℤ) + 1)) (conj z ^ (M + 1) • E ((M : ℤ) + 1)),
                    Lp.coeFn_smul (conj z ^ (M + 1)) (E ((M : ℤ) + 1)),
                    (MeasureTheory.memLp_one_iff_integrable.mpr
                      (integrable_circleProb_of_continuous (continuous_eChar ((M : ℤ) + 1)))).coeFn_toLp, ih] with θ h1 h2 h3 h4
                  simp only [Finset.sum_range_succ, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, E, h3]
              filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, z ^ k • E (-(k : ℤ)))
                (∑ n ∈ Finset.range m, conj z ^ (n + 1) • E ((n : ℤ) + 1)), hs_a m, hs_b m] with θ h1 h2 h3
              change (((∑ k ∈ Finset.range m, z ^ k • E (-(k : ℤ))) +
                (∑ n ∈ Finset.range m, conj z ^ (n + 1) • E ((n : ℤ) + 1)) : Lp ℂ 1 circleProb) : ℝ → ℂ) θ = _
              rw [h1, Pi.add_apply, h2, h3]
            have hae_bd : ∀ᵐ θ ∂circleProb, ‖((S m - pzL : Lp ℂ 1 circleProb) : ℝ → ℂ) θ‖ ≤ C_m := by
              filter_upwards [Lp.coeFn_sub (S m) pzL, hS_ae,
                (MeasureTheory.memLp_one_iff_integrable.mpr (integrable_circleProb_of_continuous hp_cont)).coeFn_toLp] with θ hsub hS hp
              rw [hsub, Pi.sub_apply, hS, hp, poisson_eq_tsum hzn θ]
              have hs1θ : Summable (fun k : ℕ => z ^ k * eChar (-(k : ℤ)) θ) :=
                Summable.of_norm (by simpa [norm_eChar] using hsum_pos)
              have hs2θ : Summable (fun n : ℕ => conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) :=
                Summable.of_norm (by simpa [norm_eChar] using hsum_neg)
              rw [← hs1θ.sum_add_tsum_nat_add m, ← hs2θ.sum_add_tsum_nat_add m]
              have hdiff : ((∑ k ∈ Finset.range m, z ^ k * eChar (-(k : ℤ)) θ) +
                  (∑ n ∈ Finset.range m, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ)) -
                  (((∑ k ∈ Finset.range m, z ^ k * eChar (-(k : ℤ)) θ) +
                    ∑' k : ℕ, z ^ (k + m) * eChar (-((k + m : ℕ) : ℤ)) θ) +
                   ((∑ n ∈ Finset.range m, conj z ^ (n + 1) * eChar ((n : ℤ) + 1) θ) +
                    ∑' n : ℕ, conj z ^ (n + m + 1) * eChar (((n + m : ℕ) : ℤ) + 1) θ)) =
                  -(∑' k : ℕ, z ^ (k + m) * eChar (-((k + m : ℕ) : ℤ)) θ) -
                  (∑' n : ℕ, conj z ^ (n + m + 1) * eChar (((n + m : ℕ) : ℤ) + 1) θ) := by ring
              rw [hdiff]
              calc _ ≤ ‖-(∑' k : ℕ, z ^ (k + m) * eChar (-((k + m : ℕ) : ℤ)) θ)‖ +
                      ‖∑' n : ℕ, conj z ^ (n + m + 1) * eChar (((n + m : ℕ) : ℤ) + 1) θ‖ :=
                      norm_sub_le _ _
                _ = ‖∑' k : ℕ, z ^ (k + m) * eChar (-((k + m : ℕ) : ℤ)) θ‖ +
                      ‖∑' n : ℕ, conj z ^ (n + m + 1) * eChar (((n + m : ℕ) : ℤ) + 1) θ‖ := by rw [norm_neg]
                _ ≤ (∑' k : ℕ, ‖z‖ ^ (k + m)) + (∑' n : ℕ, ‖z‖ ^ (n + m + 1)) := by
                    apply add_le_add
                    · exact (norm_tsum_le_tsum_norm (by
                        simpa only [norm_mul, norm_pow, norm_eChar, mul_one] using
                          (summable_nat_add_iff m).mpr hsum_pos)).trans_eq
                        (tsum_congr fun k => by rw [norm_mul, norm_pow, norm_eChar, mul_one])
                    · exact (norm_tsum_le_tsum_norm (by
                        have hsn : Summable (fun n : ℕ => ‖z‖ ^ (n + m + 1)) := by
                          exact ((summable_nat_add_iff m).mpr hsum_neg).congr fun n => by congr 1
                        simpa only [norm_mul, norm_pow, Complex.norm_conj, norm_eChar, mul_one] using hsn)).trans_eq
                        (tsum_congr fun n => by rw [norm_mul, norm_pow, Complex.norm_conj, norm_eChar, mul_one])
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
            have hle_lint : ∫⁻ θ, ‖((S m - pzL : Lp ℂ 1 circleProb) : ℝ → ℂ) θ‖ₑ ∂circleProb ≤
                ENNReal.ofReal C_m := by
              calc _ ≤ ∫⁻ _, ENNReal.ofReal C_m ∂circleProb :=
                    lintegral_mono_ae (by filter_upwards [hae_bd] with θ hθ; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hθ)
                _ = ENNReal.ofReal C_m := by simp
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans_eq (ENNReal.toReal_ofReal hC_nn)
          have hmono1 : ∑' k : ℕ, ‖z‖ ^ (k + m) ≤ ∑' k : ℕ, ‖z‖ ^ (k + N) :=
            Summable.tsum_le_tsum (fun k => pow_le_pow_of_le_one (norm_nonneg _) hzn.le (by omega))
              (hsum_pos.comp_injective (add_left_injective m))
              (hsum_pos.comp_injective (add_left_injective N))
          have hmono2 : ∑' n : ℕ, ‖z‖ ^ (n + m + 1) ≤ ∑' n : ℕ, ‖z‖ ^ (n + N + 1) :=
            Summable.tsum_le_tsum (fun n => pow_le_pow_of_le_one (norm_nonneg _) hzn.le (by omega))
              (hsum_neg.comp_injective (add_left_injective m))
              (hsum_neg.comp_injective (add_left_injective N))
          linarith
        have hΦ_S : Tendsto (fun N => Φ (S N)) atTop (𝓝 (Fp z + ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1))) := by
          have heq : ∀ N, Φ (S N) =
              (∑ k ∈ Finset.range N, Φ (E (-(k : ℤ))) * z ^ k) +
              (∑ n ∈ Finset.range N, c (-(n : ℤ) - 1) * conj z ^ (n + 1)) := fun N => by
            dsimp only [S]; rw [map_add, map_sum, map_sum]; congr 1
            · refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
            · refine Finset.sum_congr rfl fun n _ => by rw [map_smul, hΦ_pos n, smul_eq_mul, mul_comm]
          simp_rw [heq]
          have hs1 : Summable (fun k : ℕ => Φ (E (-(k : ℤ))) * z ^ k) :=
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun k => by
                rw [norm_mul, norm_pow]
                have hΦk : ‖Φ (E (-(k : ℤ)))‖ ≤ ‖H‖ :=
                  (Φ.le_opNorm _).trans (by rw [hE_norm, mul_one]; exact hΦ_le)
                exact mul_le_mul_of_nonneg_right hΦk (pow_nonneg (norm_nonneg z) k))
              (hsum_pos.mul_left ‖H‖))
          have hs2 : Summable (fun n : ℕ => c (-(n : ℤ) - 1) * conj z ^ (n + 1)) :=
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun n => by
                rw [norm_mul, norm_pow, Complex.norm_conj]
                have hcn : ‖c (-(n : ℤ) - 1)‖ ≤ B_neg :=
                  (hc_neg_bd n).trans (mul_le_of_le_one_right hB_neg_nn (pow_le_one₀ hrm_pos.le hrm2.le))
                exact mul_le_mul_of_nonneg_right hcn (pow_nonneg (norm_nonneg z) (n + 1)))
              (hsum_neg.mul_left B_neg))
          exact hs1.hasSum.tendsto_sum_nat.add hs2.hasSum.tendsto_sum_nat
        exact tendsto_nhds_unique (Φ.continuous.continuousAt.tendsto.comp hS_lim) hΦ_S
      rw [← hΦ_pz]; exact (Φ.le_opNorm pzL).trans (by rw [hpz_norm, mul_one]; exact hΦ_le)
    let Λ := (‖H‖ + 1) / 2
    have hΛ_pos : 0 < Λ := by dsimp only [Λ]; linarith [norm_nonneg H]
    have hΛ_lt : Λ < 1 := by dsimp only [Λ]; linarith
    have hgap_pos : 0 < (1 - ‖H‖) / 2 := by linarith
    let r_mid := (rm + 1) / 2
    have hrm_mid : rm < r_mid := by dsimp only [r_mid]; linarith
    have hmid_lt : r_mid < 1 := by dsimp only [r_mid]; linarith
    have hdiff_lim : Tendsto (fun r : ℝ =>
        B_neg * ((rm / r) / (1 - rm / r) - (rm * r) / (1 - rm * r))) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ =>
          B_neg * ((rm / r) / (1 - rm / r) - (rm * r) / (1 - rm * r))) 1 := by
        have hne : (1 - rm / 1 : ℝ) ≠ 0 := by linarith
        have hne2 : (1 - rm * 1 : ℝ) ≠ 0 := by linarith
        fun_prop (disch := positivity)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨r₁, hr₁_gt, hr₁_lt, hr₁_bd⟩ : ∃ r₁ : ℝ, r_mid < r₁ ∧ r₁ < 1 ∧
        ∀ r ∈ Ioo r₁ 1, B_neg * ((rm / r) / (1 - rm / r) - (rm * r) / (1 - rm * r)) ≤ (1 - ‖H‖) / 2 := by
      have hev := eventually_nhdsWithin_iff.mp (hdiff_lim.eventually (gt_mem_nhds hgap_pos))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_le⟩ := hev
      refine ⟨max ((r_mid + 1) / 2) (1 - δ / 2),
        lt_of_lt_of_le (by linarith [hmid_lt]) (le_max_left _ _),
        max_lt (by linarith [hmid_lt]) (by linarith), fun r ⟨hr1, hr2⟩ => (hδ_le ?_ hr2).le⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr2)]; linarith [le_max_right ((r_mid + 1) / 2) (1 - δ / 2)]
    let h₀ : ℂ → ℂ := fun z => Fp z - g_pos z
    let h : ℂ → ℂ := fun z => (h₀ z + conj (h₀ (conj z))) / 2
    have hh_d : DifferentiableOn ℂ h (ball 0 1) := fun z hz => by
      have hh₀_d : DifferentiableOn ℂ h₀ (ball 0 1) := hFp_d.sub hgp_d
      have hconj_d : DifferentiableAt ℂ (fun w => conj (h₀ (conj w))) z :=
        differentiableAt_conj_comp isOpen_ball hh₀_d
          (by simpa [mem_ball_zero_iff, Complex.norm_conj] using hz)
      exact (((hh₀_d.differentiableAt (isOpen_ball.mem_nhds hz)).add hconj_d).div_const 2).differentiableWithinAt
    have hraw_bd : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → ‖g z + h₀ z‖ ≤ Λ := fun z hlo hhi => by
      have hzn_pos : 0 < ‖z‖ := hrm_pos.trans (hrm_mid.trans (hr₁_gt.trans hlo))
      have heq : g z + h₀ z = (Fp z + ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1)) +
          ∑' n : ℕ, c (-(n : ℤ) - 1) * (z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1)) := by
        rw [hg_split z (hrm1.trans (hrm_mid.trans (hr₁_gt.trans hlo))) hhi]
        dsimp only [h₀, g_neg]
        have hs1 : Summable (fun n : ℕ => c (-(n : ℤ) - 1) * z ^ (-(n : ℤ) - 1)) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => by
              rw [norm_mul, norm_zpow, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
              calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * (‖z‖ ^ (n + 1))⁻¹
                  ≤ (B_neg * rm ^ (n + 1)) * (‖z‖ ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right
                    (by simpa [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] using hc_neg_bd n) (by positivity)
                _ = B_neg * (rm / ‖z‖) ^ (n + 1) := by rw [div_pow rm ‖z‖ (n + 1)]; ring)
            (((summable_geometric_of_lt_one (by positivity)
              ((div_lt_one hzn_pos).mpr (hrm_mid.trans (hr₁_gt.trans hlo)))).comp_injective Nat.succ_injective).mul_left B_neg))
        have hs2 : Summable (fun n : ℕ => c (-(n : ℤ) - 1) * conj z ^ (n + 1)) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => by
              rw [norm_mul, norm_pow, Complex.norm_conj]
              calc ‖c (-(n : ℤ) - 1)‖ * ‖z‖ ^ (n + 1)
                  ≤ (B_neg * rm ^ (n + 1)) * ‖z‖ ^ (n + 1) := mul_le_mul_of_nonneg_right (hc_neg_bd n) (by positivity)
                _ = B_neg * (rm * ‖z‖) ^ (n + 1) := by rw [mul_pow]; ring)
            (((summable_geometric_of_lt_one (by positivity) (by nlinarith [hrm2, hhi, hrm_pos])).comp_injective
              Nat.succ_injective).mul_left B_neg))
        rw [show (∑' n : ℕ, c (-(n : ℤ) - 1) * (z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1))) =
          (∑' n : ℕ, c (-(n : ℤ) - 1) * z ^ (-(n : ℤ) - 1)) - ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1) by
            simp_rw [mul_sub]; exact hs1.tsum_sub hs2]
        ring
      rw [heq]
      have htail_bd : ‖∑' n : ℕ, c (-(n : ℤ) - 1) * (z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1))‖ ≤
          B_neg * ((rm / ‖z‖) / (1 - rm / ‖z‖) - (rm * ‖z‖) / (1 - rm * ‖z‖)) := by
        have hterm_bd : ∀ n : ℕ, ‖c (-(n : ℤ) - 1) * (z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1))‖ ≤
            B_neg * ((rm / ‖z‖) ^ (n + 1) - (rm * ‖z‖) ^ (n + 1)) := fun n => by
          rw [norm_mul]
          have hphase : ‖z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1)‖ = ‖z‖ ^ (-(n : ℤ) - 1) - ‖z‖ ^ (n + 1) := by
            let ζ := z / (‖z‖ : ℂ)
            have hζn : ‖ζ‖ = 1 := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzn_pos.le, div_self hzn_pos.ne']
            have hζc : conj ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', hζn]; norm_num)
            have hz_eq : z = (‖z‖ : ℂ) * ζ := by
              dsimp only [ζ]; field_simp [Complex.ofReal_ne_zero.mpr hzn_pos.ne']
            have h1 : z ^ (-(n : ℤ) - 1) = ((‖z‖ ^ (-(n : ℤ) - 1) : ℝ) : ℂ) * (ζ⁻¹) ^ (n + 1) := by
              conv_lhs => rw [hz_eq]
              rw [mul_zpow, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
              simp only [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
            have h2 : conj z ^ (n + 1) = ((‖z‖ ^ (n + 1) : ℝ) : ℂ) * (ζ⁻¹) ^ (n + 1) := by
              conv_lhs => rw [hz_eq]
              rw [map_mul, Complex.conj_ofReal, hζc, mul_pow, Complex.ofReal_pow]
            rw [h1, h2, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_of_nonneg (by
                rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
                have hle1 : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ hzn_pos.le hhi.le
                linarith [(one_le_inv₀ (pow_pos hzn_pos (n + 1))).mpr hle1]),
              norm_pow, norm_inv, hζn, inv_one, one_pow, mul_one]
          rw [hphase]
          calc ‖c (-(n : ℤ) - 1)‖ * (‖z‖ ^ (-(n : ℤ) - 1) - ‖z‖ ^ (n + 1))
              ≤ (B_neg * rm ^ (n + 1)) * (‖z‖ ^ (-(n : ℤ) - 1) - ‖z‖ ^ (n + 1)) :=
                mul_le_mul_of_nonneg_right (hc_neg_bd n) (by
                  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
                  have hle1 : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ hzn_pos.le hhi.le
                  linarith [(one_le_inv₀ (pow_pos hzn_pos (n + 1))).mpr hle1])
            _ = B_neg * ((rm / ‖z‖) ^ (n + 1) - (rm * ‖z‖) ^ (n + 1)) := by
                rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
                  div_pow rm ‖z‖ (n + 1), mul_pow]; ring
        have hs_g1 : Summable (fun n : ℕ => (rm / ‖z‖) ^ (n + 1)) :=
          (summable_geometric_of_lt_one (by positivity)
            ((div_lt_one hzn_pos).mpr (hrm_mid.trans (hr₁_gt.trans hlo)))).comp_injective Nat.succ_injective
        have hs_g2 : Summable (fun n : ℕ => (rm * ‖z‖) ^ (n + 1)) :=
          (summable_geometric_of_lt_one (by positivity) (by nlinarith [hrm2, hhi, hrm_pos])).comp_injective Nat.succ_injective
        have hs_b := (hs_g1.sub hs_g2).mul_left B_neg
        have hsum_t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hs_b
        have h1 := (norm_tsum_le_tsum_norm hsum_t).trans (Summable.tsum_le_tsum hterm_bd hsum_t hs_b)
        rw [tsum_mul_left, hs_g1.tsum_sub hs_g2] at h1
        have hg1 : ∑' n : ℕ, (rm / ‖z‖) ^ (n + 1) = (rm / ‖z‖) / (1 - rm / ‖z‖) := by
          simp_rw [pow_succ', tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) ((div_lt_one hzn_pos).mpr (hrm_mid.trans (hr₁_gt.trans hlo)))]
          ring
        have hg2 : ∑' n : ℕ, (rm * ‖z‖) ^ (n + 1) = (rm * ‖z‖) / (1 - rm * ‖z‖) := by
          have hlt_rm : rm * ‖z‖ < 1 := by nlinarith [hrm2, hhi, hrm_pos, hzn_pos]
          simp_rw [pow_succ', tsum_mul_left,
            tsum_geometric_of_lt_one (mul_nonneg hrm_pos.le hzn_pos.le) hlt_rm]
          ring
        rwa [hg1, hg2] at h1
      calc _ ≤ ‖Fp z + ∑' n : ℕ, c (-(n : ℤ) - 1) * conj z ^ (n + 1)‖ +
              ‖∑' n : ℕ, c (-(n : ℤ) - 1) * (z ^ (-(n : ℤ) - 1) - conj z ^ (n + 1))‖ := norm_add_le _ _
        _ ≤ ‖H‖ + (1 - ‖H‖) / 2 := add_le_add (hP_bd z (mem_ball_zero_iff.mpr hhi))
            (htail_bd.trans (hr₁_bd ‖z‖ ⟨hlo, hhi⟩))
        _ = Λ := by dsimp only [Λ]; ring
    refine ⟨h, r₁, Λ, hrm1.trans (hrm_mid.trans hr₁_gt), hr₁_lt, hΛ_pos, hΛ_lt, hh_d,
      fun z _ => by dsimp only [h]; rw [map_div₀, map_add, Complex.conj_conj, add_comm, map_ofNat, Complex.conj_conj],
      fun z hlo hhi => ?_⟩
    have hsym : g z + h z = ((g z + h₀ z) + conj (g (conj z) + h₀ (conj z))) / 2 := by
      rw [map_add, hgr z (hrm1.trans (hrm_mid.trans (hr₁_gt.trans hlo))) hhi, Complex.conj_conj]
      dsimp only [h]; ring
    rw [hsym, norm_div, Complex.norm_ofNat]
    have h1 := hraw_bd z hlo hhi
    have h2 := hraw_bd (conj z) (by simpa [Complex.norm_conj] using hlo) (by simpa [Complex.norm_conj] using hhi)
    calc ‖(g z + h₀ z) + conj (g (conj z) + h₀ (conj z))‖ / 2
        ≤ (‖g z + h₀ z‖ + ‖g (conj z) + h₀ (conj z)‖) / 2 := by
          gcongr
          have htri := norm_add_le (g z + h₀ z) (conj (g (conj z) + h₀ (conj z)))
          rwa [Complex.norm_conj] at htri
      _ ≤ (Λ + Λ) / 2 := by gcongr
      _ = Λ := by ring
  · /- #### CASE 2: `‖H‖ = 1` (maximizer, unimodular continuation, winding `m < 0`) #### -/
    right
    have hH_eq_one : ‖H‖ = 1 := le_antisymm hH_norm_le_one (le_of_not_gt hlt1)
    have hex_seq : ∀ n : ℕ, ∃ x : L2N, ‖x‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) ≤ ‖H x‖ := fun n => by
      have hlt : 1 - 1 / ((n : ℝ) + 1) < ‖H‖ := by
        rw [hH_eq_one]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      by_contra hall; push Not at hall
      have hle : ‖H‖ ≤ 1 - 1 / ((n : ℝ) + 1) := by
        refine ContinuousLinearMap.opNorm_le_bound H (by
          have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith) fun x => ?_
        by_cases hx0 : ‖x‖ = 0
        · rw [norm_eq_zero.mp hx0, map_zero, norm_zero, mul_zero]
        · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
          have h := (hall ((‖x‖⁻¹ : ℂ) • x) (by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne'])).le
          rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h
          exact ((inv_mul_le_iff₀ hpos).mp h).trans_eq (mul_comm _ _)
      linarith
    choose xSeq hx_bd hx_low using hex_seq
    have hK_prod : IsCompact (Set.pi Set.univ fun _ : ℕ => closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have hmem_prod : ∀ n : ℕ, (fun ℓ : ℕ => xSeq n ℓ) ∈ Set.pi Set.univ fun _ : ℕ => closedBall (0 : ℂ) 1 :=
      fun n ℓ _ => mem_closedBall_zero_iff.mpr <| by
        have hsq : ‖xSeq n ℓ‖ ^ 2 ≤ 1 := by
          have hs' : Summable (fun k : ℕ => ‖xSeq n k‖ ^ 2) := by
            simpa [Real.rpow_two] using (lp.memℓp (xSeq n)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          calc ‖xSeq n ℓ‖ ^ 2 ≤ ∑' k : ℕ, ‖xSeq n k‖ ^ 2 := hs'.le_tsum ℓ fun _ _ => sq_nonneg _
            _ = ‖xSeq n‖ ^ 2 := (norm_sq_L2N _).symm
            _ ≤ 1 := by nlinarith [hx_bd n, norm_nonneg (xSeq n)]
        nlinarith [norm_nonneg (xSeq n ℓ)]
    obtain ⟨x₀_fn, _, φ, hφ_mono, hφ_lim⟩ := hK_prod.tendsto_subseq hmem_prod
    have hcoord_lim : ∀ ℓ : ℕ, Tendsto (fun m : ℕ => xSeq (φ m) ℓ) atTop (𝓝 (x₀_fn ℓ)) := fun ℓ =>
      (continuous_apply ℓ).continuousAt.tendsto.comp hφ_lim
    have hx₀_sq : Summable (fun ℓ : ℕ => ‖x₀_fn ℓ‖ ^ 2) :=
      summable_of_sum_le (c := 1) (fun _ => sq_nonneg _) fun s => by
        have hl : Tendsto (fun m : ℕ => ∑ ℓ ∈ s, ‖xSeq (φ m) ℓ‖ ^ 2) atTop (𝓝 (∑ ℓ ∈ s, ‖x₀_fn ℓ‖ ^ 2)) :=
          tendsto_sum_finset _ fun ℓ _ => (hcoord_lim ℓ).norm.pow 2
        refine le_of_tendsto hl (Eventually.of_forall fun m => ?_)
        have hs' : Summable (fun k : ℕ => ‖xSeq (φ m) k‖ ^ 2) := by
          simpa [Real.rpow_two] using (lp.memℓp (xSeq (φ m))).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        exact (hs'.sum_le_tsum s fun _ _ => sq_nonneg _).trans
          (by rw [← norm_sq_L2N]; nlinarith [hx_bd (φ m), norm_nonneg (xSeq (φ m))])
    let x₀ : L2N := mkL2 x₀_fn hx₀_sq
    have hH_lim : Tendsto (fun m : ℕ => H (xSeq (φ m))) atTop (𝓝 (H x₀)) :=
      hH_compact (fun m => xSeq (φ m)) x₀ (fun m => hx_bd (φ m)) hcoord_lim
    have hx₀_norm_le : ‖x₀‖ ≤ 1 := by
      have hsq : ‖x₀‖ ^ 2 ≤ 1 := by
        rw [norm_sq_L2N]
        refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
        have hl : Tendsto (fun m : ℕ => ∑ ℓ ∈ s, ‖xSeq (φ m) ℓ‖ ^ 2) atTop (𝓝 (∑ ℓ ∈ s, ‖x₀_fn ℓ‖ ^ 2)) :=
          tendsto_sum_finset _ fun ℓ _ => (hcoord_lim ℓ).norm.pow 2
        refine le_of_tendsto hl (Eventually.of_forall fun m => ?_)
        have hs' : Summable (fun k : ℕ => ‖xSeq (φ m) k‖ ^ 2) := by
          simpa [Real.rpow_two] using (lp.memℓp (xSeq (φ m))).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        exact (hs'.sum_le_tsum s fun _ _ => sq_nonneg _).trans
          (by rw [← norm_sq_L2N]; nlinarith [hx_bd (φ m), norm_nonneg (xSeq (φ m))])
      nlinarith [norm_nonneg x₀]
    let y₀ : L2N := H x₀
    have hy₀_norm : ‖y₀‖ = 1 := by
      have hlow_lim : Tendsto (fun m : ℕ => 1 - 1 / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => 1 / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub h1
      have hge1 : 1 ≤ ‖y₀‖ := le_of_tendsto_of_tendsto hlow_lim (hH_lim.norm)
        (Eventually.of_forall fun m => hx_low (φ m))
      exact le_antisymm ((H.le_opNorm x₀).trans (by rw [hH_eq_one, one_mul]; exact hx₀_norm_le)) hge1
    have hx₀_norm : ‖x₀‖ = 1 :=
      le_antisymm hx₀_norm_le (by
        have := (H.le_opNorm x₀).trans (by rw [hH_eq_one, one_mul])
        rwa [hy₀_norm] at this)
    -- Use reality of `c` to get `x₀ = conj (H (conj y₀))`, giving geometric decay for both `x₀` and `y₀`.
    let cy₀ : L2N := mkL2 (fun j => conj (y₀ j)) (by
      simpa [Real.rpow_two] using (lp.memℓp y₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal))
    have hcy₀_norm : ‖cy₀‖ = 1 := by
      have : ‖cy₀‖ ^ 2 = ‖y₀‖ ^ 2 := by rw [norm_sq_L2N, norm_sq_L2N]; simp [cy₀]
      rw [hy₀_norm] at this; nlinarith [norm_nonneg cy₀]
    let z₀ : L2N := mkL2 (fun ℓ => conj (H cy₀ ℓ)) (by
      simpa [Real.rpow_two] using (lp.memℓp (H cy₀)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal))
    have hz₀_le : ‖z₀‖ ≤ 1 := by
      have h1 : ‖z₀‖ = ‖H cy₀‖ := by
        have : ‖z₀‖ ^ 2 = ‖H cy₀‖ ^ 2 := by rw [norm_sq_L2N, norm_sq_L2N]; simp [z₀]
        nlinarith [norm_nonneg z₀, norm_nonneg (H cy₀)]
      rw [h1]; exact (H.le_opNorm cy₀).trans (by rw [hH_eq_one, hcy₀_norm, mul_one])
    have hinner_zx : ⟪z₀, x₀⟫_ℂ = 1 := by
      have hsum_dbl : Summable (fun p : ℕ × ℕ => ‖y₀ p.1‖ * ‖x₀ p.2‖ * ‖c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
          (((summable_geometric_of_lt_one hrm_pos.le hrm2).mul_of_nonneg
            (summable_geometric_of_lt_one hrm_pos.le hrm2) (fun _ => by positivity) (fun _ => by positivity)).mul_left B_neg)
        have hx1 : ‖x₀ p.2‖ ≤ 1 := by
          have hsq : ‖x₀ p.2‖ ^ 2 ≤ 1 := (hx₀_sq.le_tsum p.2 fun _ _ => sq_nonneg _).trans
            (by rw [show ∑' i : ℕ, ‖x₀_fn i‖ ^ 2 = ‖x₀‖ ^ 2 from (norm_sq_L2N x₀).symm, hx₀_norm]; norm_num)
          nlinarith [norm_nonneg (x₀ p.2)]
        have hy1 : ‖y₀ p.1‖ ≤ 1 := by
          have hs' : Summable (fun k : ℕ => ‖y₀ k‖ ^ 2) := by
            simpa [Real.rpow_two] using (lp.memℓp y₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          have hsq : ‖y₀ p.1‖ ^ 2 ≤ 1 := (hs'.le_tsum p.1 fun _ _ => sq_nonneg _).trans (by rw [← norm_sq_L2N, hy₀_norm]; norm_num)
          nlinarith [norm_nonneg (y₀ p.1)]
        have hc1 := hc_neg_bd (p.1 + p.2)
        rw [show -((p.1 + p.2 : ℕ) : ℤ) - 1 = -(p.1 : ℤ) - (p.2 : ℤ) - 1 by push_cast; ring] at hc1
        calc ‖y₀ p.1‖ * ‖x₀ p.2‖ * ‖c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)‖
            ≤ 1 * 1 * (B_neg * rm ^ (p.1 + p.2 + 1)) := by gcongr
          _ ≤ B_neg * (rm ^ p.1 * rm ^ p.2) := by
              rw [pow_add, pow_succ']
              have hrm_le : rm ^ p.1 * (rm * rm ^ p.2) ≤ rm ^ p.1 * rm ^ p.2 := by
                have h1 : rm * rm ^ p.2 ≤ rm ^ p.2 := mul_le_of_le_one_left (pow_nonneg hrm_pos.le p.2) hrm2.le
                exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hrm_pos.le p.1)
              have heq_p : B_neg * (rm * rm ^ (p.1 + p.2)) = B_neg * (rm ^ p.1 * (rm * rm ^ p.2)) := by
                rw [pow_add]; ring
              rw [show 1 * 1 * (B_neg * (rm ^ (p.1 + p.2) * (rm * rm ^ 0))) =
                B_neg * (rm ^ p.1 * (rm * rm ^ p.2)) by rw [pow_zero, mul_one, pow_add]; ring]
              have hmul' : B_neg * (rm ^ p.1 * (rm * rm ^ p.2)) ≤ B_neg * (rm ^ p.1 * rm ^ p.2) :=
                mul_le_mul_of_nonneg_left hrm_le hB_neg_nn
              exact hmul'
      have hs_c : Summable (fun p : ℕ × ℕ => conj (y₀ p.1) * x₀ p.2 * c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)) := by
        have hnb : ∀ p : ℕ × ℕ, ‖conj (y₀ p.1) * x₀ p.2 * c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)‖ =
            ‖y₀ p.1‖ * ‖x₀ p.2‖ * ‖c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)‖ := fun p => by
          rw [norm_mul, norm_mul, Complex.norm_conj]
        exact Summable.of_norm (by simpa only [hnb] using hsum_dbl)
      calc ⟪z₀, x₀⟫_ℂ
          = ∑' ℓ : ℕ, (∑' j : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j)) * x₀ ℓ := by
            rw [inner_L2N]; refine tsum_congr fun ℓ => ?_
            have hzℓ : conj (z₀ ℓ) = H cy₀ ℓ := by simp [z₀]
            rw [hzℓ, hH_apply]; congr 1; refine tsum_congr fun j => ?_
            rw [show -(ℓ : ℤ) - (j : ℤ) - 1 = -(j : ℤ) - (ℓ : ℤ) - 1 by ring]
            change uCoeff rm g (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j) = c (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j)
            rfl
        _ = ∑' ℓ : ℕ, ∑' j : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j) * x₀ ℓ :=
            tsum_congr fun ℓ => tsum_mul_right.symm
        _ = ∑' j : ℕ, ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j) * x₀ ℓ := by
            have hs_jl : Summable (Function.uncurry fun j ℓ : ℕ =>
                c (-(j : ℤ) - (ℓ : ℤ) - 1) * conj (y₀ j) * x₀ ℓ) :=
              Summable.of_norm (hsum_dbl.congr fun p => by
                change ‖y₀ p.1‖ * ‖x₀ p.2‖ * ‖c (-(p.1 : ℤ) - (p.2 : ℤ) - 1)‖ =
                  ‖c (-(p.1 : ℤ) - (p.2 : ℤ) - 1) * conj (y₀ p.1) * x₀ p.2‖
                rw [norm_mul, norm_mul, Complex.norm_conj]; ring)
            exact hs_jl.tsum_comm
        _ = ⟪y₀, y₀⟫_ℂ := by
            rw [inner_L2N]; refine tsum_congr fun j => ?_
            have hyj : y₀ j = ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ := hH_apply x₀ j
            rw [hyj, ← tsum_mul_left]; refine tsum_congr fun ℓ => by ring
        _ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy₀_norm]; norm_num
    have hz₀_eq_x₀ : x₀ = z₀ := by
      have hsq : ‖x₀ - z₀‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ) x₀ z₀, hx₀_norm]
        have hre : (⟪x₀, z₀⟫_ℂ).re = 1 := by
          have := congrArg Complex.re (show ⟪x₀, z₀⟫_ℂ = 1 by rw [← inner_conj_symm, hinner_zx, map_one])
          simpa using this
        have hnn : 0 ≤ ‖z₀‖ := norm_nonneg z₀
        have hz2 : ‖z₀‖ ^ 2 ≤ 1 := by nlinarith [hz₀_le, hnn]
        rw [RCLike.re_to_complex, hre]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₀ - z₀)]))
    let B₁ := B_neg / (1 - rm)
    have hB₁_nn : 0 ≤ B₁ := by positivity
    have hy₀_bd : ∀ j : ℕ, ‖y₀ j‖ ≤ B₁ * rm ^ (j + 1) := fun j => by
      have hterm_le : ∀ ℓ : ℕ, ‖c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ‖ ≤ B_neg * rm ^ (j + 1) * rm ^ ℓ := fun ℓ => by
        rw [norm_mul]
        have hx1 : ‖x₀ ℓ‖ ≤ 1 := by
          have hsq : ‖x₀ ℓ‖ ^ 2 ≤ 1 := (hx₀_sq.le_tsum ℓ fun _ _ => sq_nonneg _).trans
            (by rw [show ∑' i : ℕ, ‖x₀_fn i‖ ^ 2 = ‖x₀‖ ^ 2 from (norm_sq_L2N x₀).symm, hx₀_norm]; norm_num)
          nlinarith [norm_nonneg (x₀ ℓ)]
        have hc1 := hc_neg_bd (j + ℓ)
        rw [show -((j + ℓ : ℕ) : ℤ) - 1 = -(j : ℤ) - (ℓ : ℤ) - 1 by push_cast; ring] at hc1
        calc ‖c (-(j : ℤ) - (ℓ : ℤ) - 1)‖ * ‖x₀ ℓ‖
            ≤ (B_neg * rm ^ (j + ℓ + 1)) * 1 := mul_le_mul hc1 hx1 (norm_nonneg _) (by positivity)
          _ = B_neg * rm ^ (j + 1) * rm ^ ℓ := by rw [pow_add, pow_add]; ring
      have hsum_bd := (summable_geometric_of_lt_one hrm_pos.le hrm2).mul_left (B_neg * rm ^ (j + 1))
      have hsum_t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_bd
      have h2 := (norm_tsum_le_tsum_norm hsum_t).trans (Summable.tsum_le_tsum hterm_le hsum_t hsum_bd)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hrm_pos.le hrm2] at h2
      have hbd' : ‖y₀ j‖ ≤ B_neg * rm ^ (j + 1) * (1 - rm)⁻¹ := by
        simpa only [show y₀ j = ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ from hH_apply x₀ j] using h2
      exact hbd'.trans_eq (by dsimp only [B₁]; rw [div_eq_mul_inv]; ring)
    have hx₀_bd : ∀ ℓ : ℕ, ‖x₀ ℓ‖ ≤ B₁ * rm ^ (ℓ + 1) := fun ℓ => by
      have heq : ‖x₀ ℓ‖ = ‖H cy₀ ℓ‖ := by rw [hz₀_eq_x₀]; simp [z₀]
      rw [heq, hH_apply]
      have hcy_sq : Summable (fun j : ℕ => ‖cy₀ j‖ ^ 2) := by
        simpa [Real.rpow_two] using (lp.memℓp cy₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hterm_le : ∀ j : ℕ, ‖c (-(ℓ : ℤ) - (j : ℤ) - 1) * cy₀ j‖ ≤ B_neg * rm ^ (ℓ + 1) * rm ^ j := fun j => by
        rw [norm_mul]
        have hy1 : ‖cy₀ j‖ ≤ 1 := by
          have hsq : ‖cy₀ j‖ ^ 2 ≤ 1 := (hcy_sq.le_tsum j fun _ _ => sq_nonneg _).trans (by rw [← norm_sq_L2N, hcy₀_norm]; norm_num)
          nlinarith [norm_nonneg (cy₀ j)]
        have hc1 := hc_neg_bd (ℓ + j)
        rw [show -((ℓ + j : ℕ) : ℤ) - 1 = -(ℓ : ℤ) - (j : ℤ) - 1 by push_cast; ring] at hc1
        calc ‖c (-(ℓ : ℤ) - (j : ℤ) - 1)‖ * ‖cy₀ j‖
            ≤ (B_neg * rm ^ (ℓ + j + 1)) * 1 := mul_le_mul hc1 hy1 (norm_nonneg _) (by positivity)
          _ = B_neg * rm ^ (ℓ + 1) * rm ^ j := by rw [pow_add, pow_add]; ring
      have hsum_bd := (summable_geometric_of_lt_one hrm_pos.le hrm2).mul_left (B_neg * rm ^ (ℓ + 1))
      have hsum_t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_bd
      have h2 := (norm_tsum_le_tsum_norm hsum_t).trans (Summable.tsum_le_tsum hterm_le hsum_t hsum_bd)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hrm_pos.le hrm2] at h2
      exact h2.trans_eq (by dsimp only [B₁]; rw [div_eq_mul_inv]; ring)
    have hx₀_l1 : Summable (fun ℓ : ℕ => ‖x₀ ℓ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx₀_bd
        (((summable_geometric_of_lt_one hrm_pos.le hrm2).comp_injective Nat.succ_injective).mul_left B₁)
    have hy₀_l1 : Summable (fun j : ℕ => ‖y₀ j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hy₀_bd
        (((summable_geometric_of_lt_one hrm_pos.le hrm2).comp_injective Nat.succ_injective).mul_left B₁)
    let h₀ : ℂ → ℂ := fun z => ∑' ℓ : ℕ, x₀ ℓ * z ^ ℓ
    let K₀ : ℂ → ℂ := fun w => ∑' j : ℕ, y₀ j * w ^ (j + 1)
    let k₀ : ℂ → ℂ := fun z => K₀ z⁻¹
    have hh₀_d : DifferentiableOn ℂ h₀ (ball 0 rm⁻¹) := fun z hz => by
      let s := (‖z‖ + rm⁻¹) / 2
      have hs_pos : 0 < s := by dsimp only [s]; linarith [norm_nonneg z, inv_pos.mpr hrm_pos]
      have hs_lt : s < rm⁻¹ := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
      have hzs : ‖z‖ < s := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
      have hsr : s * rm < 1 := by
        have h1 : s * rm < rm⁻¹ * rm := mul_lt_mul_of_pos_right hs_lt hrm_pos
        rwa [inv_mul_cancel₀ hrm_pos.ne'] at h1
      have hsum : Summable (fun ℓ : ℕ => ‖x₀ ℓ * (s : ℂ) ^ ℓ‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          calc ‖x₀ ℓ‖ * s ^ ℓ ≤ (B₁ * rm ^ (ℓ + 1)) * s ^ ℓ := mul_le_mul_of_nonneg_right (hx₀_bd ℓ) (by positivity)
            _ = (B₁ * rm) * (s * rm) ^ ℓ := by rw [pow_succ', mul_pow]; ring)
          ((summable_geometric_of_lt_one (by positivity) hsr).mul_left (B₁ * rm))
      have hd := WienerAlgebra.differentiableOn_powerSeries hs_pos hsum
      refine ((hd.congr fun w _ => ?_).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzs))).differentiableWithinAt
      dsimp only [h₀]; refine tsum_congr fun ℓ => ?_
      rw [div_pow]; field_simp [pow_ne_zero ℓ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
    have hK₀_d : DifferentiableOn ℂ K₀ (ball 0 rm⁻¹) := fun w hw => by
      let s := (‖w‖ + rm⁻¹) / 2
      have hs_pos : 0 < s := by dsimp only [s]; linarith [norm_nonneg w, inv_pos.mpr hrm_pos]
      have hs_lt : s < rm⁻¹ := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hw]
      have hws : ‖w‖ < s := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hw]
      have hsr : s * rm < 1 := by
        have h1 : s * rm < rm⁻¹ * rm := mul_lt_mul_of_pos_right hs_lt hrm_pos
        rwa [inv_mul_cancel₀ hrm_pos.ne'] at h1
      let a : ℕ → ℂ := fun n => match n with | 0 => 0 | j + 1 => y₀ j * (s : ℂ) ^ (j + 1)
      have hsum : Summable (fun n : ℕ => ‖a n‖) := by
        rw [← summable_nat_add_iff 1]
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
          dsimp only [a]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          calc ‖y₀ j‖ * s ^ (j + 1) ≤ (B₁ * rm ^ (j + 1)) * s ^ (j + 1) := mul_le_mul_of_nonneg_right (hy₀_bd j) (by positivity)
            _ = B₁ * (s * rm) ^ (j + 1) := by rw [mul_pow]; ring)
          (((summable_geometric_of_lt_one (by positivity) hsr).comp_injective Nat.succ_injective).mul_left B₁)
      have hd := WienerAlgebra.differentiableOn_powerSeries hs_pos hsum
      refine ((hd.congr fun u hu => ?_).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hws))).differentiableWithinAt
      have hsum_u : Summable (fun n : ℕ => a n * (u / (s : ℂ)) ^ n) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
            ((div_le_one hs_pos).mpr (mem_ball_zero_iff.mp hu).le))) hsum)
      rw [hsum_u.tsum_eq_zero_add]; simp only [a, zero_mul, zero_add]
      dsimp only [K₀]; refine tsum_congr fun j => ?_
      rw [div_pow]; field_simp [pow_ne_zero (j + 1) (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
    have hk₀_d : DifferentiableOn ℂ k₀ {z : ℂ | rm < ‖z‖} := fun z hz => by
      have hz_inv : z⁻¹ ∈ ball (0 : ℂ) rm⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hrm_pos hz
      exact ((hK₀_d.differentiableAt (isOpen_ball.mem_nhds hz_inv)).comp z
        (differentiableAt_inv (norm_pos_iff.mp (hrm_pos.trans hz)))).differentiableWithinAt
    -- For every `m : ℤ`, `c (m - ℓ) * x₀ ℓ` is summable (since `x₀` decays geometrically at rate `rm < 1`).
    have hcx_sum' : ∀ m : ℤ, Summable (fun ℓ : ℕ => c (m - (ℓ : ℤ)) * x₀ ℓ) := fun m => by
      rw [← summable_nat_add_iff (m.natAbs + 1)]
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_)
        (((summable_geometric_of_lt_one hrm_pos.le hrm2).comp_injective (add_left_injective (m.natAbs + 1))).mul_left (B_neg * B₁)))
      rw [norm_mul]
      let n : ℕ := (-1 - (m - ((ℓ + (m.natAbs + 1) : ℕ) : ℤ))).toNat
      have hn : -(n : ℤ) - 1 = m - ((ℓ + (m.natAbs + 1) : ℕ) : ℤ) := by omega
      have hcb : ‖c (m - ((ℓ + (m.natAbs + 1) : ℕ) : ℤ))‖ ≤ B_neg := by
        rw [← hn]
        exact (hc_neg_bd n).trans (mul_le_of_le_one_right hB_neg_nn (pow_le_one₀ hrm_pos.le hrm2.le))
      calc ‖c (m - ((ℓ + (m.natAbs + 1) : ℕ) : ℤ))‖ * ‖x₀ (ℓ + (m.natAbs + 1))‖
          ≤ B_neg * (B₁ * rm ^ (ℓ + (m.natAbs + 1) + 1)) := mul_le_mul hcb (hx₀_bd _) (norm_nonneg _) hB_neg_nn
        _ ≤ B_neg * B₁ * rm ^ (ℓ + (m.natAbs + 1)) := by
            rw [pow_succ']
            have h1 : rm * rm ^ (ℓ + (m.natAbs + 1)) ≤ rm ^ (ℓ + (m.natAbs + 1)) :=
              mul_le_of_le_one_left (pow_nonneg hrm_pos.le _) hrm2.le
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB_neg_nn hB₁_nn)
            linarith
    -- From Parseval equality, `∑' ℓ, c (k - ℓ) * x₀ ℓ = 0` for all `k : ℕ`.
    have hcoeff_pos_zero : ∀ k : ℕ, ∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ = 0 := fun k => by
      have hsq_zero : ‖∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2 ≤ 0 := by
        have hJ_bd : ∀ J : ℕ,
            (∑ j ∈ Finset.range J, ‖y₀ j‖ ^ 2) + ‖∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2 ≤ 1 := fun J => by
          have hl : Tendsto (fun N : ℕ =>
              (∑ j ∈ Finset.range J, ‖∑ ℓ ∈ Finset.range N, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ‖ ^ 2) +
              (∑ i ∈ Finset.range (k + 1), ‖∑ ℓ ∈ Finset.range N, c ((i : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2))
              atTop (𝓝 ((∑ j ∈ Finset.range J, ‖y₀ j‖ ^ 2) +
                ∑ i ∈ Finset.range (k + 1), ‖∑' ℓ : ℕ, c ((i : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2)) :=
            (tendsto_sum_finset _ fun j _ => by
              have hlim := ((norm_tsum_mul_sq_le (hrow_sum j) hx₀_sq).1.hasSum.tendsto_sum_nat.norm).pow 2
              have heq_y : y₀ j = ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ := hH_apply x₀ j
              rw [heq_y]; exact hlim).add
            (tendsto_sum_finset _ fun i _ =>
              ((hcx_sum' i).hasSum.tendsto_sum_nat.norm).pow 2)
          have hle1 : (∑ j ∈ Finset.range J, ‖y₀ j‖ ^ 2) +
              ∑ i ∈ Finset.range (k + 1), ‖∑' ℓ : ℕ, c ((i : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2 ≤ 1 :=
            le_of_tendsto hl (Eventually.of_forall fun N =>
              (hparseval_fin N x₀ J (k + 1)).trans (by
                rw [show (1 : ℝ) = ‖x₀‖ ^ 2 by rw [hx₀_norm, one_pow], norm_sq_L2N]
                exact hx₀_sq.sum_le_tsum _ fun _ _ => sq_nonneg _))
          have hk_le : ‖∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2 ≤
              ∑ i ∈ Finset.range (k + 1), ‖∑' ℓ : ℕ, c ((i : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : ℕ => ‖∑' ℓ : ℕ, c ((i : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
          linarith
        have hJ_lim : Tendsto (fun J : ℕ =>
            (∑ j ∈ Finset.range J, ‖y₀ j‖ ^ 2) + ‖∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2)
            atTop (𝓝 (1 + ‖∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ‖ ^ 2)) := by
          have hy_sq : Summable (fun j : ℕ => ‖y₀ j‖ ^ 2) := by
            simpa [Real.rpow_two] using (lp.memℓp y₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          have hy_tsum : ∑' j : ℕ, ‖y₀ j‖ ^ 2 = 1 := by rw [← norm_sq_L2N, hy₀_norm, one_pow]
          rw [← hy_tsum]
          exact hy_sq.hasSum.tendsto_sum_nat.add tendsto_const_nhds
        have := le_of_tendsto hJ_lim (Eventually.of_forall hJ_bd)
        linarith
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (∑' ℓ : ℕ, c ((k : ℤ) - (ℓ : ℤ)) * x₀ ℓ)])
    -- Deduce `g z * h₀ z = k₀ z` for all `rm < ‖z‖ < 1` via uniqueness of Laurent coefficients!
    have hg_h_eq_k_inner : ∀ z : ℂ, rm < ‖z‖ → ‖z‖ < 1 → g z * h₀ z = k₀ z := fun z hlo hhi => by
      let r := ‖z‖
      have hr_pos : 0 < r := hrm_pos.trans hlo
      let s₁ := (rm + r) / 2; let s₂ := (r + 1) / 2
      have hs₁_gt : rm < s₁ := by dsimp only [s₁]; linarith
      have hs₁_lt : s₁ < r := by dsimp only [s₁]; linarith
      have hs₂_gt : r < s₂ := by dsimp only [s₂]; linarith
      have hs₂_lt : s₂ < 1 := by dsimp only [s₂]; linarith
      let diffF : ℂ → ℂ := fun w => g w * h₀ w - k₀ w
      have hdiff_d : DifferentiableOn ℂ diffF {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} :=
        ((hg.mono (show {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} ⊆ {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < 1} from
            fun _ hw => ⟨hrm1.trans hw.1, hw.2⟩)).mul
          (hh₀_d.mono (show {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} ⊆ ball 0 rm⁻¹ from
            fun _ hw => mem_ball_zero_iff.mpr (hw.2.trans ((one_lt_inv₀ hrm_pos).mpr hrm2))))).sub
          (hk₀_d.mono (show {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} ⊆ {w : ℂ | rm < ‖w‖} from fun _ hw => hw.1))
      have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
        (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨Bd, hBd⟩ := hK.exists_bound_of_continuousOn
        (hdiff_d.continuousOn.mono fun w hw => ⟨hs₁_gt.trans_le hw.1, hw.2.trans_lt hs₂_lt⟩)
      have hcoeff_0 : ∀ m : ℤ, uCoeff r diffF m = 0 := fun m => by
        obtain ⟨Mg, hMg⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
          (hg.continuousOn.mono fun w hw => by
            show r₀ < ‖w‖ ∧ ‖w‖ < 1
            rw [show ‖w‖ = r by simpa [abs_of_pos hr_pos] using mem_sphere_zero_iff_norm.mp hw]
            exact ⟨hrm1.trans hlo, hhi⟩)
        have hgh_c : uCoeff r (fun w => g w * h₀ w) m = ∑' ℓ : ℕ, c (m - (ℓ : ℤ)) * x₀ ℓ := by
          dsimp only [uCoeff, circleIntegral]
          have hsum_b : Summable (fun ℓ : ℕ =>
              (2 * Real.pi)⁻¹ * (r * (r ^ (-m - 1) * (max Mg 0 * (‖x₀ ℓ‖ * r ^ ℓ))))) :=
            Summable.of_nonneg_of_le (fun _ => by positivity) (fun ℓ => by
              have hr_le : r ^ ℓ ≤ 1 := pow_le_one₀ hr_pos.le hhi.le
              have : ‖x₀ ℓ‖ * r ^ ℓ ≤ ‖x₀ ℓ‖ := mul_le_of_le_one_right (norm_nonneg _) hr_le
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (le_max_right Mg 0))
                  (zpow_nonneg hr_pos.le _)) hr_pos.le) (by positivity))
              (((hx₀_l1.mul_left (max Mg 0)).mul_left (r ^ (-m - 1))).mul_left r |>.mul_left (2 * Real.pi)⁻¹)
          have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
            (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
            (F := fun ℓ θ => deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ (-m - 1) * (g (circleMap 0 r θ) * (x₀ ℓ * (circleMap 0 r θ) ^ ℓ))))
            (f := fun θ => deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ (-m - 1) * (g (circleMap 0 r θ) * h₀ (circleMap 0 r θ))))
            (bound := fun ℓ _ => r * (r ^ (-m - 1) * (max Mg 0 * (‖x₀ ℓ‖ * r ^ ℓ))))
            (fun ℓ => Continuous.aestronglyMeasurable (by
              have hcm := continuous_circleMap 0 r
              have hne : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ => norm_ne_zero_iff.mp (by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_pos.ne')
              have hgc : Continuous (fun θ => g (circleMap 0 r θ)) :=
                hg.continuousOn.comp_continuous hcm fun θ => by
                  have hwn : ‖circleMap 0 r θ‖ = r := by
                    rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                      Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact ⟨hwn.symm ▸ (hrm1.trans hlo), hwn.symm ▸ hhi⟩
              exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 r) θ).smul
                ((hcm.zpow₀ _ fun θ => Or.inl (hne θ)).mul (hgc.mul (continuous_const.mul (hcm.pow ℓ)))))))
            (fun ℓ => Eventually.of_forall fun θ _ => by
              have hwn : ‖circleMap 0 r θ‖ = r := by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              rw [deriv_circleMap, norm_smul, norm_mul, hwn, Complex.norm_I, mul_one,
                norm_mul, norm_zpow, hwn, norm_mul, norm_mul, norm_pow, hwn]
              have hgb' : ‖g (circleMap 0 r θ)‖ ≤ max Mg 0 :=
                (hMg _ (mem_sphere_zero_iff_norm.mpr hwn)).trans (le_max_left _ _)
              gcongr)
            (Eventually.of_forall fun _ _ =>
              Summable.of_nonneg_of_le (fun _ => by positivity) (fun ℓ => by
                have hr_le : r ^ ℓ ≤ 1 := pow_le_one₀ hr_pos.le hhi.le
                have : ‖x₀ ℓ‖ * r ^ ℓ ≤ ‖x₀ ℓ‖ := mul_le_of_le_one_right (norm_nonneg _) hr_le
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left this (le_max_right Mg 0))
                  (zpow_nonneg hr_pos.le _)) hr_pos.le)
              (((hx₀_l1.mul_left (max Mg 0)).mul_left (r ^ (-m - 1))).mul_left r))
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            (Eventually.of_forall fun θ _ => by
              have hwn : ‖circleMap 0 r θ‖ = r := by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              have hsum_h : Summable (fun ℓ : ℕ => x₀ ℓ * (circleMap 0 r θ) ^ ℓ) :=
                Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                  (fun ℓ => by rw [norm_mul, norm_pow, hwn]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr_pos.le hhi.le))
                  hx₀_l1)
              exact ((hsum_h.hasSum.mul_left (g (circleMap 0 r θ))).mul_left ((circleMap 0 r θ) ^ (-m - 1))).const_smul
                (deriv (circleMap 0 r) θ))
          have hts := (hsw.mul_left (2 * Real.pi * I)⁻¹).tsum_eq
          rw [← hts]; refine tsum_congr fun ℓ => ?_
          have hrew : (fun θ => deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ (-m - 1) * (g (circleMap 0 r θ) * (x₀ ℓ * (circleMap 0 r θ) ^ ℓ)))) =
              fun θ => x₀ ℓ * (deriv (circleMap 0 r) θ •
                ((circleMap 0 r θ) ^ (-(m - (ℓ : ℤ)) - 1) * g (circleMap 0 r θ))) := by
            ext θ
            have hne : circleMap 0 r θ ≠ 0 := norm_ne_zero_iff.mp (by
              rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_pos.ne')
            simp only [smul_eq_mul]
            rw [show -(m - (ℓ : ℤ)) - 1 = (-m - 1) + (ℓ : ℤ) by ring, zpow_add₀ hne, zpow_natCast]; ring
          rw [hrew, intervalIntegral.integral_const_mul,
            show (2 * (Real.pi : ℂ) * I)⁻¹ * (x₀ ℓ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-(m - (ℓ : ℤ)) - 1) * g (circleMap 0 r θ))) =
              uCoeff r g (m - (ℓ : ℤ)) * x₀ ℓ by dsimp only [uCoeff, circleIntegral]; ring,
            uCoeff_indep hr₀ (hrm1.trans hlo) hhi hrm1 hrm2 hg (m - (ℓ : ℤ))]
        have hk_c : uCoeff r k₀ m = if m < 0 then y₀ (-1 - m).toNat else 0 := by
          dsimp only [uCoeff, circleIntegral]
          have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
            (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
            (F := fun j θ => deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ (-m - 1) * (y₀ j * (circleMap 0 r θ)⁻¹ ^ (j + 1))))
            (f := fun θ => deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ (-m - 1) * k₀ (circleMap 0 r θ)))
            (bound := fun j _ => r * (r ^ (-m - 1) * (B₁ * (rm / r) ^ (j + 1))))
            (fun j => Continuous.aestronglyMeasurable (by
              have hcm := continuous_circleMap 0 r
              have hne : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ => norm_ne_zero_iff.mp (by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_pos.ne')
              exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 r) θ).smul
                ((hcm.zpow₀ _ fun θ => Or.inl (hne θ)).mul (continuous_const.mul ((hcm.inv₀ hne).pow (j + 1)))))))
            (fun j => Eventually.of_forall fun θ _ => by
              have hwn : ‖circleMap 0 r θ‖ = r := by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              rw [deriv_circleMap, norm_smul, norm_mul, hwn, Complex.norm_I, mul_one,
                norm_mul, norm_zpow, hwn, norm_mul, norm_pow, norm_inv, hwn]
              have hjb := hy₀_bd j
              calc r * (r ^ (-m - 1) * (‖y₀ j‖ * (r⁻¹) ^ (j + 1)))
                  ≤ r * (r ^ (-m - 1) * ((B₁ * rm ^ (j + 1)) * (r⁻¹) ^ (j + 1))) := by gcongr
                _ = r * (r ^ (-m - 1) * (B₁ * (rm / r) ^ (j + 1))) := by
                    rw [div_pow rm r (j + 1), div_eq_mul_inv, inv_pow]; ring)
            (Eventually.of_forall fun _ _ =>
              (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hlo)).comp_injective
                Nat.succ_injective).mul_left B₁ |>.mul_left (r ^ (-m - 1)) |>.mul_left r))
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            (Eventually.of_forall fun θ _ => by
              have hwn : ‖circleMap 0 r θ‖ = r := by
                rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              have hsum_k : Summable (fun j : ℕ => y₀ j * (circleMap 0 r θ)⁻¹ ^ (j + 1)) :=
                Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
                  rw [norm_mul, norm_pow, norm_inv, hwn]
                  calc ‖y₀ j‖ * (r⁻¹) ^ (j + 1) ≤ (B₁ * rm ^ (j + 1)) * (r⁻¹) ^ (j + 1) := by gcongr; exact hy₀_bd j
                    _ = B₁ * (rm / r) ^ (j + 1) := by rw [div_pow rm r (j + 1), div_eq_mul_inv, inv_pow]; ring)
                  (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hlo)).comp_injective
                    Nat.succ_injective).mul_left B₁))
              exact (hsum_k.hasSum.mul_left ((circleMap 0 r θ) ^ (-m - 1))).const_smul (deriv (circleMap 0 r) θ))
          have hts := (hsw.mul_left (2 * Real.pi * I)⁻¹).tsum_eq
          rw [← hts]
          have hterm : ∀ j : ℕ, (2 * Real.pi * I)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
              deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-m - 1) * (y₀ j * (circleMap 0 r θ)⁻¹ ^ (j + 1)))) =
              if -m - 1 - ((j + 1 : ℕ) : ℤ) + 1 = 0 then y₀ j else 0 := fun j => by
            have hrew : (fun θ => deriv (circleMap 0 r) θ •
                ((circleMap 0 r θ) ^ (-m - 1) * (y₀ j * (circleMap 0 r θ)⁻¹ ^ (j + 1)))) =
                fun θ => (y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ))) * (I * eChar (-m - 1 - (j : ℤ)) θ) := by
              ext θ
              have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
              have he_ne : exp (I * (θ : ℂ)) ≠ 0 := exp_ne_zero _
              have hcm_eq : circleMap 0 r θ = (r : ℂ) * exp (I * (θ : ℂ)) := by
                simp [circleMap, mul_comm]
              rw [deriv_circleMap, smul_eq_mul, hcm_eq, inv_pow, ← zpow_natCast ((r : ℂ) * exp (I * (θ : ℂ))) (j + 1),
                ← zpow_neg, mul_zpow, mul_zpow]
              have hrpow : (r : ℂ) * ((r : ℂ) ^ (-m - 1) * (r : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) =
                  (r : ℂ) ^ (-m - 1 - (j : ℤ)) := by
                rw [← zpow_add₀ hrc, ← zpow_one_add₀ hrc]; congr 1; push_cast; ring
              have hepow : exp (I * (θ : ℂ)) * (exp (I * (θ : ℂ)) ^ (-m - 1) * exp (I * (θ : ℂ)) ^ (-((j + 1 : ℕ) : ℤ))) =
                  eChar (-m - 1 - (j : ℤ)) θ := by
                rw [← zpow_add₀ he_ne, ← zpow_one_add₀ he_ne, show 1 + (-m - 1 + -((j + 1 : ℕ) : ℤ)) = -m - 1 - (j : ℤ) by push_cast; ring]
                dsimp only [eChar]; rw [← Complex.exp_int_mul]; congr 1; ring
              rw [show (r : ℂ) * exp (I * (θ : ℂ)) * I * ((r : ℂ) ^ (-m - 1) * exp (I * (θ : ℂ)) ^ (-m - 1) *
                  (y₀ j * ((r : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) * exp (I * (θ : ℂ)) ^ (-((j + 1 : ℕ) : ℤ))))) =
                (y₀ j * ((r : ℂ) * ((r : ℂ) ^ (-m - 1) * (r : ℂ) ^ (-((j + 1 : ℕ) : ℤ))))) *
                  (I * (exp (I * (θ : ℂ)) * (exp (I * (θ : ℂ)) ^ (-m - 1) * exp (I * (θ : ℂ)) ^ (-((j + 1 : ℕ) : ℤ))))) by ring,
                hrpow, hepow]
            have hcalc : (2 * Real.pi * I)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
                deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-m - 1) * (y₀ j * (circleMap 0 r θ)⁻¹ ^ (j + 1)))) =
                y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ)) * ∫ θ, eChar (-m - 1 - (j : ℤ)) θ ∂circleProb := by
              rw [hrew]
              have hpull : (∫ θ in (0 : ℝ)..2 * Real.pi,
                  y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ)) * (I * eChar (-m - 1 - (j : ℤ)) θ)) =
                  (y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ)) * I) *
                  ∫ θ in (0 : ℝ)..2 * Real.pi, eChar (-m - 1 - (j : ℤ)) θ := by
                have heq : (fun θ : ℝ => y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ)) * (I * eChar (-m - 1 - (j : ℤ)) θ)) =
                    fun θ => (y₀ j * (r : ℂ) ^ (-m - 1 - (j : ℤ)) * I) * eChar (-m - 1 - (j : ℤ)) θ := funext fun _ => by ring
                rw [heq, intervalIntegral.integral_const_mul]
              rw [hpull, integral_circleProb, Complex.real_smul]
              have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
              push_cast; field_simp [hpi, Real.pi_ne_zero, Complex.I_ne_zero]
            rw [hcalc, integral_eChar]
            split_ifs with h1 h2
            · have : -m - 1 - (j : ℤ) = 0 := by omega
              rw [this, zpow_zero, mul_one, mul_one]
            · omega
            · omega
            · simp
          simp_rw [hterm]
          split_ifs with hm
          · have hidx : ∀ j : ℕ, (-m - 1 - ((j + 1 : ℕ) : ℤ) + 1 = 0) ↔ j = (-1 - m).toNat := fun j => by omega
            simp_rw [hidx, tsum_ite_eq]
          · have hno : ∀ j : ℕ, ¬(-m - 1 - ((j + 1 : ℕ) : ℤ) + 1 = 0) := fun j => by omega
            simp_rw [hno, ite_false]; exact tsum_zero
        have hsub_u : uCoeff r diffF m = uCoeff r (fun w => g w * h₀ w) m - uCoeff r k₀ m := by
          dsimp only [uCoeff, diffF]
          have hci1 : CircleIntegrable (fun w : ℂ => w ^ (-m - 1) * (g w * h₀ w)) 0 r :=
            ((show DifferentiableOn ℂ (fun w : ℂ => w ^ (-m - 1) * (g w * h₀ w)) {w | rm < ‖w‖ ∧ ‖w‖ < 1} from
              DifferentiableOn.mul
                (fun w hw => (hasDerivAt_zpow (-m - 1) w (Or.inl (norm_pos_iff.mp (hrm_pos.trans hw.1)))).differentiableAt.differentiableWithinAt)
                ((hg.mono (show {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} ⊆ {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < 1} from
                    fun _ hw => ⟨hrm1.trans hw.1, hw.2⟩)).mul
                  (hh₀_d.mono (show {w : ℂ | rm < ‖w‖ ∧ ‖w‖ < 1} ⊆ ball 0 rm⁻¹ from
                    fun _ hw => mem_ball_zero_iff.mpr (hw.2.trans ((one_lt_inv₀ hrm_pos).mpr hrm2)))))).continuousOn.mono
              fun w hw => by
                have hwn : ‖w‖ = r := by simpa [abs_of_pos hr_pos] using mem_sphere_zero_iff_norm.mp hw
                exact ⟨hwn.symm ▸ hlo, hwn.symm ▸ hhi⟩).circleIntegrable hr_pos.le
          have hci2 : CircleIntegrable (fun w : ℂ => w ^ (-m - 1) * k₀ w) 0 r :=
            ((show DifferentiableOn ℂ (fun w : ℂ => w ^ (-m - 1) * k₀ w) {w | rm < ‖w‖ ∧ ‖w‖ < 1} from
              DifferentiableOn.mul
                (fun w hw => (hasDerivAt_zpow (-m - 1) w (Or.inl (norm_pos_iff.mp (hrm_pos.trans hw.1)))).differentiableAt.differentiableWithinAt)
                (hk₀_d.mono fun (w : ℂ) (hw : rm < ‖w‖ ∧ ‖w‖ < 1) => hw.1)).continuousOn.mono
              fun w hw => by
                have hwn : ‖w‖ = r := by simpa [abs_of_pos hr_pos] using mem_sphere_zero_iff_norm.mp hw
                exact ⟨hwn.symm ▸ hlo, hwn.symm ▸ hhi⟩).circleIntegrable hr_pos.le
          rw [show (∮ w in C(0, r), w ^ (-m - 1) * (g w * h₀ w - k₀ w)) =
            (∮ w in C(0, r), w ^ (-m - 1) * (g w * h₀ w)) - (∮ w in C(0, r), w ^ (-m - 1) * k₀ w) by
              simp_rw [mul_sub]; exact circleIntegral.integral_sub hci1 hci2, mul_sub]
        rw [hsub_u, hgh_c, hk_c]
        split_ifs with hm
        · let j := (-1 - m).toNat
          have hj : -(j : ℤ) - 1 = m := by omega
          rw [← hj]
          have hrew : (∑' ℓ : ℕ, c (-(j : ℤ) - 1 - (ℓ : ℤ)) * x₀ ℓ) =
              ∑' ℓ : ℕ, c (-(j : ℤ) - (ℓ : ℤ) - 1) * x₀ ℓ := tsum_congr fun ℓ => by
            congr 2; ring
          have hto : (-1 - (-(j : ℤ) - 1)).toNat = j := by omega
          rw [hrew, hto]; exact sub_eq_zero.mpr (hH_apply x₀ j).symm
        · push_neg at hm
          let k := m.toNat
          have hk : (k : ℤ) = m := Int.toNat_of_nonneg hm
          rw [← hk, hcoeff_pos_zero k, sub_zero]
      have hev := WienerAlgebra.evalA_laurentSeq hrm_pos hs₁_gt hs₁_lt hs₂_gt hs₂_lt (le_max_right Bd 0)
        hdiff_d (fun w a b => (hBd w ⟨a, b⟩).trans (le_max_left Bd 0)) hs₁_lt hs₂_gt
      have hzero_seq : WienerAlgebra.laurentSeq r diffF hr_pos ⟨rm, 1, hrm_pos, hlo, hhi, hdiff_d⟩ = 0 := by
        ext m; simp only [WienerAlgebra.laurentSeq_apply, lp.coeFn_zero, Pi.zero_apply]
        have := congrArg (· * (r : ℂ) ^ m) (hcoeff_0 m)
        rw [uCoeff_eq_laurentCoeff hr_pos] at this
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hz_ne : (r : ℂ) ^ m ≠ 0 := zpow_ne_zero m hrc
        exact (mul_eq_zero.mp (by simpa [mul_assoc, ← zpow_add₀ hrc] using this)).resolve_right hz_ne
      rw [hzero_seq] at hev
      have h0 : diffF z = 0 := by
        rw [← hev]; simp [WienerAlgebra.evalA]
      exact sub_eq_zero.mp h0
    -- Sending `r ↑ 1` gives `‖k₀ ζ‖ ≤ ‖h₀ ζ‖` on `T`; Parseval on `T` forces equality everywhere on `T`!
    have hnorm_eq_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖k₀ ζ‖ = ‖h₀ ζ‖ := fun ζ hζ => by
      have hle_T : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖k₀ ξ‖ ≤ ‖h₀ ξ‖ := fun ξ hξ => by
        have hk_lim : Tendsto (fun r : ℝ => ‖k₀ ((r : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 ‖k₀ ξ‖) := by
          have hk_ca : ContinuousAt k₀ (((1 : ℝ) : ℂ) * ξ) :=
            hk₀_d.continuousOn.continuousAt
              ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
                show rm < ‖((1 : ℝ) : ℂ) * ξ‖; simp [hξ]; exact hrm2))
          have hr_ca : ContinuousAt (fun r : ℝ => (r : ℂ) * ξ) 1 := by fun_prop
          simpa using (ContinuousAt.comp_of_eq hk_ca hr_ca rfl).norm.tendsto.mono_left nhdsWithin_le_nhds
        have hh_lim : Tendsto (fun r : ℝ => ‖h₀ ((r : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 ‖h₀ ξ‖) := by
          have hh_ca : ContinuousAt h₀ (((1 : ℝ) : ℂ) * ξ) :=
            hh₀_d.continuousOn.continuousAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
                simp [hξ]; exact (one_lt_inv₀ hrm_pos).mpr hrm2)))
          have hr_ca : ContinuousAt (fun r : ℝ => (r : ℂ) * ξ) 1 := by fun_prop
          simpa using (ContinuousAt.comp_of_eq hh_ca hr_ca rfl).norm.tendsto.mono_left nhdsWithin_le_nhds
        have hlim_bd : ∀ ε > 0, ‖k₀ ξ‖ ≤ (1 + ε) * ‖h₀ ξ‖ := fun ε hε => by
          obtain ⟨s, ⟨hs1, hs2⟩, hs_bd⟩ := hgb ε hε
          exact le_of_tendsto_of_tendsto hk_lim (hh_lim.const_mul (1 + ε))
            (by filter_upwards [Ioo_mem_nhdsLT (max_lt hrm2 hs2)] with r ⟨hrs, hr1⟩
                have hzn : ‖(r : ℂ) * ξ‖ = r := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrm_pos.trans ((le_max_left rm s).trans_lt hrs)).le, hξ, mul_one]
                rw [← hg_h_eq_k_inner _ (hzn.symm ▸ ((le_max_left rm s).trans_lt hrs)) (hzn.symm ▸ hr1), norm_mul]
                exact mul_le_mul_of_nonneg_right (hs_bd _ (hzn.symm ▸ ((le_max_right rm s).trans_lt hrs)) (hzn.symm ▸ hr1)) (norm_nonneg _))
        have hε0 : Tendsto (fun ε : ℝ => (1 + ε) * ‖h₀ ξ‖) (𝓝[>] 0) (𝓝 ‖h₀ ξ‖) := by
          have hc : ContinuousAt (fun ε : ℝ => (1 + ε) * ‖h₀ ξ‖) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hε0 (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hlim_bd ε hε)
      have hint_h : ∫ θ, ‖h₀ (eChar 1 θ)‖ ^ 2 ∂circleProb = 1 := by
        let az : ℤ → ℂ := fun k => match k with | Int.ofNat ℓ => x₀ ℓ | Int.negSucc _ => 0
        have haz : Summable (fun k : ℤ => ‖az k‖) :=
          summable_int_of_nat_neg (fun _ => norm_nonneg _) hx₀_l1 (by
            have : ∀ n : ℕ, ‖az (-(n : ℤ) - 1)‖ = 0 := fun n => by
              rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]; simp [az]
            simp_rw [this]; exact summable_zero)
        have h1 := parseval_tsum haz
        rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2) hx₀_sq (by
          have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
            rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
          simp_rw [this]; exact summable_zero)] at h1
        have hneg0 : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := by
          have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
            rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
          simp_rw [this]; exact tsum_zero
        rw [hneg0, add_zero, show ∑' n : ℕ, ‖x₀ n‖ ^ 2 = 1 by rw [← norm_sq_L2N, hx₀_norm, one_pow]] at h1
        rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only; congr 2; rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
          (Summable.of_norm (by
            have hnb : ∀ n : ℕ, ‖az (n : ℤ) * eChar (n : ℤ) θ‖ = ‖x₀ n‖ := fun n => by rw [norm_mul, norm_eChar, mul_one]
            simpa only [hnb] using hx₀_l1))
          (by
            have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
              rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
            simp_rw [this]; exact summable_zero)]
        have hz_neg : ∑' n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := by
          have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
            rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
          simp_rw [this]; exact tsum_zero
        rw [hz_neg, add_zero]; dsimp only [h₀]; refine tsum_congr fun n => ?_
        change x₀ n * eChar 1 θ ^ n = x₀ n * eChar (n : ℤ) θ
        congr 1; dsimp only [eChar]; simp only [Int.cast_one, mul_one]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hint_k : ∫ θ, ‖k₀ (eChar 1 θ)‖ ^ 2 ∂circleProb = 1 := by
        let az : ℤ → ℂ := fun k => match k with | Int.ofNat _ => 0 | Int.negSucc j => y₀ j
        have haz : Summable (fun k : ℤ => ‖az k‖) :=
          summable_int_of_nat_neg (fun _ => norm_nonneg _)
            (by have : ∀ n : ℕ, ‖az (n : ℤ)‖ = 0 := fun _ => by simp [az]
                simp_rw [this]; exact summable_zero)
            (hy₀_l1.congr fun n => by rw [show -(n : ℤ) - 1 = Int.negSucc n by omega])
        have h1 := parseval_tsum haz
        rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2)
          (by have : ∀ n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := fun _ => by simp [az]
              simp_rw [this]; exact summable_zero)
          (by
            have hys := (lp.memℓp y₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
            exact (by simpa [Real.rpow_two] using hys : Summable fun n : ℕ => ‖y₀ n‖ ^ 2).congr fun n => by
              rw [show -((n : ℤ) + 1) = Int.negSucc n by omega])] at h1
        have hpos0 : ∑' n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := by
          have : ∀ n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := fun _ => by simp [az]
          simp_rw [this]; exact tsum_zero
        have hneg_eq : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = ∑' n : ℕ, ‖y₀ n‖ ^ 2 :=
          tsum_congr fun n => by rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]
        rw [hpos0, zero_add, hneg_eq] at h1
        have hy_sq : ∑' j : ℕ, ‖y₀ j‖ ^ 2 = 1 := by rw [← norm_sq_L2N, hy₀_norm, one_pow]
        have h1' : ∫ θ, ‖∑' k : ℤ, az k * eChar k θ‖ ^ 2 ∂circleProb = 1 := by simpa [hy_sq] using h1
        rw [← h1']; refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only; congr 2; rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
          (by have : ∀ n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := fun _ => by simp [az]
              simp_rw [this]; exact summable_zero)
          (Summable.of_norm (by
            have hnb : ∀ n : ℕ, ‖az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ‖ = ‖y₀ n‖ := fun n => by
              rw [show -((n : ℤ) + 1) = Int.negSucc n by omega, norm_mul, norm_eChar, mul_one]
            simpa only [hnb] using hy₀_l1))]
        have hpos_z : ∑' n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := by
          have : ∀ n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := fun _ => by simp [az]
          simp_rw [this]; exact tsum_zero
        rw [hpos_z, zero_add]; dsimp only [k₀, K₀]; refine tsum_congr fun j => ?_
        rw [show -((j : ℤ) + 1) = Int.negSucc j by omega]
        change y₀ j * (eChar 1 θ)⁻¹ ^ (j + 1) = y₀ j * eChar (-((j : ℤ) + 1)) θ
        congr 1; simp [eChar, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hc_diff : Continuous (fun θ : ℝ => ‖h₀ (eChar 1 θ)‖ ^ 2 - ‖k₀ (eChar 1 θ)‖ ^ 2) :=
        (((hh₀_d.continuousOn.comp_continuous (continuous_eChar 1) fun θ =>
            mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact (one_lt_inv₀ hrm_pos).mpr hrm2)).norm).pow 2).sub
          (((hk₀_d.continuousOn.comp_continuous (continuous_eChar 1) fun θ => by
            show rm < ‖eChar 1 θ‖; rw [norm_eChar]; exact hrm2).norm).pow 2)
      have hzero := eq_zero_of_integral_circleProb_eq_zero hc_diff
        (fun θ => by have := hle_T (eChar 1 θ) (norm_eChar 1 θ); nlinarith [norm_nonneg (h₀ (eChar 1 θ)), norm_nonneg (k₀ (eChar 1 θ))])
        (by
          have hi_h : Integrable (fun θ : ℝ => ‖h₀ (eChar 1 θ)‖ ^ 2) circleProb :=
            integrable_circleProb_of_continuous (((hh₀_d.continuousOn.comp_continuous (continuous_eChar 1) fun θ =>
              mem_ball_zero_iff.mpr (by rw [norm_eChar]; exact (one_lt_inv₀ hrm_pos).mpr hrm2)).norm).pow 2)
          have hi_k : Integrable (fun θ : ℝ => ‖k₀ (eChar 1 θ)‖ ^ 2) circleProb :=
            integrable_circleProb_of_continuous (((hk₀_d.continuousOn.comp_continuous (continuous_eChar 1) fun θ => by
              show rm < ‖eChar 1 θ‖; rw [norm_eChar]; exact hrm2).norm).pow 2)
          rw [integral_sub hi_h hi_k, hint_h, hint_k, sub_self])
      have hsq_eq : ‖h₀ ζ‖ ^ 2 = ‖k₀ ζ‖ ^ 2 := by
        let θ := ζ.arg
        have hζ_eq : eChar 1 θ = ζ := by
          dsimp only [eChar, θ]; simp only [Int.cast_one, mul_one]
          rw [show I * (ζ.arg : ℂ) = (ζ.arg : ℂ) * I by ring]
          simpa [hζ] using Complex.norm_mul_exp_arg_mul_I ζ
        have hper_0 : ∀ φ : ℝ, ‖h₀ (eChar 1 φ)‖ ^ 2 - ‖k₀ (eChar 1 φ)‖ ^ 2 = 0 := fun φ => by
          let φ' := φ - 2 * Real.pi * ⌊φ / (2 * Real.pi)⌋
          have hφ_eq : eChar 1 φ' = eChar 1 φ := by
            dsimp only [eChar, φ']; simp only [Int.cast_one, mul_one, one_mul]
            rw [show I * (((φ - 2 * Real.pi * (⌊φ / (2 * Real.pi)⌋ : ℝ)) : ℝ) : ℂ) =
                I * (φ : ℂ) + (-⌊φ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * I) by push_cast; ring,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [← hφ_eq]
          have hlo : 0 ≤ φ' := by
            have := Int.floor_le (φ / (2 * Real.pi))
            have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
            dsimp only [φ']; nlinarith [(le_div_iff₀ hpi2).mp this]
          have hhi : φ' < 2 * Real.pi := by
            have := Int.lt_floor_add_one (φ / (2 * Real.pi))
            have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
            dsimp only [φ']; nlinarith [(div_lt_iff₀ hpi2).mp this]
          by_cases hφ0 : φ' = 0
          · rw [hφ0]
            have ht : Tendsto (fun t : ℝ => ‖h₀ (eChar 1 t)‖ ^ 2 - ‖k₀ (eChar 1 t)‖ ^ 2) (𝓝[>] 0) (𝓝 (‖h₀ (eChar 1 0)‖ ^ 2 - ‖k₀ (eChar 1 0)‖ ^ 2)) :=
              hc_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have h0_lim : Tendsto (fun t : ℝ => ‖h₀ (eChar 1 t)‖ ^ 2 - ‖k₀ (eChar 1 t)‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
              tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with t ht; exact (hzero t ht).symm)
            exact tendsto_nhds_unique ht h0_lim
          · exact hzero φ' ⟨lt_of_le_of_ne hlo (Ne.symm hφ0), hhi⟩
        have := hper_0 θ; rw [hζ_eq] at this; linarith
      nlinarith [norm_nonneg (h₀ ζ), norm_nonneg (k₀ ζ)]
    -- Non-vanishing of `h₀` and `K₀` (hence `k₀`).
    have hh₀_ne : ∃ z ∈ ball (0 : ℂ) rm⁻¹, h₀ z ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ ℓ : ℕ, x₀ ℓ = 0 := fun ℓ => by
        have hx0 : ‖x₀‖ = 0 := by
          have h1 : ∀ z : ℂ, ‖z‖ = 1 → h₀ z = 0 := fun z hz =>
            hall z (mem_ball_zero_iff.mpr (by rw [hz]; exact (one_lt_inv₀ hrm_pos).mpr hrm2))
          have hsq : ∑' k : ℕ, ‖x₀ k‖ ^ 2 = 0 := by
            let az : ℤ → ℂ := fun k => match k with | Int.ofNat ℓ => x₀ ℓ | Int.negSucc _ => 0
            have haz : Summable (fun k : ℤ => ‖az k‖) :=
              summable_int_of_nat_neg (fun _ => norm_nonneg _) hx₀_l1 (by
                have : ∀ n : ℕ, ‖az (-(n : ℤ) - 1)‖ = 0 := fun n => by
                  rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]; simp [az]
                simp_rw [this]; exact summable_zero)
            have hp := parseval_tsum haz
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2) hx₀_sq (by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact summable_zero)] at hp
            have hneg0 : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := by
              have : ∀ n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
                rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
              simp_rw [this]; exact tsum_zero
            rw [hneg0, add_zero] at hp
            have h0int : ∫ θ, ‖∑' k : ℤ, az k * eChar k θ‖ ^ 2 ∂circleProb = 0 := by
              have hpt0 : ∀ θ : ℝ, ‖∑' k : ℤ, az k * eChar k θ‖ ^ 2 = 0 := fun θ => by
                rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
                  (Summable.of_norm (by
                    have hnb : ∀ n : ℕ, ‖az (n : ℤ) * eChar (n : ℤ) θ‖ = ‖x₀ n‖ := fun n => by
                      rw [norm_mul, norm_eChar, mul_one]
                    simpa only [hnb] using hx₀_l1))
                  (by
                    have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                      rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                    simp_rw [this]; exact summable_zero)]
                have hz_neg : ∑' n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := by
                  have : ∀ n : ℕ, az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ = 0 := fun n => by
                    rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]; simp [az]
                  simp_rw [this]; exact tsum_zero
                rw [hz_neg, add_zero]
                have heq_h : (∑' n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ) = h₀ (eChar 1 θ) :=
                  tsum_congr fun n => by
                    change x₀ n * eChar (n : ℤ) θ = x₀ n * eChar 1 θ ^ n
                    congr 1; dsimp only [eChar]; simp only [Int.cast_one, mul_one]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
                rw [heq_h, h1 (eChar 1 θ) (norm_eChar 1 θ)]; simp
              simp_rw [hpt0]; exact integral_zero ℝ ℝ
            exact hp.symm.trans h0int
          have := norm_sq_L2N x₀; nlinarith [hsq, norm_nonneg x₀]
        simp [norm_eq_zero.mp hx0]
      have : ‖x₀‖ = 0 := by rw [← sq_eq_zero_iff, norm_sq_L2N]; simp [h0]
      linarith
    have hK₀_ne : ∃ w ∈ ball (0 : ℂ) rm⁻¹, K₀ w ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ j : ℕ, y₀ j = 0 := fun j => by
        have hy0 : ‖y₀‖ = 0 := by
          have h1 : ∀ z : ℂ, ‖z‖ = 1 → k₀ z = 0 := fun z hz =>
            hall z⁻¹ (mem_ball_zero_iff.mpr (by rw [norm_inv, hz, inv_one]; exact (one_lt_inv₀ hrm_pos).mpr hrm2))
          have hsq : ∑' k : ℕ, ‖y₀ k‖ ^ 2 = 0 := by
            let az : ℤ → ℂ := fun k => match k with | Int.ofNat _ => 0 | Int.negSucc j => y₀ j
            have haz : Summable (fun k : ℤ => ‖az k‖) :=
              summable_int_of_nat_neg (fun _ => norm_nonneg _)
                (by have : ∀ n : ℕ, ‖az (n : ℤ)‖ = 0 := fun _ => by simp [az]
                    simp_rw [this]; exact summable_zero)
                (hy₀_l1.congr fun n => by rw [show -(n : ℤ) - 1 = Int.negSucc n by omega])
            have hp := parseval_tsum haz
            rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖az k‖ ^ 2)
              (by have : ∀ n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := fun _ => by simp [az]
                  simp_rw [this]; exact summable_zero)
              (by
                have hys := (lp.memℓp y₀).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
                exact (by simpa [Real.rpow_two] using hys : Summable fun n : ℕ => ‖y₀ n‖ ^ 2).congr fun n => by
                  rw [show -((n : ℤ) + 1) = Int.negSucc n by omega])] at hp
            have hpos0 : ∑' n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := by
              have : ∀ n : ℕ, ‖az (n : ℤ)‖ ^ 2 = 0 := fun _ => by simp [az]
              simp_rw [this]; exact tsum_zero
            have hneg_eq : ∑' n : ℕ, ‖az (-((n : ℤ) + 1))‖ ^ 2 = ∑' n : ℕ, ‖y₀ n‖ ^ 2 :=
              tsum_congr fun n => by rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]
            rw [hpos0, zero_add, hneg_eq] at hp
            have h0int : ∫ θ, ‖∑' k : ℤ, az k * eChar k θ‖ ^ 2 ∂circleProb = 0 := by
              have hpt0 : ∀ θ : ℝ, ‖∑' k : ℤ, az k * eChar k θ‖ ^ 2 = 0 := fun θ => by
                rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => az k * eChar k θ)
                  (by have : ∀ n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := fun _ => by simp [az]
                      simp_rw [this]; exact summable_zero)
                  (Summable.of_norm (by
                    have hnb : ∀ n : ℕ, ‖az (-((n : ℤ) + 1)) * eChar (-((n : ℤ) + 1)) θ‖ = ‖y₀ n‖ := fun n => by
                      rw [show -((n : ℤ) + 1) = Int.negSucc n by omega, norm_mul, norm_eChar, mul_one]
                    simpa only [hnb] using hy₀_l1))]
                have hpos_z : ∑' n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := by
                  have : ∀ n : ℕ, az (n : ℤ) * eChar (n : ℤ) θ = 0 := fun _ => by simp [az]
                  simp_rw [this]; exact tsum_zero
                rw [hpos_z, zero_add]
                have heq_k : (∑' j : ℕ, az (-((j : ℤ) + 1)) * eChar (-((j : ℤ) + 1)) θ) = k₀ (eChar 1 θ) :=
                  tsum_congr fun j => by
                    rw [show -((j : ℤ) + 1) = Int.negSucc j by omega]
                    change y₀ j * eChar (-((j : ℤ) + 1)) θ = y₀ j * (eChar 1 θ)⁻¹ ^ (j + 1)
                    congr 1; simp [eChar, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
                rw [heq_k, h1 (eChar 1 θ) (norm_eChar 1 θ)]; simp
              simp_rw [hpt0]; exact integral_zero ℝ ℝ
            exact hp.symm.trans h0int
          have := norm_sq_L2N y₀; nlinarith [hsq, norm_nonneg y₀]
        simp [norm_eq_zero.mp hy0]
      have : ‖y₀‖ = 0 := by rw [← sq_eq_zero_iff, norm_sq_L2N]; simp [h0]
      linarith
    -- Zero-order cancellation on `T`: for every `ζ₀ ∈ T`, `k₀ / h₀` extends holomorphically and nonvanishingly!
    have hlocal_ext : ∀ ζ₀ : ℂ, ‖ζ₀‖ = 1 →
        ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧
          ball ζ₀ δ ⊆ {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} ∧
          DifferentiableOn ℂ F (ball ζ₀ δ) ∧
          (∀ z ∈ ball ζ₀ δ, F z ≠ 0) ∧
          (∀ z ∈ ball ζ₀ δ, h₀ z ≠ 0 → F z = k₀ z / h₀ z) ∧
          ‖F ζ₀‖ = 1 := by
      intro ζ₀ hζ₀
      have hA_open : IsOpen {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hζ₀_A : ζ₀ ∈ {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} :=
        ⟨by rw [hζ₀]; exact hrm2, by rw [hζ₀]; exact (one_lt_inv₀ hrm_pos).mpr hrm2⟩
      have hconn_A : IsPreconnected {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} := by
        have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioo rm rm⁻¹ ×ˢ univ) =
            {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} := by
          ext w; constructor
          · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
            have hn : ‖(ρ : ℂ) * exp ((θ : ℂ) * I)‖ = ρ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrm_pos.trans hρ.1).le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨by linarith [hn, hρ.1], by linarith [hn, hρ.2]⟩
          · intro hw; exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        rw [← himg]
        exact ((convex_Ioo rm rm⁻¹).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
      have hana_h : AnalyticAt ℂ h₀ ζ₀ :=
        (hh₀_d.analyticOnNhd isOpen_ball) ζ₀ (mem_ball_zero_iff.mpr hζ₀_A.2)
      have hana_k : AnalyticAt ℂ k₀ ζ₀ :=
        (hk₀_d.analyticOnNhd (isOpen_lt continuous_const continuous_norm)) ζ₀ hζ₀_A.1
      have hnot_h0 : ¬(∀ᶠ z in 𝓝 ζ₀, h₀ z = 0) := fun hev => by
        obtain ⟨z₁, hz₁, hne1⟩ := hh₀_ne
        have hzero := ((hh₀_d.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 rm⁻¹).isPreconnected (mem_ball_zero_iff.mpr hζ₀_A.2) hev)
        exact hne1 (hzero hz₁)
      have hnot_k0 : ¬(∀ᶠ z in 𝓝 ζ₀, k₀ z = 0) := fun hev => by
        obtain ⟨w₁, hw₁, hne1⟩ := hK₀_ne
        have hana_K : AnalyticOnNhd ℂ K₀ (ball 0 rm⁻¹) := hK₀_d.analyticOnNhd isOpen_ball
        have hev_K : ∀ᶠ w in 𝓝 ζ₀⁻¹, K₀ w = 0 := by
          have hinv_c : ContinuousAt (fun w : ℂ => w⁻¹) ζ₀⁻¹ :=
            continuousAt_inv₀ (inv_ne_zero (norm_ne_zero_iff.mp (by rw [hζ₀]; norm_num)))
          have h := hinv_c.tendsto.eventually (by simpa [inv_inv] using hev)
          exact h.mono fun w hw => by simpa [k₀] using hw
        have hζ₀_inv : ζ₀⁻¹ ∈ ball (0 : ℂ) rm⁻¹ := by
          rw [mem_ball_zero_iff, norm_inv, hζ₀, inv_one]; exact (one_lt_inv₀ hrm_pos).mpr hrm2
        have hzero := hana_K.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 rm⁻¹).isPreconnected hζ₀_inv hev_K
        exact hne1 (hzero hw₁)
      obtain ⟨n₁, H₁, hH₁_an, hH₁_ne, hH₁_eq⟩ := (hana_h.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_h0
      obtain ⟨n₂, K₁, hK₁_an, hK₁_ne, hK₁_eq⟩ := (hana_k.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_k0
      -- Compare `‖k₀ (ζ₀ * e^{it})‖ = ‖h₀ (ζ₀ * e^{it})‖` as `t → 0` (`t ≠ 0`).
      have hratio_lim : Tendsto (fun t : ℝ =>
          ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ ((n₂ : ℤ) - (n₁ : ℤ)) *
            ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖ / ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖) (𝓝[≠] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        have hcurve : Tendsto (fun t : ℝ => ζ₀ * exp (I * (t : ℂ))) (𝓝[≠] 0) (𝓝 ζ₀) := by
          have hc : ContinuousAt (fun t : ℝ => ζ₀ * exp (I * (t : ℂ))) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [hcurve.eventually hH₁_eq, hcurve.eventually hK₁_eq,
          hcurve.eventually (hH₁_an.continuousAt.eventually_ne hH₁_ne),
          hcurve.eventually (hK₁_an.continuousAt.eventually_ne hK₁_ne),
          nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos),
          self_mem_nhdsWithin] with t htH htK hHne hKne ⟨ht_lo, ht_hi⟩ ht0
        have hpt_n : ‖ζ₀ * exp (I * (t : ℂ))‖ = 1 := by
          rw [norm_mul, hζ₀, one_mul, show I * (t : ℂ) = (t : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
        have hdiff_ne : ζ₀ * exp (I * (t : ℂ)) - ζ₀ ≠ 0 := by
          intro h0
          have he1 : exp (I * (t : ℂ)) = 1 := mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hζ₀]; norm_num)) (by linear_combination h0)
          obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he1
          have him := congrArg Complex.im hm
          simp [Real.pi_ne_zero] at him
          have : t = m * (2 * Real.pi) := by linarith
          rcases Int.lt_or_gt_of_ne (show m ≠ 0 by intro hm0; subst hm0; simp at this; exact ht0 this) with hm' | hm'
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
            nlinarith [Real.pi_pos]
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            nlinarith [Real.pi_pos]
        have hdn : 0 < ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ := norm_pos_iff.mpr hdiff_ne
        have heq := hnorm_eq_T _ hpt_n
        rw [htH, htK, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow] at heq
        have hHpos : 0 < ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖ := norm_pos_iff.mpr hHne
        rw [zpow_sub₀ hdn.ne', zpow_natCast, zpow_natCast]
        have hdn1 : ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ n₁ ≠ 0 := (pow_pos hdn n₁).ne'
        rw [show ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ n₂ / ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ n₁ *
            ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖ / ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖ =
          (‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ n₂ * ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖) /
            (‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ n₁ * ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖) by ring,
          eq_div_iff (mul_ne_zero hdn1 hHpos.ne'), one_mul]
        exact heq.symm
      have hconst_lim : Tendsto (fun t : ℝ => ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖ / ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖)
          (𝓝[≠] 0) (𝓝 (‖K₁ ζ₀‖ / ‖H₁ ζ₀‖)) := by
        have hH0 : ContinuousAt H₁ (ζ₀ * exp (I * ((0 : ℝ) : ℂ))) := by simpa using hH₁_an.continuousAt
        have hK0 : ContinuousAt K₁ (ζ₀ * exp (I * ((0 : ℝ) : ℂ))) := by simpa using hK₁_an.continuousAt
        have hcurve0 : ContinuousAt (fun t : ℝ => ζ₀ * exp (I * (t : ℂ))) 0 := by fun_prop
        have hc : ContinuousAt (fun t : ℝ => ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖ / ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖) 0 :=
          (hK0.comp_of_eq hcurve0 rfl).norm.div (hH0.comp_of_eq hcurve0 rfl).norm
            (norm_ne_zero_iff.mpr (by simpa using hH₁_ne))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hK_pos : 0 < ‖K₁ ζ₀‖ / ‖H₁ ζ₀‖ := div_pos (norm_pos_iff.mpr hK₁_ne) (norm_pos_iff.mpr hH₁_ne)
      have hpow_lim : Tendsto (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ ((n₂ : ℤ) - (n₁ : ℤ)))
          (𝓝[≠] 0) (𝓝 (‖H₁ ζ₀‖ / ‖K₁ ζ₀‖)) := by
        have := hratio_lim.div hconst_lim hK_pos.ne'
        rw [one_div, inv_div] at this
        have hcurve : Tendsto (fun t : ℝ => ζ₀ * exp (I * (t : ℂ))) (𝓝[≠] 0) (𝓝 ζ₀) := by
          have hc : ContinuousAt (fun t : ℝ => ζ₀ * exp (I * (t : ℂ))) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        refine this.congr' ?_
        filter_upwards [hcurve.eventually (hH₁_an.continuousAt.eventually_ne hH₁_ne),
          hcurve.eventually (hK₁_an.continuousAt.eventually_ne hK₁_ne)] with t hHne hKne
        have hpos : 0 < ‖K₁ (ζ₀ * exp (I * (t : ℂ)))‖ / ‖H₁ (ζ₀ * exp (I * (t : ℂ)))‖ :=
          div_pos (norm_pos_iff.mpr hKne) (norm_pos_iff.mpr hHne)
        dsimp only [Pi.div_apply]
        field_simp [hpos.ne', norm_ne_zero_iff.mpr hHne, norm_ne_zero_iff.mpr hKne]
      have hdn_lim : Tendsto (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hord_eq : n₁ = n₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let d : ℕ := n₂ - n₁
          have hd_pos : 0 < d := by omega
          have hlim0 : Tendsto (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ ((n₂ : ℤ) - (n₁ : ℤ))) (𝓝[≠] 0) (𝓝 0) := by
            have heq : (n₂ : ℤ) - (n₁ : ℤ) = (d : ℤ) := by omega
            simp_rw [heq, zpow_natCast]
            simpa [zero_pow hd_pos.ne'] using hdn_lim.pow d
          have : ‖H₁ ζ₀‖ / ‖K₁ ζ₀‖ = 0 := tendsto_nhds_unique hpow_lim hlim0
          have : 0 < ‖H₁ ζ₀‖ / ‖K₁ ζ₀‖ := div_pos (norm_pos_iff.mpr hH₁_ne) (norm_pos_iff.mpr hK₁_ne)
          linarith
        · let d : ℕ := n₁ - n₂
          have hd_pos : 0 < d := by omega
          have hlim_top : Tendsto (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ d *
              ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ ((n₂ : ℤ) - (n₁ : ℤ))) (𝓝[≠] 0) (𝓝 0) := by
            have := (hdn_lim.pow d).mul hpow_lim
            simpa [zero_pow hd_pos.ne'] using this
          have hlim_one : Tendsto (fun t : ℝ => ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ d *
              ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ^ ((n₂ : ℤ) - (n₁ : ℤ))) (𝓝[≠] 0) (𝓝 1) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos),
              self_mem_nhdsWithin] with t ⟨ht_lo, ht_hi⟩ ht0
            have hdiff_ne : ζ₀ * exp (I * (t : ℂ)) - ζ₀ ≠ 0 := by
              intro h0
              have he1 : exp (I * (t : ℂ)) = 1 := mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hζ₀]; norm_num)) (by linear_combination h0)
              obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he1
              have him := congrArg Complex.im hm; simp [Real.pi_ne_zero] at him
              have : t = m * (2 * Real.pi) := by linarith
              rcases Int.lt_or_gt_of_ne (show m ≠ 0 by intro hm0; subst hm0; simp at this; exact ht0 this) with hm' | hm'
              · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
                nlinarith [Real.pi_pos]
              · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
                nlinarith [Real.pi_pos]
            have hdn : ‖ζ₀ * exp (I * (t : ℂ)) - ζ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hdiff_ne
            rw [← zpow_natCast _ d, ← zpow_add₀ hdn, show (d : ℤ) + ((n₂ : ℤ) - (n₁ : ℤ)) = 0 by omega, zpow_zero]
          have : (0 : ℝ) = 1 := tendsto_nhds_unique hlim_top hlim_one
          norm_num at this
      have hFζ₀_norm : ‖K₁ ζ₀ / H₁ ζ₀‖ = 1 := by
        subst hord_eq
        simp only [sub_self, zpow_zero] at hpow_lim
        have h1 : (1 : ℝ) = ‖H₁ ζ₀‖ / ‖K₁ ζ₀‖ := tendsto_nhds_unique tendsto_const_nhds hpow_lim
        have h2 : 1 * ‖K₁ ζ₀‖ = ‖H₁ ζ₀‖ := (eq_div_iff (norm_ne_zero_iff.mpr hK₁_ne)).mp h1
        have heq_norm : ‖K₁ ζ₀‖ = ‖H₁ ζ₀‖ := by simpa [one_mul] using h2
        rw [norm_div, heq_norm, div_self (norm_ne_zero_iff.mpr hH₁_ne)]
      -- Choose a small ball around `ζ₀` where `K₁ / H₁` is holomorphic, nonzero, and agrees with `k₀ / h₀`.
      have hH₁_d : ∀ᶠ z in 𝓝 ζ₀, DifferentiableAt ℂ H₁ z :=
        (hH₁_an.eventually_analyticAt).mono fun _ hz => hz.differentiableAt
      have hK₁_d : ∀ᶠ z in 𝓝 ζ₀, DifferentiableAt ℂ K₁ z :=
        (hK₁_an.eventually_analyticAt).mono fun _ hz => hz.differentiableAt
      have hball_mem : ∀ᶠ z in 𝓝 ζ₀,
          z ∈ {z : ℂ | rm < ‖z‖ ∧ ‖z‖ < rm⁻¹} ∧
          DifferentiableAt ℂ H₁ z ∧ DifferentiableAt ℂ K₁ z ∧
          H₁ z ≠ 0 ∧ K₁ z ≠ 0 ∧
          h₀ z = (z - ζ₀) ^ n₁ * H₁ z ∧ k₀ z = (z - ζ₀) ^ n₂ * K₁ z := by
        filter_upwards [hA_open.mem_nhds hζ₀_A, hH₁_d, hK₁_d,
          hH₁_an.continuousAt.eventually_ne hH₁_ne, hK₁_an.continuousAt.eventually_ne hK₁_ne,
          hH₁_eq, hK₁_eq] with z hz1 hz2 hz3 hz4 hz5 hz6 hz7
        exact ⟨hz1, hz2, hz3, hz4, hz5, by simpa [smul_eq_mul] using hz6, by simpa [smul_eq_mul] using hz7⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hball_mem
      refine ⟨δ, fun z => K₁ z / H₁ z, hδ,
        fun z hz => (hδ_sub hz).1,
        fun z hz => ((hδ_sub hz).2.2.1.div (hδ_sub hz).2.1 (hδ_sub hz).2.2.2.1).differentiableWithinAt,
        fun z hz => div_ne_zero (hδ_sub hz).2.2.2.2.1 (hδ_sub hz).2.2.2.1,
        fun z hz hhne => by
          have ⟨_, _, _, hHz, _, hhz, hkz⟩ := hδ_sub hz
          have hpow_ne : (z - ζ₀) ^ n₁ ≠ 0 := fun h0 => hhne (by rw [hhz, h0, zero_mul])
          subst hord_eq; rw [hhz, hkz]; field_simp [hpow_ne, hHz],
        hFζ₀_norm⟩
    -- Glue the local extensions into `G` on a thin annulus `r₁ < ‖z‖ < R` around `T` by compactness.
    choose δ_of F_of hδ_pos hδ_sub hF_d hF_ne hF_eq hF_norm using
      fun (ζ : sphere (0 : ℂ) 1) => hlocal_ext ζ.1 (mem_sphere_zero_iff_norm.mp ζ.2)
    have hcov : sphere (0 : ℂ) 1 ⊆ ⋃ ζ : sphere (0 : ℂ) 1, ball ζ.1 (δ_of ζ) := fun z hz =>
      mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos ⟨z, hz⟩)⟩
    have hopen_U : IsOpen (⋃ ζ : sphere (0 : ℂ) 1, ball ζ.1 (δ_of ζ)) :=
      isOpen_iUnion fun _ => isOpen_ball
    obtain ⟨ε_T, hε_T_pos, hthick⟩ :=
      (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen_U hcov
    let δ_T := min (ε_T / 2) (min ((1 - rm) / 2) ((rm⁻¹ - 1) / 2))
    have hδ_T_pos : 0 < δ_T :=
      lt_min (half_pos hε_T_pos) (lt_min (by linarith) (by have := (one_lt_inv₀ hrm_pos).mpr hrm2; linarith))
    let r₁ := 1 - δ_T
    let R := 1 + δ_T
    have hr₁_gt_rm : rm < r₁ := by
      dsimp only [r₁, δ_T]; linarith [min_le_right (ε_T / 2) (min ((1 - rm) / 2) ((rm⁻¹ - 1) / 2)),
        min_le_left ((1 - rm) / 2) ((rm⁻¹ - 1) / 2)]
    have hr₁_gt : r₀ < r₁ := hrm1.trans hr₁_gt_rm
    have hr₁_lt : r₁ < 1 := by dsimp only [r₁]; linarith
    have hR_gt : 1 < R := by dsimp only [R]; linarith
    have hR_lt : R < rm⁻¹ := by
      dsimp only [R, δ_T]; linarith [min_le_right (ε_T / 2) (min ((1 - rm) / 2) ((rm⁻¹ - 1) / 2)),
        min_le_right ((1 - rm) / 2) ((rm⁻¹ - 1) / 2)]
    let G : ℂ → ℂ := fun z =>
      if h : h₀ z ≠ 0 then k₀ z / h₀ z else limUnder (𝓝[≠] z) (fun w => k₀ w / h₀ w)
    have hG_eq_F : ∀ (ζ : sphere (0 : ℂ) 1) (z : ℂ), z ∈ ball ζ.1 (δ_of ζ) → G z = F_of ζ z := fun ζ z hz => by
      have hne_ev : ∀ᶠ w in 𝓝[≠] z, h₀ w ≠ 0 := by
        have hana_h := (hh₀_d.analyticOnNhd isOpen_ball) z (mem_ball_zero_iff.mpr (hδ_sub ζ hz).2)
        rcases hana_h.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
        · obtain ⟨z₁, hz₁, hne1⟩ := hh₀_ne
          exact (((hh₀_d.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball 0 rm⁻¹).isPreconnected (mem_ball_zero_iff.mpr (hδ_sub ζ hz).2) heq0) hz₁ |> fun h => (hne1 h).elim)
        · exact hne0
      dsimp only [G]
      split_ifs with hh
      · exact (hF_eq ζ z hz hh).symm
      · have hlim : Tendsto (fun w => k₀ w / h₀ w) (𝓝[≠] z) (𝓝 (F_of ζ z)) := by
          have hc : Tendsto (F_of ζ) (𝓝[≠] z) (𝓝 (F_of ζ z)) :=
            ((hF_d ζ).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
          exact hc.congr' (by filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz), hne_ev] with w hw1 hw2
                              exact hF_eq ζ w hw1 hw2)
        exact hlim.limUnder_eq
    have hmem_U : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < R → ∃ ζ : sphere (0 : ℂ) 1, z ∈ ball ζ.1 (δ_of ζ) := fun z hlo hhi => by
      have hzn_pos : 0 < ‖z‖ := (hrm_pos.trans hr₁_gt_rm).trans hlo
      let ξ : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hξn : ‖ξ‖ = 1 := by
        dsimp only [ξ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hzn_pos.le),
          inv_mul_cancel₀ hzn_pos.ne']
      have hdist : dist z ξ < ε_T := by
        rw [dist_eq_norm, show z - ξ = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z by dsimp only [ξ]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show 1 - ‖z‖⁻¹ = (‖z‖ - 1) / ‖z‖ by field_simp [hzn_pos.ne'],
          abs_div, abs_of_pos hzn_pos, div_mul_cancel₀ _ hzn_pos.ne']
        have h1 : |‖z‖ - 1| < δ_T := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith [min_le_left (ε_T / 2) (min ((1 - rm) / 2) ((rm⁻¹ - 1) / 2))]
      have hmem := hthick (mem_thickening_iff.mpr ⟨ξ, mem_sphere_zero_iff_norm.mpr hξn, hdist⟩)
      exact mem_iUnion.mp hmem
    have hG_d : DifferentiableOn ℂ G {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
      obtain ⟨ζ, hζ⟩ := hmem_U z hz.1 hz.2
      exact (((hF_d ζ).congr fun w hw => hG_eq_F ζ w hw).differentiableAt
        (isOpen_ball.mem_nhds hζ)).differentiableWithinAt
    have hG_ne : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < R → G z ≠ 0 := fun z hlo hhi => by
      obtain ⟨ζ, hζ⟩ := hmem_U z hlo hhi
      rw [hG_eq_F ζ z hζ]; exact hF_ne ζ z hζ
    have hG_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖G ζ‖ = 1 := fun ζ hζ => by
      rw [hG_eq_F ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩ ζ (mem_ball_self (hδ_pos _))]
      exact hF_norm ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩
    have hG_eq_g : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → G z = g z := fun z hlo hhi => by
      have hne_ev : ∀ᶠ w in 𝓝[≠] z, h₀ w ≠ 0 := by
        have hana_h := (hh₀_d.analyticOnNhd isOpen_ball) z
          (mem_ball_zero_iff.mpr (hhi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2)))
        rcases hana_h.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
        · obtain ⟨z₁, hz₁, hne1⟩ := hh₀_ne
          exact (((hh₀_d.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball 0 rm⁻¹).isPreconnected
            (mem_ball_zero_iff.mpr (hhi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2))) heq0) hz₁ |> fun h => (hne1 h).elim)
        · exact hne0
      have hlim_g : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
        (hg.continuousOn.continuousAt
          (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨hr₁_gt.trans hlo, hhi⟩)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim_G : Tendsto G (𝓝[≠] z) (𝓝 (G z)) :=
        (hG_d.continuousOn.continuousAt
          (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨hlo, hhi.trans hR_gt⟩)).tendsto.mono_left nhdsWithin_le_nhds
      have hev_eq : G =ᶠ[𝓝[≠] z] g := by
        have hopen_in : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < 1} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [nhdsWithin_le_nhds (hopen_in.mem_nhds ⟨hlo, hhi⟩), hne_ev] with w ⟨hw1, hw2⟩ hhw
        dsimp only [G]; rw [dif_pos hhw, ← hg_h_eq_k_inner w (hr₁_gt_rm.trans hw1) hw2, mul_div_cancel_right₀ _ hhw]
      exact tendsto_nhds_unique hlim_G (hlim_g.congr' hev_eq.symm)
    -- Reality of `G` on `r₁ < ‖z‖ < R` by analytic continuation from `r₁ < ‖z‖ < 1`.
    have hG_real : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < R → G (conj z) = conj (G z) := by
      let A' := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R}
      have hA'_open : IsOpen A' :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hA'_conn : IsPreconnected A' := by
        have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioo r₁ R ×ˢ univ) = A' := by
          ext w; constructor
          · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
            have hn : ‖(ρ : ℂ) * exp ((θ : ℂ) * I)‖ = ρ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hrm_pos.trans hr₁_gt_rm).trans hρ.1).le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨by linarith [hn, hρ.1], by linarith [hn, hρ.2]⟩
          · intro hw; exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        rw [← himg]
        exact ((convex_Ioo r₁ R).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
      have hGc_d : DifferentiableOn ℂ (fun z => conj (G (conj z))) A' := fun z hz =>
        (differentiableAt_conj_comp hA'_open hG_d
          (by simpa [A', Complex.norm_conj] using hz)).differentiableWithinAt
      let z₀ : ℂ := (((r₁ + 1) / 2 : ℝ) : ℂ)
      have hz₀_lo : r₁ < ‖z₀‖ := by
        dsimp only [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hrm_pos.trans hr₁_gt_rm])]; linarith
      have hz₀_hi : ‖z₀‖ < 1 := by
        dsimp only [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hrm_pos.trans hr₁_gt_rm])]; linarith
      have hev : (fun z => conj (G (conj z))) =ᶠ[𝓝 z₀] G := by
        have hopen_in : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hopen_in.mem_nhds ⟨hz₀_lo, hz₀_hi⟩] with z ⟨hlo, hhi⟩
        rw [hG_eq_g (conj z) (by simpa [Complex.norm_conj] using hlo) (by simpa [Complex.norm_conj] using hhi),
          hG_eq_g z hlo hhi, hgr z (hr₁_gt.trans hlo) hhi, Complex.conj_conj]
      have heq := (hGc_d.analyticOnNhd hA'_open).eqOn_of_preconnected_of_eventuallyEq
        (hG_d.analyticOnNhd hA'_open) hA'_conn ⟨hz₀_lo, hz₀_hi.trans hR_gt⟩ hev
      intro z hlo hhi
      have := congrArg conj (heq ⟨hlo, hhi⟩)
      simpa [Complex.conj_conj] using this
    -- Winding number `m < 0`: pick `ρ ∈ (r₁, 1)` avoiding the finitely many zeros of `h₀` in `closedBall 0 1`.
    have hZ_h : {z ∈ closedBall (0 : ℂ) 1 | h₀ z = 0}.Finite :=
      finite_zeros_on_closedBall ((one_lt_inv₀ hrm_pos).mpr hrm2) hh₀_d hh₀_ne
    obtain ⟨ρ, hρ_lo, hρ_hi, hρ_avoid⟩ : ∃ ρ : ℝ, r₁ < ρ ∧ ρ < 1 ∧
        ∀ z ∈ sphere (0 : ℂ) ρ, h₀ z ≠ 0 := by
      let bad : Finset ℝ := (hZ_h.toFinset.image norm).filter (· < 1)
      let ρ₀ := if h : bad.Nonempty then max r₁ (bad.max' h) else r₁
      have hρ₀_lt : ρ₀ < 1 := by
        dsimp only [ρ₀]; split_ifs with h
        · exact max_lt hr₁_lt (Finset.mem_filter.mp (Finset.max'_mem bad h)).2
        · exact hr₁_lt
      have hρ₀_ge : r₁ ≤ ρ₀ := by
        dsimp only [ρ₀]; split_ifs with h
        · exact le_max_left _ _
        · exact le_rfl
      refine ⟨(ρ₀ + 1) / 2, by linarith, by linarith,
        fun z hz hh0 => ?_⟩
      have hzn : ‖z‖ = (ρ₀ + 1) / 2 := mem_sphere_zero_iff_norm.mp hz
      have hmem : ‖z‖ ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨z, hZ_h.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith), hh0⟩, rfl⟩,
          by linarith⟩
      have hle : ‖z‖ ≤ ρ₀ := by
        have hne : bad.Nonempty := ⟨‖z‖, hmem⟩
        dsimp only [ρ₀]; rw [dif_pos hne]
        exact (Finset.le_max' bad ‖z‖ hmem).trans (le_max_right _ _)
      linarith
    have hρ_pos : 0 < ρ := (hrm_pos.trans hr₁_gt_rm).trans hρ_lo
    have hρ_gt_rm : rm < ρ := hr₁_gt_rm.trans hρ_lo
    have hρ_inv_lt : ρ⁻¹ < rm⁻¹ := inv_strictAnti₀ hrm_pos hρ_gt_rm
    have hk₀_sph : ∀ z ∈ sphere (0 : ℂ) ρ, k₀ z ≠ 0 := fun z hz hk0 => by
      have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
      have hG0 : G z = 0 := by
        dsimp only [G]; rw [dif_pos (hρ_avoid z hz), hk0, zero_div]
      exact hG_ne z (hzn.symm ▸ hρ_lo) (hzn.symm ▸ (hρ_hi.trans hR_gt)) hG0
    have hK₀_sph : ∀ w ∈ sphere (0 : ℂ) ρ⁻¹, K₀ w ≠ 0 := fun w hw => by
      have hwn : ‖w‖ = ρ⁻¹ := mem_sphere_zero_iff_norm.mp hw
      have := hk₀_sph w⁻¹ (by rw [mem_sphere_zero_iff_norm, norm_inv, hwn, inv_inv])
      simpa [k₀] using this
    obtain ⟨n_h, hn_h, _⟩ := arg_principle_disk hρ_pos
      (hρ_hi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2)) hh₀_d hh₀_ne hρ_avoid
    obtain ⟨n_K, hn_K, hn_K_ge⟩ := arg_principle_disk (inv_pos.mpr hρ_pos) hρ_inv_lt hK₀_d hK₀_ne hK₀_sph
    have hn_K_pos : 1 ≤ n_K := hn_K_ge (by dsimp only [K₀]; simp)
    -- Relate `wind_{C(0,ρ)}(k₀) = -wind_{C(0,ρ⁻¹)}(K₀)`.
    have hwind_k : (2 * Real.pi * I)⁻¹ * (∮ z in C(0, ρ), deriv k₀ z / k₀ z) = -(n_K : ℂ) := by
      have hsub : (∮ z in C(0, ρ), deriv k₀ z / k₀ z) = -(∮ w in C(0, ρ⁻¹), deriv K₀ w / K₀ w) := by
        unfold circleIntegral
        have hpt : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • (deriv k₀ (circleMap 0 ρ θ) / k₀ (circleMap 0 ρ θ)) =
            -(deriv (circleMap 0 ρ⁻¹) (-θ) • (deriv K₀ (circleMap 0 ρ⁻¹ (-θ)) / K₀ (circleMap 0 ρ⁻¹ (-θ)))) := fun θ => by
          have hcm_inv : (circleMap 0 ρ θ)⁻¹ = circleMap 0 ρ⁻¹ (-θ) := by
            simp [circleMap, Complex.ofReal_inv, mul_inv, ← Complex.exp_neg, mul_comm]
          have hne_z : circleMap 0 ρ θ ≠ 0 := norm_ne_zero_iff.mp (by
            rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ_pos.ne')
          have hdK : HasDerivAt K₀ (deriv K₀ (circleMap 0 ρ θ)⁻¹) (circleMap 0 ρ θ)⁻¹ :=
            (hK₀_d.differentiableAt (isOpen_ball.mem_nhds (by
              rw [mem_ball_zero_iff, norm_inv,
                show circleMap 0 ρ θ = (ρ : ℂ) * exp (I * (θ : ℂ)) by simp [circleMap, mul_comm],
                norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
                show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hρ_inv_lt))).hasDerivAt
          have hdk : deriv k₀ (circleMap 0 ρ θ) = deriv K₀ (circleMap 0 ρ θ)⁻¹ * -((circleMap 0 ρ θ ^ 2)⁻¹) := by
            have hd' := hdK.comp (circleMap 0 ρ θ) (hasDerivAt_inv hne_z)
            exact hd'.deriv
          rw [hdk, deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul, ← hcm_inv]
          dsimp only [k₀]; field_simp [hne_z]
        simp_rw [hpt, intervalIntegral.integral_neg]; congr 1
        rw [intervalIntegral.integral_comp_neg (f := fun θ =>
          deriv (circleMap 0 ρ⁻¹) θ • (deriv K₀ (circleMap 0 ρ⁻¹ θ) / K₀ (circleMap 0 ρ⁻¹ θ)))]
        have hper : Function.Periodic
            (fun θ => deriv (circleMap 0 ρ⁻¹) θ • (deriv K₀ (circleMap 0 ρ⁻¹ θ) / K₀ (circleMap 0 ρ⁻¹ θ)))
            (2 * Real.pi) := fun θ => by
          dsimp only; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap]
        simpa [sub_eq_add_neg] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      rw [hsub, mul_neg, hn_K]
    -- Combine on `C(0, ρ)` and deform to `C(0, 1)`.
    have hwind_G : (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, 1), deriv G ζ / G ζ) = ((-(n_K : ℤ) - (n_h : ℤ) : ℤ) : ℂ) := by
      have hlogG_d : DifferentiableOn ℂ (fun z => deriv G z / G z) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} :=
        ((hG_d.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))).deriv.differentiableOn).div
          hG_d (fun z hz => hG_ne z hz.1 hz.2)
      rw [← WienerAlgebra.circleIntegral_eq_of_annulus (hrm_pos.trans hr₁_gt_rm).le hρ_lo hρ_hi.le hR_gt hlogG_d]
      have hlog_eq : ∀ z ∈ sphere (0 : ℂ) ρ, deriv G z / G z = deriv k₀ z / k₀ z - deriv h₀ z / h₀ z := fun z hz => by
        have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
        have hhz : h₀ z ≠ 0 := hρ_avoid z hz
        have hkz : k₀ z ≠ 0 := hk₀_sph z hz
        have hGz : G z = k₀ z / h₀ z := by dsimp only [G]; rw [dif_pos hhz]
        have hev : G =ᶠ[𝓝 z] fun w => k₀ w / h₀ w := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hzn.symm ▸ hρ_gt_rm),
            (hh₀_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
              (by rw [hzn]; exact hρ_hi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2))))).eventually_ne hhz] with w _ hw_h
          dsimp only [G]; rw [dif_pos hw_h]
        have hdk := (hk₀_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hzn.symm ▸ hρ_gt_rm))).hasDerivAt
        have hdh := (hh₀_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
          (by rw [hzn]; exact hρ_hi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2))))).hasDerivAt
        have hdG : deriv G z = (deriv k₀ z * h₀ z - k₀ z * deriv h₀ z) / h₀ z ^ 2 :=
          ((hdk.div hdh hhz).congr_of_eventuallyEq hev).deriv
        rw [hdG, hGz]; field_simp [hhz, hkz]
      have hci_k : CircleIntegrable (fun z : ℂ => deriv k₀ z / k₀ z) 0 ρ :=
        (((hk₀_d.analyticOnNhd (isOpen_lt continuous_const continuous_norm)).deriv.continuousOn.mono fun z hz => by
            show rm < ‖z‖; rw [show ‖z‖ = ρ by simpa [abs_of_pos hρ_pos] using mem_sphere_zero_iff_norm.mp hz]; exact hρ_gt_rm).div
          (hk₀_d.continuousOn.mono fun z hz => by
            show rm < ‖z‖; rw [show ‖z‖ = ρ by simpa [abs_of_pos hρ_pos] using mem_sphere_zero_iff_norm.mp hz]; exact hρ_gt_rm)
          fun z hz => hk₀_sph z (by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ_pos] using hz)).circleIntegrable hρ_pos.le
      have hci_h : CircleIntegrable (fun z : ℂ => deriv h₀ z / h₀ z) 0 ρ :=
        (((hh₀_d.analyticOnNhd isOpen_ball).deriv.continuousOn.mono fun z hz =>
            mem_ball_zero_iff.mpr (by
              rw [show ‖z‖ = ρ by simpa [abs_of_pos hρ_pos] using mem_sphere_zero_iff_norm.mp hz]
              exact hρ_hi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2))).div
          (hh₀_d.continuousOn.mono fun z hz =>
            mem_ball_zero_iff.mpr (by
              rw [show ‖z‖ = ρ by simpa [abs_of_pos hρ_pos] using mem_sphere_zero_iff_norm.mp hz]
              exact hρ_hi.trans ((one_lt_inv₀ hrm_pos).mpr hrm2)))
          fun z hz => hρ_avoid z (by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ_pos] using hz)).circleIntegrable hρ_pos.le
      rw [circleIntegral.integral_congr hρ_pos.le hlog_eq, circleIntegral.integral_sub hci_k hci_h,
        mul_sub, hwind_k, hn_h]
      push_cast; ring
    exact ⟨G, r₁, R, -(n_K : ℤ) - (n_h : ℤ), hr₁_gt, hr₁_lt, hR_gt, by omega,
      hG_d, hG_eq_g, hG_real, hG_T, hG_ne, hwind_G⟩

end Nehari
