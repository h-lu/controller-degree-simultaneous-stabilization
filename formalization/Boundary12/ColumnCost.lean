module

public import Boundary12.IntegerColumn
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Closing the last rounding step from exponential bounds, for either scale. -/

@[expose] public section
noncomputable section
open Polynomial Metric DiskIndex

namespace Boundary12

theorem coeff_of_bound {P : ℝ[X]} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z ∈ E, ‖atC P z‖ ≤ A) (k : ℕ) : |P.coeff k| ≤ A := by
  let Q := P.map (algebraMap ℝ ℂ)
  have hQ : ∀ z ∈ E, ‖Q.eval z‖ ≤ A := by rwa [atC_map] at h
  have he : ‖Q.coeff k‖ = |P.coeff k| := by simp [Q,coeff_map,Complex.norm_real]
  rw [← he]
  by_cases hk : Q.coeff k = 0
  · rwa [hk,norm_zero]
  have hd : Continuous (fun z : ℂ => ‖Q.eval z‖^2) :=
    (show Continuous (fun z => Q.eval z) from continuous_iff_continuousAt.mpr fun z => (Q.hasDerivAt z).continuousAt).norm.pow 2
  have hsum : ‖Q.coeff k‖^2 ≤ ∑ j ∈ Q.support, ‖Q.coeff j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖Q.coeff j‖^2) (fun _ _ => by positivity)
      (mem_support_iff.mpr hk)
  rw [sum_sq_norm_coeff_eq_circleAverage] at hsum
  have hu : ‖Q.coeff k‖^2 ≤ A^2 := by
    refine hsum.trans (Real.circleAverage_mono_on_of_le_circle
      (hd.continuousOn.circleIntegrable zero_le_one) (fun z hz => ?_))
    rw [abs_one] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hQ z (sphere_subset_closedBall hz)) 2
  nlinarith

theorem exponential_dyadic (t : ℝ) :
    Real.exp t ≤ (2:ℝ)^(2 * ⌈t⌉₊) := by
  rw [pow_mul]
  refine (Real.exp_le_exp.mpr (Nat.le_ceil t)).trans ?_
  rw [← mul_one (⌈t⌉₊ : ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

variable {ι : Type} {W : ι → Row} {u : PairR}

/-- A single explicit bound for the logarithmic scale in §3.3 and the
linear-in-inverse-loss scale in §9. -/
theorem integer_exponential (e : ℝ) {t : ℝ}
    (hd : ((max u.1.natDegree u.2.natDegree : ℕ) : ℝ) ≤ t)
    (hc : ∀ z ∈ E, ‖values u z‖ ≤ Real.exp t)
    (hw : ∀ i, ∀ z ∈ E, ‖W i z‖ ≤ Real.exp t)
    (hm : ∀ i, ∀ z ∈ E, 1 ≤ Real.exp t * ‖product (W i z) (values u z)‖) :
    ∃ v : PairZ, Works e W (toRealPair v) ∧ SizeAtMost v (8*t+12) := by
  have ht := (Nat.cast_nonneg _).trans hd
  let k := 2 * ⌈t⌉₊
  have hk : max u.1.natDegree u.2.natDegree ≤ k := by
    have h' : max u.1.natDegree u.2.natDegree ≤ ⌈t⌉₊ := by exact_mod_cast hd.trans (Nat.le_ceil t)
    unfold k
    omega
  have hh := exponential_dyadic t
  have h₁ (z) (hz : z ∈ E) : ‖atC u.1 z‖ ≤ (2:ℝ)^k :=
    (le_max_left _ ‖atC u.2 z‖).trans (by simpa only [Prod.norm_def,values,k] using (hc z hz).trans hh)
  have h₂ (z) (hz : z ∈ E) : ‖atC u.2 z‖ ≤ (2:ℝ)^k :=
    (le_max_right ‖atC u.1 z‖ _).trans (by simpa only [Prod.norm_def,values,k] using (hc z hz).trans hh)
  obtain ⟨v,hv,hs⟩ := integer_dyadic e k hk
    (fun j => ⟨coeff_of_bound (by positivity) h₁ j,coeff_of_bound (by positivity) h₂ j⟩)
    (fun i z hz => (hw i z hz).trans hh)
    (fun i z hz => (hm i z hz).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  refine ⟨v,hv,hs.mono ?_⟩
  unfold k
  push_cast
  linarith [Nat.ceil_lt_add_one ht]

end Boundary12
