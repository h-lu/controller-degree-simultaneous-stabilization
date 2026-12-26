module

public import Boundary12.Rows
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! The reality and properness corrections in §2.3. -/

@[expose] public section
noncomputable section
open DiskIndex Polynomial Metric Set Filter
open scoped ComplexConjugate NNReal ENNReal Topology

namespace Boundary12

/-- Symmetrization of a finite complex Taylor section is represented by a real polynomial. -/
theorem real_section (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    ∃ P : ℝ[X], ∀ z, 2 * atC P z = p.partialSum n z + conj (p.partialSum n (conj z)) := by
  induction n with
  | zero => exact ⟨0,by simp [FormalMultilinearSeries.partialSum]⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih
    let a := p n (fun _ => 1)
    have he (z : ℂ) : p n (fun _ => z) = z ^ n * a := by
      simpa only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_fin] using
        (p n).map_smul_univ (fun _ => z) (fun _ => 1)
    have ha : a + conj a = 2 * (a.re : ℂ) := by rw [Complex.add_conj]; push_cast; rfl
    refine ⟨P + X ^ n * C a.re,fun z => ?_⟩
    have hp : atC (X ^ n) z = z ^ n := by simp [atC,eval₂_pow]
    rw [atC_add,atC_mul,hp,atC_C,mul_add,hP]
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, map_add, he, map_mul,
      map_pow, starRingEnd_self_apply]
    linear_combination -(z^n) * ha

theorem real_approx {R : ℝ} (hr : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hs : ∀ z ∈ E, f (conj z) = conj (f z)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℝ[X], ∀ z ∈ E, dist (atC P z) (f z) < δ := by
  obtain ⟨r,h1,h2⟩ := exists_between hr
  obtain ⟨t,h3,h4⟩ := exists_between h1
  lift r to ℝ≥0 using (by linarith : 0 ≤ r)
  lift t to ℝ≥0 using (by linarith : 0 ≤ t)
  have htr : t < r := h4
  have hp := (hf.mono (closedBall_subset_ball h2)).hasFPowerSeriesOnBall
    (show 0 < r from NNReal.coe_pos.mp (by linarith))
  have hu := hp.tendstoUniformlyOn (ENNReal.coe_lt_coe.mpr htr)
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu δ hδ).exists
  let p := cauchyPowerSeries f 0 r
  have hb (z : ℂ) (hz : z ∈ E) : ‖p.partialSum n z - f z‖ < δ := by
    simpa only [zero_add, dist_comm (f z),dist_eq_norm] using
      hn z (closedBall_subset_ball h3 hz)
  obtain ⟨P,hP⟩ := real_section p n
  refine ⟨P,fun z hz => ?_⟩
  have he : (2:ℂ) * (atC P z - f z) = p.partialSum n z - f z +
      conj (p.partialSum n (conj z) - f (conj z)) := by
    rw [mul_sub,hP,map_sub,hs z hz,starRingEnd_self_apply]
    ring
  have hz' : conj z ∈ E := by simpa [E] using hz
  have ht := norm_add_le (p.partialSum n z - f z)
    (conj (p.partialSum n (conj z) - f (conj z)))
  rw [← he,norm_mul,Complex.norm_conj] at ht
  rw [dist_eq_norm]
  norm_num at ht
  linarith [hb z hz,hb _ hz']

theorem proper_approx {R : ℝ} (hr : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hs : ∀ z ∈ E, f (conj z) = conj (f z)) {δ : ℝ} (hδ : 0 < δ) (e : ℝ) :
    ∃ P : ℝ[X], P.eval e ≠ 0 ∧ ∀ z ∈ E, dist (atC P z) (f z) < δ := by
  obtain ⟨P,hP⟩ := real_approx hr hf hs (half_pos hδ)
  by_cases h : P.eval e = 0
  · refine ⟨P + C (δ/2),by simp [h,(half_pos hδ).ne'],fun z hz => ?_⟩
    rw [atC_add, atC_C]
    apply lt_of_le_of_lt (dist_triangle _ (atC P z) _)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
    linarith [hP z hz]
  · exact ⟨P,h,fun z hz => (hP z hz).trans (half_lt_self hδ)⟩

end Boundary12
