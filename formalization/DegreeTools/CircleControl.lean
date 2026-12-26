module

public import DegreeTools.Schottky
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Propagation of one bound along a circle with a fixed collar width. -/

@[expose] public section
noncomputable section
open Set Metric Complex
open scoped Real

namespace DiskBounds

variable {f : ℂ → ℂ} {ρ d : ℝ}

theorem circle_lipschitz (c : ℂ) (hρ : 0 ≤ ρ) (x y : ℝ) :
    dist (circleMap c ρ y) (circleMap c ρ x) ≤ ρ * |y-x| := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_circleMap c ρ t).differentiableAt) (fun t _ => ?_)
    (mem_univ x) (mem_univ y)
  rw [deriv_circleMap,norm_mul,norm_circleMap_zero,norm_I,mul_one,abs_of_nonneg hρ]

theorem circle_chain (hρ : 0 ≤ ρ) {n : ℕ} (hn : 0 < n) (hd : 2*π*ρ ≤ d*n)
    {x y : ℂ} (hx : x ∈ sphere 0 ρ) (hy : y ∈ sphere 0 ρ) :
    ∃ z : ℕ → ℂ, z 0 = x ∧ z n = y ∧ (∀ k, z k ∈ sphere 0 ρ) ∧
      ∀ k, dist (z (k+1)) (z k) ≤ d := by
  let a := (y.arg - x.arg)/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ha : ρ * |a| ≤ d := by
    unfold a
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
    have hb : |y.arg - x.arg| ≤ 2*π :=
      (abs_sub _ _).trans (by linarith [abs_arg_le_pi y,abs_arg_le_pi x])
    exact (mul_le_mul_of_nonneg_left hb hρ).trans (by linarith)
  refine ⟨fun k => circleMap 0 ρ (x.arg + k*a),?_,?_,fun _ => circleMap_mem_sphere _ hρ _,?_⟩
  · simpa [circleMap_zero,mem_sphere_zero_iff_norm.mp hx] using norm_mul_exp_arg_mul_I x
  · dsimp only
    rw [show x.arg + n*a = y.arg by unfold a; field_simp; ring]
    simpa [circleMap_zero,mem_sphere_zero_iff_norm.mp hy] using norm_mul_exp_arg_mul_I y
  · intro k
    refine (circle_lipschitz 0 hρ _ _).trans ?_
    rw [show x.arg + ↑(k+1) * a - (x.arg + k * a) = a by push_cast; ring]
    exact ha

theorem circle_propagate (hρ : 0 ≤ ρ) {n : ℕ} (hn : 0 < n) (hd : 2*π*ρ ≤ d/2*n)
    (hf : ∀ x ∈ sphere (0:ℂ) ρ, DifferentiableOn ℂ f (ball x d))
    (ho : ∀ x ∈ sphere (0:ℂ) ρ, ∀ z ∈ ball x d, f z ≠ 0 ∧ f z ≠ 1)
    (hp : 0 < d) {b : ℝ} {x : ℂ} (hx : x ∈ sphere 0 ρ)
    (hb : |Real.log ‖f x‖| ≤ b) :
    ∀ y ∈ sphere (0:ℂ) ρ, |Real.log ‖f y‖| ≤ step^[n] b := by
  intro y hy
  obtain ⟨z,h0,hN,hz,hs⟩ := circle_chain hρ hn hd hx hy
  have hi (k : ℕ) : |Real.log ‖f (z k)‖| ≤ step^[k] b := by
    induction k with
    | zero => simpa [h0] using hb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (schottky hp (hf _ (hz k)) (ho _ (hz k)) (mem_closedBall.mpr (hs k))).trans
        (step_mono ih)
  exact hN ▸ hi n

theorem propagate_norm (hρ : 0 ≤ ρ) (hd : 0 < d) (L U : ℝ) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : ℂ → ℂ,
      (∀ x ∈ sphere (0:ℂ) ρ, DifferentiableOn ℂ f (ball x d)) →
      (∀ x ∈ sphere (0:ℂ) ρ, ∀ z ∈ ball x d, f z ≠ 0 ∧ f z ≠ 1) →
      (∃ x ∈ sphere (0:ℂ) ρ, L ≤ ‖f x‖ ∧ ‖f x‖ ≤ U) →
      ∀ y ∈ sphere (0:ℂ) ρ, ‖f y‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*π*ρ / (d/2))
  have hN : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hdn : 2*π*ρ ≤ d/2*n := by
    rw [mul_comm (d/2)]
    exact ((div_lt_iff₀ (by positivity : 0 < d/2)).mp hn).le
  let b := max (-Real.log L) (Real.log U)
  refine ⟨Real.exp (step^[n] b),Real.exp_pos _,?_⟩
  rintro f hf ho ⟨x,hx,hxL,hxU⟩ y hy
  have hb : |Real.log ‖f x‖| ≤ b := by
    rw [abs_le]
    exact ⟨(neg_le.mp (le_max_left _ _)).trans (Real.log_le_log hL hxL),
      (Real.log_le_log (hL.trans_le hxL) hxU).trans (le_max_right _ _)⟩
  have hh := circle_propagate hρ (by exact_mod_cast hN : 0 < n) hdn hf ho hd hx hb y hy
  have hy' := (ho y hy y (mem_ball_self hd)).1
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hy')).mp ((le_abs_self _).trans hh)

theorem same_norm (hf : DifferentiableOn ℂ f (closedBall 0 ρ))
    (hn : ∀ z ∈ closedBall 0 ρ, f z ≠ 0) {a : ℂ} (ha : a ∈ closedBall 0 ρ) :
    ∃ x ∈ sphere (0:ℂ) ρ, ‖f x‖ = ‖f a‖ := by
  obtain ⟨x,hx,hx'⟩ := circle_min hf hn ha
  obtain ⟨y,hy,hy'⟩ := circle_max hf ha
  have hc : IsPreconnected (sphere (0:ℂ) ρ) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  exact hc.intermediate_value hx hy (hf.continuousOn.norm.mono sphere_subset_closedBall)
    ⟨hx',hy'⟩

end DiskBounds
