module

public import DegreeTools.CoverStage
public import DegreeTools.ZeroPersistence
public import DegreeTools.CircleEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Local normality for holomorphic motions and the finite-stage
projections. Two omitted points suffice, with no lower bound on the
distance from the central value to the nearer one. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskBounds
open scoped Topology

namespace Fiber

variable {r R M : ℝ} {f : ℂ → ℂ}

theorem log_on_smaller (hr : 0 ≤ r) (hR : r < R) (M : ℝ) :
    ∃ B : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) →
      (∀ w ∈ ball (0:ℂ) R, f w ≠ 0 ∧ f w ≠ 1) →
      |Real.log ‖f 0‖| ≤ M → ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B := by
  let d := R-r
  have hd : 0 < d := sub_pos.mpr hR
  obtain ⟨n,hn⟩ := exists_nat_gt (r/(d/2))
  have h₁ : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have h₂ : r/n ≤ d/2 := by
    rw [div_le_iff₀ h₁,mul_comm]
    exact ((div_lt_iff₀ (half_pos hd)).mp hn).le
  refine ⟨Real.exp (step^[n] M),fun f hf ho h₀ z hz => ?_⟩
  let x := fun k : ℕ => (k:ℂ)*(z/n)
  have hc (k : ℕ) (hk : k ≤ n) : ball (x k) d ⊆ ball 0 R := by
    apply ball_subset_ball'
    unfold x
    rw [dist_zero_right,norm_mul,norm_div,Complex.norm_natCast,
      Complex.norm_natCast]
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have he := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ ‖z‖/n)
    rw [mul_div_cancel₀ _ h₁.ne'] at he
    unfold d
    linarith [mem_closedBall_zero_iff.mp hz]
  have hi (k : ℕ) (hk : k ≤ n) : |Real.log ‖f (x k)‖| ≤ step^[k] M := by
    induction k with
    | zero => simpa [x] using h₀
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hdist : x (k+1) ∈ closedBall (x k) (d/2) := by
        rw [mem_closedBall,dist_eq_norm]
        unfold x
        push_cast
        rw [add_mul,one_mul,add_sub_cancel_left,norm_div,Complex.norm_natCast]
        exact (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hz) h₁.le).trans h₂
      rw [Function.iterate_succ_apply']
      exact (schottky hd (hf.mono (hc k hk')) (fun _ hw => ho _ (hc k hk' hw))
        hdist).trans (step_mono (ih hk'))
  have he : x n = z := mul_div_cancel₀ _ (by exact_mod_cast h₁.ne')
  have ht := hi n le_rfl
  rw [he] at ht
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (ho _ (closedBall_subset_ball hR hz)).1)).mp
    ((le_abs_self _).trans ht)

theorem two_points (hr : 0 ≤ r) (hR : r < R) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) →
      (∀ w ∈ ball (0:ℂ) R, f w ≠ 0 ∧ f w ≠ 1) →
      ‖f 0‖ ≤ M → ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B := by
  obtain ⟨B,hB⟩ := log_on_smaller hr hR (max (1+M) 2)
  have he (y : ℂ) (hy : 1/2 ≤ ‖y‖) (hy' : ‖y‖ ≤ 1+M) :
      |Real.log ‖y‖| ≤ max (1+M) 2 := by
    exact (Encloses.mk' (norm_nonneg y) (hy'.trans (le_max_left _ _))
      ((show 1 ≤ 2*‖y‖ by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))).log
  refine ⟨1+|B|,by positivity,fun f hf ho h₀ z hz => ?_⟩
  rcases le_or_gt (1/2) ‖f 0‖ with h|h
  · exact (hB _ hf ho (he _ h (by linarith)) z hz).trans
      ((le_abs_self B).trans (le_add_of_nonneg_left zero_le_one))
  have ho' (w) (hw : w ∈ ball (0:ℂ) R) : 1-f w ≠ 0 ∧ 1-f w ≠ 1 :=
    ⟨sub_ne_zero.mpr (ho w hw).2.symm,fun he => (ho w hw).1 (sub_eq_self.mp he)⟩
  have hl (x : ℂ) : 1 - ‖x‖ ≤ ‖1-x‖ := by simpa using norm_sub_norm_le (1:ℂ) x
  have hi := hB _ (hf.const_sub (1:ℂ)) ho' (he _ (by linarith [hl (f 0)])
    ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))) z hz
  have hj := norm_sub_le (1:ℂ) (1-f z)
  rw [sub_sub_cancel,norm_one] at hj
  exact hj.trans (add_le_add_right (hi.trans (le_abs_self _)) _)

end Fiber
