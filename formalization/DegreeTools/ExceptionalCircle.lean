module

public import DegreeTools.CircleEstimate
public import DegreeTools.Projective
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Control near a single exceptional point of arbitrary multiplicity.
The chart takes the value one there and never takes zero or infinity. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Real

namespace DiskBounds

variable {f g : ℂ → ℂ} {a z : ℂ} {d : ℝ}

theorem single_circle (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a (4*d)))
    (hn : ∀ x ∈ ball a (4*d), f x ≠ 0) (ha : f a = 1)
    (ho : ∀ x ∈ ball a (4*d), x ≠ a → f x ≠ 1)
    (hz : z ∈ closedBall a (2*d)) : ‖f z‖ ≤ circleCost 1 32 := by
  let g := fun x => f (x+a)
  have hm : MapsTo (fun x => x+a) (ball (0:ℂ) (4*d)) (ball a (4*d)) :=
    fun x hx => by simpa [mem_ball] using hx
  have hg : DifferentiableOn ℂ g (ball 0 (4*d)) := hf.comp (by fun_prop) hm
  have hs : closedBall (0:ℂ) (2*d) ⊆ ball 0 (4*d) := closedBall_subset_ball (by linarith)
  have hg' (x) (hx : x ∈ closedBall (0:ℂ) (2*d)) : g x ≠ 0 := hn _ (hm (hs hx))
  have hr : 0 ≤ 2*d := by positivity
  obtain ⟨x,hx,hx'⟩ := same_norm (hg.mono hs) hg' (mem_closedBall_self hr)
  have hx₁ : Encloses ↑(1:ℕ) ‖g x‖ := by
    rw [hx']
    simp [g,ha]
    exact ⟨one_pos,le_rfl,by simp⟩
  have ht (y : ℂ) (hy : y ∈ sphere (0:ℂ) (2*d)) : ball y d ⊆ ball (0:ℂ) (4*d) :=
    ball_subset_ball' (by rw [mem_sphere.mp hy]; linarith)
  have h₀ (y) (hy : y ∈ sphere (0:ℂ) (2*d)) (w) (hw : w ∈ ball y d) :
      g w ≠ 0 ∧ g w ≠ 1 := by
    have he := hm (ht y hy hw)
    refine ⟨hn _ he,ho _ he ?_⟩
    intro h
    have hw₀ : w = 0 := add_right_cancel (h.trans (zero_add _).symm)
    rw [hw₀,mem_ball,dist_comm,mem_sphere.mp hy] at hw
    linarith
  have ht' : 2*π*(2*d) ≤ d/2*(32:ℕ) := by
    push_cast
    nlinarith [Real.pi_le_four]
  have hz' : z-a ∈ closedBall (0:ℂ) (2*d) := by
    rwa [mem_closedBall_zero_iff,← dist_eq_norm,← mem_closedBall]
  obtain ⟨y,hy,hy'⟩ := circle_max (hg.mono hs) hz'
  have hb := circle_bound hr (by norm_num : (0:ℕ) < 32) ht'
    (fun w hw => hg.mono (ht _ hw)) h₀ hd hx hx₁ y hy
  simpa only [g,sub_add_cancel] using hy'.trans hb

theorem single_deriv (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a (4*d)))
    (hn : ∀ x ∈ ball a (4*d), f x ≠ 0) (ha : f a = 1)
    (ho : ∀ x ∈ ball a (4*d), x ≠ a → f x ≠ 1) (hz : z ∈ ball a d) :
    d * ‖deriv f z‖ ≤ circleCost 1 32 := by
  have hs : closedBall z d ⊆ ball a (4*d) := closedBall_subset_ball'
    (by linarith [mem_ball.mp hz])
  have h : DifferentiableOn ℂ f (closure (ball z d)) := (hf.mono hs).mono closure_ball_subset_closedBall
  rw [mul_comm,← le_div_iff₀ hd]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd h.diffContOnCl
  intro x hx
  exact single_circle hd hf hn ha ho (mem_closedBall.mpr
    ((dist_triangle x z a).trans (by rw [mem_sphere.mp hx]; linarith [mem_ball.mp hz])))

theorem single_wedge (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a (4*d)))
    (hg : DifferentiableOn ℂ g (ball a (4*d)))
    (hn : ∀ x ∈ ball a (4*d), f x ≠ 0 ∧ g x ≠ 0)
    (ha : g a = f a) (ho : ∀ x ∈ ball a (4*d), x ≠ a → g x ≠ f x) (hz : z ∈ ball a d) :
    d * ‖wedge f g z‖ ≤ (circleCost 1 32 : ℝ) * ‖f z‖^2 := by
  have hz' : z ∈ ball a (4*d) := ball_subset_ball (by linarith : d ≤ 4*d) hz
  have h₁ := (hn z hz').1
  have hr := single_deriv hd (hg.div hf fun x hx => (hn x hx).1)
    (fun x hx => div_ne_zero (hn _ hx).2 (hn _ hx).1)
    ((div_eq_one_iff_eq (hn _ (mem_ball_self (by positivity))).1).mpr ha)
    (fun x hx hx' he => ho x hx hx' ((div_eq_one_iff_eq (hn _ hx).1).mp he)) hz
  have hj := (hg.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt.div
    (hf.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt h₁
  rw [hj.deriv,mul_comm (deriv g z),norm_div,norm_pow,← mul_div_assoc] at hr
  exact (div_le_iff₀ (by positivity : 0 < ‖f z‖^2)).mp hr

end DiskBounds
