module

public import DegreeTools.OmittedDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A projective derivative estimate for a fixed pair with no common zero
and with only finitely many possible exceptional values of the quotient. -/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped ComplexConjugate Topology

namespace DiskBounds

def mass (f g : ℂ → ℂ) (z : ℂ) := ‖f z‖^2 + ‖g z‖^2

def wedge (f g : ℂ → ℂ) (z : ℂ) := f z * deriv g z - g z * deriv f z

structure Regular (f g : ℂ → ℂ) : Prop where
  left : DifferentiableOn ℂ f (ball 0 1)
  right : DifferentiableOn ℂ g (ball 0 1)
  noZero : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0 ∨ g z ≠ 0

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem Regular.pos (h : Regular f g) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 < mass f g z := by
  unfold mass
  rcases h.noZero z hz with hf|hg <;> positivity

theorem Regular.cont (h : Regular f g) : ContinuousOn (mass f g) (ball 0 1) :=
  (h.left.continuousOn.norm.pow 2).add (h.right.continuousOn.norm.pow 2)

theorem Regular.wedge_cont (h : Regular f g) : ContinuousOn (wedge f g) (ball 0 1) :=
  (h.left.continuousOn.mul (h.right.deriv isOpen_ball).continuousOn).sub
    (h.right.continuousOn.mul (h.left.deriv isOpen_ball).continuousOn)

theorem wedge_bound (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hg : DifferentiableOn ℂ g (ball c R))
    (h : ∀ z ∈ ball c R, f z ≠ 0 ∧ g z ≠ 0 ∧ g z ≠ f z) :
    R * ‖wedge f g c‖ ≤ landauK * mass f g c := by
  have hc := mem_ball_self (x := c) hr
  have h₀ := (h c hc).1
  have hd := (hg.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt.div
    (hf.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt h₀
  have hb := spherical_derivative hr (hg.div hf (fun z hz => (h z hz).1))
    (fun z hz => ⟨div_ne_zero (h z hz).2.1 (h z hz).1,fun he =>
      (h z hz).2.2 ((div_eq_one_iff_eq (h z hz).1).mp he)⟩)
  rw [hd.deriv,Pi.div_apply,mul_comm (deriv g c),norm_div,norm_pow,norm_div,div_pow] at hb
  unfold mass wedge
  field_simp [norm_ne_zero_iff.mpr h₀] at hb
  linarith

theorem Regular.bounded (h : Regular f g) {r : ℝ} (hr' : r < 1)
    (ho : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → f z ≠ 0 ∧ g z ≠ 0 ∧ g z ≠ f z) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ ball (0:ℂ) 1,
      (1-‖z‖) * ‖wedge f g z‖ ≤ A * mass f g z := by
  let a := (r+1)/2
  have hs : closedBall (0:ℂ) a ⊆ ball (0:ℂ) 1 := closedBall_subset_ball (by unfold a; linarith)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).bddAbove_image
    ((h.wedge_cont.norm.div h.cont (fun z hz => (h.pos hz).ne')).mono hs)
  refine ⟨max (2*landauK) B,(mul_pos two_pos landauK_pos).trans_le (le_max_left _ _),?_⟩
  intro z hz
  rcases le_or_gt ‖z‖ a with hl|hl
  · have ht : ‖wedge f g z‖ / mass f g z ≤ B :=
      hB (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hl))
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (norm_nonneg _))).trans
      ((div_le_iff₀ (h.pos hz)).mp (ht.trans (le_max_right _ _)))
  · let d := (1-‖z‖)/2
    have hu := mem_ball_zero_iff.mp hz
    have hd : 0 < d := by unfold d; linarith
    have ht : ball z d ⊆ ball (0:ℂ) 1 := ball_subset_ball'
      (by rw [dist_zero_right]; unfold d; linarith)
    have hb : ∀ x ∈ ball z d, f x ≠ 0 ∧ g x ≠ 0 ∧ g x ≠ f x := by
      intro x hx
      apply ho x _ (mem_ball_zero_iff.mp (ht hx))
      have he := mem_ball.mp hx
      rw [dist_comm,dist_eq_norm] at he
      unfold d at he
      unfold a at hl
      linarith [norm_sub_norm_le z x]
    have hh := wedge_bound hd (h.left.mono ht) (h.right.mono ht) hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos hz).le)
    unfold d at hh
    linarith

end DiskBounds
