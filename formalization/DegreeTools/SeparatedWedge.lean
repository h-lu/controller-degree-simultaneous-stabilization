module

public import DegreeTools.ExceptionalCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Projective derivative bound with explicit dependence on the
separation of the exceptional points. No collar free of exceptions is
required at the boundary of the trial disk. -/

@[expose] public section
noncomputable section
open Metric Set

namespace DiskBounds

def ordinary (f g : ℂ → ℂ) (z : ℂ) := f z ≠ 0 ∧ g z ≠ 0 ∧ g z ≠ f z

def exceptionGap (f g : ℂ → ℂ) (N : ℝ) :=
  ∀ a ∈ ball (0:ℂ) 1, ¬ ordinary f g a →
    ∀ x ∈ ball (0:ℂ) 1, ¬ ordinary f g x → x ≠ a → 1 ≤ N * dist x a

variable {f g : ℂ → ℂ} {a z : ℂ} {d N : ℝ}

theorem single_zero (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a (4*d)))
    (hg : DifferentiableOn ℂ g (ball a (4*d))) (hfa : f a ≠ 0) (hga : g a = 0)
    (ho : ∀ x ∈ ball a (4*d), x ≠ a → ordinary f g x) (hz : z ∈ ball a d) :
    d * ‖wedge f g z‖ ≤ (circleCost 1 32 : ℝ) * ‖f z‖^2 := by
  have ht (x) (hx : x ∈ ball a (4*d)) : f x ≠ 0 ∧ (f-g) x ≠ 0 := by
    by_cases h : x = a
    · simp [h,hga,hfa]
    exact ⟨(ho x hx h).1,sub_ne_zero.mpr (ho x hx h).2.2.symm⟩
  have he := single_wedge hd hf (hf.sub hg) ht (by simp [hga])
    (fun x hx h he => (ho x hx h).2.1 (sub_eq_self.mp he)) hz
  have hz' : z ∈ ball a (4*d) := ball_subset_ball (by linarith : d ≤ 4*d) hz
  have hw : wedge f (f-g) z = -wedge f g z := by
    have hr := isOpen_ball.mem_nhds hz'
    unfold wedge
    rw [deriv_sub (hf.differentiableAt hr) (hg.differentiableAt hr),Pi.sub_apply]
    ring
  rwa [hw,norm_neg] at he

theorem single_exception (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a (4*d)))
    (hg : DifferentiableOn ℂ g (ball a (4*d))) (ha : f a ≠ 0 ∨ g a ≠ 0)
    (he : ¬ ordinary f g a) (ho : ∀ x ∈ ball a (4*d), x ≠ a → ordinary f g x)
    (hz : z ∈ ball a d) :
    d * ‖wedge f g z‖ ≤ (circleCost 1 32 : ℝ) * mass f g z := by
  have hl : ‖f z‖^2 ≤ mass f g z := le_add_of_nonneg_right (sq_nonneg _)
  by_cases h₁ : f a = 0
  · have ho' (x) (hx : x ∈ ball a (4*d)) (h : x ≠ a) : ordinary g f x := by
      obtain ⟨h1,h2,h3⟩ := ho x hx h
      exact ⟨h2,h1,h3.symm⟩
    have hb := single_zero hd hg hf (ha.resolve_left (not_not.mpr h₁)) h₁ ho' hz
    rw [show wedge g f z = -wedge f g z by unfold wedge; ring,norm_neg] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
      (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  by_cases h₂ : g a = 0
  · exact single_zero hd hf hg h₁ h₂ ho hz
  have h₃ : g a = f a := by_contra fun h => he ⟨h₁,h₂,h⟩
  refine single_wedge hd hf hg ?_ h₃ (fun x hx h => (ho x hx h).2.2) hz
  intro x hx
  by_cases h : x = a
  · exact h ▸ ⟨h₁,h₂⟩
  exact ⟨(ho x hx h).1,(ho x hx h).2.1⟩

def localCost : ℕ := ⌈landauK⌉₊ + circleCost 1 32 + 1

theorem Regular.separated (h : Regular f g) (hn : 1 ≤ N) (he : exceptionGap f g N)
    (hz : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖) * ‖wedge f g z‖ ≤ (8*N*localCost)*mass f g z := by
  have hn' := zero_lt_one.trans_le hn
  have hz' := mem_ball_zero_iff.mp hz
  let d := (1-‖z‖)/(8*N)
  have hd : 0 < d := div_pos (sub_pos.mpr hz') (by positivity)
  have hmul : 8*N*d = 1-‖z‖ := by unfold d; field_simp
  have hs : ball z (5*d) ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; nlinarith)
  have hs₁ : ball z d ⊆ ball (0:ℂ) 1 := (ball_subset_ball (by linarith : d ≤ 5*d)).trans hs
  suffices ht : d * ‖wedge f g z‖ ≤ localCost * mass f g z by
    rw [← hmul,mul_assoc,mul_assoc (8*N)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  by_cases ho : ∀ x ∈ ball z d, ordinary f g x
  · refine (wedge_bound hd (h.left.mono hs₁) (h.right.mono hs₁) ho).trans
      (mul_le_mul_of_nonneg_right ?_ (h.pos hz).le)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold localCost; omega))
  push Not at ho
  obtain ⟨a,ha,ha'⟩ := ho
  have ht : ball a (4*d) ⊆ ball (0:ℂ) 1 := (ball_subset_ball'
    (show 4*d + dist a z ≤ 5*d by linarith [mem_ball.mp ha])).trans hs
  have hs' (x) (hx : x ∈ ball a (4*d)) (hxa : x ≠ a) : ordinary f g x := by
    by_contra h'
    have hh := he a (hs₁ ha) ha' x (ht hx) h' hxa
    have h₁ := mul_lt_mul_of_pos_left (mem_ball.mp hx) hn'
    linarith [norm_nonneg z]
  refine (single_exception hd (h.left.mono ht) (h.right.mono ht) (h.noZero _ (hs₁ ha))
    ha' hs' (by rwa [mem_ball,dist_comm,← mem_ball] : z ∈ ball a d)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (h.pos hz).le)
  unfold localCost
  omega

end DiskBounds
