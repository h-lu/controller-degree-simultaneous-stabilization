module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A disk version of Bloch's estimate. We need only the radius of an
image disk, with no assertion about an inverse branch. -/

@[expose] public section
noncomputable section
open Set Metric

namespace DiskBounds

variable {f : ℂ → ℂ} {a c : ℂ} {R r : ℝ}

theorem circle_max (h : DifferentiableOn ℂ f (closedBall a r))
    {x : ℂ} (hx : x ∈ closedBall a r) :
    ∃ z ∈ sphere a r, ‖f x‖ ≤ ‖f z‖ := by
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_closedBall
    ⟨x,hx⟩ (h.mono isClosed_closedBall.closure_subset).diffContOnCl
  exact ⟨z,frontier_closedBall_subset_sphere hz,hmax (subset_closure hx)⟩

theorem circle_min (h : DifferentiableOn ℂ f (closedBall a r))
    (hn : ∀ z ∈ closedBall a r, f z ≠ 0) {x : ℂ} (hx : x ∈ closedBall a r) :
    ∃ z ∈ sphere a r, ‖f z‖ ≤ ‖f x‖ := by
  obtain ⟨z,hz,hmin⟩ := circle_max (h.inv hn) hx
  simp only [Pi.inv_apply,norm_inv] at hmin
  exact ⟨z,hz,(inv_le_inv₀ (norm_pos_iff.mpr (hn x hx))
    (norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz)))).mp hmin⟩

theorem local_expansion (hr : 0 < r) (h : DifferentiableOn ℂ f (ball a r))
    (hb : ∀ z ∈ ball a r, ‖deriv f z‖ ≤ 2 * ‖deriv f a‖)
    {z : ℂ} (hz : z ∈ sphere a (r/6)) :
    r * ‖deriv f a‖ / 12 ≤ dist (f z) (f a) := by
  let A := deriv f a
  have hm : MapsTo (deriv f) (ball a r) (closedBall (deriv f a) (3 * ‖A‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by unfold A; linarith [hb w hw])
  have hs : closedBall a (r/6) ⊆ ball a r := closedBall_subset_ball (by linarith)
  let g := fun w : ℂ => f w - A*w
  have hd (w : ℂ) (hw : w ∈ closedBall a (r/6)) :
      HasDerivAt g (deriv f w - A) w := by
    have hh := (h.differentiableAt (isOpen_ball.mem_nhds (hs hw))).hasDerivAt
    have hh' := hh.sub ((hasDerivAt_id' w).const_mul A)
    rw [mul_one] at hh'
    exact hh'
  have hder (w : ℂ) (hw : w ∈ closedBall a (r/6)) : ‖deriv g w‖ ≤ ‖A‖ / 2 := by
    rw [(hd w hw).deriv,← dist_eq_norm]
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball (h.deriv isOpen_ball) hm
      (hs hw)).trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hw)
      (by positivity : 0 ≤ 3 * ‖A‖ / r)).trans ?_)
    field_simp
    linarith
  have he := (convex_closedBall a (r/6)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hd w hw).differentiableAt) hder (mem_closedBall_self (by positivity))
    (sphere_subset_closedBall hz)
  rw [show g z - g a = (f z - f a) - A * (z-a) by unfold g; ring, norm_sub_rev] at he
  have hi := (norm_sub_norm_le (A * (z-a)) (f z - f a)).trans he
  rw [norm_mul,← dist_eq_norm,mem_sphere.mp hz,← dist_eq_norm] at hi
  change r * ‖A‖ / 12 ≤ _
  linarith

theorem find_scale (hr : 0 < R) (h : DifferentiableOn ℂ f (ball c R))
    (hn : 0 < ‖deriv f c‖) :
    ∃ a : ℂ, ∃ r : ℝ, 0 < r ∧ ball a r ⊆ ball c R ∧
      R * ‖deriv f c‖ ≤ 4 * r * ‖deriv f a‖ ∧
      ∀ z ∈ ball a r, ‖deriv f z‖ ≤ 2 * ‖deriv f a‖ := by
  have hs : closedBall c (R/2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  let F := fun z => (R/2 - dist z c) * ‖deriv f z‖
  have hF : ContinuousOn F (closedBall c (R/2)) :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      ((h.deriv isOpen_ball).continuousOn.mono hs).norm
  have hc : c ∈ closedBall c (R/2) := mem_closedBall_self (by positivity)
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨c,hc⟩ hF
  have h0 : R/2 * ‖deriv f c‖ ≤ (R/2 - dist a c) * ‖deriv f a‖ := by
    simpa [F] using (show F c ≤ F a from hm hc)
  let r := (R/2 - dist a c)/2
  have ha' : dist a c < R/2 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (norm_nonneg _)))
      ((mul_pos (by positivity : 0 < R/2) hn).trans_le h0)
  have hp : 0 < r := by unfold r; linarith
  have hb : ball a r ⊆ ball c (R/2) := ball_subset_ball' (by unfold r; linarith)
  refine ⟨a,r,hp,hb.trans (ball_subset_ball (by linarith)),by unfold r; linarith,?_⟩
  intro z hz
  have hl : r ≤ R/2 - dist z c := by
    have := mem_ball.mp hz
    unfold r at *
    linarith [dist_triangle z a c]
  apply le_of_mul_le_mul_left _ hp
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
    ((show F z ≤ F a from hm (ball_subset_closedBall (hb hz))).trans
      (le_of_eq (by unfold F r; ring)))

theorem bloch {L : ℝ} (hL : 0 ≤ L) (hr : 0 < R)
    (h : DifferentiableOn ℂ f (ball c R))
    (ho : ∀ a ∈ ball c R, ∃ w : ℂ, dist (f a) w ≤ L ∧ ∀ z ∈ ball c R, f z ≠ w) :
    R * ‖deriv f c‖ ≤ 96 * L := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h0|hp
  · rw [← h0,mul_zero]; positivity
  obtain ⟨a,r,hr',hs,hb,hd⟩ := find_scale hr h hp
  obtain ⟨w,hw,hn⟩ := ho a (hs (mem_ball_self hr'))
  have ht : closedBall a (r/6) ⊆ ball c R := (closedBall_subset_ball (by linarith : r/6 < r)).trans hs
  obtain ⟨z,hz,hmin⟩ := circle_min ((h.mono ht).sub (differentiableOn_const w))
    (fun z hz => sub_ne_zero.mpr (hn z (ht hz))) (mem_closedBall_self (by positivity))
  change ‖f z - w‖ ≤ ‖f a - w‖ at hmin
  rw [← dist_eq_norm,← dist_eq_norm] at hmin
  linarith [local_expansion hr' (h.mono hs) hd hz,dist_triangle_right (f z) (f a) w]

end DiskBounds
