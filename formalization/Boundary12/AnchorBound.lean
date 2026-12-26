module

public import Boundary12.MovingRows
import Mathlib.Tactic.Linarith

/-! Uniform normalized column bounds from one interior collision, §2.4 step 1. -/

@[expose] public section
noncomputable section
open Set Metric Filter DiskIndex DiskBounds
open scoped Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : ℕ → Fin p → Row}
  {i j k : Fin p} {e ρ : ℝ} {a : ℂ} {u : ℕ → Row}

theorem Moving.anchor (h : Moving V W) (hv : ProperRows e V)
    (hu : ∀ n, Normalized (W n) (u n) i)
    (hp : 0 ≤ ρ) (hr : ρ < 1) (ha : a ∈ closedBall (0:ℂ) ρ)
    (he : det (rows V i a) (rows V j a) = 0)
    (hij : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ n in atTop, ∃ z ∈ sphere (0:ℂ) ρ,
      m ≤ ‖product (W n j z) (u n z)‖ ∧ ‖product (W n j z) (u n z)‖ ≤ M := by
  have hs : closedBall (0:ℂ) ρ ⊆ D := closedBall_subset_ball hr
  have hd (j) : DifferentiableOn ℂ (rows V j) D := (values_diff _).differentiableOn
  have hcol := (joint_det (h.lim i) (h.lim j)).persist (det_diff (hd i) (hd j)).continuousOn
    (fun n => det_diff (h.diff n i) (h.diff n j)) hp hs hij ha he
  obtain ⟨x,X,hx,hX,hi⟩ := h.row_bounds hv hp hr i
  obtain ⟨y,Y,hy,hY,hj⟩ := h.row_bounds hv hp hr j
  refine ⟨y / X,Y / x,by positivity,by positivity,?_⟩
  filter_upwards [hcol,hi,hj] with n hn hi' hj'
  obtain ⟨b,hb,hb'⟩ := hn
  have hbnd := collision_norm (u := u n b) hb'
  rw [(hu n).one b (hs hb),norm_one,one_mul] at hbnd
  obtain ⟨z,hz,hz'⟩ := same_norm ((product_diff (h.diff n j) (hu n).diff).mono hs)
    (fun z hz => (hu n).ne j z (hs hz)) hb
  refine ⟨z,hz,?_⟩
  rw [hz',div_le_iff₀ hX,le_div_iff₀ hx]
  exact ⟨(hj' b hb).1.trans (hbnd.ge.trans
    (mul_le_mul_of_nonneg_left (hi' b hb).2 (norm_nonneg _))),
    (mul_le_mul_of_nonneg_left (hi' b hb).1 (norm_nonneg _)).trans
      (hbnd.le.trans (hj' b hb).2)⟩

theorem Moving.second_bound (h : Moving V W) (hv : ProperRows e V)
    (hu : ∀ n, Normalized (W n) (u n) i)
    (hp : 0 ≤ ρ) (hr : ρ < 1) (ha : a ∈ closedBall (0:ℂ) ρ)
    (he : det (rows V i a) (rows V j a) = 0)
    (hij : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0)
    (hik : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V k z) ≠ 0)
    (hjk : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V j z) (rows V k z) ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ z ∈ sphere (0:ℂ) ρ,
      ‖product (W n j z) (u n z)‖ ≤ B := by
  obtain ⟨m,M,hm,_,hb⟩ := h.anchor hv hu hp hr ha he hij
  obtain ⟨l,L,hl,_,hlb⟩ := h.ratio_bounds hp hr hik hjk
  obtain ⟨d,hd,hc⟩ := h.collar hr hij hik hjk
  obtain ⟨B,hB,hs⟩ := propagate_norm hp hd (l*m) (L*M) (mul_pos hl hm)
  refine ⟨B/l,by positivity,?_⟩
  filter_upwards [hb,hlb,hc] with n hn hq hn'
  let F := fun z => coord (W n i z) (W n j z) (W n k z) (u n z)
  have hf (x) (hx : x ∈ sphere (0:ℂ) ρ) : DifferentiableOn ℂ F (ball x d) := by
    have ht : ball x d ⊆ D := fun z hz => (hn' x hx z hz).1
    exact coord_diff ((h.diff n i).mono ht) ((h.diff n j).mono ht) ((h.diff n k).mono ht)
      ((hu n).diff.mono ht) (fun z hz => (hn' x hx z hz).2.2.2)
  have ho (x) (hx : x ∈ sphere (0:ℂ) ρ) (z) (hz : z ∈ ball x d) : F z ≠ 0 ∧ F z ≠ 1 := by
    obtain ⟨hz',h1,h2,h3⟩ := hn' x hx z hz
    exact coord_avoids ((hu n).one z hz') ((hu n).ne j z hz') ((hu n).ne k z hz') h1 h2 h3
  obtain ⟨x,hx,h₁,h₂⟩ := hn
  have h0 : l*m ≤ ‖F x‖ ∧ ‖F x‖ ≤ L*M := by
    unfold F coord
    rw [norm_mul]
    exact ⟨mul_le_mul (hq x hx).1 h₁ hm.le (norm_nonneg _),
      mul_le_mul (hq x hx).2 h₂ (norm_nonneg _) ((norm_nonneg _).trans (hq x hx).2)⟩
  intro z hz
  have hh := hs F hf ho ⟨x,hx,h0⟩ z hz
  unfold F coord at hh
  rw [norm_mul] at hh
  rw [le_div_iff₀ hl,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hq z hz).1 (norm_nonneg _)).trans hh

theorem Moving.column_bound (h : Moving V W) (hv : ProperRows e V)
    (hu : ∀ n, Normalized (W n) (u n) i)
    (hp : 0 ≤ ρ) (hr : ρ < 1) (ha : a ∈ closedBall (0:ℂ) ρ)
    (he : det (rows V i a) (rows V j a) = 0)
    (hij : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0)
    (hik : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V k z) ≠ 0)
    (hjk : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V j z) (rows V k z) ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ z ∈ closedBall (0:ℂ) ρ, ‖u n z‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := h.second_bound hv hu hp hr ha he hij hik hjk
  obtain ⟨m,hm,hd⟩ := h.det_lower hp hr hij
  obtain ⟨_,X,_,hX,hi⟩ := h.row_bounds hv hp hr i
  obtain ⟨_,Y,_,hY,hj⟩ := h.row_bounds hv hp hr j
  have ht : closedBall (0:ℂ) ρ ⊆ D := closedBall_subset_ball hr
  refine ⟨(B*X+Y)/m,by positivity,?_⟩
  filter_upwards [hb,hd,hi,hj] with n h₁ h₂ h₃ h₄
  intro z hz
  refine disk_max ((hu n).diff.mono ht) (fun w hw => ?_) hz
  have hw' := sphere_subset_closedBall hw
  rw [le_div_iff₀ hm,mul_comm]
  exact (mul_le_mul_of_nonneg_right (h₂ w hw) (norm_nonneg _)).trans
    ((solve_bound _ (W n j w) _ ((hu n).one w (ht hw'))).trans
      (add_le_add (mul_le_mul (h₁ w hw) (h₃ w hw').2 (norm_nonneg _) hB.le) (h₄ w hw').2))

end Boundary12
