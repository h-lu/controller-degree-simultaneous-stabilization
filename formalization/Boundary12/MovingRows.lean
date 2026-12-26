module

public import Boundary12.AnchorAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Holomorphic rows on the unit disk and the scalar omitted-value coordinate. -/

@[expose] public section
noncomputable section
open Set Metric Filter DiskIndex DiskBounds
open scoped Topology ComplexConjugate

namespace Boundary12

variable {p : ℕ}

structure Moving (V : Fin p → PairR) (W : ℕ → Fin p → Row) : Prop where
  diff : ∀ n i, DifferentiableOn ℂ (W n i) D
  lim : ∀ i, JointOn (fun n => W n i) (rows V i) D

structure Normalized (W : Fin p → Row) (u : Row) (j : Fin p) : Prop where
  diff : DifferentiableOn ℂ u D
  symm : ∀ z ∈ D, u (conj z) = (conj (u z).1,conj (u z).2)
  one : ∀ z ∈ D, product (W j z) (u z) = 1
  ne : ∀ i, ∀ z ∈ D, product (W i z) (u z) ≠ 0

def ratio (a b c : ℂ × ℂ) := det a c / det b c

def coord (a b c u : ℂ × ℂ) := ratio a b c * product b u

theorem coord_avoids {a b c u : ℂ × ℂ}
    (ha : product a u = 1) (hb : product b u ≠ 0) (hc : product c u ≠ 0)
    (hab : det a b ≠ 0) (hac : det a c ≠ 0) (hbc : det b c ≠ 0) :
    coord a b c u ≠ 0 ∧ coord a b c u ≠ 1 := by
  refine ⟨mul_ne_zero (div_ne_zero hac hbc) hb,fun h => ?_⟩
  apply mul_ne_zero hab hc
  unfold coord ratio at h
  rw [div_mul_eq_mul_div,div_eq_iff hbc,one_mul] at h
  rw [det_product,ha,mul_one,h,sub_self]

theorem coord_diff {s : Set ℂ} {a b c u : Row} (ha : DifferentiableOn ℂ a s)
    (hb : DifferentiableOn ℂ b s) (hc : DifferentiableOn ℂ c s)
    (hu : DifferentiableOn ℂ u s) (hbc : ∀ z ∈ s, det (b z) (c z) ≠ 0) :
    DifferentiableOn ℂ (fun z => coord (a z) (b z) (c z) (u z)) s :=
  ((det_diff ha hc).div (det_diff hb hc) hbc).mul (product_diff hb hu)

variable {V : Fin p → PairR} {W : ℕ → Fin p → Row} {i j k : Fin p} {ρ : ℝ}

theorem Moving.ratio_bounds (h : Moving V W) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hik : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V k z) ≠ 0)
    (hjk : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V j z) (rows V k z) ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ n in atTop, ∀ z ∈ sphere (0:ℂ) ρ,
      m ≤ ‖ratio (W n i z) (W n j z) (W n k z)‖ ∧
      ‖ratio (W n i z) (W n j z) (W n k z)‖ ≤ M := by
  have hs : sphere (0:ℂ) ρ ⊆ D := sphere_subset_closedBall.trans (closedBall_subset_ball hr)
  have hh : JointOn (fun n z => ratio (W n i z) (W n j z) (W n k z))
      (fun z => ratio (rows V i z) (rows V j z) (rows V k z)) (sphere 0 ρ) := by
    intro z hz
    exact (joint_det (h.lim i) (h.lim k) z (hs hz)).div
      (joint_det (h.lim j) (h.lim k) z (hs hz)) (hjk z hz)
  have hc (i) : DifferentiableOn ℂ (rows V i) (sphere 0 ρ) := (values_diff _).differentiableOn
  exact hh.bounds (((det_diff (hc i) (hc k)).div (det_diff (hc j) (hc k)) hjk).continuousOn)
    (isCompact_sphere _ _) ⟨_,circleMap_mem_sphere _ hp 0⟩ Subset.rfl (fun z hz =>
      div_ne_zero (hik z hz) (hjk z hz))

theorem Moving.collar (h : Moving V W) (hr : ρ < 1)
    (hij : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0)
    (hik : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V k z) ≠ 0)
    (hjk : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V j z) (rows V k z) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ x ∈ sphere (0:ℂ) ρ, ∀ z ∈ ball x d,
      z ∈ D ∧ det (W n i z) (W n j z) ≠ 0 ∧ det (W n i z) (W n k z) ≠ 0 ∧
        det (W n j z) (W n k z) ≠ 0 := by
  refine DiskBounds.collar (isCompact_sphere _ _) (fun z hz => ?_)
  have hs : z ∈ D := closedBall_subset_ball hr (sphere_subset_closedBall hz)
  exact (tendsto_snd.eventually (eventually_mem_set.mpr (isOpen_ball.mem_nhds hs))).and
    (((joint_det (h.lim i) (h.lim j) z hs).eventually_ne (hij z hz)).and
      (((joint_det (h.lim i) (h.lim k) z hs).eventually_ne (hik z hz)).and
       ((joint_det (h.lim j) (h.lim k) z hs).eventually_ne (hjk z hz))))

theorem Moving.row_bounds (h : Moving V W) {e : ℝ} (hv : ProperRows e V)
    (hp : 0 ≤ ρ) (hr : ρ < 1) (i : Fin p) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ n in atTop, ∀ z ∈ closedBall (0:ℂ) ρ,
      m ≤ ‖W n i z‖ ∧ ‖W n i z‖ ≤ M :=
  (h.lim i).bounds (values_cont _).continuousOn (isCompact_closedBall _ _)
    ⟨_,mem_closedBall_self hp⟩ (closedBall_subset_ball hr) (fun z _ => row_ne_zero hv i z)

theorem Moving.det_lower (h : Moving V W) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hij : ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, ∀ z ∈ sphere (0:ℂ) ρ,
      m ≤ ‖det (W n i z) (W n j z)‖ := by
  have hd (j) : DifferentiableOn ℂ (rows V j) D := (values_diff _).differentiableOn
  obtain ⟨m,_,hm,_,hb⟩ := (joint_det (h.lim i) (h.lim j)).bounds
    (det_diff (hd i) (hd j)).continuousOn (isCompact_sphere _ _)
    ⟨_,circleMap_mem_sphere _ hp 0⟩ (sphere_subset_closedBall.trans (closedBall_subset_ball hr)) hij
  exact ⟨m,hm,hb.mono fun _ hn z hz => (hn z hz).1⟩

end Boundary12
