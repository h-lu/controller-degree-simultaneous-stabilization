module

public import Boundary12.AnchorBound
import Mathlib.Tactic.Linarith

/-! The normalized compactness corollary. The bound uses one collision.
Hurwitz and the other partners prevent degeneration of the limit. -/

@[expose] public section
noncomputable section
open Set Metric Filter DiskIndex DiskBounds
open scoped Topology ComplexConjugate

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : ℕ → Fin p → Row} {i : Fin p}
  {e : ℝ} {u : ℕ → Row} {g : Row}

theorem Moving.montel (h : Moving V W) (hp : 3 ≤ p)
    (hv : ProperRows e V) (hd : DistinctPlants V)
    (hi : Partner V i) (hu : ∀ n, Normalized (W n) (u n) i) :
    ∃ g : Row, DifferentiableOn ℂ g D ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) g atTop D := by
  obtain ⟨j,hj,a,ha,he⟩ := hi
  obtain ⟨k,hik,hjk⟩ := third_index hp (Ne.symm hj)
  apply OAI.Release061.montel_expanding_domains isOpen_ball
  intro x hx
  obtain ⟨ρ,hρ,hρ',ho⟩ := ordinary_circle hd (max_lt ha (zero_disk.mp hx))
  obtain ⟨ha',hx'⟩ := max_lt_iff.mp hρ
  have hρ0 := (norm_nonneg a).trans ha'.le
  obtain ⟨B,hB,hb⟩ := h.column_bound hv hu hρ0 hρ' (mem_closedBall_zero_iff.mpr ha'.le)
    (show det (rows V i a) (rows V j a) = 0 by rw [det_swap,he,neg_zero])
    (ho i j hj.symm) (ho i k hik) (ho j k hjk)
  have ht : ball x (ρ - ‖x‖) ⊆ closedBall (0:ℂ) ρ :=
    (ball_subset_ball' (by rw [dist_zero_right,sub_add_cancel] : ρ - ‖x‖ + dist x 0 ≤ ρ)).trans
      ball_subset_closedBall
  have hs := ht.trans (closedBall_subset_ball hρ')
  exact ⟨ρ - ‖x‖,sub_pos.mpr hx',B,hB,hs,hb.mono fun n hn =>
    ⟨(hu n).diff.mono hs,fun y hy => hn y (ht hy)⟩⟩

theorem conj_disk {z : ℂ} (h : z ∈ D) : conj z ∈ D := by
  rwa [zero_disk,Complex.norm_conj,← zero_disk]

theorem Moving.normal_limit (h : Moving V W)
    (hv : ProperRows e V) (hd : DistinctPlants V) (hp : ∀ i, Partner V i)
    (hu : ∀ n, Normalized (W n) (u n) i)
    (hg : DifferentiableOn ℂ g D) (hl : JointOn u g D) : Normalized (rows V) g i := by
  have one (z) (hz : z ∈ D) : product (rows V i z) (g z) = 1 := by
    have hlim := (joint_product (h.lim i) hl).at_point hz
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hu n).one z hz).symm))
  refine ⟨hg,?_,one,?_⟩
  · intro z hz
    have h₁ := hl.at_point (conj_disk hz)
    have h₂ := hl.at_point hz
    exact tendsto_nhds_unique h₁ ((h₂.fst_nhds.star.prodMk_nhds h₂.snd_nhds.star).congr'
      (Eventually.of_forall fun n => ((hu n).symm z hz).symm))
  · have hz (j : Fin p) (a) (ha : a ∈ D) (he : product (rows V j a) (g a) = 0) :
        ∀ z ∈ D, product (rows V j z) (g z) = 0 := by
      exact (joint_product (h.lim j) hl).hurwitz isOpen_ball (convex_ball _ _).isPreconnected
        (product_diff (values_diff _).differentiableOn hg)
        (fun n => product_diff (h.diff n j) (hu n).diff) (fun n => (hu n).ne j) ha he
    intro j a ha he
    have hj := hz j a ha he
    obtain ⟨k,hkj,b,hb,hcol⟩ := hp j
    have hb' := zero_disk.mpr hb
    have hk : product (rows V k b) (g b) = 0 := by
      have hc := collision_norm (u := g b) hcol
      rw [hj b hb',norm_zero,zero_mul] at hc
      exact norm_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_right
        (norm_ne_zero_iff.mpr (row_ne_zero hv j b)))
    obtain ⟨r,hr,hr',ho⟩ := ordinary_circle hd zero_lt_one
    let z := circleMap 0 r 0
    have hs : z ∈ sphere (0:ℂ) r := circleMap_mem_sphere _ hr.le _
    have hD : z ∈ D := closedBall_subset_ball hr' (sphere_subset_closedBall hs)
    have heq := det_product (rows V k z) (rows V j z) (rows V i z) (g z)
    rw [one z hD,hj z hD,hz k b hb' hk z hD,mul_one,mul_zero,mul_zero,sub_zero] at heq
    exact ho k j hkj z hs heq

theorem Moving.compactness (h : Moving V W) (hp : 3 ≤ p)
    (hv : ProperRows e V) (hd : DistinctPlants V) (hV : ∀ i, Partner V i)
    (hu : ∀ n, Normalized (W n) (u n) i) :
    ∃ g : Row, Normalized (rows V) g i ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) g atTop D := by
  obtain ⟨g,hg,φ,hφ,hl⟩ := h.montel hp hv hd (hV i) hu
  have h' : Moving V (fun n => W (φ n)) :=
    ⟨fun n => h.diff (φ n),fun j => (h.lim j).subseq hφ⟩
  exact ⟨g,h'.normal_limit hv hd hV (fun n => hu (φ n)) hg
    (joint_limit isOpen_ball hg.continuousOn hl),φ,hφ,hl⟩

end Boundary12
