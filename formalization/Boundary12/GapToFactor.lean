module

public import Boundary12.Normalize
import Mathlib.Tactic.Linarith

/-! Local comparison in the other direction, with the full set of columns preserved. -/

@[expose] public section
noncomputable section
open Set DiskIndex Metric

namespace Boundary12

variable {e : ℝ} {p : ℕ} {V : Fin p → PairR} {W U : Fin p → Row}

theorem nu_congr (h : ∀ u, Works e W u ↔ Works e U u) : nu e W = nu e U := by
  unfold nu
  congr 1
  ext x
  simp only [mem_ofPred_eq,h]

theorem normalize_one (he : (e : ℂ) ∈ E) {v : PairR} (hv : IsCoprime v.1 v.2)
    (he' : v.1.eval e ≠ 0) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ w : Row, Admissible e w → gap (values v) w < δ →
      ∃ u : Row, Admissible e u ∧ factorDist (values v) u ≤ B * gap (values v) w ∧
        ∀ z ∈ E, ∀ b, product (u z) b ≠ 0 ↔ product (w z) b ≠ 0 := by
  obtain ⟨c,hc⟩ := bezout hv
  obtain ⟨δ,B,hδ,hB,h⟩ := normalized_on_circle (polynomial_admissible hv he') hc
  refine ⟨δ,2*B,hδ,by positivity,fun w hw hg => ?_⟩
  obtain ⟨hn,hb⟩ := h w hw hg
  have ha := hw.normalize he hn
  refine ⟨normalize w c,ha,factor_le_of_bound ?_,fun z hz b => ?_⟩
  · intro z hz
    have hm := disk_max (ha.diff.sub (values_diff v).differentiableOn) hb hz
    rw [Prod.norm_def,max_le_iff] at hm
    refine (length_le_sum _).trans ((add_le_add hm.1 hm.2).trans ?_)
    rw [← two_mul,← mul_assoc]
  · unfold normalize
    rw [normalized_product,mul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero (hn z hz))

variable [NeZero p]

theorem max_factor_of_gap (he : (e : ℂ) ∈ E) (hv : ProperRows e V) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ W, Ambient e W → maxDist gap (rows V) W < δ →
      ∃ U, Ambient e U ∧ nu e U = nu e W ∧
        maxDist factorDist (rows V) U ≤ B * maxDist gap (rows V) W := by
  choose δ B hδ hB h using fun i => normalize_one he (hv i).1 (hv i).2
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ B Finset.univ_nonempty
  refine ⟨δ j,B k,hδ j,hB k,fun W hw hg => ?_⟩
  choose U ha hf hn using fun i => h i (W i) (hw i) ((dist_le_max gap (rows V) W i).trans_lt
    (hg.trans_le (hj i (Finset.mem_univ i))))
  refine ⟨U,ha,nu_congr ?_,max_le_bound fun i => (hf i).trans ?_⟩
  · intro u
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun z =>
      forall_congr' fun hz => hn i z (mem_closedBall_zero_iff.mpr hz) (values u z)
  · exact mul_le_mul (hk i (Finset.mem_univ i)) (dist_le_max gap (rows V) W i)
      (gap_nonneg (ambient_rows hv i) (hw i)) (hB k).le

theorem Boundary.factor_approx (h : Boundary e (rows V))
    (he : (e : ℂ) ∈ E) (hv : ProperRows e V) :
    ∀ ε : ℝ, 0 < ε → ∃ W ∈ S e p, maxDist factorDist (rows V) W < ε := by
  obtain ⟨δ,B,hδ,hB,hc⟩ := max_factor_of_gap he hv
  intro ε hε
  obtain ⟨W,hw,hg⟩ := (h.2 (min δ (ε/B)) (by positivity)).1
  obtain ⟨hg',hg''⟩ := lt_min_iff.mp hg
  obtain ⟨U,ha,hν,hf⟩ := hc W hw.1 hg'
  refine ⟨U,(mem_stabilizable ha).mpr (hν.symm ▸ (mem_stabilizable hw.1).mp hw),hf.trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hB).mp hg''

end Boundary12
