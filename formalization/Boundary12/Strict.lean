module

public import Boundary12.Taylor
import Mathlib.Tactic.Linarith

/-! Strict columns give proper polynomial controllers, also after radial contraction.
The admissibility of the dilated rows is not required in this argument. -/

@[expose] public section
noncomputable section
open DiskIndex Metric Set Polynomial
open scoped Topology ComplexConjugate

namespace Boundary12

variable {ι : Type} [Finite ι] {W : ι → Row}

theorem product_cont : Continuous (fun a : (ℂ × ℂ) × (ℂ × ℂ) => product a.1 a.2) := by
  unfold product
  fun_prop

/-- A common perturbation tolerance follows from compactness of the graph. -/
theorem tube {u : Row} (hw : ∀ i, Continuous (W i))
    (hc : ContinuousOn u E) (hu : ∀ i, ∀ z ∈ E, product (W i z) (u z) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ E, ∀ b, dist b (u z) < δ → ∀ i, product (W i z) b ≠ 0 := by
  let S := ⋂ i, {p : ℂ × (ℂ × ℂ) | product (W i p.1) p.2 ≠ 0}
  have hop : IsOpen S := by
    refine isOpen_iInter_of_finite fun i => isOpen_ne_fun ?_ continuous_const
    exact product_cont.comp (((hw i).comp continuous_fst).prodMk continuous_snd)
  have hK := (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn (continuousOn_id.prodMk hc)
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hop
    (image_subset_iff.mpr (fun z hz => mem_iInter.mpr fun i => hu i z hz))
  refine ⟨δ,hδ,fun z hz b hb i => ?_⟩
  have h : (z,b) ∈ S := hsub (mem_thickening_iff.mpr
    ⟨(z,u z), mem_image_of_mem _ hz, by rw [Prod.dist_eq]; exact max_lt (by simpa using hδ) hb⟩)
  exact mem_iInter.mp h i

/-- Open-disk analyticity with a strict radius margin suffices for the
closed-disk column test, with an arbitrary prescribed infinity point. -/
theorem polynomial_of_strict (e : ℝ) {u : Row} {R : ℝ} (hr : 1 < R)
    (hw : ∀ i, Continuous (W i)) (hu : DifferentiableOn ℂ u (ball 0 R))
    (hs : ∀ z ∈ E, u (conj z) = (conj (u z).1, conj (u z).2))
    (hn : ∀ i, ∀ z ∈ E, product (W i z) (u z) ≠ 0) :
    ∃ v : PairR, Works e W v := by
  obtain ⟨δ,hδ,ht⟩ := tube hw (hu.continuousOn.mono (closedBall_subset_ball hr)) hn
  obtain ⟨Y,hY,hY'⟩ := proper_approx hr hu.fst (fun z hz => congrArg Prod.fst (hs z hz)) hδ e
  obtain ⟨X,hX⟩ := real_approx hr hu.snd (fun z hz => congrArg Prod.snd (hs z hz)) hδ
  refine ⟨(Y,X),hY,fun i z hz => ?_⟩
  have hz' := mem_closedBall_zero_iff.mpr hz
  exact ht z hz' _ (by rw [Prod.dist_eq]; exact max_lt (hY' z hz') (hX z hz')) i

theorem proper_of_polynomial (e : ℝ) (hw : ∀ i, Continuous (W i))
    (v : PairR) (hn : ∀ i, ∀ z ∈ E, product (W i z) (values v z) ≠ 0) :
    ∃ u : PairR, Works e W u :=
  polynomial_of_strict e (show (1:ℝ) < 2 by norm_num) hw (values_diff v).differentiableOn
    (fun _ _ => by simp [values]) hn

variable {p : ℕ} {V : Fin p → PairR} {R r : ℝ}

theorem Feasible.mono (h : Feasible V R) (hr : r ≤ R) : Feasible V r := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u, hu.mono (fun _ hz => lt_of_lt_of_le hz hr), fun z hz => h z (hz.trans_le hr)⟩

theorem Feasible.works (h : Feasible V R) (hr : 1 < R) (e : ℝ) :
    ∃ u : PairR, Works e (rows V) u := by
  obtain ⟨u,hu,h⟩ := h
  have hd (z) (hz : z ∈ E) := h z ((mem_closedBall_zero_iff.mp hz).trans_lt hr)
  exact polynomial_of_strict e hr (fun _ => values_cont _)
    (hu.mono fun _ hz => mem_ball_zero_iff.mp hz)
    (fun z hz => (hd z hz).1) (fun i z hz => (hd z hz).2 i)

theorem radial_cont (V : Fin p → PairR) (r : ℝ) (i : Fin p) : Continuous (radial V r i) :=
  (values_cont _).comp (continuous_const.mul continuous_id)

theorem Feasible.radial_works (h : Feasible V R) (hr : 0 < r) (hrR : r < R) (e : ℝ) :
    ∃ u : PairR, Works e (radial V r) u := by
  obtain ⟨u,hu,h⟩ := h
  have hr' : 1 < R/r := (one_lt_div hr).mpr hrR
  have hmap : MapsTo (fun z : ℂ => r * z) (ball 0 (R/r)) {z : ℂ | ‖z‖ < R} := by
    intro z hz
    change ‖(r : ℂ) * z‖ < R
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_comm]
    exact (lt_div_iff₀ hr).mp (mem_ball_zero_iff.mp hz)
  have hd (z) (hz : z ∈ E) := h _ (hmap (closedBall_subset_ball hr' hz))
  apply polynomial_of_strict e hr' (radial_cont V r)
    (hu.comp (show DifferentiableOn ℂ (fun z : ℂ => r * z) _ by fun_prop) hmap)
  · intro z hz
    simpa only [Function.comp_apply,map_mul,Complex.conj_ofReal] using (hd z hz).1
  · exact fun i z hz => (hd z hz).2 i

/-- A real polynomial witness satisfying (1.1) persists on a larger disk. -/
theorem Works.larger {e : ℝ} {u : PairR} (hu : Works e (rows V) u) :
    ∃ R : ℝ, 1 < R ∧ Feasible V R := by
  let S := ⋂ i, {z | product (rows V i z) (values u z) ≠ 0}
  have hop : IsOpen S := by
    refine isOpen_iInter_of_finite fun i => isOpen_ne_fun ?_ continuous_const
    exact product_cont.comp ((values_cont (V i)).prodMk (values_cont u))
  have hsub : E ⊆ S := fun z hz => mem_iInter.mpr fun i => hu.2 i z (mem_closedBall_zero_iff.mp hz)
  obtain ⟨δ,hδ,hd⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hop hsub
  rw [thickening_closedBall hδ zero_le_one] at hd
  refine ⟨δ + 1,by linarith,values u,(values_diff _).differentiableOn,?_⟩
  intro z hz
  exact ⟨by simp [values],mem_iInter.mp (hd (mem_ball_zero_iff.mpr hz))⟩

end Boundary12
