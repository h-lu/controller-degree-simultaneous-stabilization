module

public import Boundary12.ColumnCost
public import Boundary12.Radius
import Mathlib.Tactic.Linarith

/-! Integer witnesses for arbitrary strict polynomial witnesses, including
the empty tested family. This also applies to contractions with improper rows. -/

@[expose] public section
noncomputable section
open Polynomial Metric DiskIndex Set

namespace Boundary12

variable {ι : Type} [Finite ι] {W : ι → Row} {u : PairR}

theorem uniform_upper {X : Type} [NormedAddCommGroup X] {f : ι → ℂ → X}
    (hf : ∀ i, ContinuousOn (f i) E) :
    ∃ M : ℝ, ∀ i, ∀ z ∈ E, ‖f i z‖ ≤ M := by
  choose B hB using fun i => (isCompact_closedBall _ _).bddAbove_image (hf i).norm
  obtain ⟨M,hM⟩ := (finite_range B).bddAbove
  exact ⟨M,fun i z hz => (hB i (mem_image_of_mem _ hz)).trans (hM (mem_range_self i))⟩

theorem integer_of_avoids (e : ℝ) (hw : ∀ i, ContinuousOn (W i) E)
    (hn : ∀ i, ∀ z ∈ E, product (W i z) (values u z) ≠ 0) :
    ∃ v : PairZ, Works e W (toRealPair v) := by
  obtain ⟨U,hU⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image (values_cont u).norm.continuousOn
  obtain ⟨M,hM⟩ := uniform_upper hw
  have hc (i) : ContinuousOn (fun z => (product (W i z) (values u z))⁻¹) E :=
    (product_cont.comp_continuousOn ((hw i).prodMk (values_cont u).continuousOn)).inv₀ (hn i)
  obtain ⟨L,hL⟩ := uniform_upper hc
  let t : ℝ := max (max u.1.natDegree u.2.natDegree : ℕ) (max U (max M L))
  have ht : max U (max M L) ≤ Real.exp t :=
    (show max U (max M L) ≤ t from le_max_right _ _).trans
      (by linarith [Real.add_one_le_exp t])
  obtain ⟨hu,hml⟩ := max_le_iff.mp ht
  obtain ⟨hm,hl⟩ := max_le_iff.mp hml
  have hl' (i) (z) (hz : z ∈ E) : 1 ≤ Real.exp t * ‖product (W i z) (values u z)‖ := by
    rw [← div_le_iff₀ (norm_pos_iff.mpr (hn i z hz)),one_div,← norm_inv]
    exact (hL i z hz).trans hl
  obtain ⟨v,hv,_⟩ := integer_exponential (u := u) e (le_max_left _ _ : _ ≤ t)
    (fun z hz => (hU (mem_image_of_mem _ hz)).trans hu)
    (fun i z hz => (hM i z hz).trans hm) hl'
  exact ⟨v,hv⟩

theorem Works.integer {e : ℝ} (h : Works e W u) (hw : ∀ i, ContinuousOn (W i) E) :
    ∃ v : PairZ, Works e W (toRealPair v) :=
  integer_of_avoids e hw (u := u) (fun i z hz => h.2 i z (mem_closedBall_zero_iff.mp hz))

theorem Feasible.radial_integer {p : ℕ} {V : Fin p → PairR} {r R : ℝ}
    (h : Feasible V R) (hr : 0 < r) (hrR : r < R) (e : ℝ) :
    ∃ v : PairZ, Works e (radial V r) (toRealPair v) := by
  obtain ⟨u,hu⟩ := h.radial_works hr hrR e
  exact hu.integer fun i => (radial_cont _ _ i).continuousOn

end Boundary12
