module

public import Boundary12.Strict
public import Boundary12.Openness

/-! The extended minimum and the strict side of the feasible radius. -/

@[expose] public section
noncomputable section
open DiskIndex Metric Set
open scoped ENNReal

namespace Boundary12

variable {p : ℕ} {e R r : ℝ} {V : Fin p → PairR} {W : Fin p → Row}

theorem Works.nu_le {u : PairR} (hu : Works e W u) :
    nu e W ≤ ((max u.1.natDegree u.2.natDegree : ℕ) : ℕ∞) :=
  sInf_le ⟨u,hu,rfl⟩

theorem Works.nu_lt_top {u : PairR} (hu : Works e W u) : nu e W < ⊤ :=
  hu.nu_le.trans_lt (ENat.natCast_lt_top _)

theorem nu_attained (h : nu e W < ⊤) :
    ∃ u : PairR, Works e W u ∧ nu e W = ((max u.1.natDegree u.2.natDegree : ℕ) : ℕ∞) := by
  let A : Set ℕ∞ := {m | ∃ u : PairR, Works e W u ∧ m = ↑(max u.1.natDegree u.2.natDegree)}
  have ha : A.Nonempty := by
    by_contra he
    change sInf A < ⊤ at h
    rw [Set.not_nonempty_iff_eq_empty.mp he, sInf_empty] at h
    exact lt_irrefl _ h
  exact csInf_mem ha

theorem nu_le_iff {n : ℕ} : nu e W ≤ (n : ℕ∞) ↔
    ∃ u : PairR, Works e W u ∧ max u.1.natDegree u.2.natDegree ≤ n := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := nu_attained (h.trans_lt (ENat.natCast_lt_top _))
    exact ⟨u,hu,ENat.natCast_le_natCast.mp (he ▸ h)⟩
  · rintro ⟨u,hu,hle⟩
    exact hu.nu_le.trans (ENat.natCast_le_natCast.mpr hle)

theorem nu_finite : nu e W < ⊤ ↔ ∃ u : PairR, Works e W u :=
  ⟨fun h => (nu_attained h).imp (fun _ h' => h'.1),fun ⟨_,hu⟩ => hu.nu_lt_top⟩

theorem mem_stabilizable (hw : Ambient e W) : W ∈ S e p ↔ nu e W < ⊤ :=
  ⟨fun h => nu_finite.mpr h.2,fun h => ⟨hw,nu_finite.mp h⟩⟩

theorem Feasible.radius_ge (h : Feasible V R) (hR : 0 < R) :
    ENNReal.ofReal R ≤ radius V := le_sSup (mem_insert_of_mem _ ⟨R,⟨hR,h⟩,rfl⟩)

theorem below_radius (h : ENNReal.ofReal r < radius V) :
    ∃ R : ℝ, r < R ∧ Feasible V R := by
  obtain ⟨a,ha,ht⟩ := lt_sSup_iff.mp h
  rcases mem_insert_iff.mp ha with h0|⟨R,⟨_,hR⟩,rfl⟩
  · exact False.elim (not_lt_of_ge (show 0 ≤ ENNReal.ofReal r from bot_le) (h0 ▸ ht))
  · exact ⟨R,lt_of_not_ge (fun hn => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hn)) ht),hR⟩

theorem radial_works_of_radius (h : 1 ≤ radius V) (hr : 0 < r) (hl : r < 1) (e : ℝ) :
    ∃ u : PairR, Works e (radial V r) u := by
  obtain ⟨R,hR,hf⟩ := below_radius ((ENNReal.ofReal_lt_one.mpr hl).trans_le h)
  exact hf.radial_works hr hR e

/-- Strict inequality of the extended radius is equivalent to a finite minimum.
No separation, collision or distinctness input is needed. -/
theorem nu_lt_top_iff_radius_gt (e : ℝ) (V : Fin p → PairR) :
    nu e (rows V) < ⊤ ↔ 1 < radius V := by
  rw [nu_finite]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨R,hr,hf⟩ := hu.larger
    exact (ENNReal.one_lt_ofReal.mpr hr).trans_le (hf.radius_ge (zero_lt_one.trans hr))
  · intro h
    obtain ⟨R,hr,hf⟩ := below_radius (r := 1) (by simpa using h : ENNReal.ofReal 1 < radius V)
    exact hf.works hr e

theorem nu_top_iff_radius_le (e : ℝ) (V : Fin p → PairR) :
    nu e (rows V) = ⊤ ↔ radius V ≤ 1 := by
  rw [← not_lt, ← nu_lt_top_iff_radius_gt e, not_lt, top_le_iff]

theorem stabilizable_iff_radius_gt (hp : ProperRows e V) :
    rows V ∈ S e p ↔ 1 < radius V :=
  (mem_stabilizable (ambient_rows hp)).trans (nu_lt_top_iff_radius_gt _ _)

theorem Critical.radius_eq (h : Critical e V) : radius V = 1 := by
  refine le_antisymm ((nu_top_iff_radius_le e V).mp h.2) ?_
  simpa using h.1.radius_ge zero_lt_one

theorem Boundary.not_stabilizable [NeZero p] (h : Boundary e W) : W ∉ S e p := by
  intro hs
  obtain ⟨ε,hε,ho⟩ := open_stabilizable e p W hs
  obtain ⟨U,hu,hn,hd⟩ := (h.2 ε hε).2
  exact hn (ho U hu hd)

theorem Boundary.nu_top [NeZero p] (h : Boundary e W) : nu e W = ⊤ :=
  eq_top_iff.mpr (not_lt.mp (fun hn => h.not_stabilizable ((mem_stabilizable h.1).mpr hn)))

theorem Boundary.radius_le [NeZero p] (h : Boundary e (rows V)) :
    radius V ≤ 1 := (nu_top_iff_radius_le e V).mp h.nu_top

end Boundary12
