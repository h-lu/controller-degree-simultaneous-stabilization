module

public import Boundary12.PairExtension
public import Mathlib.Data.Set.Card

/-! Strict subfamilies having at most two rows or an isolated row.
In particular these cover every proper subfamily of a triple. -/

@[expose] public section
noncomputable section
open Set Metric DiskIndex

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e : ℝ} {I : Set (Fin p)}

theorem single_works (hv : ProperRows e V) (h : I.ncard ≤ 1) :
    ∃ u : PairR, Works e (fun i : I => rows V i.val) u := by
  rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨(1,0),by simp,fun j => False.elim j.2⟩
  obtain ⟨c,hc⟩ := bezout (hv i).1
  refine proper_of_polynomial e (fun _ => values_cont _) c ?_
  intro j z _
  rw [ncard_le_one_iff_subsingleton.mp h j.2 hi]
  exact (hc z).trans_ne one_ne_zero

theorem pair_works (hv : ProperRows e V) (hd : DistinctPlants V) (hs : Separated V)
    (hf : Feasible V 1) (h : I.ncard ≤ 2) :
    ∃ u : PairR, Works e (fun i : I => rows V i.val) u := by
  rcases h.lt_or_eq with hl|he
  · exact single_works hv (by omega)
  obtain ⟨i,j,hij,hI⟩ := ncard_eq_two.mp he
  subst I
  obtain ⟨R,hR,v,hv',hc,hn⟩ := extend_products hv hd hs hf hij
  refine polynomial_of_strict e hR (fun _ => values_cont _) hv' hc ?_
  intro k z hz
  have hk := k.property
  rw [mem_insert_iff,mem_singleton_iff] at hk
  rcases hk with h|h
  · rw [h]; exact (hn z hz).1.trans_ne one_ne_zero
  · rw [h]; exact (hn z hz).2

theorem isolated_works (hv : ProperRows e V) (hs : Separated V) (j : I)
    (hj : ∀ i ∈ I, i ≠ j.val → ∀ z ∈ D, det (rows V i z) (rows V j.val z) ≠ 0) :
    ∃ u : PairR, Works e (fun i : I => rows V i.val) u := by
  classical
  let f : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let W := fun k => V (f.symm k).val
  have hw : ProperRows e W := fun k => hv (f.symm k).val
  obtain ⟨v,hv'⟩ := unpaired_column hw (f j) (isCompact_closedBall 0 1)
  refine proper_of_polynomial e (fun _ => values_cont _) v ?_
  intro i z hz
  have h (k) (hk : k ≠ f j) : det (rows W k z) (rows W (f j) z) ≠ 0 := by
    have hne : (f.symm k).val ≠ j.val := fun he => hk
      (by rw [← Subtype.ext he,f.apply_symm_apply])
    change det (rows V (f.symm k).val z) (rows V (f.symm (f j)).val z) ≠ 0
    rw [f.symm_apply_apply]
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hl|he
    · exact hj _ (f.symm k).property hne z (zero_disk.mpr hl)
    · exact hs _ _ hne z he
  simpa only [rows,W,f.symm_apply_apply] using hv' z hz h (f i)

theorem triple_subfamilies {V : Fin 3 → PairR} (hv : ProperRows e V) (hd : DistinctPlants V)
    (he : e = 0 ∨ e = 1) (hb : Boundary e (rows V)) (hs : Separated V) :
    AllProperSubfamilies e V := by
  intro I hI
  have hn := ncard_lt_ncard hI
  rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at hn
  exact pair_works hv hd hs (hb.critical le_rfl (infinity_mem he) hv hd).1 (by omega)

end Boundary12
