module

public import Boundary12.Radius
import Mathlib.Tactic.Linarith

/-! The factor distance controls the gap with a constant depending only on
the reference representative. No degree bound occurs on the other row. -/

@[expose] public section
noncomputable section
open Metric DiskIndex Set

namespace Boundary12

variable {e : ℝ} {v w : Row}

theorem gap_le_one (hv : Admissible e v) (hw : Admissible e w) : gap v w ≤ 1 := by
  by_cases ht : PassesGapTest v w
  · refine gap_le_of_bound ht (fun z hz => ?_)
    have ha := sphere_subset_closedBall hz
    exact (div_le_one (mul_pos (hv.length_pos ha) (hw.length_pos ha))).mpr (det_le _ _)
  · rw [gap, ite_eq_right ht]

theorem factor_nonneg {v w : Row} (hv : ContinuousOn v E) (hw : ContinuousOn w E) :
    0 ≤ factorDist v w :=
  (length_nonneg _).trans (length_le_factor hv hw (show (0:ℂ) ∈ E by simp [E]))

theorem passes_of_factor (hv : Admissible e v) (hw : Admissible e w)
    (h : ∀ z ∈ T, factorDist v w < length₂ (v z)) : PassesGapTest v w := by
  have he (z) (hz : z ∈ T) :
      ‖pairing v w z - pairing v v z‖ < ‖pairing v v z‖ := by
    have heq : pairing v w z - pairing v v z = gram (v z) (w z - v z) := by
      simp only [gram,pairing,Prod.fst_sub,Prod.snd_sub]
      ring
    have hlen := hv.length_pos (sphere_subset_closedBall hz)
    rw [heq]
    refine (gram_le _ _).trans_lt ?_
    change _ < ‖gram (v z) (v z)‖
    rw [gram_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_lt_mul_of_pos_left ((length_le_factor hv.cont hw.cont
      (sphere_subset_closedBall hz)).trans_lt (h z hz)) hlen
  refine passes_of_inc (fun z hz hn => ?_) ?_
  · have hb := he z hz
    rw [hn,zero_sub,norm_neg] at hb
    exact lt_irrefl _ hb
  · exact (inc_zero_of_disk (gram_cont hv.cont hv.cont) (fun _ => hv.self_pairing_ne)).perturb
      ((gram_cont hv.cont hw.cont).mono sphere_subset_closedBall) he

theorem gap_le_factor_div (hv : Admissible e v) (hw : Admissible e w)
    {m : ℝ} (hm : 0 < m) (hb : ∀ z ∈ T, m ≤ length₂ (v z)) :
    gap v w ≤ factorDist v w / m := by
  rcases lt_or_ge (factorDist v w) m with h|h
  · refine gap_le_of_bound (passes_of_factor hv hw (fun z hz => h.trans_le (hb z hz))) ?_
    intro z hz
    have ha := sphere_subset_closedBall hz
    have he : det (v z) (w z) = det (v z - w z) (w z) := by
      simp only [det, Prod.fst_sub,Prod.snd_sub]
      ring
    have hl : length₂ (v z - w z) = length₂ (w z - v z) := by
      simp only [length₂,Prod.fst_sub,Prod.snd_sub,norm_sub_rev (v z).1,norm_sub_rev (v z).2]
    rw [he, div_le_iff₀ (mul_pos (hv.length_pos ha) (hw.length_pos ha)), ← mul_assoc]
    apply (det_le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (hw.length_pos ha).le
    rw [hl]
    refine (length_le_factor hv.cont hw.cont ha).trans ?_
    exact (div_mul_cancel₀ _ hm.ne').symm.le.trans (mul_le_mul_of_nonneg_left (hb z hz)
      (div_nonneg (factor_nonneg hv.cont hw.cont) hm.le))
  · exact (gap_le_one hv hw).trans ((one_le_div hm).mpr h)

variable {p : ℕ} [NeZero p] {V W : Fin p → Row}

theorem uniform_length (hv : Ambient e V) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, ∀ z ∈ E, m ≤ length₂ (V i z) := by
  choose x hx hmin using fun i => (isCompact_closedBall _ _).exists_isMinOn
    (show E.Nonempty from ⟨0,by simp [E]⟩) (length_cont.comp_continuousOn (hv i).cont)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => length₂ (V i (x i)))
    Finset.univ_nonempty
  exact ⟨_,(hv i).length_pos (hx i), fun j _ hz =>
    (hi j (Finset.mem_univ j)).trans (hmin j hz)⟩

theorem max_gap_le_factor (hv : Ambient e V) :
    ∃ m : ℝ, 0 < m ∧ ∀ W : Fin p → Row, Ambient e W →
      maxDist gap V W ≤ maxDist factorDist V W / m := by
  obtain ⟨m,hm,hmin⟩ := uniform_length hv
  refine ⟨m,hm,fun W hw => max_le_bound fun i => ?_⟩
  exact (gap_le_factor_div (hv i) (hw i) hm (fun z hz =>
    hmin i z (sphere_subset_closedBall hz))).trans
      (div_le_div_of_nonneg_right (dist_le_max _ V W i) hm.le)

theorem max_factor_nonneg (hv : Ambient e V) (hw : Ambient e W) :
    0 ≤ maxDist factorDist V W := by
  let i : Fin p := 0
  exact (factor_nonneg (hv i).cont (hw i).cont).trans (dist_le_max _ _ _ i)

theorem max_gap_nonneg (hv : Ambient e V) (hw : Ambient e W) :
    0 ≤ maxDist gap V W := by
  let i : Fin p := 0
  exact (gap_nonneg (hv i) (hw i)).trans (dist_le_max _ _ _ i)

theorem max_factor_self (hv : Ambient e V) : maxDist factorDist V V = 0 := by
  refine le_antisymm (max_le_bound fun i => factor_le_of_bound fun z _ => ?_)
    (max_factor_nonneg hv hv)
  simp [length₂]

theorem max_gap_self (hv : Ambient e V) : maxDist gap V V = 0 := by
  obtain ⟨_,_,hb⟩ := max_gap_le_factor hv
  exact le_antisymm (by simpa [max_factor_self hv] using hb V hv) (max_gap_nonneg hv hv)

end Boundary12
