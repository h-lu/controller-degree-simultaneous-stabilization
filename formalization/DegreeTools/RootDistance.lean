module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-! Uniform polynomial estimates from distances to individual roots.
All multiplicities are counted. Roots on the unit circle are allowed. -/

@[expose] public section
noncomputable section
open Polynomial Set

namespace DiskBounds

variable {P : ℂ[X]} {z : ℂ} {t : ℝ}

theorem root_product (s : Multiset ℂ) (ht : 0 ≤ t)
    (h : ∀ a ∈ s, t ≤ ‖z - a‖) :
    t^s.card ≤ ‖(s.map fun a => z-a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (h _ (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (by positivity) (norm_nonneg _)

theorem eval_lower (hp : P ≠ 0) (ht : 0 ≤ t)
    (h : ∀ a : ℂ, P.eval a = 0 → t ≤ ‖z - a‖) :
    ‖P.leadingCoeff‖ * t^P.natDegree ≤ ‖P.eval z‖ := by
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots,norm_mul,← splits_iff_card_roots.mp hs]
  exact mul_le_mul_of_nonneg_left (root_product _ ht
    (fun a ha => h a ((mem_roots hp).mp ha))) (norm_nonneg _)

theorem eval_lower_disk (hp : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0)
    (ht : 0 ≤ t) (hz : ‖z‖ ≤ 1-t) :
    ‖P.leadingCoeff‖ * t^P.natDegree ≤ ‖P.eval z‖ := by
  have h : P ≠ 0 := fun h0 => hp 0 (by simp) (by rw [h0,eval_zero])
  refine eval_lower h ht (fun a ha => ?_)
  have hu : 1 ≤ ‖a‖ := le_of_not_gt (fun h' => hp a h' ha)
  linarith [norm_sub_norm_le a z,norm_sub_rev a z]

theorem ordinary_annulus (hp : P ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ →
      ∀ a : ℂ, P.eval a = 0 → 1 - ‖z‖ ≤ ‖z-a‖ := by
  let S := insert 0 ((norm '' {a : ℂ | P.IsRoot a}) ∩ Iio 1)
  have hf : S.Finite :=
    (((finite_setOfPred_isRoot hp).image norm).inter_of_left _).insert _
  obtain ⟨b,hb,hmax⟩ := hf.isCompact.exists_isMaxOn ⟨0,mem_insert _ _⟩ continuousOn_id
  have hb' : b < 1 := by
    rcases mem_insert_iff.mp hb with h|h
    · rw [h]; norm_num
    · exact h.2
  have hb0 : 0 ≤ b := hmax (show 0 ∈ S from mem_insert _ _)
  refine ⟨(b+1)/2,by linarith,by linarith,fun z hz a ha => ?_⟩
  rcases le_or_gt 1 ‖a‖ with hu|hl
  · linarith [norm_sub_norm_le a z,norm_sub_rev a z]
  · have hab : ‖a‖ ≤ b := hmax (show ‖a‖ ∈ S from
      mem_insert_of_mem _ ⟨⟨a,ha,rfl⟩,hl⟩)
    linarith [norm_sub_norm_le z a]

theorem eval_lower_annulus (hp : P ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ‖P.leadingCoeff‖ * (1-‖z‖)^P.natDegree ≤ ‖P.eval z‖ := by
  obtain ⟨r,hr,hr',h⟩ := ordinary_annulus hp
  exact ⟨r,hr,hr',fun z hz hz' => eval_lower hp (sub_nonneg.mpr hz') (h z hz)⟩

end DiskBounds
