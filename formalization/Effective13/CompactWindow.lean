module

public import Effective13.Integer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Uniformity away from zero loss. This argument only needs the strict
side of the radius problem and imposes no restrictions on collisions. -/

@[expose] public section
noncomputable section
open Set Filter Metric DiskIndex
open scoped Topology

namespace Effective13

variable {p : ℕ} {V : Fin p → PairR} {a b : ℝ}

theorem works_open (e : ℝ) (V : Fin p → PairR) (u : PairR) :
    IsOpen {r : ℝ | Works e (radial V r) u} := by
  let A := ⋂ i, {t : ℝ × ℂ | product (radial V t.1 i t.2) (values u t.2) ≠ 0}
  have ho : IsOpen A := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_ne_fun _ continuous_const
    exact Boundary12.product_cont.comp
      (((Boundary12.values_cont (V i)).comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)).prodMk
        ((Boundary12.values_cont u).comp continuous_snd))
  rw [isOpen_iff_mem_nhds]
  intro r hr
  have h : {r} ×ˢ E ⊆ A := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    change s = r at hs
    subst s
    exact mem_iInter.mpr fun i => hr.2 i z (mem_closedBall_zero_iff.mp hz)
  obtain ⟨U,T,hU,_,hrU,hT,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) ho h
  exact mem_of_superset (hU.mem_nhds (hrU (mem_singleton r))) fun s hs =>
    ⟨hr.1,fun i z hz => mem_iInter.mp (hsub
      (show (s,z) ∈ U ×ˢ T from ⟨hs,hT (mem_closedBall_zero_iff.mpr hz)⟩)) i⟩

theorem uniform_cost (e : ℝ) (V : Fin p → PairR) {K : Set ℝ} (hk : IsCompact K)
    (h : ∀ r ∈ K, ∃ v : PairZ, Works e (radial V r) (toRealPair v)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ K, ∃ v : PairZ,
      Works e (radial V r) (toRealPair v) ∧ SizeAtMost v B := by
  let U := fun v : PairZ => {r : ℝ | Works e (radial V r) (toRealPair v)}
  obtain ⟨T,hT⟩ := hk.elim_finite_subcover U (fun _ => works_open _ _ _)
    (fun r hr => mem_iUnion.mpr (h r hr))
  choose b _ hb using SizeAtMost.exists_cost
  obtain ⟨B,hB⟩ := (T.finite_toSet.image b).bddAbove
  refine ⟨max 1 B,by positivity,fun r hr => ?_⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hT hr)
  obtain ⟨ht,hu⟩ := mem_iUnion.mp hv
  exact ⟨v,hu,(hb v).mono ((hB (mem_image_of_mem b ht)).trans (le_max_right _ _))⟩

/-- A positive lower cutoff on the loss permits a bounded cost across
the entire window, even with arbitrary coincidences among the rows. -/
theorem cost_away_zero (V : Fin p → PairR) (ha : 0 < a) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ e : ℝ, (e = 0 ∨ e = 1) →
      ∀ R ∈ Icc a b, ∀ δ ∈ Icc η (1/2), Feasible V R →
        ∃ v : PairZ, Works e (radial V (R*(1-δ))) (toRealPair v) ∧ SizeAtMost v B := by
  let S := {R : ℝ | R ∈ Icc a b ∧ Feasible V R}
  by_cases hS : S.Nonempty
  · have hb : BddAbove S := ⟨b,fun _ h => h.1.2⟩
    have hs : 0 < sSup S := by
      obtain ⟨x,hx⟩ := hS
      exact (ha.trans_le hx.1.1).trans_le (le_csSup hb hx)
    let K := Icc (a/2) (sSup S * (1-η))
    have hk (e : ℝ) (r) (hr : r ∈ K) : ∃ v : PairZ, Works e (radial V r) (toRealPair v) := by
      have hrl := lt_of_lt_of_le (by positivity : 0 < a/2) hr.1
      have hru := hr.2.trans_lt (mul_lt_of_lt_one_right hs (by linarith : 1-η < 1))
      obtain ⟨t,ht,ht'⟩ := exists_lt_of_lt_csSup hS hru
      exact Boundary12.Feasible.radial_integer (V := V) (R := t) ht.2 hrl ht' e
    obtain ⟨B,hB,h₀⟩ := uniform_cost 0 V isCompact_Icc (hk 0)
    obtain ⟨C,hC,h₁⟩ := uniform_cost 1 V isCompact_Icc (hk 1)
    refine ⟨max B C,by positivity,fun e he R hR δ hδ hF => ?_⟩
    have hr : R*(1-δ) ∈ K := by
      have hr' := ha.trans_le hR.1
      have hd : 1/2 ≤ 1-δ := by linarith [hδ.2]
      refine ⟨?_,mul_le_mul (le_csSup hb (show R ∈ S from ⟨hR,hF⟩))
        (sub_le_sub_left hδ.1 _) (by linarith) hs.le⟩
      linarith [mul_le_mul hR.1 hd (by norm_num) hr'.le]
    rcases he with rfl|rfl
    · obtain ⟨v,hv,ht⟩ := h₀ _ hr
      exact ⟨v,hv,ht.mono (le_max_left _ _)⟩
    · obtain ⟨v,hv,ht⟩ := h₁ _ hr
      exact ⟨v,hv,ht.mono (le_max_right _ _)⟩
  · exact ⟨1,zero_lt_one,fun _ _ R hR _ _ hf => (hS ⟨R,hR,hf⟩).elim⟩

theorem loss_scale_ge_one {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    1 ≤ δ⁻¹ * Real.log (2/δ) := by
  have h₂ : 2 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num : 0 < (2:ℝ)) h₂
  rw [← div_eq_inv_mul,le_div_iff₀ hδ]
  linarith [Real.log_two_gt_d9]

end Effective13
