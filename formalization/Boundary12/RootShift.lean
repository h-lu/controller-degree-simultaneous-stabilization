module

public import Boundary12.Residues
import Mathlib.Tactic.Linarith

/-! Shifting zeros lying on the circle. The comparison is relative and
counts multiple zeros without any simplicity hypothesis. -/

@[expose] public section
noncomputable section
open Polynomial Set Metric DiskIndex Filter
open scoped Topology

namespace Boundary12

variable {r : ℝ} {z : ℂ}

theorem radial_root_distance (hr : 0 ≤ r) (hl : r ≤ 1) (hz : z ∈ E)
    {a : ℂ} (ha : 1 ≤ ‖a‖) : ‖z-a‖ ≤ 2 * ‖(r:ℂ)*z-a‖ := by
  have h₁ : ‖z - (r:ℂ)*z‖ ≤ 1-r := by
    rw [← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hl) (mem_closedBall_zero_iff.mp hz)
  have h₂ : ‖(r:ℂ)*z‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (mem_closedBall_zero_iff.mp hz)
  have h₃ := norm_sub_norm_le a ((r:ℂ)*z)
  rw [norm_sub_rev] at h₃
  linarith [norm_sub_le_norm_sub_add_norm_sub z ((r:ℂ)*z) a]

theorem shifted_factors (s : Multiset ℂ) (hr : 0 ≤ r) (hl : r ≤ 1) (hz : z ∈ E)
    (h : ∀ a ∈ s, 1 ≤ ‖a‖) :
    ‖(s.map fun a => z-a).prod‖ ≤ 2^s.card * ‖(s.map fun a => (r:ℂ)*z-a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul,
      Multiset.map_cons,Multiset.prod_cons,norm_mul]
    refine (mul_le_mul (radial_root_distance hr hl hz (h a (Multiset.mem_cons_self _ _)))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))) (norm_nonneg _)
      (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem shifted_test (P : ℝ[X]) (hp : ∀ z ∈ D, atC P z ≠ 0)
    (hr : 0 ≤ r) (hl : r ≤ 1) (hz : z ∈ E) :
    ‖atC P z‖ ≤ 2^P.natDegree * ‖atC P (r*z)‖ := by
  let Q := P.map (algebraMap ℝ ℂ)
  have hn : Q ≠ 0 := by
    have hh := hp 0 (mem_ball_self zero_lt_one)
    rw [atC_map] at hh
    exact fun h0 => hh (by change Q.eval 0 = 0; rw [h0,eval_zero])
  have ha (a) (ha : a ∈ Q.roots) : 1 ≤ ‖a‖ := by
    by_contra! hne
    apply hp _ (zero_disk.mpr hne)
    rw [atC_map]
    exact (mem_roots hn).mp ha
  have hs := IsAlgClosed.splits Q
  have he : Q.roots.card = P.natDegree :=
    (splits_iff_card_roots.mp hs).trans
      (natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P)
  rw [atC_map]
  change ‖Q.eval z‖ ≤ 2^P.natDegree * ‖Q.eval (r*z)‖
  rw [hs.eval_eq_prod_roots,hs.eval_eq_prod_roots,norm_mul,norm_mul,← he]
  exact (mul_le_mul_of_nonneg_left (shifted_factors _ hr hl hz ha) (norm_nonneg _)).trans
    (le_of_eq (by ring))

theorem shift_safe (P G : ℝ[X]) (hp : ∀ z ∈ D, atC P z ≠ 0)
    (hg : ∀ z ∈ E, atC G z ≠ 0) (L : ℝ → ℂ → ℂ)
    (hc : Continuous (fun x : ℝ × ℂ => L x.1 x.2)) (h0 : ∀ z, L 1 z = 0) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z ∈ E, atC G z * atC P (r*z) + atC P z * L r z ≠ 0 := by
  let S := {t : ℝ × ℂ | 2^P.natDegree * ‖L t.1 t.2‖ < ‖atC G t.2‖}
  have hs : IsOpen S := isOpen_lt (continuous_const.mul hc.norm) ((atC_cont _).comp continuous_snd).norm
  have ht : {1} ×ˢ E ⊆ S := by
    rintro ⟨r,z⟩ ⟨hr,hz⟩
    change r = 1 at hr
    subst r
    change 2^P.natDegree * ‖L 1 z‖ < ‖atC G z‖
    simpa [h0] using norm_pos_iff.mpr (hg z hz)
  obtain ⟨U,V,hU,_,h1,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hs ht
  filter_upwards [(eventually_mem_set.mpr (hU.mem_nhds (h1 (mem_singleton _)))).filter_mono
    nhdsWithin_le_nhds, (lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hu hr hl
  intro z hz h
  have hrz : (r:ℂ)*z ∈ D := by
    rw [zero_disk,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans_lt hl
  have hb : 2^P.natDegree * ‖L r z‖ < ‖atC G z‖ := hUV
    (show (r,z) ∈ U ×ˢ V from ⟨hu,hV hz⟩)
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_mul,norm_mul] at he
  have hi := mul_le_mul_of_nonneg_right (shifted_test P hp hr.le (le_of_lt hl) hz)
    (norm_nonneg (L r z))
  exact (mul_lt_mul_of_pos_right hb (norm_pos_iff.mpr (hp _ hrz))).not_ge (by linarith)

end Boundary12
