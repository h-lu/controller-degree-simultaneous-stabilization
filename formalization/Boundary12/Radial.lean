module

public import Boundary12.FactorToGap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Radial estimates in the two topologies, with the original representatives. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Metric Set Filter
open scoped Topology NNReal ENNReal

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e r : ℝ}

theorem radial_admissible (hv : ProperRows e V)
    (he : ∀ i, (radial V r i e).1 ≠ 0) : Ambient e (radial V r) := by
  intro i
  refine ⟨he i, (V i).1.comp (C r * X), (V i).2.comp (C r * X), 1, univ, isOpen_univ,
    subset_univ _,fun z _ => ?_⟩
  have heval (P : ℝ[X]) : atC (P.comp (C r * X)) z = atC P (r*z) := by
    simp [atC,eval₂_comp,eval₂_mul]
  rw [heval,heval,atC_one]
  exact ⟨one_ne_zero,no_common_zero (hv i).1 _,by simp [radial,values]⟩

theorem eventually_proper (hv : ProperRows e V) :
    ∀ᶠ r : ℝ in 𝓝 1, ∀ i, (radial V r i e).1 ≠ 0 := by
  rw [eventually_all]
  intro i
  have hc : Continuous (fun r : ℝ => atC (V i).1 (r * e)) := by fun_prop
  exact hc.continuousAt.eventually_ne (by simpa using (hv i).2)

theorem eventually_ambient (hv : ProperRows e V) :
    ∀ᶠ r : ℝ in 𝓝 1, Ambient e (radial V r) :=
  (eventually_proper hv).mono (fun _ hr => radial_admissible hv hr)

theorem radial_lipschitz (V : Fin p → PairR) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ i, ∀ z ∈ E,
      length₂ (radial V r i z - rows V i z) ≤ M * (1 - r) := by
  choose K hK using fun i =>
    (values_diff (V i)).contDiff.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => 2 * (K i : ℝ)).bddAbove
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro r hr hl i z hz
  have hzn := mem_closedBall_zero_iff.mp hz
  have hrz : (r:ℂ) * z ∈ E := by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hzn).trans hl
  have hdist : dist ((r:ℂ) * z) z ≤ 1 - r := by
    rw [dist_comm,dist_eq_norm,← one_sub_mul,norm_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hl) hzn
  have hd : dist (radial V r i z) (rows V i z) ≤ K i * (1-r) :=
    ((hK i).dist_le_mul _ hrz _ hz).trans (mul_le_mul_of_nonneg_left hdist (K i).coe_nonneg)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,max_le_iff] at hd
  have hk : 2 * (K i : ℝ) ≤ max 1 M :=
    (hM (mem_range_self i)).trans (le_max_right _ _)
  refine (length_le_sum _).trans ((add_le_add hd.1 hd.2).trans ?_)
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hl)

variable [NeZero p]

theorem radial_estimates (hv : ProperRows e V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[<] 1,
      Ambient e (radial V r) ∧
      maxDist factorDist (rows V) (radial V r) ≤ C * (1 - r) ∧
      maxDist gap (rows V) (radial V r) ≤ C * (1 - r) := by
  obtain ⟨M,hM,hb⟩ := radial_lipschitz V
  obtain ⟨m,hm,hg⟩ := max_gap_le_factor (ambient_rows hv)
  refine ⟨max M (M/m),hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [(eventually_ambient hv).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r ha hr hl
  have hr' : r < 1 := hl
  have hd : 0 ≤ 1 - r := sub_nonneg.mpr hr'.le
  have hf : maxDist factorDist (rows V) (radial V r) ≤ M * (1 - r) :=
    max_le_bound fun i => factor_le_of_bound (hb r (le_of_lt hr) hr'.le i)
  refine ⟨ha,hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd),
    (hg _ ha).trans ((div_le_div_of_nonneg_right hf hm.le).trans ?_)⟩
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd

/-- Approximating by contractions needs only the inequality R* ≥ 1. -/
theorem approx_of_radius (hv : ProperRows e V) (hr : 1 ≤ radius V) :
    ∀ ε : ℝ, 0 < ε → ∃ W ∈ S e p, maxDist gap (rows V) W < ε := by
  obtain ⟨C,hC,h⟩ := radial_estimates hv
  intro ε hε
  have hm : ∀ᶠ r : ℝ in 𝓝[<] 1, C * (1 - r) < ε :=
    ((show Continuous (fun r : ℝ => C * (1 - r)) by fun_prop).continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε : C * (1 - 1) < ε)))
  obtain ⟨r,⟨ha,_,hg⟩,hb,hr',hr''⟩ := (h.and (hm.and
    (((lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin)))).exists
  exact ⟨_,⟨ha,radial_works_of_radius hr hr' hr'' e⟩,hg.trans_lt hb⟩

theorem boundary_of_radius_eq (hv : ProperRows e V) (hr : radius V = 1) :
    Boundary e (rows V) := by
  have ha := ambient_rows hv
  have hn : rows V ∉ S e p := fun hs => lt_irrefl _ (hr ▸ (stabilizable_iff_radius_gt hv).mp hs)
  exact ⟨ha,fun ε hε => ⟨approx_of_radius hv hr.ge ε hε,
    rows V,ha,hn,by rwa [max_gap_self ha]⟩⟩

theorem Critical.boundary (hv : ProperRows e V) (h : Critical e V) : Boundary e (rows V) :=
  boundary_of_radius_eq hv h.radius_eq

end Boundary12
