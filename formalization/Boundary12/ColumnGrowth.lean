module

public import Boundary12.ColumnMajorant
public import DegreeTools.MajorantGrowth
import Mathlib.Tactic.Linarith

/-! Uniform bounds on the projective distance from the finitely many
moving kernels, on a fixed feasible disk. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Set Metric InnerProductSpace OAI.CrouzeixHilbert.Conformal

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {a u : Row} {r A M : ℝ}

def logRisk (M : ℝ) (a u : Row) (z : ℂ) :=
  1 + Real.log M + logSize u z - 2*Real.log ‖output a u z‖

theorem row_size (V : Fin p → PairR) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, ∀ z ∈ E, sqSize (rows V i z) ≤ M := by
  obtain ⟨m,hm⟩ := uniform_upper (f := fun i => sqSize ∘ rows V i)
    (fun i => (sqSize_cont.comp (values_cont _)).continuousOn)
  exact ⟨max 1 m,le_max_left _ _,fun i z hz => (le_abs_self _).trans
    ((hm i z hz).trans (le_max_right _ _))⟩

theorem logRisk_pos (hu : DifferentiableOn ℂ u D)
    (hn : ∀ z ∈ D, product (a z) (u z) ≠ 0) (hm : 1 ≤ M) (ha : ∀ z ∈ E, sqSize (a z) ≤ M)
    (z : ℂ) (hz : z ∈ D) : 0 < logRisk M a u z := by
  have hx : 0 < ‖output a u z‖ := norm_pos_iff.mpr (hn z hz)
  have hy : 0 < sqSize (u z) := (regular_of_output hu hn).pos hz
  have h : ‖output a u z‖^2 ≤ M * sqSize (u z) :=
    (product_sq _ _).trans (mul_le_mul_of_nonneg_right (ha z (ball_subset_closedBall hz)) hy.le)
  have hl := Real.log_le_log (pow_pos hx _) h
  rw [Real.log_mul (zero_lt_one.trans_le hm).ne' hy.ne',Real.log_pow] at hl
  push_cast at hl
  unfold logRisk logSize
  linarith

def LogControl (u : Row) (r A : ℝ) : Prop :=
  ∀ s : ℝ, r ≤ s → s < 1 → ∀ z ∈ closedBall (0:ℂ) s,
    0 ≤ dirichletExtension s (logSize u) z - logSize u z ∧
    dirichletExtension s (logSize u) z - logSize u z ≤ A * Real.log (2/(1-s))

theorem logRisk_growth (hu : DifferentiableOn ℂ u D) (hd : Differentiable ℂ a)
    (hn : ∀ z ∈ D, product (a z) (u z) ≠ 0) (hm : 1 ≤ M) (ha : ∀ z ∈ E, sqSize (a z) ≤ M)
    (hr : 1/2 ≤ r) (hr' : r < 1) (hA : 0 < A) (hh : LogControl u r A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, logRisk M a u z ≤ C/(1-‖z‖) := by
  have hc : ContinuousOn (logSize u) D := (regular_of_output hu hn).log_cont
  have hw : DifferentiableOn ℂ (output a u) D := product_diff hd.differentiableOn hu
  have hy : ContinuousOn (fun z => Real.log ‖output a u z‖) D :=
    hw.continuousOn.norm.log fun z hz => norm_ne_zero_iff.mpr (hn z hz)
  have hf : ContinuousOn (logRisk M a u) D :=
    (continuousOn_const.add hc).sub (continuousOn_const.mul hy)
  apply HasMajorants.growth _ hr' hA.le hf (logRisk_pos hu hn hm ha)
  intro s hs hs'
  have hs₀ : 0 < s := by linarith
  have he := harmonicContOnCl_dirichletExtension hs₀
    (hc.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hs')))
  refine ⟨fun z => 1+Real.log M + dirichletExtension s (logSize u) z -
    2*Real.log ‖output a u z‖,fun z hz => ?_,fun z hz => ?_⟩
  · have hz' : z ∈ D := ball_subset_ball hs'.le hz
    have ht := (hw.analyticOnNhd isOpen_ball z hz').harmonicAt_log_norm (hn z hz')
    exact ((harmonicAt_const (c := 1+Real.log M)).add (he.harmonicOnNhd _ hz)).sub
      (ht.const_smul (c := (2:ℝ)))
  · have ht := hh s hs hs' z (ball_subset_closedBall hz)
    unfold logRisk
    constructor <;> linarith [ht.1,ht.2]

theorem column_growth (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hu : DifferentiableOn ℂ u D) (hn : ∀ i, ∀ z ∈ D, product (rows V i z) (u z) ≠ 0) :
    ∃ r A M C : ℝ, 1/2 ≤ r ∧ r < 1 ∧ 0 < A ∧ 1 ≤ M ∧ 0 < C ∧ LogControl u r A ∧
      (∀ i, ∀ z ∈ E, sqSize (rows V i z) ≤ M) ∧
      ∀ i, ∀ z ∈ D, logRisk M (rows V i) u z ≤ C/(1-‖z‖) := by
  obtain ⟨M,hm,ha⟩ := row_size V
  obtain ⟨r,A,hr,hr',hA,hh⟩ := column_majorant hp hd hu hn
  choose B _ hb using fun i => logRisk_growth hu (values_diff _) (hn i) hm (ha i) hr hr' hA hh
  obtain ⟨C,hc⟩ := (finite_range B).bddAbove
  refine ⟨r,A,M,max 1 C,hr,hr',hA,hm,zero_lt_one.trans_le (le_max_left _ _),hh,ha,fun i z hz =>
    (hb i _ hz).trans (div_le_div_of_nonneg_right
      ((hc (mem_range_self i)).trans (le_max_right _ _)) (sub_nonneg.mpr (zero_disk.mp hz).le))⟩

end Boundary12
