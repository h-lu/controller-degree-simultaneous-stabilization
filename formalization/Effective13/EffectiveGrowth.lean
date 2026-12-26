module

public import Effective13.LogControl
public import DegreeTools.QuantitativeGrowth
import Mathlib.Tactic.Linarith

/-! Inverse-distance growth with integer constants for all original
rows at once. The ratio of the column norm and each nonzero output
was bounded at the origin before the disk rescaling. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric InnerProductSpace OAI.CrouzeixHilbert.Conformal

namespace Effective13

variable {n : ℕ} {L : Family} {a b : AR} {v : PairA} {R : ℝ} {u : Row}

def riskBase (n : ℕ) := 1 + matrixCost n + 2*origin n^2

def growthCost (n : ℕ) := 9*(32*(riskBase n+32*diskCost n))+192*diskCost n

theorem growth_pos (n : ℕ) : 0 < (growthCost n:ℝ) := by
  unfold growthCost
  push_cast
  have := diskCost_pos n
  positivity

theorem OnUnit.initial (hu : OnUnit n L R u) (hv : v ∈ L) :
    Boundary12.logRisk (matrixCost n) (plant R v) u 0 ≤ riskBase n := by
  have hz : (0:ℂ) ∈ Boundary12.D := mem_ball_self one_pos
  have hx : 0 < ‖response R u v 0‖ := norm_pos_iff.mpr (hu.avoid _ hv 0 hz)
  have hy : 0 < Boundary12.sqSize (u 0) :=
    (Boundary12.regular_of_output hu.diff (a := plant R v) (hu.avoid v hv)).pos hz
  have h₁ : Boundary12.sqSize (u 0) ≤ 2*‖u 0‖^2 := by
    rw [Boundary12.sqSize,two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hu.bound v hv) 2) (by norm_num))
  rw [mul_pow,← mul_assoc] at h₂
  have ht := Real.log_le_log hy h₂
  have hp : 0 < 2*(origin n:ℝ)^2 := pos_of_mul_pos_left (hy.trans_le h₂) (sq_nonneg _)
  rw [Real.log_mul hp.ne' (pow_pos hx _).ne',Real.log_pow] at ht
  unfold riskBase Boundary12.logRisk Boundary12.logSize
  unfold response at ht
  push_cast at ht ⊢
  linarith [Real.log_le_self hp.le,Real.log_le_self (Nat.cast_nonneg (α := ℝ) (matrixCost n))]

theorem OnUnit.row_size (hc : Caps n L a b) (hR : 0 < R) (hb : R ≤ (b:ℝ))
    (hv : v ∈ L) (z) (hz : z ∈ E) :
    Boundary12.sqSize (plant R v z) ≤ matrixCost n := by
  refine ((hc.2.2.1 v hv).1.sq hR hb hz).trans ?_
  unfold matrixCost
  push_cast
  linarith [sq_nonneg (n:ℝ)]

theorem OnUnit.majorants (hu : OnUnit n L R u) (hv : v ∈ L)
    (hh : Boundary12.LogControl u (1/2) (diskCost n)) :
    HasMajorants (Boundary12.logRisk (matrixCost n) (plant R v) u) (1/2) (diskCost n) := by
  have hn := hu.avoid v hv
  have hc : ContinuousOn (Boundary12.logSize u) Boundary12.D :=
    (Boundary12.regular_of_output hu.diff (a := plant R v) hn).log_cont
  have hw : DifferentiableOn ℂ (response R u v) Boundary12.D :=
    Boundary12.product_diff (plant_diff R v).differentiableOn hu.diff
  intro s hs hs'
  have hs₀ : 0 < s := by linarith
  have he := harmonicContOnCl_dirichletExtension hs₀
    (hc.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hs')))
  refine ⟨fun z => 1+Real.log (matrixCost n) + dirichletExtension s (Boundary12.logSize u) z -
    2*Real.log ‖response R u v z‖,fun z hz => ?_,fun z hz => ?_⟩
  · have hz' : z ∈ Boundary12.D := ball_subset_ball hs'.le hz
    have ht := (hw.analyticOnNhd isOpen_ball z hz').harmonicAt_log_norm (hn z hz')
    exact ((harmonicAt_const (c := 1+Real.log (matrixCost n))).add (he.harmonicOnNhd _ hz)).sub
      (ht.const_smul (c := (2:ℝ)))
  · have ht := hh s hs hs' z (ball_subset_closedBall hz)
    unfold Boundary12.logRisk response
    constructor <;> linarith [ht.1,ht.2]

theorem OnUnit.growth (hu : OnUnit n L R u) (hv : v ∈ L)
    (hc : Caps n L a b) (hR : 0 < R) (hb : R ≤ (b:ℝ))
    (hh : Boundary12.LogControl u (1/2) (diskCost n)) (z) (hz : z ∈ Boundary12.D) :
    Boundary12.logRisk (matrixCost n) (plant R v) u z ≤ growthCost n / (1-‖z‖) := by
  have hp := Boundary12.logRisk_pos hu.diff (a := plant R v)
    (hu.avoid _ hv) (matrix_one n) (row_size hc hR hb hv)
  unfold growthCost
  push_cast
  exact (hu.majorants hv hh).from_zero (diskCost_pos n).le hp (hu.initial hv) z hz

end Effective13
