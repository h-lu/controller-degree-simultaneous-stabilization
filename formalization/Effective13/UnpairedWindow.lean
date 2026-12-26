module

public import Effective13.Maximum
public import Boundary12.PolynomialLoss
import Mathlib.Tactic.Linarith

/-! A logarithmic bound on the whole window if one row has no partner
inside a common upper radius. The upper circle itself can contain collisions. -/

@[expose] public section
noncomputable section
open Set Metric DiskIndex

namespace Effective13

variable {p : ℕ} {V : Fin p → PairR} {e Q : ℝ}

theorem polynomial_window (hQ : 0 < Q) (u : PairR)
    (h : ∀ i (z : ℂ), ‖z‖ < 1 → product (radial V Q i z) (values u z) ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ e R : ℝ, 0 < R → R ≤ Q →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ v : PairZ,
        Works e (radial V (R*(1-δ))) (toRealPair v) ∧ SizeAtMost v (A * Real.log (2/δ)) := by
  have hn : ∀ i, ∀ z ∈ Boundary12.D,
      Boundary12.product (Boundary12.rows (Boundary12.dilate V Q) i z)
        (Boundary12.values u z) ≠ 0 := by
    rw [Boundary12.rows_dilate]
    exact fun i z hz => h i z (mem_ball_zero_iff.mp hz)
  obtain ⟨A,hA,hB⟩ := Boundary12.polynomial_loss hn
  refine ⟨A,hA,fun e R hr hr' δ hδ hδ' => ?_⟩
  have hl : 0 < 1-δ := by linarith
  have ht : R*(1-δ)/Q ≤ 1-δ := by
    rw [div_le_iff₀ hQ,mul_comm (1-δ)]
    exact mul_le_mul_of_nonneg_right hr' hl.le
  have hv := hB e δ hδ hδ' _ (by positivity) ht
  rw [Boundary12.radial_dilate,mul_div_cancel₀ _ hQ.ne'] at hv
  exact hv

theorem unpaired_window (hQ : 0 < Q) (hv : ProperRows e V) (j : Fin p)
    (hj : ¬ Boundary12.Partner (Boundary12.dilate V Q) j) :
    ∃ A : ℝ, 0 < A ∧ ∀ e R : ℝ, 0 < R → R ≤ Q →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ v : PairZ,
        Works e (radial V (R*(1-δ))) (toRealPair v) ∧ SizeAtMost v (A * Real.log (2/δ)) := by
  have hv' := Boundary12.ProperRows.dilate (V := V) (e := e) hv hQ.ne'
  obtain ⟨u,hu⟩ := Boundary12.unpaired_column hv' j (isCompact_closedBall 0 1)
  refine polynomial_window hQ u ?_
  intro i z hz
  have hx := hu z (mem_closedBall_zero_iff.mpr hz.le)
    (fun k hk he => hj ⟨k,hk,z,hz,he⟩) i
  rw [Boundary12.rows_dilate] at hx
  exact hx

end Effective13
