module

public import Effective13.Maximum
public import Effective13.Names
public import Boundary12.CostAfterLoss
import Mathlib.Tactic.Linarith

/-! The full analytic and bit-complexity estimate of Theorem 1.3.
The integer constant here comes from existence on the maximal feasible
disk. No computability property is inferred from that argument. -/

@[expose] public section
noncomputable section
open Set

namespace Effective13

variable {p : ℕ} {V : Fin p → PairR} {e a b Q : ℝ}

/-- Even the infinity test point can be chosen after the constant. -/
theorem maximal_disk_estimate (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hQ : 0 < Q) (hf : Feasible V Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ e R : ℝ, 0 < R → R ≤ Q → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      ∃ u : PairZ, Works e (radial V (R*(1-δ))) (toRealPair u) ∧
        SizeAtMost u (B*δ⁻¹*Real.log (2/δ)) := by
  have hd' := Boundary12.DistinctPlants.dilate (V := V) hd hQ.ne'
  have hf' : Boundary12.Feasible (Boundary12.dilate V Q) 1 :=
    (Boundary12.feasible_dilate_iff hQ).mpr (by rw [mul_one]; exact hf)
  obtain ⟨B,hB,hw⟩ := hf'.uniform_integer hp hd'
  refine ⟨B,hB,fun e R hr hr' δ hδ hδ' => ?_⟩
  have hl : 0 < 1-δ := by linarith
  have ht : R*(1-δ)/Q ≤ 1-δ := by
    rw [div_le_iff₀ hQ,mul_comm (1-δ)]
    exact mul_le_mul_of_nonneg_right hr' hl.le
  have hv := hw δ hδ hδ' _ (by positivity) ht e
  rw [Boundary12.radial_dilate,mul_div_cancel₀ _ hQ.ne',Boundary12.baseCost,
    Boundary12.loss,← mul_assoc] at hv
  exact hv

/-- All radii in the interval, both conventions and arbitrary collisions,
with one positive natural number for all of the degree and bit estimates. -/
theorem integer_window (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hv : ProperRows e V) (ha : 0 < a) (b : ℝ) :
    ∃ c : ℕ, 0 < c ∧ ∀ e R : ℝ, a ≤ R → R ≤ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      Feasible V R → ∃ u : PairZ, Works e (radial V (R*(1-δ))) (toRealPair u) ∧
        SizeAtMost u (c*δ⁻¹*Real.log (2/δ)) := by
  by_cases h : ∃ R ∈ Icc a b, Feasible V R
  · obtain ⟨Q,hQ,hf,hm⟩ := window_maximum hp hd hv ha h
    obtain ⟨B,hB,hw⟩ := maximal_disk_estimate hp hd (ha.trans_le hQ.1) hf
    refine ⟨⌈B⌉₊,Nat.ceil_pos.mpr hB,fun e R hr hr' δ hδ hδ' hR => ?_⟩
    obtain ⟨u,hu,hs⟩ := hw e R (ha.trans_le hr) (hm R ⟨hr,hr'⟩ hR) δ hδ hδ'
    refine ⟨u,hu,hs.mono ?_⟩
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil B) (zero_le_one.trans (loss_scale_ge_one hδ hδ'))
  · exact ⟨1,Nat.one_pos,fun _ R hr hr' _ _ _ hR => (h ⟨R,⟨hr,hr'⟩,hR⟩).elim⟩

end Effective13
