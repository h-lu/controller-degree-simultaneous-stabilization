module

public import Effective13.Statement
public import Boundary12.IntegerExistence
import Mathlib.Tactic.Linarith

/-! The same integer witness, with the independently frozen definitions of §1.3. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Metric

namespace Effective13

variable {p : ℕ} {V : Fin p → PairR} {R δ : ℝ}

theorem Feasible.integer_after_loss (h : Feasible V R) (hr : 0 < R)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (e : ℝ) :
    ∃ v : PairZ, Works e (radial V (R*(1-δ))) (toRealPair v) := by
  exact Boundary12.Feasible.radial_integer (V := V) (R := R) h
    (r := R*(1-δ)) (mul_pos hr (by linarith))
    (mul_lt_of_lt_one_right hr (by linarith)) e

theorem integer_exponential {u : PairR} {t r : ℝ} (e : ℝ)
    (hd : ((max u.1.natDegree u.2.natDegree : ℕ) : ℝ) ≤ t)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖values u z‖ ≤ Real.exp t)
    (hw : ∀ i (z : ℂ), ‖z‖ ≤ 1 → ‖radial V r i z‖ ≤ Real.exp t)
    (hm : ∀ i (z : ℂ), ‖z‖ ≤ 1 →
      1 ≤ Real.exp t * ‖product (radial V r i z) (values u z)‖) :
    ∃ v : PairZ, Works e (radial V r) (toRealPair v) ∧ SizeAtMost v (8*t+12) :=
  Boundary12.integer_exponential (W := radial V r) (u := u) e hd
    (fun z hz => hc z (mem_closedBall_zero_iff.mp hz))
    (fun i z hz => hw i z (mem_closedBall_zero_iff.mp hz))
    (fun i z hz => hm i z (mem_closedBall_zero_iff.mp hz))

theorem SizeAtMost.mono {u : PairZ} {A B : ℝ} (h : SizeAtMost u A) (hle : A ≤ B) :
    SizeAtMost u B := Boundary12.SizeAtMost.mono (u := u) h hle

theorem SizeAtMost.exists_cost (v : PairZ) : ∃ c : ℝ, 0 < c ∧ SizeAtMost v c := by
  let d := max v.1.natDegree v.2.natDegree
  let h := fun k => max (bits (v.1.coeff k)) (bits (v.2.coeff k))
  obtain ⟨b,hb⟩ := (Set.finite_Iic d).image h |>.bddAbove
  let c := max (max 1 d) b
  have hc : 1 ≤ c := (le_max_left _ d).trans (le_max_left _ _)
  have hd : d ≤ c := (le_max_right _ d).trans (le_max_left _ _)
  refine ⟨c,by exact_mod_cast (show 0 < c from hc),by exact_mod_cast hd,fun k => ?_⟩
  have hk : h k ≤ c := by
    by_cases h' : k ≤ d
    · exact (hb (Set.mem_image_of_mem _ h')).trans (le_max_right _ _)
    have hh := not_le.mp h'
    have h₁ := coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt hh : v.1.natDegree < k)
    have h₂ := coeff_eq_zero_of_natDegree_lt ((le_max_right _ _).trans_lt hh : v.2.natDegree < k)
    unfold h
    rw [h₁,h₂,max_self]
    exact (show bits 0 ≤ 1 by decide).trans hc
  exact ⟨by exact_mod_cast (max_le_iff.mp hk).1,by exact_mod_cast (max_le_iff.mp hk).2⟩

end Effective13
