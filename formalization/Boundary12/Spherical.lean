module

public import Boundary12.Statement
public import DegreeTools.Annulus

/-! Specialization to the exact column and degree conventions of Theorem 1.2. -/

@[expose] public section
noncomputable section
open ControllerArea MeasureTheory Polynomial
open scoped ENNReal Real

namespace Boundary12

def controllerSpeed (u : PairR) (z : ℂ) : ℝ :=
  ‖atC u.1 z * atC (derivative u.2) z - atC u.2 z * atC (derivative u.1) z‖ /
  (‖atC u.1 z‖ ^ 2 + ‖atC u.2 z‖ ^ 2)

theorem controllerSpeed_eq (u : PairR) :
    controllerSpeed u = speed (u.1.map (algebraMap ℝ ℂ)) (u.2.map (algebraMap ℝ ℂ)) := by
  funext z
  simp only [controllerSpeed, speed, atC, derivative_map, eval_map]

theorem controller_area_le (u : PairR) :
    (∫⁻ z, ENNReal.ofReal (controllerSpeed u z ^ 2)) ≤
      (max u.1.natDegree u.2.natDegree : ℕ) * ENNReal.ofReal π := by
  rw [controllerSpeed_eq]
  simpa only [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using
    spherical_area_le (u.1.map (algebraMap ℝ ℂ)) (u.2.map (algebraMap ℝ ℂ))

/-- Last step of (7.2) for a single column, including poles in the annulus. -/
theorem column_degree_lower (u : PairR) {A ε c : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hc : 0 < c) (hs : A * ε ≤ 1/4)
    (hf : FastOnAnnulus (controllerSpeed u) (A * ε) c) :
    (c ^ 2 / (8 * A)) / ε ≤ (max u.1.natDegree u.2.natDegree : ℕ) := by
  rw [controllerSpeed_eq] at hf
  rw [← div_mul_eq_div_div, mul_assoc]
  simpa only [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using degree_of_fast hc (mul_pos hA hε) hs hf

end Boundary12
