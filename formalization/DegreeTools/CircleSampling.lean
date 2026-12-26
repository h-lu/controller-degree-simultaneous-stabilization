module

public import DegreeTools.CircleControl
public import DegreeTools.DiskIndex
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Equal subdivisions on the unit circle. Compare discrete and continuous
averages whenever values within one mesh width are comparable. -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory DiskIndex
open scoped Real

namespace DiskBounds

def meshWidth (n : ℕ) := 2*Real.pi / n
def angle (n j : ℕ) := j * meshWidth n
def circleNode (n j : ℕ) := circleMap 0 1 (angle n j)

theorem circleNode_mem (n j : ℕ) : circleNode n j ∈ T := circleMap_mem_sphere _ zero_le_one _

theorem angle_diff (n j : ℕ) : angle n (j+1) - angle n j = meshWidth n := by
  unfold angle
  push_cast
  ring

theorem nearCircleNode {n j : ℕ} {x : ℝ} (hx : x ∈ Icc (angle n j) (angle n (j+1))) :
    dist (circleMap 0 1 x) (circleNode n j) ≤ meshWidth n := by
  refine (circle_lipschitz 0 zero_le_one _ _).trans ?_
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact (sub_le_sub_right hx.2 _).trans_eq (angle_diff n j)

theorem circle_sample {f : ℂ → ℝ} {n : ℕ} {B : ℝ} (hn : 0 < n) (hc : ContinuousOn f T)
    (h : ∀ z ∈ T, ∀ w ∈ T, dist z w ≤ meshWidth n → f z ≤ B * f w) :
    n * Real.circleAverage f 0 1 ≤ B * ∑ j ∈ Finset.range n, f (circleNode n j) ∧
    ∑ j ∈ Finset.range n, f (circleNode n j) ≤ B * (n * Real.circleAverage f 0 1) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 0 < meshWidth n := by unfold meshWidth; positivity
  let g := fun t => f (circleMap 0 1 t)
  have hm (t) : circleMap 0 1 t ∈ T := circleMap_mem_sphere _ zero_le_one _
  have hg : Continuous g := hc.comp_continuous (by fun_prop) hm
  let I := fun j => ∫ t in angle n j..angle n (j+1), g t
  have he : ∑ j ∈ Finset.range n, I j = meshWidth n * (n * Real.circleAverage f 0 1) := by
    dsimp only [I]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hg.intervalIntegrable _ _),
      show angle n 0 = 0 by simp [angle],
      show angle n n = 2*Real.pi by unfold angle meshWidth; field_simp,
      Real.circleAverage_def,smul_eq_mul]
    unfold meshWidth g
    field_simp
  have hl (j : ℕ) : I j ≤ meshWidth n * (B*f (circleNode n j)) ∧ meshWidth n * f (circleNode n j) ≤ B * I j := by
    have hj := sub_nonneg.mp ((angle_diff n j).symm ▸ hs.le : 0 ≤ angle n (j+1)-angle n j)
    constructor
    · have hx := intervalIntegral.integral_mono_on (μ := volume) hj (hg.intervalIntegrable _ _)
        (intervalIntegrable_const (c := B*f (circleNode n j)))
        (fun t ht => h _ (hm t) _ (circleNode_mem n j) (nearCircleNode ht))
      rwa [intervalIntegral.integral_const,angle_diff,smul_eq_mul] at hx
    · have hx := intervalIntegral.integral_mono_on (μ := volume) hj
        (intervalIntegrable_const (c := f (circleNode n j))) ((continuous_const.mul hg :
          Continuous (fun t => B*g t)).intervalIntegrable _ _)
        (fun t ht => h _ (circleNode_mem n j) _ (hm t) (by rw [dist_comm]; exact nearCircleNode ht))
      simp only [Pi.mul_apply] at hx
      rwa [intervalIntegral.integral_const,angle_diff,smul_eq_mul,
        intervalIntegral.integral_const_mul] at hx
  have h₁ := Finset.sum_le_sum (s := Finset.range n) (fun j _ => (hl j).1)
  have h₂ := Finset.sum_le_sum (s := Finset.range n) (fun j _ => (hl j).2)
  rw [he,← Finset.mul_sum,← Finset.mul_sum] at h₁
  rw [← Finset.mul_sum,← Finset.mul_sum,he,mul_left_comm B] at h₂
  exact ⟨le_of_mul_le_mul_left h₁ hs,le_of_mul_le_mul_left h₂ hs⟩

end DiskBounds
