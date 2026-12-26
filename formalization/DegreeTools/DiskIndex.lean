module

public import DegreeTools.LogIncrement
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.LinearCombination

/-! A disk argument principle for polynomials, in the continuous-logarithm
form needed by the scalar ν-gap. All pointwise tests are on the unit circle. -/

@[expose] public section
noncomputable section
open OAI.Brennan Polynomial Set Metric
open scoped Topology

namespace DiskIndex

abbrev E := closedBall (0 : ℂ) 1
abbrev T := sphere (0 : ℂ) 1

/-- Logarithmic increment of the boundary values, in complex units. -/
def Inc (f : ℂ → ℂ) (q : ℂ) : Prop :=
  ∃ A : C(unitInterval, ℂ), (∀ t, Complex.exp (A t) = f (circleLoop t)) ∧ A 1 - A 0 = q

variable {f g : ℂ → ℂ} {q r : ℂ}

theorem onT (t : unitInterval) : circleLoop t ∈ T := by simp [T]

theorem Inc.congr (hf : Inc f q) (h : EqOn f g T) : Inc g q := by
  obtain ⟨A,hA,hq⟩ := hf
  exact ⟨A,fun t => (hA t).trans (h (onT t)),hq⟩

theorem Inc.unique (hf : Inc f q) (hg : Inc f r) : q = r := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  have he := log_lifts_difference_constant A.continuous B.continuous
    (fun t => (hA t).trans (hB t).symm) (0 : unitInterval) 1
  linear_combination ha.symm - hb.symm + he

theorem Inc.mul (hf : Inc f q) (hg : Inc g r) : Inc (fun z => f z * g z) (q + r) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,?_,?_⟩
  · intro t
    rw [ContinuousMap.add_apply, Complex.exp_add, hA, hB]
  · simp only [ContinuousMap.add_apply]
    linear_combination ha + hb

theorem Inc.mul_zero (hf : Inc f 0) (hg : Inc g 0) : Inc (fun z => f z * g z) 0 := by
  simpa only [add_zero] using hf.mul hg

theorem Inc.inv_zero (hf : Inc f 0) : Inc (fun z => (f z)⁻¹) 0 := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨-A,?_,?_⟩
  · intro t
    rw [ContinuousMap.neg_apply, Complex.exp_neg, hA]
  · simp [sub_eq_zero.mp ha]

/-- A strict relative error on the circle preserves the increment. -/
theorem Inc.perturb (hf : Inc f q) (hg : ContinuousOn g T)
    (h : ∀ z ∈ T, ‖g z - f z‖ < ‖f z‖) : Inc g q := by
  obtain ⟨A,hA,ha⟩ := hf
  let γ : C(unitInterval, ℂ) := ⟨fun t => Complex.exp (A t), by fun_prop⟩
  let η : C(unitInterval, ℂ) := ⟨fun t => g (circleLoop t),
    hg.comp_continuous circleLoop.continuous onT⟩
  have hγ : HasLogIncrement γ q := ⟨A, fun _ => rfl, ha⟩
  have c : γ 1 = γ 0 := (hA 1).trans (by rw [circleLoop_one, ← circleLoop_zero]; exact (hA 0).symm)
  have d : η 1 = η 0 := by simp [η]
  apply hγ.perturb c d
  intro t
  change ‖g (circleLoop t) - Complex.exp (A t)‖ < ‖Complex.exp (A t)‖
  rw [hA]
  exact h _ (onT t)

theorem inc_zero_of_disk (hc : ContinuousOn f E) (hn : ∀ z ∈ E, f z ≠ 0) : Inc f 0 := by
  let cv : Convex ℝ E := convex_closedBall _ _
  let x : E := ⟨0, by simp [E]⟩
  let := cv.contractibleSpace ⟨x,x.property⟩
  let := cv.locallyPathConnectedSpace
  let F : C(E,ℂ) := ⟨fun z => f z, continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨A,hA⟩ := exists_log_lift_of_simplyConnected x F (fun y => hn y y.2)
  let γ : C(unitInterval,E) := ⟨fun t => ⟨circleLoop t,sphere_subset_closedBall (onT t)⟩,
    circleLoop.continuous.subtype_mk _⟩
  have hγ : γ 1 = γ 0 := Subtype.ext (by simp [γ])
  exact ⟨A.comp γ,fun t => hA (γ t),by simp [hγ]⟩

theorem inc_zero_of_one (hc : ContinuousOn f T) (h : ∀ z ∈ T, ‖f z - 1‖ < 1) :
    Inc f 0 := by
  have h1 : Inc (fun _ => 1) 0 := hasLogIncrement_constant _ one_ne_zero
  exact h1.perturb hc (fun z hz => by simpa using h z hz)

theorem inc_linear {a : ℂ} (ha : ‖a‖ < 1) :
    Inc (fun z => z - a) (2 * Real.pi * Complex.I) := by
  have hi : Inc (fun z => z) (2 * Real.pi * Complex.I) := by
    have := circleLoop_logIncrement (1 : ℂ) one_ne_zero
    rw [one_smul] at this
    exact this
  refine hi.perturb (by fun_prop) ?_
  intro z hz
  simpa [sub_right_comm z a z, mem_sphere_zero_iff_norm.mp hz] using ha

/-- Each zero in the disk contributes a positive increment. This proof only
divides off a linear factor when an interior root actually exists. -/
theorem polynomial_increment (P : ℂ[X]) (hP : ∀ z ∈ T, P.eval z ≠ 0) :
    ∃ n : ℕ, Inc (fun z => P.eval z) (n * (2 * Real.pi * Complex.I)) ∧
      (n = 0 → ∀ z ∈ E, P.eval z ≠ 0) := by
  by_cases hn : ∀ a ∈ E, P.eval a ≠ 0
  · refine ⟨0, ?_, fun _ => hn⟩
    rw [Nat.cast_zero, zero_mul]
    exact inc_zero_of_disk
      (continuous_iff_continuousAt.mpr (fun z => (P.hasDerivAt z).continuousAt)).continuousOn hn
  push Not at hn
  obtain ⟨a,ha,har⟩ := hn
  have ha' : ‖a‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha)
      (fun h => hP a (mem_sphere_zero_iff_norm.mpr h) har)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from har)
  have hq : ∀ z ∈ T, Q.eval z ≠ 0 := by
    intro z hz he
    apply hP z hz
    rw [hQ, eval_mul, he, mul_zero]
  have hq0 : Q ≠ 0 := by
    intro he
    exact hq 1 (by simp [T]) (by simp [he])
  have hlt : Q.natDegree < P.natDegree := by
    rw [hQ, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C]
    omega
  obtain ⟨n,hinc,_⟩ := polynomial_increment Q hq
  refine ⟨n + 1,?_,fun h => by cases h⟩
  have he : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
      (2 * Real.pi * Complex.I) + n * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, hQ]
  exact ((inc_linear ha').mul hinc).congr (fun z _ => by simp)
termination_by P.natDegree

/-- The zero-index test rules out zeros in the entire closed disk. -/
theorem polynomial_nonzero (P : ℂ[X]) (hP : ∀ z ∈ T, P.eval z ≠ 0)
    (hi : Inc (fun z => P.eval z) 0) : ∀ z ∈ E, P.eval z ≠ 0 := by
  obtain ⟨n,h,hn⟩ := polynomial_increment P hP
  have hc := (mul_eq_zero.mp (h.unique hi)).resolve_right period_ne_zero
  exact hn (by exact_mod_cast hc)

end DiskIndex
