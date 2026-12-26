module

public import DegreeTools.LogLift
public import DegreeTools.LogIncrement
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real holomorphic interpolation of logarithms, with all jets retained.
Dividing by one linear factor removes one multiplicity of a root. -/

@[expose] public section
noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ComplexConjugate

namespace DiskBounds

variable {P : ℂ[X]} {f : ℂ → ℂ} {R : ℝ}

/-- Analytic division on an open disk. Roots outside the disk require
no constraint on the interpolant. -/
theorem analytic_remainder {P : ℂ[X]} {f : ℂ → ℂ} (hp : P ≠ 0) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ DifferentiableOn ℂ h (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, f z - g z = P.eval z * h z := by
  by_cases hn : ∀ a ∈ ball (0:ℂ) R, P.eval a ≠ 0
  · refine ⟨fun _ => 0,fun z => f z / P.eval z,differentiable_const _,
      hf.div (fun z _ => (P.hasDerivAt z).differentiableAt.differentiableWithinAt) hn,?_⟩
    intro z hz
    rw [sub_zero,mul_div_cancel₀ _ (hn z hz)]
  push Not at hn
  obtain ⟨a,ha,h0⟩ := hn
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from h0)
  have hq0 : Q ≠ 0 := by intro h; rw [h,mul_zero] at hq; exact hp hq
  have hl : Q.natDegree < P.natDegree := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero a) hq0,natDegree_X_sub_C]
    omega
  have hd := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr hf
  obtain ⟨g,h,hg,hh,he⟩ := analytic_remainder hq0 hd
  refine ⟨fun z => f a + (z-a) * g z,h,by fun_prop,hh,fun z hz => ?_⟩
  have hx := sub_smul_dslope f a z
  rw [smul_eq_mul] at hx
  rw [hq,eval_mul,eval_sub,eval_X,eval_C]
  linear_combination -hx + (z-a) * he z hz
termination_by P.natDegree

def reflect (f : ℂ → ℂ) : ℂ → ℂ := fun z => conj (f (conj z))

theorem reflect_diff (hf : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (reflect f) (ball 0 R) := by
  intro z hz
  have hc : conj z ∈ ball (0:ℂ) R := by simpa [mem_ball_zero_iff] using hz
  exact (differentiableAt_conj_conj_iff.mpr
    (hf.differentiableAt (isOpen_ball.mem_nhds hc))).differentiableWithinAt

theorem reflect_global (hf : Differentiable ℂ f) :
    Differentiable ℂ (reflect f) := fun z => differentiableAt_conj_conj_iff.mpr (hf (conj z))

def realPart (g : ℂ → ℂ) := fun z => (g z + reflect g z) / 2

theorem realPart_symm (g : ℂ → ℂ) (z : ℂ) : realPart g (conj z) = conj (realPart g z) := by
  simp [reflect,realPart,add_comm,map_ofNat]

theorem realPart_diff (hf : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (realPart f) (ball 0 R) :=
  (hf.add (reflect_diff hf)).div_const _

theorem real_log (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) (h0 : f 0 = 1)
    (hs : ∀ z ∈ ball (0:ℂ) R, f (conj z) = conj (f z)) :
    ∃ g, DifferentiableOn ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0:ℂ) R, Complex.exp (g z) = f z) ∧
      ∀ z ∈ ball (0:ℂ) R, g (conj z) = conj (g z) := by
  obtain ⟨g,hg,hg0,he⟩ := log_lift hr hf hn
  rw [h0,Complex.log_one] at hg0
  let S := ball (0:ℂ) R
  let A : S → ℂ := fun z => g z
  let B : S → ℂ := fun z => reflect g z
  have ha : Continuous A := continuousOn_iff_continuous_domRestrict.mp hg.continuousOn
  have hb : Continuous B := continuousOn_iff_continuous_domRestrict.mp (reflect_diff hg).continuousOn
  have hh (z : S) : Complex.exp (A z) = Complex.exp (B z) := by
    have hc : conj z.1 ∈ S := by
      apply mem_ball_zero_iff.mpr
      rw [Complex.norm_conj]
      exact mem_ball_zero_iff.mp z.2
    simp [A,B,reflect,Complex.exp_conj,he _ z.2,he _ hc,hs _ z.2]
  have : PreconnectedSpace S := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  refine ⟨g,hg,he,fun z hz => ?_⟩
  have h := OAI.Brennan.log_lifts_difference_constant ha hb hh ⟨0,mem_ball_self hr⟩ ⟨z,hz⟩
  simp [A,B,reflect,hg0,sub_eq_zero] at h
  rw [h]
  simp

end DiskBounds
