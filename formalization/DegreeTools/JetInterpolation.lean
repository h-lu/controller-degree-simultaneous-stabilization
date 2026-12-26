module

public import DegreeTools.AnalyticDivision
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Interpolate a zero-free function modulo a real polynomial on the disk,
then extend a holomorphic quotient across the circle. -/

@[expose] public section
noncomputable section
open Metric Set Filter Polynomial
open scoped Topology ComplexConjugate

namespace DiskBounds

variable {P : ℂ[X]} {f : ℂ → ℂ}

theorem exp_division {a b h p : ℂ} (he : a - b = p * h) :
    Complex.exp a - Complex.exp b =
      p * (h * dslope Complex.exp 0 (a-b) * Complex.exp b) := by
  have hx := sub_smul_dslope Complex.exp 0 (a-b)
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at hx
  calc
    _ = (Complex.exp (a-b) - 1) * Complex.exp b := by
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    _ = _ := by rw [← hx,he]; ring

theorem interpolate_log (hp : P ≠ 0) (hs : ∀ z, P.eval (conj z) = conj (P.eval z))
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : ∀ z ∈ ball (0:ℂ) 1, f (conj z) = conj (f z)) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g (conj z) = conj (g z)) ∧
      DifferentiableOn ℂ h (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1, f z - g z = P.eval z * h z := by
  obtain ⟨g,h,hg,hh,he⟩ := analytic_remainder hp hf
  refine ⟨realPart g,realPart h,(hg.add (reflect_global hg)).div_const _,
    realPart_symm _,realPart_diff hh,fun z hz => ?_⟩
  have hc : conj z ∈ ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  have h' := congrArg conj (he _ hc)
  simp only [map_sub,map_mul,hr z hz,hs z,starRingEnd_self_apply] at h'
  unfold realPart reflect
  linear_combination (he z hz) / 2 + h' / 2

theorem interpolate_nonzero (hp : P ≠ 0) (hs : ∀ z, P.eval (conj z) = conj (P.eval z))
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : ∀ z ∈ ball (0:ℂ) 1, f (conj z) = conj (f z))
    (hn : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g (conj z) = conj (g z)) ∧
      (∀ z, g z ≠ 0) ∧ DifferentiableOn ℂ h (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1, f z - g z = P.eval z * h z := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hx := hn 0 h0
  have hc : conj (f 0) = f 0 := by simpa using (hr 0 h0).symm
  obtain ⟨L,hL,hl,hl'⟩ := real_log zero_lt_one (hf.div_const (f 0))
    (fun z hz => div_ne_zero (hn z hz) hx) (div_self hx)
    (fun z hz => by simp [hr z hz,hc])
  obtain ⟨g,h,hg,hg',hh,he⟩ := interpolate_log hp hs hL hl'
  have hd : DifferentiableOn ℂ (dslope Complex.exp 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr Complex.differentiable_exp.differentiableOn
  refine ⟨fun z => Complex.exp (g z) * f 0,
    fun z => (h z * dslope Complex.exp 0 (L z - g z) * Complex.exp (g z)) * f 0,
    hg.cexp.mul_const _,fun z => by simp [hg' z,Complex.exp_conj,hc],
    fun z => mul_ne_zero (Complex.exp_ne_zero _) hx,?_,fun z hz => ?_⟩
  · exact ((hh.mul (hd.comp (hL.sub hg.differentiableOn) (mapsTo_univ _ _))).mul
      hg.cexp.differentiableOn).mul_const _
  · have hu := exp_division (he z hz)
    have h' : Complex.exp (L z) * f 0 = f z := by rw [hl z hz,div_mul_cancel₀ _ hx]
    rw [← mul_assoc (P.eval z),← hu,sub_mul,h']

theorem extend_quotient {a p : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hp : Differentiable ℂ p) (ht : ∀ z ∈ sphere (0:ℂ) 1, p z ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (he : ∀ z ∈ ball (0:ℂ) 1, a z = p z * f z) :
    ∃ R : ℝ, 1 < R ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, a z = p z * g z := by
  classical
  let g := fun z => if z ∈ ball (0:ℂ) 1 then f z else a z / p z
  let U := ball (0:ℂ) 1 ∪ {z | p z ≠ 0}
  have hu : IsOpen U := isOpen_ball.union (isOpen_ne_fun hp.continuous continuous_const)
  have hs : closedBall (0:ℂ) 1 ⊆ U := by
    intro z hz
    rcases (mem_closedBall.mp hz).lt_or_eq with h|h
    · exact Or.inl (mem_ball.mpr h)
    · exact Or.inr (ht z (mem_sphere.mpr h))
  have hg : DifferentiableOn ℂ g U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases hz with h|h
    · exact (hf.differentiableAt (isOpen_ball.mem_nhds h)).congr_of_eventuallyEq
        ((eventually_mem_set.mpr (isOpen_ball.mem_nhds h)).mono fun w hw => ite_eq_left hw)
    · change p z ≠ 0 at h
      refine ((ha z).div (hp z) h).congr_of_eventuallyEq ?_
      filter_upwards [(hp z).continuousAt.eventually_ne h] with w hw
      by_cases hb : w ∈ ball (0:ℂ) 1
      · simp only [g,Pi.div_apply,ite_eq_left hb,he w hb,mul_div_cancel_left₀ _ hw]
      · simp only [g,Pi.div_apply,ite_eq_right hb]
  obtain ⟨d,hd,h'⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hu hs
  rw [thickening_closedBall hd zero_le_one] at h'
  refine ⟨d+1,by linarith,g,hg.mono h',fun z hz => ?_⟩
  rcases (mem_closedBall.mp hz).lt_or_eq with h|h
  · simp only [g,ite_eq_left (mem_ball.mpr h),he z (mem_ball.mpr h)]
  · have hb : z ∉ ball (0:ℂ) 1 := fun h' => (mem_ball.mp h').ne h
    simp only [g,ite_eq_right hb,mul_div_cancel₀ _ (ht z (mem_sphere.mpr h))]

end DiskBounds
