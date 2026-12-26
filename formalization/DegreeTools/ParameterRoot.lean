module

public import DegreeTools.NormalizedCover
public import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.LinearCombination

/-! Holomorphic functions on a parameter ball. Logarithms and square
roots with prescribed values, and uniqueness of the choice of sign.
The local logarithm argument generalizes DegreeTools.LogLift. -/

@[expose] public section
noncomputable section
open Metric Set Filter Complex
open scoped ComplexConjugate Topology Real

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {f g : X → ℂ} {c t : X} {R : ℝ}

theorem branch_diff {s : Set X} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (hg : ContinuousOn g s)
    (he : ∀ z ∈ s, exp (g z) = f z) : DifferentiableOn ℂ g s := by
  intro z hz
  have hn : f z ≠ 0 := by rw [← he z hz]; exact exp_ne_zero _
  have hd : DifferentiableAt ℂ (fun w => f w/f z) z := by
    simp_rw [div_eq_mul_inv]
    exact (hf.differentiableAt (hs.mem_nhds hz)).mul_const _
  have hl := (hd.clog (by simp [div_self hn])).add_const (g z)
  apply DifferentiableAt.differentiableWithinAt
  refine hl.congr_of_eventuallyEq ?_
  have ht : ContinuousAt (fun w => (g w - g z).im) z :=
    continuous_im.continuousAt.comp ((hg.continuousAt (hs.mem_nhds hz)).sub (continuousAt_const (y := g z)))
  have h1 : ∀ᶠ w in 𝓝 z, -π < (g w - g z).im :=
    ht.eventually (lt_mem_nhds (by simp [Real.pi_pos]))
  have h2 : ∀ᶠ w in 𝓝 z, (g w - g z).im < π :=
    ht.eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [h1,h2,hs.mem_nhds hz] with w hw hw' hws
  change g w = log (f w / f z) + g z
  rw [← he w hws,← he z hz,← exp_sub,log_exp hw hw'.le,sub_add_cancel]

theorem log_lift (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ g c = log (f c) ∧
      ∀ z ∈ ball c R, exp (g z) = f z := by
  have hc : c ∈ ball c R := mem_ball_self hr
  let := (convex_ball c R).contractibleSpace ⟨c,hc⟩
  have hs : IsSimplyConnected (ball c R) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L,hl,he⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_ball hf.continuousOn
    (by rintro ⟨z,hz,h⟩; exact hn z hz h)
  have he' : ∀ z ∈ ball c R, exp (L z) = f z := fun _ hz => he hz
  refine ⟨fun z => L z - L c + log (f c),
    ((branch_diff isOpen_ball hf hl he').sub_const _).add_const _,by simp,fun z hz => ?_⟩
  rw [exp_add,exp_sub,he' z hz,he' c hc,exp_log (hn c hc),div_mul_cancel₀ _ (hn c hc)]


theorem root_at (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball (0:X) R))
    (hn : ∀ z ∈ ball (0:X) R, f z ≠ 0) {b : ℂ} (hb : f 0 = b^2) :
    ∃ g, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = b ∧ ∀ z ∈ ball 0 R, g z ^ 2 = f z := by
  obtain ⟨L,hL,_,he⟩ := log_lift hr hf hn
  refine ⟨fun z => exp ((L z - L 0) / 2)*b,by
    simp_rw [div_eq_mul_inv]
    exact (((hL.sub_const _).mul_const _).cexp).mul_const _,
    by simp,fun z hz => ?_⟩
  simp only [mul_pow,sq (exp _),← exp_add,add_halves,exp_sub,he z hz,he _ (mem_ball_self hr)]
  rw [← hb,div_mul_cancel₀ _ (hn _ (mem_ball_self hr))]

omit [NormedSpace ℂ X] in
theorem sign_constant {D : Set X} (hc : IsPreconnected D) (hf : ContinuousOn f D)
    (hs : ∀ z ∈ D, f z ^ 2 = 1) (ht : t ∈ D) (hz : c ∈ D) : f t = f c := by
  refine hc.induction₂ (fun a b => f a = f b) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h' => h'.symm) ht hz
  intro a ha
  have hn : f a ≠ -f a := fun he => by
    have h : f a = 0 := by linear_combination he / 2
    simpa [h] using hs a ha
  filter_upwards [(hf a ha).eventually (eventually_ne_nhds hn),self_mem_nhdsWithin]
    with y hy hy'
  exact ((sq_eq_sq_iff_eq_or_eq_neg.mp ((hs y hy').trans (hs a ha).symm)).resolve_right hy).symm

omit [NormedSpace ℂ X] in
theorem root_sign {D : Set X} (hc : IsPreconnected D) (hf : ContinuousOn f D)
    (hg : ContinuousOn g D) (hs : ∀ z ∈ D, f z ^ 2 = g z ^ 2) (hn : ∀ z ∈ D, g z ≠ 0)
    (ht : t ∈ D) (hz : c ∈ D) (he : f t = g t) : f c = g c := by
  have hh := sign_constant hc (hf.div hg hn)
    (fun z h => by rw [Pi.div_apply,div_pow,hs z h,div_self (pow_ne_zero _ (hn _ h))]) hz ht
  rw [Pi.div_apply,Pi.div_apply,he,div_self (hn t ht)] at hh
  exact (div_eq_one_iff_eq (hn c hz)).mp hh

variable [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X]

omit [NormedSpace ℂ X] [StarModule ℂ X] in
theorem reflect_mem (ht : t ∈ ball (0:X) R) : star t ∈ ball (0:X) R := by
  rw [mem_ball_zero_iff,norm_star]
  exact mem_ball_zero_iff.mp ht

theorem reflect_diff (hf : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (fun t => conj (f (star t))) (ball 0 R) := by
  intro t ht
  have hd := (hf.differentiableAt (isOpen_ball.mem_nhds (reflect_mem ht))).star_star
  rw [star_star] at hd
  exact hd.differentiableWithinAt

end Fiber
