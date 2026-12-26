module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Analytic logarithms on disks and a lift of a function omitting zero and one. -/

@[expose] public section
noncomputable section
open Metric Set Filter Complex
open scoped Real Topology

namespace DiskBounds

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem branch_diff {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (hg : ContinuousOn g s)
    (he : ∀ z ∈ s, exp (g z) = f z) : DifferentiableOn ℂ g s := by
  intro z hz
  have hn : f z ≠ 0 := by rw [← he z hz]; exact exp_ne_zero _
  have hd := (hf.differentiableAt (hs.mem_nhds hz)).div_const (f z)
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

theorem sqrt_lift (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ ∀ z ∈ ball c R, g z ^ 2 = f z := by
  obtain ⟨L,hL,_,he⟩ := log_lift hr hf hn
  refine ⟨fun z => exp (L z / 2),(hL.div_const _).cexp,fun z hz => ?_⟩
  rw [sq,← exp_add,add_halves,he z hz]

theorem cosh_lift (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ^ 2 - 1 ≠ 0) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ ∀ z ∈ ball c R, cosh (g z) = f z := by
  have hd : DifferentiableOn ℂ (fun z => f z ^ 2 - 1) (ball c R) := by
    simp only [sq]
    exact (hf.mul hf).sub_const _
  obtain ⟨u,hu,he⟩ := sqrt_lift hr hd hn
  have hid (z) (hz : z ∈ ball c R) : (f z + u z) * (f z - u z) = 1 := by
    rw [← sq_sub_sq,he z hz]
    ring
  obtain ⟨g,hg,_,hg'⟩ := log_lift hr (hf.add hu)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨g,hg,fun z hz => ?_⟩
  have hgz : exp (g z) = f z + u z := hg' z hz
  rw [cosh,exp_neg,hgz,inv_eq_of_mul_eq_one_right (hid z hz)]
  ring

def period : ℂ := 2 * π * I

theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

theorem double_lift (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0 ∧ f z ≠ 1) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ cosh (g c) * period = log (f c) ∧
      ∀ z ∈ ball c R, exp (cosh (g z) * period) = f z := by
  obtain ⟨L,hL,hl,he⟩ := log_lift hr hf (fun z hz => (hn z hz).1)
  have h (z) (hz : z ∈ ball c R) : (L z / period)^2 - 1 ≠ 0 := by
    intro h0
    apply (hn z hz).2
    rw [← he z hz]
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1|h1
    · rw [(div_eq_iff period_ne_zero).mp h1,one_mul]
      exact exp_two_pi_mul_I
    · rw [(div_eq_iff period_ne_zero).mp h1,neg_one_mul,exp_neg,period,exp_two_pi_mul_I,inv_one]
  obtain ⟨g,hg,hg'⟩ := cosh_lift hr (hL.div_const period) h
  have hid (z) (hz : z ∈ ball c R) : cosh (g z) * period = L z :=
    (hg' z hz ▸ div_mul_cancel₀ (L z) period_ne_zero)
  exact ⟨g,hg,(hid c (mem_ball_self hr)).trans hl,fun z hz => by rw [hid z hz,he z hz]⟩

end DiskBounds
