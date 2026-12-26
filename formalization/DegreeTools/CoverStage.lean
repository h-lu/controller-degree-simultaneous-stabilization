module

public import DegreeTools.DoubleCover
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite stages of a disk uniformization by successive two-sheeted
maps. At each stage the target punctures can still have preimages, but
every holomorphic disk avoiding them lifts from every point above it. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped Topology

namespace Fiber

def initial (R : ℝ) (z : ℂ) := (R:ℂ)*z

inductive Stage (S : Set ℂ) (R : ℝ) : (ℂ → ℂ) → Prop
  | base : Stage S R (initial R)
  | branch {p : ℂ → ℂ} {b : ℂ} (hp : Stage S R p) (hb : b ∈ U)
      (he : p (b^2) ∈ S) : Stage S R (p ∘ double b)

def Lifts (p f : ℂ → ℂ) (V : Set ℂ) (z x : ℂ) :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ MapsTo g V U ∧ g z = x ∧ ∀ w ∈ V, p (g w) = f w

variable {R r : ℝ} {S : Set ℂ} {p f : ℂ → ℂ} {x z c : ℂ}

theorem Stage.zero (h : Stage S R p) : p 0 = 0 := by
  induction h with
  | base => simp [initial]
  | branch _ _ _ ih => rw [Function.comp_apply,double_zero,ih]

theorem Stage.diff (h : Stage S R p) : DifferentiableOn ℂ p U := by
  induction h with
  | base => unfold initial; fun_prop
  | branch _ hb _ ih => exact ih.comp (double_diff hb) (fun _ hx => double_open hb hx)

theorem Stage.lift (h : Stage S R p) (hR : 0 < R) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hm : MapsTo f (ball c r) (ball 0 R \ S))
    (hz : z ∈ ball c r) (hx : x ∈ U) (he : p x = f z) :
    Lifts p f (ball c r) z x := by
  induction h generalizing x with
  | base =>
    have hn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    refine ⟨fun w => f w/R,hf.div_const _,fun w hw => ?_,?_,fun w _ => mul_div_cancel₀ _ hn⟩
    · rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_one hR]
      exact mem_ball_zero_iff.mp (hm hw).1
    · exact (div_eq_iff hn).mpr (by rw [mul_comm]; exact he.symm)
  | @branch q b _ hb hq ih =>
    obtain ⟨g,hg,hg',h₁,h₂⟩ := ih (double_open hb hx) he
    have hn (w) (hw : w ∈ ball c r) : g w ≠ b^2 := by
      intro he'
      apply (hm hw).2
      rw [← h₂ _ hw,he']
      exact hq
    obtain ⟨l,hl,hl',h₃,h₄⟩ := double_lift hb hr hg hg' hn hz hx h₁.symm
    exact ⟨l,hl,hl',h₃,fun w hw => (congrArg q (h₄ w hw)).trans (h₂ _ hw)⟩

theorem Stage.lower (h : Stage S R p) (hr : 0 < r) (hr' : r ≤ R)
    (hs : ∀ z ∈ ball (0:ℂ) r, z ∉ S) : r ≤ ‖deriv p 0‖ := by
  have hz := mem_ball_self (x := (0:ℂ)) hr
  have hx := mem_ball_self (x := (0:ℂ)) one_pos
  obtain ⟨g,hg,hm,h₁,h₂⟩ := h.lift (hr.trans_le hr') hr
    (f := id) differentiableOn_id (fun w hw => ⟨ball_subset_ball hr' hw,hs w hw⟩) hz hx h.zero
  have h₃ := Complex.norm_deriv_le_div_of_mapsTo_ball hg (R₂ := 1)
    (by rw [h₁]; exact fun _ hw => ball_subset_closedBall (hm hw)) hr
  have h₄ := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt.comp 0
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hi := h₄.congr_of_eventuallyEq (f₁ := id)
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hz)).mono fun w hw => (h₂ w hw).symm)
  have he := congrArg norm hi.deriv
  rw [(hasDerivAt_id _).deriv,norm_one,norm_mul,h₁] at he
  have hh := he.le.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ hr,one_mul,mul_one] at hh
  exact hh

theorem exists_stage {ρ : ℝ} (hρ : ρ < 1) (hr : 0 < r) (hr' : r ≤ R)
    (hs : ∀ z ∈ ball (0:ℂ) r, z ∉ S) :
    ∃ p, Stage S R p ∧ ∀ x ∈ closedBall (0:ℂ) ρ, p x ∉ S := by
  let A := {d : ℝ | ∃ p, Stage S R p ∧ ‖deriv p 0‖ = d}
  have hn : A.Nonempty := ⟨_,_,Stage.base,rfl⟩
  have hb : BddBelow A := ⟨r,by rintro _ ⟨g,hg,rfl⟩; exact hg.lower hr hr' hs⟩
  have he : 0 < (1-ρ)^2/8 := by have := sub_pos.mpr hρ; positivity
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (sInf A) (mul_pos hr he))
  refine ⟨p,hp,fun x hx hx' => ?_⟩
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x zero_lt_two
  have h₁ := open_of_sq (closedBall_subset_ball hρ hx)
  have h₂ : sInf A ≤ ‖deriv (p ∘ double b) 0‖ :=
    csInf_le hb ⟨_,hp.branch h₁ hx',rfl⟩
  have h₀ := mem_ball_self (x := (0:ℂ)) one_pos
  have h₃ := (hp.diff.differentiableAt (isOpen_ball.mem_nhds (double_open h₁ h₀))).hasDerivAt.comp 0
    ((double_diff h₁).differentiableAt (isOpen_ball.mem_nhds h₀)).hasDerivAt
  rw [h₃.deriv,norm_mul,double_zero] at h₂
  have h₄ := mul_le_mul_of_nonneg_left (double_bound h₁ hρ (mem_closedBall_zero_iff.mp hx))
    (norm_nonneg (deriv p 0))
  linarith [mul_le_mul_of_nonneg_right (hp.lower hr hr' hs) he.le]

end Fiber
