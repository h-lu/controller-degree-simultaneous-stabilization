module

public import DegreeTools.DiskCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Normalized disk projections and their extremal property. -/

@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Topology

namespace Fiber

variable {S : Set ℂ} {p f : ℂ → ℂ} {a : ℂ}

structure Centered (S : Set ℂ) (p : ℂ → ℂ) : Prop extends Cover S p where
  zero : p 0 = 0
  positive : deriv p 0 = (‖deriv p 0‖ : ℂ)

theorem rotate_mem (ha : ‖a‖ = 1) {x : ℂ} (hx : x ∈ U) : a*x ∈ U := by
  simpa [mem_ball_zero_iff,norm_mul,ha] using mem_ball_zero_iff.mp hx

theorem Cover.rotate (h : Cover S p) (ha : ‖a‖ = 1) : Cover S (fun z => p (a*z)) := by
  have hi : ‖a⁻¹‖ = 1 := by rw [norm_inv,ha,inv_one]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  refine ⟨h.fin,h.diff.comp (differentiableOn_id.const_mul a)
    (fun _ hx => rotate_mem ha hx),fun _ hx => h.avoids _ (rotate_mem ha hx),?_⟩
  intro c r f z x hf hm hz hx he
  obtain ⟨g,hg,hgm,hg₀,he'⟩ := h.lift hf hm hz (rotate_mem ha hx) he
  refine ⟨fun w => a⁻¹*g w,hg.const_mul _,
    fun _ hw => rotate_mem hi (hgm hw),by dsimp; rw [hg₀,inv_mul_cancel_left₀ hn],?_⟩
  exact fun w hw => by dsimp; rw [mul_inv_cancel_left₀ hn,he' w hw]

theorem Punctures.centered (h : Punctures S) : ∃ p, Centered S p := by
  obtain ⟨p,hp,h₀⟩ := h.cover
  have hz : (0:ℂ) ∈ U := mem_ball_self one_pos
  have hn := hp.deriv_ne hz
  let a := (‖deriv p 0‖ : ℂ)/deriv p 0
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hn)]
  refine ⟨_,hp.rotate ha,by simpa using h₀,?_⟩
  have hd := (hp.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hi : HasDerivAt (fun z : ℂ => a*z) a 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul a
  have hd' : HasDerivAt p (deriv p 0) (a*0) := by rw [mul_zero]; exact hd
  have he : deriv (fun z => p (a*z)) 0 = (‖deriv p 0‖ : ℂ) := by
    refine (hd'.comp 0 hi).deriv.trans ?_
    unfold a
    field_simp
  rw [he,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem Cover.comparison (h : Cover S p) (hf : DifferentiableOn ℂ f U)
    (hm : ∀ x ∈ U, f x ∉ S) (hz : p 0 = f 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ MapsTo g U U ∧ g 0 = 0 ∧
      (∀ x ∈ U, p (g x) = f x) ∧ deriv p 0 * deriv g 0 = deriv f 0 ∧ ‖deriv g 0‖ ≤ 1 := by
  have h₀ : (0:ℂ) ∈ U := mem_ball_self one_pos
  obtain ⟨g,hg,hgm,hgz,he⟩ := h.lift hf hm h₀ h₀ hz
  have hn := isOpen_ball.mem_nhds h₀
  have hp := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hgm h₀))).hasDerivAt
  have hi := hp.comp 0 (hg.differentiableAt hn).hasDerivAt
  have he' : p ∘ g =ᶠ[𝓝 0] f := by filter_upwards [hn] with w hw; exact he w hw
  rw [hgz] at hi
  refine ⟨g,hg,hgm,hgz,he,(hi.congr_of_eventuallyEq he'.symm).deriv.symm,
    Complex.norm_deriv_le_one_of_mapsTo_ball hg ?_ one_pos⟩
  rw [hgz]
  exact fun _ hx => ball_subset_closedBall (hgm hx)

theorem Cover.optimal (h : Cover S p) (hf : DifferentiableOn ℂ f U)
    (hm : ∀ x ∈ U, f x ∉ S) (hz : p 0 = f 0) :
    ‖deriv f 0‖ ≤ ‖deriv p 0‖ := by
  obtain ⟨_,_,_,_,_,he,hle⟩ := h.comparison hf hm hz
  rw [← he,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hle

theorem Centered.unique (h : Centered S p) (h' : Centered S f) : EqOn p f U := by
  have hz := h.zero.trans h'.zero.symm
  have he := (h.optimal h'.diff h'.avoids hz).antisymm (h'.optimal h.diff h.avoids hz.symm)
  have hd : deriv f 0 = deriv p 0 :=
    h'.positive.trans ((congrArg Complex.ofReal he).trans h.positive.symm)
  obtain ⟨g,hg,hm,h₀,hg',he',_⟩ := h.comparison h'.diff h'.avoids hz
  have hz' : (0:ℂ) ∈ U := mem_ball_self one_pos
  have hd' := mul_left_cancel₀ (h.deriv_ne hz')
    (he'.trans (hd.trans (mul_one _).symm))
  have hm' : MapsTo g U (closedBall (g 0) 1) := by
    rw [h₀]
    exact fun _ hx => ball_subset_closedBall (hm hx)
  have hi := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg hm' hz'
    (by simp [dslope_same,hd'])
  intro x hx
  have he'' : g x = x := by simpa [dslope_same,hd',h₀] using hi hx
  simpa [he''] using hg' x hx

end Fiber
