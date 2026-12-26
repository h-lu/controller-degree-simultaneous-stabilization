module

public import DegreeTools.LiftLimit
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A holomorphic disk cover of a finitely punctured plane. We use the
pointed disk lifting property, including for disks based off center. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskBounds
open scoped Topology

namespace Fiber

structure Cover (S : Set ℂ) (p : ℂ → ℂ) : Prop where
  fin : S.Finite
  diff : DifferentiableOn ℂ p U
  avoids : ∀ x ∈ U, p x ∉ S
  lift : ∀ {c : ℂ} {r : ℝ} {f : ℂ → ℂ} {z x : ℂ}, DifferentiableOn ℂ f (ball c r) →
    (∀ y ∈ ball c r, f y ∉ S) → z ∈ ball c r → x ∈ U → p x = f z →
    Lifts p f (ball c r) z x

variable {S V : Set ℂ} {p f g : ℂ → ℂ} {x z c : ℂ} {r : ℝ}

theorem Punctures.cover (hs : Punctures S) : ∃ p, Cover S p ∧ p 0 = 0 := by
  obtain ⟨R,F,h⟩ := hs.exhaust
  obtain ⟨p,hp,φ,hφ,hl⟩ := h.limit hs
  have h' := h.subseq hφ
  exact ⟨p,⟨hs.fin,hp,h'.avoids hs hp hl,h'.lift hs hl⟩,h'.center hl⟩

theorem Cover.inverse (h : Cover S p) (hx : x ∈ U) (hz : p x ∈ ball c r)
    (hs : ball c r ⊆ Sᶜ) : Lifts p id (ball c r) (p x) x :=
  h.lift differentiableOn_id (fun _ hy => hs hy) hz hx rfl

theorem Cover.deriv_ne (h : Cover S p) (hx : x ∈ U) : deriv p x ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.fin.isClosed.isOpen_compl _ (h.avoids _ hx)
  have hz := mem_ball_self (x := p x) hr
  obtain ⟨g,hg,_,he,hpg⟩ := h.inverse hx hz hs
  have h₁ := (h.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  rw [← he] at h₁
  have h₂ := h₁.comp (p x) (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hi : p ∘ g =ᶠ[𝓝 (p x)] id := by
    filter_upwards [ball_mem_nhds (p x) hr] with w hw
    exact hpg w hw
  have he' := (h₂.congr_of_eventuallyEq hi.symm).unique (hasDerivAt_id _)
  rw [he] at he'
  exact left_ne_zero_of_mul (he'.symm ▸ one_ne_zero)

theorem Cover.onto (h : Cover S p) {y : ℂ} (hy : y ∉ S) : ∃ x ∈ U, p x = y := by
  have hc := (h.fin.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have h₀ : (0:ℂ) ∈ U := mem_ball_self one_pos
  have he : p 0 ∈ p '' U ↔ y ∈ p '' U := by
    refine hc.induction₂ (fun a b => a ∈ p '' U ↔ b ∈ p '' U) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h' => h'.symm) (h.avoids _ h₀) hy
    intro a ha
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.fin.isClosed.isOpen_compl _ ha
    have hi {v w} (hv : v ∈ ball a r) (hw : w ∈ ball a r)
        (h' : v ∈ p '' U) : w ∈ p '' U := by
      obtain ⟨x,hx,rfl⟩ := h'
      obtain ⟨g,_,hg,_,he⟩ := h.inverse hx hv hs
      exact ⟨g w,hg hw,he w hw⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
    exact ⟨hi (mem_ball_self hr) hb,hi hb (mem_ball_self hr)⟩
  exact he.mp ⟨0,h₀,rfl⟩

theorem Cover.unique (h : Cover S p) (ho : IsOpen V) (hc : IsPreconnected V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) (hz : z ∈ V)
    (hx : f z ∈ U) (he : f z = g z) (hp : ∀ y ∈ V, p (f y) = p (g y)) : EqOn f g V := by
  have ha := (h.diff.analyticOnNhd isOpen_ball _ hx).hasStrictDerivAt
  have hi := ha.eventually_left_inverse (h.deriv_ne hx)
  have hn := ho.mem_nhds hz
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd ho) hc hz ?_
  have hg' : Tendsto g (𝓝 z) (𝓝 (f z)) := he.symm ▸ (hg.continuousOn.continuousAt hn)
  filter_upwards [(hf.continuousOn.continuousAt hn).eventually hi,hg'.eventually hi,hn]
    with y h₁ h₂ hy
  exact h₁.symm.trans ((congrArg _ (hp y hy)).trans h₂)

end Fiber
