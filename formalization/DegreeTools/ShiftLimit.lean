module

public import DegreeTools.ShiftBounds
import Mathlib.Tactic.Linarith

/-! Joint convergence up to a boundary point and exclusion of
cancellation along a displaced factor. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace EdgeShift

def OffRay (w : ℂ) : Prop := w.re < 0 ∨ w.im ≠ 0

theorem OffRay.mul {w : ℂ} (h : OffRay w) {c : ℝ} (hc : 0 < c) : OffRay (c*w) := by
  simp only [OffRay,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  exact h.imp (mul_neg_of_pos_of_neg hc) (mul_ne_zero hc.ne')

variable {α : Type} {l : Filter α} {s : α → ℝ} {t f : α → ℂ} {x w : ℂ}

theorem OffRay.eventually (h : OffRay w) (hf : Tendsto f l (𝓝 w)) :
    ∀ᶠ a in l, OffRay (f a) := by
  rcases h with h|h
  · exact ((Complex.continuous_re.continuousAt.tendsto.comp hf).eventually_lt_const h).mono
      fun _ => Or.inl
  · exact ((Complex.continuous_im.continuousAt.tendsto.comp hf).eventually_ne h).mono
      fun _ => Or.inr

theorem small (hs : Tendsto s l (𝓝[>] 0)) : ∀ᶠ a in l, 0 < s a ∧ s a ≤ 1 :=
  (hs.eventually self_mem_nhdsWithin).and
    ((hs.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one)

theorem lift_limit (hs : Tendsto s l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 x))
    (hr : ∀ᶠ a in l, 0 ≤ (t a).re) :
    Tendsto (fun a => lift (s a) (t a)) l (𝓝 x) := by
  suffices Tendsto (fun a => lift (s a) (t a) - t a) l (𝓝 0) by
    simpa using this.add ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (((small hs).and hr).mono fun a h => lift_error h.1.1 h.1.2 h.2)
  simpa only [zero_mul] using (hs.mono_right nhdsWithin_le_nhds).mul
    (tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((ht.add_const 1).norm.const_mul (1+2*Real.pi)))

theorem exclude_ratio (hs : Tendsto s l (𝓝[>] 0)) (hr : ∀ᶠ a in l, 0 ≤ (t a).re)
    (hf : Tendsto f l (𝓝 w)) (hw : OffRay w) :
    ∀ᶠ a in l, t a / lift (s a) (t a) ≠ f a := by
  have hs' := hs.mono_right nhdsWithin_le_nhds
  rcases hw with h|h
  · have hu := (Complex.continuous_re.continuousAt.tendsto.comp hf).eventually_lt_const
      (show w.re < w.re/2 by linarith)
    filter_upwards [small hs,hr,hu,hs'.eventually_lt_const (show 0 < -(w.re/2) by linarith)]
      with a ha ha' hf' hs'' he
    have hh := ratio_re ha.1 ha.2 ha'
    rw [he] at hh
    change (f a).re < w.re/2 at hf'
    linarith
  · have hh := (Complex.continuous_im.continuousAt.tendsto.comp hf).abs
    have hp : 0 < |w.im| := abs_pos.mpr h
    have ht : Tendsto (fun a => s a * (2*Real.pi+1)) l (𝓝 0) := by
      simpa using hs'.mul_const (2*Real.pi+1)
    filter_upwards [small hs,hr,hh.eventually_const_lt (show |w.im|/2 < |w.im| by linarith),
      ht.eventually_lt_const (show 0 < |w.im|/2 by linarith)] with a ha ha' hf' hs'' he
    have hm := ratio_im ha.1 ha.2 ha'
    rw [he] at hm
    exact (not_lt_of_ge hm) (hs''.trans hf')

theorem ratio_times_zero (hs : Tendsto s l (𝓝[>] 0))
    (hr : ∀ᶠ a in l, 0 ≤ (t a).re) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun a => f a * (t a / lift (s a) (t a))) l (𝓝 0) := by
  apply hf.zero_mul_isBoundedUnder_le
  exact ⟨2,show ∀ᶠ a in l, ‖t a / lift (s a) (t a)‖ ≤ 2 from
    ((small hs).and hr).mono fun _ h => ratio_norm h.1.1 h.1.2 h.2⟩

theorem uniform_on {K : Set ℂ} (hk : IsCompact K) {P : ℝ → ℂ → Prop}
    (h : ∀ x ∈ K, ∀ᶠ a in 𝓝[>] (0:ℝ) ×ˢ 𝓝[K] x, P a.1 a.2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ K, P s z := by
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ K, ((s,z) ∈ Ioi 0 ×ˢ K → P s z) := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have hu := h z hz
    rw [← nhdsWithin_prod_eq,eventually_nhdsWithin_iff] at hu
    exact hu
  exact eventually_nhdsWithin_iff.mpr (hh.mono fun _ hs hpos z hz => hs z hz ⟨hpos,hz⟩)

end EdgeShift
