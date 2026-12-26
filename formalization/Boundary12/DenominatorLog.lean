module

public import Boundary12.RayLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Integrate the weighted Poisson estimate along each radius by
adding a primitive with nonnegative derivative. Only points of the
core disk occur after final dilation. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric Set

namespace Boundary12

variable {δ K t : ℝ} {v : ℂ} {H : ℂ → ℝ}

def correction (δ t : ℝ) := t*loss δ - 2*Real.log (1-t*core δ)

theorem correction_slope (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (ht : t ∈ Icc (1/2 : ℝ) 1)
    (hv : ‖v‖ ≤ core δ) :
    ∃ d : ℝ, HasDerivAt (correction δ) d t ∧ loadAt δ ((t:ℂ)*v) ≤ d := by
  obtain ⟨h₁,h₂⟩ := segment_bound ht hv
  have ha := sub_pos.mpr (h₂.trans_lt (core_lt hδ))
  have hb := div_le_div_of_nonneg_left zero_le_one ha (sub_le_sub_left h₁ 1)
  have hd : HasDerivAt (fun x : ℝ => 1 - x*core δ) (-core δ) t := by
    simpa using! (((hasDerivAt_id' t).mul_const (core δ)).const_sub 1)
  refine ⟨_,((hasDerivAt_id' t).mul_const (loss δ)).sub
    ((hd.log ha.ne').const_mul 2),?_⟩
  have hc : 1 ≤ 2*core δ := by unfold core; linarith
  have he := div_le_div_of_nonneg_right hc ha.le
  unfold loadAt
  rw [neg_div,mul_neg,← mul_div_assoc]
  linarith

theorem Envelope.ray_monotone (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hk : 0 < K) (hv : ‖v‖ ≤ core δ) :
    let n := countArcs δ
    let m := nodeWeight H n
    MonotoneOn (fun t => δ * rayLog n m v t + 21000*K * correction δ t) (Icc (1/2) 1) := by
  let n := countArcs δ
  let m := nodeWeight H n
  let f := fun t => δ * rayLog n m v t + 21000*K * correction δ t
  have hd (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) 1) : ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d := by
    have hx := (segment_bound ht hv).1.trans (segment_bound ht hv).2
    have hx' := hx.trans_lt (core_lt hδ)
    obtain ⟨a,ha,ha'⟩ := rayLog_slope n m ht hx'
    obtain ⟨b,hb,hb'⟩ := correction_slope hδ hδ' ht hv
    refine ⟨_,(ha.const_mul δ).add (hb.const_mul (21000*K)),?_⟩
    have hh := (h.upper _ (zero_disk.mpr hx')).trans (mul_le_mul_of_nonneg_left hb' hk.le)
    have hh' : δ * poissonSum n m ((t:ℂ)*v) ≤ 21000 * H ((t:ℂ)*v) := (h.weights hδ hδ' hx).2
    linarith [mul_le_mul_of_nonneg_left ha' hδ.le]
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d,hd',hp⟩ := hd t (interior_subset ht)
    rwa [hd'.deriv]

theorem correction_one (hδ : 0 < δ) : correction δ 1 = 3*loss δ := by
  rw [correction,one_mul,one_mul,core,sub_sub_cancel,loss,
    Real.log_div hδ.ne' two_ne_zero,Real.log_div two_ne_zero hδ.ne']
  ring

theorem correction_half (hδ : 0 < δ) (hδ' : δ ≤ 1/2) : 0 ≤ correction δ (1/2) := by
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have hn := Real.log_nonpos (by linarith [core_lt hδ] : 0 ≤ 1-(1/2)*core δ)
    (by linarith [core_pos hδ'])
  unfold correction
  linarith

theorem Envelope.denominator_log (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hk : 0 < K) (hv : ‖v‖ ≤ core δ) :
    let n := countArcs δ
    let m := nodeWeight H n
    (-(105000*K * baseCost δ)) ≤ ∑ j ∈ Finset.range n, (m j : ℝ)*Real.log ‖circleNode n j - v‖ := by
  let n := countArcs δ
  let m := nodeWeight H n
  have hh := h.ray_monotone hδ hδ' hk hv (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp only [correction_one hδ] at hh
  have he : δ * baseCost δ = loss δ := by
    rw [baseCost,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  have hl := rayLog_half n m (hv.trans (core_lt hδ).le)
  have hn : (↑(∑ j ∈ Finset.range n, m j) : ℝ) ≤ 42000*K * baseCost δ := h.degree hδ hδ' hk
  have hb : -(105000*K * baseCost δ) ≤ rayLog n m v 1 := by
    apply le_of_mul_le_mul_left _ hδ
    linarith [congrArg (fun x => K*x) he,mul_nonneg hk.le (correction_half hδ hδ'),
      mul_le_mul_of_nonneg_left hl hδ.le,mul_le_mul_of_nonneg_left hn hδ.le]
  simpa only [rayLog,Complex.ofReal_one,one_mul] using hb

end Boundary12
