module

public import Boundary12.PoissonSampling
import Mathlib.Tactic.Linarith

/-! Integer multiplicities. A two-sided estimate for the Poisson sum
controls both the approximation and the logarithm of the denominator. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric OAI.CrouzeixHilbert.Conformal

namespace Boundary12

variable {δ K : ℝ} {H : ℂ → ℝ} {x : ℂ}

def nodeWeight (H : ℂ → ℝ) (n j : ℕ) := ⌈12 * H (circleNode n j)⌉₊

def poissonSum (n : ℕ) (m : ℕ → ℕ) (x : ℂ) : ℝ :=
  ∑ j ∈ Finset.range n, (m j : ℝ) * poissonKernel 0 x (circleNode n j)

theorem Envelope.weights (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hx : ‖x‖ ≤ core δ) :
    let n := countArcs δ
    let m := nodeWeight H n
    128 * H x ≤ δ * poissonSum n m x ∧ δ * poissonSum n m x ≤ 21000 * H x := by
  let n := countArcs δ
  let m := nodeWeight H n
  have hx' := zero_disk.mpr (hx.trans_lt (core_lt hδ))
  have he : E ⊆ ball (0:ℂ) (width δ) := closedBall_subset_ball (width_gt hδ)
  have hl (j) : 12*(poissonKernel 0 x (circleNode n j) * H (circleNode n j)) ≤
        (m j : ℝ) * poissonKernel 0 x (circleNode n j) ∧
        (m j : ℝ) * poissonKernel 0 x (circleNode n j) ≤
        13*(poissonKernel 0 x (circleNode n j) * H (circleNode n j)) := by
    have hj := circleNode_mem n j
    have ht := h.lower _ (he (sphere_subset_closedBall hj))
    have hp := poissonKernel_nonneg hx' hj
    have hm₁ : 12*H (circleNode n j) ≤ (m j : ℝ) := Nat.le_ceil _
    have hm₂ : (m j : ℝ) ≤ 13*H (circleNode n j) :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ 12*H (circleNode n j))).le.trans (by linarith)
    constructor <;> linarith [mul_le_mul_of_nonneg_right hm₁ hp,mul_le_mul_of_nonneg_right hm₂ hp]
  have h₁ := Finset.sum_le_sum (s := Finset.range n) (fun j _ => (hl j).1)
  have h₂ := Finset.sum_le_sum (s := Finset.range n) (fun j _ => (hl j).2)
  rw [← Finset.mul_sum] at h₁ h₂
  have h₃ := h.sample hδ hδ' hx
  have hn₁ : (n:ℝ) * H x ≤ poissonSum n m x := h₃.1.trans h₁
  have hn₂ : poissonSum n m x ≤ 13*(12*((n:ℝ) * H x)) :=
    h₂.trans (mul_le_mul_of_nonneg_left h₃.2 (by norm_num))
  have hxp := zero_le_one.trans (h.lower _ (he (ball_subset_closedBall hx')))
  have hc : 128 ≤ δ * n ∧ δ * n ≤ 129 := countArcs_bounds hδ hδ'
  change 128 * H x ≤ δ * poissonSum n m x ∧ δ * poissonSum n m x ≤ 21000 * H x
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc.1 hxp,mul_le_mul_of_nonneg_right hc.2 hxp,
    mul_le_mul_of_nonneg_left hn₁ hδ.le,mul_le_mul_of_nonneg_left hn₂ hδ.le]

def baseCost (δ : ℝ) := δ⁻¹ * loss δ

theorem baseCost_pos (hδ : 0 < δ) (hδ' : δ ≤ 1/2) : 0 < baseCost δ :=
  mul_pos (inv_pos.mpr hδ) (zero_lt_one.trans_le (log_loss hδ hδ'))

theorem poissonSum_zero (n : ℕ) (m : ℕ → ℕ) :
    poissonSum n m 0 = ↑(∑ j ∈ Finset.range n, m j) := by
  unfold poissonSum
  push_cast
  simp only [poisson_at _ (circleNode_mem _ _),sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mem_sphere_zero_iff_norm.mp (circleNode_mem _ _),one_pow,div_one,mul_one]

theorem Envelope.degree (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hk : 0 < K) :
    let n := countArcs δ
    ((∑ j ∈ Finset.range n, nodeWeight H n j : ℕ) : ℝ) ≤ 42000*K * baseCost δ := by
  have hz : ‖(0:ℂ)‖ ≤ core δ := by rw [norm_zero]; exact (core_pos hδ').le
  have he := (h.weights hδ hδ' hz).2
  rw [poissonSum_zero] at he
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have hh := h.upper 0 (mem_ball_self zero_lt_one)
  rw [loadAt,norm_zero,sub_zero,div_one] at hh
  apply le_of_mul_le_mul_left _ hδ
  rw [baseCost,mul_left_comm δ (42000*K),← mul_assoc δ,mul_inv_cancel₀ hδ.ne',one_mul]
  linarith [mul_le_mul_of_nonneg_left hl hk.le]

end Boundary12
