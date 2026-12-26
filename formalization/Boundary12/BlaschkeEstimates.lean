module

public import Boundary12.NodeFactor
public import DegreeTools.BlaschkeProduct
import Mathlib.Tactic.Linarith

/-! Quantitative estimates for the actual polynomials. Adjoining all
reflected nodes with their full multiplicities avoids any parity or
tie-breaking convention for the mesh. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric Polynomial
open scoped ComplexConjugate

namespace Boundary12

variable {δ K : ℝ} {H : ℂ → ℝ} {x : ℂ}

def nodes (δ : ℝ) (j : ℕ) := node δ (circleNode (countArcs δ) j)
def multiplicities (δ : ℝ) (H : ℂ → ℝ) := nodeWeight H (countArcs δ)
def topB (δ : ℝ) (H : ℂ → ℝ) := numeratorB (countArcs δ) (multiplicities δ H) (nodes δ)
def botB (δ : ℝ) (H : ℂ → ℝ) := denominatorB (countArcs δ) (multiplicities δ H) (nodes δ)

theorem nodes_norm (hδ' : δ ≤ 1/2) (j : ℕ) : ‖nodes δ j‖ = shell δ :=
  node_norm hδ' (circleNode_mem _ _)

theorem nodes_lt (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (j : ℕ) : ‖nodes δ j‖ < 1 :=
  (nodes_norm hδ' j).trans_lt (shell_lt hδ)

theorem core_mem (hδ : 0 < δ) (hx : ‖x‖ ≤ core δ) : x ∈ E :=
  mem_closedBall_zero_iff.mpr (hx.trans (core_lt hδ).le)

theorem Envelope.botB_log (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hk : 0 < K) (hx : ‖x‖ ≤ core δ) :
    -(105000*K*baseCost δ) ≤ Real.log ‖(botB δ H).eval x‖ ∧
      Real.log ‖(botB δ H).eval x‖ ≤ 42000*K*baseCost δ := by
  rw [botB,denominatorB_log (nodes_lt hδ hδ') (core_mem hδ hx)]
  constructor
  · have hv : ‖(shell δ : ℂ)*x‖ ≤ core δ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shell_pos hδ').le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (shell_lt hδ).le).trans hx
    simp only [nodes,node_kernel _ (circleNode_mem _ _)]
    exact h.denominator_log hδ hδ' hk hv
  · refine le_trans ?_ (h.degree hδ hδ' hk)
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hl := norm_pos_iff.mpr (kernel_closed (nodes_lt hδ hδ' j) (core_mem hδ hx))
    have hu : ‖kernel (nodes δ j) x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one,norm_mul,Complex.norm_conj]
      linarith [mul_le_of_le_one_right (norm_nonneg x) (nodes_lt hδ hδ' j).le,core_lt hδ]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((Real.log_le_sub_one_of_pos hl).trans
      (by linarith))

theorem Envelope.topB_small (h : Envelope δ K H) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hx : ‖x‖ ≤ core δ) :
    ‖(topB δ H).eval x‖ ≤ Real.exp (-H x) * ‖(botB δ H).eval x‖ := by
  have hn (j) : x ≠ nodes δ j := fun he => by
    rw [he,nodes_norm hδ' j] at hx
    exact (core_shell hδ).not_ge hx
  have ht : 0 < ‖(topB δ H).eval x‖ := norm_pos_iff.mpr (numeratorB_ne hn _ _)
  have hb : 0 < ‖(botB δ H).eval x‖ :=
    norm_pos_iff.mpr (denominatorB_ne (nodes_lt hδ hδ') (core_mem hδ hx) _ _)
  rw [← Real.log_le_log_iff ht (by positivity),Real.log_mul (Real.exp_pos _).ne' hb.ne',
    Real.log_exp,topB,botB,numeratorB_log hn,denominatorB_log (nodes_lt hδ hδ') (core_mem hδ hx)]
  let n := countArcs δ
  let m := multiplicities δ H
  have ht' (j) : δ * ((m j : ℝ) * poissonKernel 0 x (circleNode n j)) ≤
      32*((m j : ℝ)*Real.log ‖kernel (nodes δ j) x‖ - (m j : ℝ)*Real.log ‖x-nodes δ j‖) := by
    have hh := node_log hδ hδ' (circleNode_mem n j) hx
    change δ * poissonKernel 0 x (circleNode n j) ≤
      32*(Real.log ‖kernel (nodes δ j) x‖ - Real.log ‖x-nodes δ j‖) at hh
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (m j) : (0:ℝ) ≤ m j)]
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ => ht' j)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  have hy : 128 * H x ≤ δ * poissonSum n m x := (h.weights hδ hδ' hx).1
  unfold poissonSum at hy
  have hp := h.lower x (closedBall_subset_ball (width_gt hδ) (core_mem hδ hx))
  linarith

end Boundary12

namespace Boundary12

structure InterpolationData (δ t : ℝ) (H : ℂ → ℝ) (P Q : ℂ[X]) (N : ℕ) : Prop where
  basic : BlaschkeData P Q N
  degree : N ≤ t
  symmetry : ∀ x, Q.eval (conj x) = conj (Q.eval x)
  den_log : ∀ x : ℂ, ‖x‖ ≤ core δ → |Real.log ‖Q.eval x‖| ≤ t
  attenuation : ∀ x : ℂ, ‖x‖ ≤ core δ → ‖P.eval x‖ ≤ Real.exp (-H x) * ‖Q.eval x‖

theorem Envelope.data {δ K : ℝ} {H : ℂ → ℝ} (h : Envelope δ K H)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hk : 0 < K) :
    ∃ P Q : ℂ[X], ∃ N : ℕ, InterpolationData δ (210000*K*baseCost δ) H P Q N := by
  let P := topB δ H
  let Q := botB δ H
  let N := ∑ j ∈ Finset.range (countArcs δ), multiplicities δ H j
  have hb : BlaschkeData P Q N := blaschke_data (nodes_lt hδ hδ') _ _
  refine ⟨doublePoly P,doublePoly Q,2*N,hb.double,?_,double_symm _,?_,?_⟩
  · have hn : (N:ℝ) ≤ 42000*K*baseCost δ := h.degree hδ hδ' hk
    push_cast
    linarith [mul_pos hk (baseCost_pos hδ hδ')]
  · intro x hx
    have hx' : ‖conj x‖ ≤ core δ := by rwa [Complex.norm_conj]
    rw [double_norm,Real.log_mul (norm_ne_zero_iff.mpr (hb.den_ne _ (core_mem hδ hx)))
      (norm_ne_zero_iff.mpr (hb.den_ne _ (core_mem hδ hx'))),abs_le]
    have h₁ := h.botB_log hδ hδ' hk hx
    have h₂ := h.botB_log hδ hδ' hk hx'
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,mul_pos hk (baseCost_pos hδ hδ')]
  · intro x hx
    have hx' : ‖conj x‖ ≤ core δ := by rwa [Complex.norm_conj]
    have hh := h.lower _ (closedBall_subset_ball (width_gt hδ) (core_mem hδ hx'))
    have he : ‖P.eval (conj x)‖ ≤ ‖Q.eval (conj x)‖ :=
      (h.topB_small hδ hδ' hx').trans (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith)))
    rw [double_norm,double_norm,← mul_assoc]
    exact mul_le_mul (h.topB_small hδ hδ' hx) he (norm_nonneg _) (by positivity)

end Boundary12
