module

public import Boundary12.BlaschkeEstimates
public import DegreeTools.BlaschkeInterpolation
import Mathlib.Tactic.Linarith

/-! Projection to real coefficients preserves the approximation bound
when the envelope and common denominator have the expected symmetries. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Metric DiskBounds
open scoped ComplexConjugate

namespace Boundary12

theorem project_poly (R : ℂ[X]) :
    ∃ S : ℝ[X], S.natDegree ≤ R.natDegree ∧
      ∀ x, 2*atC S x = R.eval x + conj (R.eval (conj x)) := by
  refine ⟨∑ j ∈ Finset.range (R.natDegree+1), C (R.coeff j).re * X^j,?_,fun x => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact natDegree_mul_le.trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · have he (z : ℂ) : R.eval z =
        ∑ j ∈ Finset.range (R.natDegree+1), R.coeff j * z^j := by
      simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
        congrArg (eval z) R.as_sum_range_C_mul_X_pow
    rw [he,he,map_sum,← Finset.sum_add_distrib,atC,eval₂_finsetSum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow,starRingEnd_self_apply,
      ← add_mul,Complex.add_conj]
    change 2 * (((R.coeff j).re : ℂ) * x^j) = _
    push_cast
    ring

theorem project_bound {R : ℂ[X]} {S : ℝ[X]} {u : ℂ → ℂ} {B : ℝ} {z : ℂ}
    (he : ∀ x, 2*atC S x = R.eval x + conj (R.eval (conj x)))
    (hu : u (conj z) = conj (u z)) (h₁ : ‖u z - R.eval z‖ ≤ B)
    (h₂ : ‖u (conj z) - R.eval (conj z)‖ ≤ B) :
    ‖u z - atC S z‖ ≤ B := by
  have ht : 2*(u z - atC S z) = u z - R.eval z + conj (u (conj z) - R.eval (conj z)) := by
    rw [mul_sub,he,hu,map_sub,starRingEnd_self_apply]
    ring
  have hl := norm_add_le (u z - R.eval z) (conj (u (conj z) - R.eval (conj z)))
  rw [← ht,norm_mul,Complex.norm_ofNat,Complex.norm_conj] at hl
  linarith

variable {δ t : ℝ} {H : ℂ → ℝ} {P Q : ℂ[X]} {N : ℕ}

def tolerance (H : ℂ → ℝ) (Q : ℂ[X]) (x : ℂ) :=
  Real.exp (-H x) * ‖Q.eval x‖ * (1/(1-‖x‖))

theorem InterpolationData.real_interpolate (h : InterpolationData δ t H P Q N)
    (hδ : 0 < δ) (hs : ∀ z ∈ E, H (conj z) = H z) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f E) (hb : ∀ z ∈ T, ‖f z‖ ≤ 1)
    (hu : ∀ z ∈ E, f (conj z) = conj (f z)) :
    ∃ S : ℝ[X], S.natDegree ≤ N ∧ ∀ x : ℂ, ‖x‖ ≤ core δ →
      ‖Q.eval x * f x - atC S x‖ ≤ tolerance H Q x := by
  obtain ⟨R,hR,he⟩ := h.basic.interpolate hf hb
  obtain ⟨S,hS,hp⟩ := project_poly R
  have hl (x : ℂ) (hx : ‖x‖ ≤ core δ) : ‖Q.eval x * f x - R.eval x‖ ≤ tolerance H Q x := by
    have hx' := hx.trans_lt (core_lt hδ)
    exact (he x hx').trans (mul_le_mul_of_nonneg_right (h.attenuation x hx)
      (one_div_nonneg.mpr (sub_nonneg.mpr hx'.le)))
  refine ⟨S,hS.trans hR,fun x hx => project_bound (u := fun z => Q.eval z * f z)
    hp ?_ (hl _ hx) ?_⟩
  · rw [h.symmetry,hu x (core_mem hδ hx),map_mul]
  · have hx' : ‖conj x‖ ≤ core δ := by rwa [Complex.norm_conj]
    have h' := hl _ hx'
    refine h'.trans (le_of_eq ?_)
    simp only [tolerance,hs _ (core_mem hδ hx),h.symmetry,Complex.norm_conj]

end Boundary12

namespace Boundary12

variable {p : ℕ} {δ t M C : ℝ} {V : Fin p → PairR} {u : Row}
  {H : ℂ → ℝ} {P Q : ℂ[X]} {N : ℕ}

theorem Ready.symmetric {r : ℝ} (h : Ready (radial V r) u δ M C) (hδ : 0 < δ) :
    ∀ z ∈ E, Boundary12.envelope (radial V r) u δ M (conj z) = Boundary12.envelope (radial V r) u δ M z := by
  intro z hz
  have he := h.real _ (closedBall_subset_ball (width_gt hδ) hz)
  have hi (i) : output (radial V r i) u (conj z) = conj (output (radial V r i) u z) := by
    have hc : (r:ℂ)*conj z = conj (r*z) := by simp
    simp only [output,radial,values,product,he,hc,atC_conj]
    simp only [map_add,map_mul]
  simp only [Boundary12.envelope,risk,hi,Complex.norm_conj]

theorem InterpolationData.pair {W : Fin p → Row} (h : InterpolationData δ t H P Q N)
    (hδ : 0 < δ) (hs : ∀ z ∈ E, H (conj z) = H z) (hu : Ready W u δ M C) :
    ∃ b : PairR, max b.1.natDegree b.2.natDegree ≤ N ∧
      ∀ x : ℂ, ‖x‖ ≤ core δ → ‖Q.eval x • u x - values b x‖ ≤ tolerance H Q x := by
  have he : E ⊆ ball (0:ℂ) (width δ) := closedBall_subset_ball (width_gt hδ)
  have hb (z) (hz : z ∈ T) : ‖(u z).1‖ ≤ 1 ∧ ‖(u z).2‖ ≤ 1 := by
    rw [← max_le_iff,← Prod.norm_def]
    exact hu.bound _ (he (sphere_subset_closedBall hz))
  have hd := hu.analytic.mono he
  obtain ⟨Y,hY,hY'⟩ := h.real_interpolate hδ hs hd.fst (fun _ hz => (hb _ hz).1)
    (fun _ hz => congrArg Prod.fst (hu.real _ (he hz)))
  obtain ⟨X,hX,hX'⟩ := h.real_interpolate hδ hs hd.snd (fun _ hz => (hb _ hz).2)
    (fun _ hz => congrArg Prod.snd (hu.real _ (he hz)))
  refine ⟨(Y,X),max_le hY hX,fun x hx => ?_⟩
  rw [Prod.norm_def,max_le_iff]
  exact ⟨hY' _ hx,hX' _ hx⟩

end Boundary12
