module

public import DegreeTools.AffineResultant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform height calculus for operations on real algebraic numbers.
A common bound suffices for all three binary ring operations. -/

@[expose] public section
noncomputable section
open Polynomial

namespace RootBounds

def binaryCap (n : ℕ) := rootCap (n*n) (((n+1)^n)*((n+1)^n)) ((n+2)^2)

variable {x y : ℝ} {n : ℕ}

theorem Named.affine_of_bound (h : Named n x) (g : Named n y) {A B : ℤ[X]}
    (ha : A.natDegree ≤ 1) (hb : B.natDegree ≤ 1)
    (hu : ∀ z w : ℂ, ‖z‖ ≤ n+1 → ‖w‖ ≤ n+1 → ‖affine A B z w‖ ≤ ((n:ℝ)+2)^2) :
    Named (binaryCap n) (realEval A x + realEval B x * y) := by
  obtain ⟨P,hf,hp,hx⟩ := h
  obtain ⟨Q,hk,hq,hy⟩ := g
  have hlead (U : ℤ[X]) (hU : Fits U n) (m : ℕ) (hm : m ≤ n) :
      ‖(liftZ U).leadingCoeff ^ m‖ ≤ ((n:ℝ)+1)^n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hU.lead.trans (by linarith : (n:ℝ) ≤ n+1)) _).trans
      (pow_le_pow_right₀ (by simp) hm)
  refine named_product (affinePoly_eq P Q ha hb)
    (mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (lift_ne hp)))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (lift_ne hq)))) ?_ ?_ ?_ ?_
  · rw [Multiset.card_map,Multiset.card_product,lift_roots_card,lift_roots_card]
    exact Nat.mul_le_mul hf.degree hk.degree
  · rw [norm_mul]
    push_cast
    exact mul_le_mul (hlead P hf _ hk.degree) (hlead Q hk _ hf.degree)
      (norm_nonneg _) (by positivity)
  · intro v hv
    obtain ⟨⟨z,w⟩,hzw,rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨hz,hw⟩ := Multiset.mem_product.mp hzw
    push_cast
    exact hu z w (hf.house hp hz) (hk.house hq hw)
  · exact Multiset.mem_map.mpr ⟨(x,y),
      Multiset.mem_product.mpr ⟨lift_mem_root hp hx,lift_mem_root hq hy⟩,
        by simp [affine,eval_real]⟩

theorem Named.add (h : Named n x) (g : Named n y) : Named (binaryCap n) (x+y) := by
  have he : ∀ z w : ℂ, ‖z‖ ≤ n+1 → ‖w‖ ≤ n+1 → ‖affine X 1 z w‖ ≤ ((n:ℝ)+2)^2 := by
    intro z w hz hw
    simp only [affine,liftZ,map_X,eval_X,Polynomial.map_one,eval_one,one_mul]
    exact (norm_add_le z w).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [realEval] using h.affine_of_bound g (by simp) (by simp) he

theorem Named.sub (h : Named n x) (g : Named n y) : Named (binaryCap n) (x-y) := by
  have he : ∀ z w : ℂ, ‖z‖ ≤ n+1 → ‖w‖ ≤ n+1 → ‖affine X (-1) z w‖ ≤ ((n:ℝ)+2)^2 := by
    intro z w hz hw
    simp only [affine,liftZ,map_X,eval_X,Polynomial.map_neg,Polynomial.map_one,eval_neg,
      eval_one,neg_mul,one_mul,← sub_eq_add_neg]
    exact (norm_sub_le z w).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [realEval,sub_eq_add_neg] using h.affine_of_bound g (by simp) (by simp) he

theorem Named.mul (h : Named n x) (g : Named n y) : Named (binaryCap n) (x*y) := by
  have he : ∀ z w : ℂ, ‖z‖ ≤ n+1 → ‖w‖ ≤ n+1 → ‖affine 0 X z w‖ ≤ ((n:ℝ)+2)^2 := by
    intro z w hz hw
    simp only [affine,liftZ,map_X,eval_X,Polynomial.map_zero,eval_zero,zero_add,norm_mul]
    exact (mul_le_mul hz hw (norm_nonneg _) (by positivity)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [realEval] using h.affine_of_bound g (by simp) (by simp) he

def gapScale (n : ℕ) := separation (binaryCap n + 1)

theorem gapScale_pos (n : ℕ) : 0 < gapScale n := separation_pos _

theorem Named.gap (h : Named n x) (g : Named n y) (hne : x ≠ y) :
    1 ≤ (gapScale n : ℝ) * |x-y| := by
  obtain ⟨Q,hq,hq',he⟩ := (h.sub g).mono (Nat.le_succ _)
  have hh : Fits X 1 := by
    refine ⟨by simp,fun j => ?_⟩
    simp only [coeff_X]; split <;> simp
  simpa only [gapScale,realEval,eval₂_X,Nat.succ_eq_add_one] using hq.real_floor (hh.mono (Nat.succ_pos _))
    hq' he (by simpa [realEval] using sub_ne_zero.mpr hne)

end RootBounds
