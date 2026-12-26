module

public import DegreeTools.HeightCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Ruling out false positive tests at a rational mesh. On a closed
interval a positive integral polynomial achieves its minimum either
at a named endpoint or at a zero of its derivative. -/

@[expose] public section
noncomputable section
open Polynomial Set

namespace RootBounds

def Named (n : ℕ) (x : ℝ) : Prop := ∃ P : ℤ[X], Fits P n ∧ P ≠ 0 ∧ realEval P x = 0

variable {n m : ℕ} {a b x y : ℝ} {P : ℤ[X]}

theorem Named.mono (h : Named n x) (hn : n ≤ m) : Named m x := by
  obtain ⟨Q,hQ,hq,hx⟩ := h
  exact ⟨Q,hQ.mono hn,hq,hx⟩

theorem Named.abs (h : Named n x) : |x| ≤ (n:ℝ)+1 := by
  obtain ⟨Q,hQ,hq,hx⟩ := h
  exact hQ.root_bound hq hx

theorem Named.floor (h : Named n x) (hp : Fits P n) (hx : 0 < realEval P x) :
    1 ≤ (separation n : ℝ) * realEval P x := by
  obtain ⟨Q,hQ,hq,he⟩ := h
  simpa only [abs_of_pos hx] using hQ.real_floor hp hq he hx.ne'

theorem Named.rat (p : ℤ) (q : ℕ) (hq : 0 < q) :
    Named (q+1+p.natAbs) ((p:ℝ)/q) := by
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨C (q:ℤ) * X - C p,?_,?_,?_⟩
  · simpa only [Int.natAbs_natCast] using fits_linear p q
  · intro he
    have h := congrArg (fun f : ℤ[X] => f.coeff 1) he
    simp only [coeff_sub,coeff_mul_X,coeff_C,one_ne_zero,ite_false,
      sub_zero,coeff_zero] at h
    exact hq' h
  · simp only [realEval,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,Int.cast_natCast]
    rw [mul_div_cancel₀ _ (by positivity),sub_self]

theorem lower_interval (ha : Named n a) (hb : Named n b) (h : Fits P n)
    (hd : Fits (derivative P) n) (hp : ∀ z ∈ Icc a b, 0 < realEval P z)
    (hy : y ∈ Icc a b) : 1 ≤ (separation n : ℝ)*realEval P y := by
  have hab := hy.1.trans hy.2
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ (real_cont P).continuousOn
  have hl : 1 ≤ (separation n : ℝ)*realEval P x := by
    by_cases hp' : derivative P = 0
    · have he : realEval P x = realEval P a := by
        rw [eq_C_of_derivative_eq_zero hp']
        simp only [realEval,eval₂_C]
      rw [he]
      exact ha.floor h (hp _ (left_mem_Icc.mpr hab))
    refine Named.floor ?_ h (hp x hx)
    rcases hx.1.eq_or_lt with h₁|h₁
    · exact h₁ ▸ ha
    rcases hx.2.eq_or_lt with h₂|h₂
    · exact h₂.symm ▸ hb
    exact ⟨derivative P,hd,hp',(hm.isLocalMin (Icc_mem_nhds h₁ h₂)).hasDerivAt_eq_zero
      (real_deriv P x)⟩
  exact hl.trans (mul_le_mul_of_nonneg_left (hm hy) (Nat.cast_nonneg _))

theorem interval_lipschitz (ha : Named n a) (hb : Named n b) (hd : Fits (derivative P) n)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |realEval P y - realEval P x| ≤ (valueCap n : ℝ) * |y-x| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (real_deriv P z).differentiableAt) (fun z hz => ?_) hx hy
  have hm : ‖(z:ℂ)‖ ≤ (n:ℝ)+1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨(abs_le.mp ha.abs).1.trans hz.1,hz.2.trans (abs_le.mp hb.abs).2⟩
  rw [(real_deriv _ _).deriv]
  simpa only [eval_real,Complex.norm_real] using hd.eval_bound hm

end RootBounds
