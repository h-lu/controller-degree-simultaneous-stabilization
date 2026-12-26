module

public import DegreeTools.RadialHarnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Dyadic growth from positive harmonic majorants with logarithmic
additive loss. A factor 1+8t and a square-root term absorb, respectively,
the multiplicative and additive errors in a single induction. -/

@[expose] public section
noncomputable section
open Metric Set InnerProductSpace

namespace DiskBounds

variable {A t : ℝ}

theorem harnack_doubling_factor (ht : 0 < t) (ht' : t ≤ 1/8) :
    let s := 1-t^2
    (s+(1-t)) * (s-(1-2*t)) / ((s-(1-t))*(s+(1-2*t))) ≤ 2*(1+4*t) := by
  dsimp only
  rw [div_le_iff₀ (mul_pos (by nlinarith) (by nlinarith))]
  have h : 0 ≤ t^2*(1-t)*(12-17*t-8*t^2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by nlinarith)
  linarith

theorem root_bound_log (ht : 0 < t) :
    t * Real.log (2/t^2) ≤ 8*Real.sqrt t := by
  have hs := Real.sqrt_pos.mpr ht
  have he : 2/t^2 ≤ (2/Real.sqrt t)^4 := by
    rw [div_pow,show Real.sqrt t ^ 4 = t^2 by rw [show 4 = 2*2 from rfl,pow_mul,
      Real.sq_sqrt ht.le]]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hl
  push_cast at hl
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < 2/Real.sqrt t)
  have hx : t*(2/Real.sqrt t) = 2*Real.sqrt t := by
    field_simp
    rw [Real.sq_sqrt ht.le]
  nlinarith [mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_left hb ht.le]

def credit (A t y : ℝ) := t*(1+8*t)*y + 192*A*Real.sqrt t

theorem credit_step {x y : ℝ} (ha : 0 ≤ A) (ht : 0 < t) (ht' : t ≤ 1/8) (hy : 0 ≤ y)
    (h : x ≤ 2*(1+4*t)*(y + A * Real.log (2/t^2))) :
    credit A t x ≤ credit A (2*t) y := by
  have hf : (1+8*t)*(1+4*t) ≤ 1+8*(2*t) := by nlinarith
  have hf' : (1+8*t)*(1+4*t) ≤ 3 := hf.trans (by linarith)
  have hs : 4/3 * Real.sqrt t ≤ Real.sqrt (2*t) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt (by norm_num) (by norm_num) |>.mpr
      (by norm_num)) (Real.sqrt_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t*(1+8*t))
  have h₂ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*t*y)
  have h₃ := mul_le_mul_of_nonneg_left (root_bound_log ht)
    (by positivity : 0 ≤ 2*A*((1+8*t)*(1+4*t)))
  have h₄ := mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ 16*A*Real.sqrt t)
  have h₅ := mul_le_mul_of_nonneg_left hs ha
  unfold credit
  linarith [mul_nonneg ha (Real.sqrt_nonneg t)]

theorem credit_bound {f : ℝ → ℝ} {τ B : ℝ}
    (ha : 0 ≤ A) (hτ' : τ ≤ 1/8)
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ f t)
    (hb : ∀ t : ℝ, τ ≤ t → t ≤ 1 → credit A t (f t) ≤ B)
    (h : ∀ t : ℝ, 0 < t → t < τ → f t ≤ 2*(1+4*t)*(f (2*t) + A*Real.log (2/t^2))) :
    ∀ t : ℝ, 0 < t → t ≤ 1 → t * f t ≤ B := by
  have hi (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ n*t → credit A t (f t) ≤ B := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht ht' hl
      by_cases hh : τ ≤ t
      · exact hb t hh ht'
      push Not at hh
      have hf := lt_of_lt_of_le hh hτ'
      push_cast at hl
      exact (credit_step ha ht hf.le (hp _ (by positivity) (by linarith)) (h t ht hh)).trans
        (ih (2*t) (by positivity) (by linarith) (by linarith))
  intro t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
  refine le_trans ?_ (hi n t ht ht' ((div_lt_iff₀ ht).mp hn).le)
  unfold credit
  linarith [mul_nonneg (sq_nonneg t) (hp t ht ht'),mul_nonneg ha (Real.sqrt_nonneg t)]

end DiskBounds
