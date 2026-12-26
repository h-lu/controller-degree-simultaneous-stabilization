module

public import Effective13.Statement
public import DegreeTools.PrimitiveInteger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Unreduced rational arithmetic for the frozen signed numerator and
denominator-minus-one representation. -/

@[expose] public section

namespace Effective13

abbrev Fraction := ℤ × ℕ

namespace Fraction

def integral (a : ℤ) : Fraction := (a,0)
def recip (n : ℕ) : Fraction := (1,n-1)
def neg (a : Fraction) : Fraction := (-a.1,a.2)
def mul (a b : Fraction) : Fraction := (a.1*b.1,(a.2+1)*(b.2+1)-1)
def add (a b : Fraction) : Fraction :=
  (a.1*(b.2+1:ℕ) + b.1*(a.2+1:ℕ),(a.2+1)*(b.2+1)-1)

def le (a b : Fraction) : Prop := a.1*(b.2+1:ℕ) ≤ b.1*(a.2+1:ℕ)
def lt (a b : Fraction) : Prop := a.1*(b.2+1:ℕ) < b.1*(a.2+1:ℕ)

variable {α : Type} [Primcodable α] {f g : α → Fraction}

@[fun_prop] theorem prim_integral {u : α → ℤ} (h : Primrec u) :
    Primrec fun x => integral (u x) := by unfold integral; fun_prop

@[fun_prop] theorem prim_recip {u : α → ℕ} (h : Primrec u) :
    Primrec fun x => recip (u x) := by unfold recip; fun_prop

@[fun_prop] theorem prim_neg (h : Primrec f) : Primrec fun x => neg (f x) := by
  unfold neg; fun_prop

@[fun_prop] theorem prim_mul (h : Primrec f) (k : Primrec g) :
    Primrec fun x => mul (f x) (g x) := by unfold mul; fun_prop

@[fun_prop] theorem prim_add (h : Primrec f) (k : Primrec g) :
    Primrec fun x => add (f x) (g x) := by unfold add; fun_prop

theorem prim_le (h : Primrec f) (k : Primrec g) : PrimrecPred fun x => le (f x) (g x) := by
  unfold le
  apply NumericCode.zle.comp <;> fun_prop

theorem prim_lt (h : Primrec f) (k : Primrec g) : PrimrecPred fun x => lt (f x) (g x) := by
  unfold lt
  apply NumericCode.zlt.comp <;> fun_prop

@[simp] theorem integral_val (a : ℤ) : rational (integral a) = a := by simp [integral,rational]

@[simp] theorem recip_val {n : ℕ} (hn : 0 < n) : rational (recip n) = (n:ℝ)⁻¹ := by
  simp only [rational,recip,← Nat.cast_add_one,Nat.sub_add_cancel hn,Int.cast_one,one_div]

@[simp] theorem neg_val (a : Fraction) : rational (neg a) = -rational a := by
  simp [neg,rational,neg_div]

@[simp] theorem mul_val (a b : Fraction) : rational (mul a b) = rational a * rational b := by
  simp only [rational,mul,← Nat.cast_add_one,
    Nat.sub_add_cancel (show 1 ≤ (a.2+1)*(b.2+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
  push_cast
  rw [div_mul_div_comm]

@[simp] theorem add_val (a b : Fraction) : rational (add a b) = rational a + rational b := by
  simp only [rational,add,← Nat.cast_add_one,
    Nat.sub_add_cancel (show 1 ≤ (a.2+1)*(b.2+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
  push_cast
  field_simp

@[simp] theorem le_val (a b : Fraction) : le a b ↔ rational a ≤ rational b := by
  rw [rational,rational,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold le
  exact_mod_cast Iff.rfl

@[simp] theorem lt_val (a b : Fraction) : lt a b ↔ rational a < rational b := by
  rw [rational,rational,div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold lt
  exact_mod_cast Iff.rfl

end Fraction
end Effective13
