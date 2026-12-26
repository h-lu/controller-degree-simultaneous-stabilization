module

public import DegreeTools.ComputableSearch
public import Mathlib.Algebra.Field.Basic

/-! Computable ring operations, including inverse with the field's
zero convention. Inverse and negation use decidable graph search. -/

@[expose] public section

namespace NumericCode

class Arithmetic (K : Type) [Primcodable K] [Add K] [Mul K] : Prop where
  add : Computable₂ ((· + ·) : K → K → K)
  mul : Computable₂ ((· * ·) : K → K → K)

instance : Arithmetic ℕ := ⟨Primrec.nat_add.to_comp,Primrec.nat_mul.to_comp⟩

variable {α K : Type} [Primcodable α] [Primcodable K]

@[fun_prop] theorem add [Add K] [Mul K] [Arithmetic K] {f g : α → K}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Arithmetic.add.comp hf hg

@[fun_prop] theorem mul [Add K] [Mul K] [Arithmetic K] {f g : α → K}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Arithmetic.mul.comp hf hg

@[fun_prop] theorem neg [Ring K] [Arithmetic K] {f : α → K} (hf : Computable f) :
    Computable fun a => -f a := by
  apply of_graph
  have h : ComputablePred (fun t : α × K => f t.1 + t.2 = 0) := by fun_prop
  exact h.of_eq fun _ => neg_eq_iff_add_eq_zero.symm

@[fun_prop] theorem sub [Ring K] [Arithmetic K] {f g : α → K}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a := by
  simpa only [sub_eq_add_neg] using add hf (neg hg)

@[fun_prop] theorem inv [Field K] [Arithmetic K] {f : α → K} (hf : Computable f) :
    Computable fun a => (f a)⁻¹ := by
  apply of_graph
  have h : ComputablePred (fun t : α × K =>
      f t.1 = 0 ∧ t.2 = 0 ∨ f t.1 * t.2 = 1) := by fun_prop
  apply h.of_eq
  rintro ⟨a,x⟩
  dsimp only
  constructor
  · rintro (⟨hz,hx⟩|hp)
    · simp only [hz,hx,inv_zero]
    · exact (eq_inv_of_mul_eq_one_right hp).symm
  · rintro rfl
    by_cases hz : f a = 0
    · exact Or.inl ⟨hz,by simp [hz]⟩
    exact Or.inr (mul_inv_cancel₀ hz)

@[fun_prop] theorem div [Field K] [Arithmetic K] {f g : α → K}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a := by
  simpa only [div_eq_mul_inv] using mul hf (inv hg)

@[fun_prop] theorem pow [Semiring K] [Arithmetic K] {f : α → K} {n : α → ℕ}
    (hf : Computable f) (hn : Computable n) : Computable fun a => f a ^ n a := by
  have hh : Computable₂ (fun (a : α) (p : ℕ × K) => p.2 * f a) := by
    unfold Computable₂
    fun_prop
  apply (Computable.nat_rec hn (Computable.const 1) hh).of_eq
  intro a
  induction n a with
  | zero => simp
  | succ n ih => exact (congrArg (· * f a) ih).trans (pow_succ (f a) n).symm

@[fun_prop] theorem natCast [Semiring K] [Arithmetic K] {n : α → ℕ}
    (hn : Computable n) : Computable fun a => (n a : K) := by
  have hh : Computable₂ (fun (_ : α) (p : ℕ × K) => p.2 + 1) := by
    unfold Computable₂
    fun_prop
  apply (Computable.nat_rec hn (Computable.const 0) hh).of_eq
  intro a
  induction n a with
  | zero => simp
  | succ n ih => exact (congrArg (· + 1) ih).trans (Nat.cast_succ n).symm

@[fun_prop] theorem nlt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := Primrec.nat_lt.compPred.comp (hf.pair hg)

@[fun_prop] theorem nle {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a := Primrec.nat_le.compPred.comp (hf.pair hg)

end NumericCode
