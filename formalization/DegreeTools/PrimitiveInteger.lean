module

public import DegreeTools.PrimitiveArithmetic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Primitive recursive operations on the actual integer encoding
used by the statement. Positive and negative parts are recovered from
the low bit and quotient by two. -/

@[expose] public section
open Encodable

namespace NumericCode

theorem encode_int (z : ℤ) :
    encode z = if 0 ≤ z then 2*z.toNat else 2*(-z).toNat-1 := by
  cases z with
  | ofNat n => change 2*n = _; rw [ite_eq_left (show 0 ≤ Int.ofNat n from Int.natCast_nonneg _)]; rfl
  | negSucc n => change 2*n+1 = _; split <;> omega

theorem int_pos : Primrec Int.toNat := by
  have h : Primrec (fun z : ℤ => if encode z % 2 = 0 then encode z / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  apply h.of_eq
  intro z
  rw [encode_int]
  split <;> split <;> omega

theorem int_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun z : ℤ => if encode z % 2 = 0 then 0 else encode z / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  apply h.of_eq
  intro z
  rw [encode_int]
  split <;> split <;> omega

variable {α : Type} [Primcodable α] {f g : α → ℤ}

@[fun_prop] theorem ztoNat (hf : Primrec f) : Primrec (fun x => (f x).toNat) :=
  int_pos.comp hf

@[fun_prop] theorem znatAbs (hf : Primrec f) : Primrec (fun x => (f x).natAbs) :=
  (nadd (int_pos.comp hf) (int_neg.comp hf)).of_eq (fun _ => Int.toNat_add_toNat_neg_eq_natAbs _)

theorem diffNat {u v : α → ℕ} (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => (u a:ℤ) - v a) := by
  apply Primrec.encode_iff.mp
  have h : Primrec (fun a => if v a ≤ u a then 2*(u a - v a) else 2*(v a-u a)-1) :=
    Primrec.ite (Primrec.nat_le.comp hv hu) (by fun_prop) (by fun_prop)
  apply h.of_eq
  intro a
  rw [encode_int]
  split <;> split <;> omega

@[fun_prop] theorem zcast {u : α → ℕ} (h : Primrec u) : Primrec (fun a => (u a:ℤ)) :=
  (diffNat h (Primrec.const 0)).of_eq fun a => by simp

@[fun_prop] theorem zneg (h : Primrec f) : Primrec (fun a => -f a) :=
  (diffNat (int_neg.comp h) (int_pos.comp h)).of_eq fun a => by omega

@[fun_prop] theorem zadd (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a + g a) :=
  (diffNat (nadd (int_pos.comp h) (int_pos.comp k))
    (nadd (int_neg.comp h) (int_neg.comp k))).of_eq fun _ => by omega

@[fun_prop] theorem zsub (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a - g a) := (zadd h (zneg k)).of_eq fun _ => by rw [sub_eq_add_neg]

@[fun_prop] theorem zmul (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a * g a) := by
  have h₁ := int_pos.comp h
  have h₂ := int_neg.comp h
  have k₁ := int_pos.comp k
  have k₂ := int_neg.comp k
  apply (diffNat (nadd (nmul h₁ k₁) (nmul h₂ k₂))
    (nadd (nmul h₁ k₂) (nmul h₂ k₁))).of_eq
  intro a
  push_cast
  linear_combination (g a) * Int.toNat_sub_toNat_neg (f a) +
    ((↑(f a).toNat : ℤ) - ↑(-f a).toNat) * Int.toNat_sub_toNat_neg (g a)

theorem zle : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  have h : PrimrecPred (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat) :=
    Primrec.nat_le.comp (by fun_prop) (by fun_prop)
  unfold PrimrecRel
  apply h.of_eq
  intro p
  omega

theorem zlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  have h : PrimrecPred (fun p : ℤ × ℤ => p.2 ≤ p.1) := zle.comp Primrec.snd Primrec.fst
  unfold PrimrecRel
  apply h.not.of_eq
  intro p
  omega

end NumericCode
