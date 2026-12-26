module

public import Mathlib.Computability.Partrec
public import Mathlib.Tactic.FunProp

/-! Composition rules for primitive recursion in the fixed library
encoding. The proof search attribute only builds ordinary proof terms. -/

@[expose] public section

attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.const Primrec.comp Primrec.pair

namespace NumericCode

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem p_id : Primrec (fun a : α => a) := Primrec.id

@[fun_prop] theorem p_fst {f : α → β × γ} (h : Primrec f) :
    Primrec (fun a => (f a).1) := Primrec.fst.comp h

@[fun_prop] theorem p_snd {f : α → β × γ} (h : Primrec f) :
    Primrec (fun a => (f a).2) := Primrec.snd.comp h

variable {f g : α → ℕ}

@[fun_prop] theorem nadd (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a + g a) := Primrec.nat_add.comp h k

@[fun_prop] theorem nsub (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a - g a) := Primrec.nat_sub.comp h k

@[fun_prop] theorem nmul (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a * g a) := Primrec.nat_mul.comp h k

@[fun_prop] theorem ndiv (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a / g a) := Primrec.nat_div.comp h k

@[fun_prop] theorem nmod (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a % g a) := Primrec.nat_mod.comp h k

@[fun_prop] theorem nsucc (h : Primrec f) :
    Primrec (fun a => (f a).succ) := nadd h (Primrec.const 1)

@[fun_prop] theorem npow (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => f a ^ g a) := by
  have hs : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => p.2 * f a) := by
    unfold Primrec₂
    fun_prop
  apply (Primrec.nat_rec' k (Primrec.const 1) hs).of_eq
  intro a
  induction g a with
  | zero => simp
  | succ n ih => exact (congrArg (· * f a) ih).trans (pow_succ (f a) n).symm

@[fun_prop] theorem penc {u : α → β} (h : Primrec u) :
    Primrec (fun a => Encodable.encode (u a)) := Primrec.encode.comp h

@[fun_prop] theorem plen {u : α → List β} (h : Primrec u) :
    Primrec (fun a => (u a).length) := Primrec.list_length.comp h

@[fun_prop] theorem pmin (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => min (f a) (g a)) := Primrec.nat_min.comp h k

@[fun_prop] theorem pmax (h : Primrec f) (k : Primrec g) :
    Primrec (fun a => max (f a) (g a)) := Primrec.nat_max.comp h k

end NumericCode
