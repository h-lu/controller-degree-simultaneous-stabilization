module

public import DegreeTools.PolynomialCoding

/-! Polynomial arithmetic by bounded coefficient calculations.
No computability of algebraic roots is assumed here. -/

@[expose] public section
noncomputable section
open Polynomial

namespace NumericCode

variable {α K : Type} [Primcodable α] [Primcodable K] [Semiring K] [Arithmetic K]

@[fun_prop] theorem sum_range {n : α → ℕ} {f : α → ℕ → K} (h : Computable n)
    (hf : Computable (fun t : α × ℕ => f t.1 t.2)) :
    Computable fun a => ∑ i ∈ Finset.range (n a), f a i := by
  have hh : Computable₂ (fun (a : α) (p : ℕ × K) => p.2 + f a p.1) :=
    add (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  apply (Computable.nat_rec h (Computable.const 0) hh).of_eq
  intro a
  induction n a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact congrArg (· + f a n) ih

@[fun_prop] theorem sum_list {l : α → List K} (hl : Computable l) :
    Computable fun a => (l a).sum := by
  apply (fold_right (f := fun _ x y => x+y) hl (Computable.const 0) (by fun_prop)).of_eq
  intro a
  induction l a <;> simp [*]

@[fun_prop] theorem prod_list {l : α → List K} (hl : Computable l) :
    Computable fun a => (l a).prod := by
  apply (fold_right (f := fun _ x y => x*y) hl (Computable.const 1) (by fun_prop)).of_eq
  intro a
  induction l a <;> simp [*]

namespace Dense

theorem addPoly : Computable₂ ((· + ·) : K[X] → K[X] → K[X]) := by
  apply of_coeff (d := fun t : K[X] × K[X] => t.1.natDegree + t.2.natDegree) (by fun_prop)
  · intro t
    exact (natDegree_add_le _ _).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  · simp only [coeff_add]
    fun_prop

theorem mulPoly : Computable₂ ((· * ·) : K[X] → K[X] → K[X]) := by
  apply of_coeff (d := fun t : K[X] × K[X] => t.1.natDegree + t.2.natDegree) (by fun_prop)
  · exact fun _ => natDegree_mul_le
  · simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
    apply sum_range <;> fun_prop

instance : Arithmetic K[X] := ⟨addPoly,mulPoly⟩

@[fun_prop] theorem eval_comp {p : α → K[X]} {x : α → K}
    (hp : Computable p) (hx : Computable x) :
    Computable fun a => (p a).eval (x a) := by
  simp only [Polynomial.eval_eq_sum_range]
  apply sum_range <;> fun_prop

end Dense

variable {L : Type} [Primcodable L] [Semiring L]

omit [Arithmetic K] in
theorem map_poly {i : K →+* L} (hi : Computable i) {p : α → K[X]} (h : Computable p) :
    Computable fun a => (p a).map i := by
  apply (Dense.make (map (f := fun _ x => i x) (Dense.coeffs h) (hi.comp Computable.snd))).of_eq
  intro a
  rw [← map_ofCoeffList,Dense.coeff_recover _]

end NumericCode

namespace NumericCode.Dense

variable {K α : Type} [Primcodable K] [Semiring K] [Primcodable α]

@[fun_prop] theorem constant {x : α → K} (hx : Computable x) :
    Computable fun a => C (x a) := by
  apply (make (cons hx (Computable.const []))).of_eq
  simp [ofCoeffList_cons]

end NumericCode.Dense
