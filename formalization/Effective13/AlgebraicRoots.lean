module

public import Effective13.AlgebraicComplex
public import DegreeTools.ComputableRoots
import Mathlib.Tactic.Linarith

/-! Exact lists of all complex roots of real algebraic polynomials,
with multiplicities, and exact algebraic moduli. -/

@[expose] public section
noncomputable section
open Polynomial

namespace Effective13

abbrev PA := AR[X]
abbrev PairA := PA × PA

namespace AR

def val : AR →+* ℝ := (algebraicClosure ℚ ℝ).val.toRingHom

@[simp] theorem val_apply (x : AR) : val x = x := rfl

def realize (P : PA) : ℝ[X] := P.map val

def row (v : PairA) : PairR := (realize v.1,realize v.2)

theorem realize_degree (P : PA) : (realize P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective val.injective _

@[simp] theorem realize_coeff (P : PA) (k : ℕ) :
    (realize P).coeff k = (P.coeff k : ℝ) := coeff_map _ _

@[simp] theorem realize_eval (P : PA) (x : AR) :
    (realize P).eval (x:ℝ) = ((P.eval x : AR) : ℝ) := eval_map_apply val x

theorem realize_zero (P : PA) : realize P = 0 ↔ P = 0 :=
  Polynomial.map_eq_zero_iff val.injective

end AR

namespace AC

instance : IsAlgClosed AC := IsAlgClosure.isAlgClosed ℚ

def val : AC →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom

@[simp] theorem val_apply (z : AC) : val z = z := rfl

def modulus (z : AC) : AR :=
  ⟨‖(z:ℂ)‖,mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by decide) (by
      rw [← square_val z]; exact mem_algebraicClosure_iff.mp (square z).property))⟩

@[simp] theorem modulus_val (z : AC) : (modulus z : ℝ) = ‖(z:ℂ)‖ := rfl

theorem modulus_graph (z : AC) (x : AR) :
    0 ≤ x ∧ x*x = square z ↔ modulus z = x := by
  constructor
  · rintro ⟨hx,he⟩
    change (0:ℝ) ≤ x at hx
    have hs := congrArg (fun a : AR => (a:ℝ)) he
    rw [IntermediateField.coe_mul,square_val] at hs
    apply Subtype.ext
    rw [modulus_val]
    nlinarith [norm_nonneg (z:ℂ)]
  · rintro rfl
    refine ⟨norm_nonneg _,Subtype.ext ?_⟩
    rw [IntermediateField.coe_mul,square_val,modulus_val,pow_two]

@[fun_prop] theorem modulus_comp {α : Type} [Primcodable α] {f : α → AC} (h : Computable f) :
    Computable fun a => modulus (f a) := by
  have hp : ComputablePred (fun t : AC × AR => 0 ≤ t.2 ∧ t.2*t.2 = square t.1) := by
    fun_prop
  have hm : Computable modulus := NumericCode.of_graph (hp.of_eq fun t => modulus_graph t.1 t.2)
  exact hm.comp h

end AC

namespace AR

def complex (P : PA) : AC[X] := P.map AC.ofReal

theorem realize_complex (P : PA) :
    (complex P).map AC.val = (realize P).map (algebraMap ℝ ℂ) := by
  rw [complex,realize,Polynomial.map_map,Polynomial.map_map]
  rfl

theorem eval_atC (P : PA) (z : AC) : atC (realize P) z = (((complex P).eval z : AC) : ℂ) := by
  rw [atC,← eval_map,← realize_complex]
  exact eval_map_apply AC.val z

def zeros (P : PA) : List AC := NumericCode.Dense.rootsList (complex P)

theorem zeros_eq (P : PA) :
    ((zeros P).map AC.val : Multiset ℂ) = ((realize P).map (algebraMap ℝ ℂ)).roots := by
  rw [← realize_complex]
  exact NumericCode.Dense.mapped_roots_list AC.val _

theorem zeros_length (P : PA) : (zeros P).length = P.natDegree := by
  rw [zeros,NumericCode.Dense.rootsList_length,complex,
    natDegree_map_eq_of_injective AC.ofReal.injective]

theorem roots_iff {P : PA} (hp : P ≠ 0) (z : ℂ) :
    atC (realize P) z = 0 ↔ ∃ r ∈ zeros P, (r:ℂ) = z := by
  have hn := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr
    (mt (realize_zero P).mp hp)
  rw [atC,← eval_map,← IsRoot.def,← mem_roots hn,← zeros_eq,Multiset.mem_coe,List.mem_map]
  rfl

variable {α : Type} [Primcodable α] {f : α → PA}

@[fun_prop] theorem complex_comp (h : Computable f) :
    Computable fun a => complex (f a) :=
  NumericCode.map_poly (AC.ofReal_comp Computable.id) h

@[fun_prop] theorem zeros_comp (h : Computable f) :
    Computable fun a => zeros (f a) := NumericCode.Dense.rootsList_comp (complex_comp h)

end AR
end Effective13
