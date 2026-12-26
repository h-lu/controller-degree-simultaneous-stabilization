module

public import DegreeTools.PolynomialArithmetic
public import Effective13.RealArithmetic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! Complex algebraic numbers, encoded by their two algebraic real
coordinates. The arithmetic is that of Mathlib's relative algebraic closure. -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace Effective13

abbrev AC := ↥(algebraicClosure ℚ ℂ)

namespace AC

theorem real_mem {x : ℝ} : (x:ℂ) ∈ algebraicClosure ℚ ℂ ↔ x ∈ algebraicClosure ℚ ℝ :=
  map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)

theorem conj_mem {z : ℂ} (h : z ∈ algebraicClosure ℚ ℂ) : conj z ∈ algebraicClosure ℚ ℂ :=
  (map_mem_algebraicClosure_iff (Complex.conjAe.toAlgHom.restrictScalars ℚ)).mpr h

theorem I_mem : Complex.I ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff']
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isIntegral_one.neg

theorem re_mem {z : ℂ} (h : z ∈ algebraicClosure ℚ ℂ) : z.re ∈ algebraicClosure ℚ ℝ := by
  rw [← real_mem,show (z.re:ℂ) = (z + conj z)/2 by rw [Complex.add_conj]; push_cast; ring]
  exact div_mem (add_mem h (conj_mem h)) (by norm_num)

theorem im_mem {z : ℂ} (h : z ∈ algebraicClosure ℚ ℂ) : z.im ∈ algebraicClosure ℚ ℝ := by
  simpa using re_mem (mul_mem (neg_mem I_mem) h)

def re (z : AC) : AR := ⟨(z:ℂ).re,re_mem z.property⟩
def im (z : AC) : AR := ⟨(z:ℂ).im,im_mem z.property⟩

def ofReal : AR →+* AC where
  toFun x := ⟨((x:ℝ):ℂ),real_mem.mpr x.property⟩
  map_one' := Subtype.ext Complex.ofReal_one
  map_zero' := Subtype.ext Complex.ofReal_zero
  map_add' _ _ := Subtype.ext (Complex.ofReal_add _ _)
  map_mul' _ _ := Subtype.ext (Complex.ofReal_mul _ _)

def pair (z : AC) := (re z,im z)
def unpack (p : AR × AR) : AC := ofReal p.1 + ofReal p.2 * ⟨Complex.I,I_mem⟩

theorem left : Function.LeftInverse unpack pair :=
  fun z => Subtype.ext (Complex.re_add_im z)

theorem right : Function.RightInverse unpack pair := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> apply Subtype.ext
  · change (((x:ℝ):ℂ) + ((y:ℝ):ℂ)*Complex.I).re = (x:ℝ)
    simp
  · change (((x:ℝ):ℂ) + ((y:ℝ):ℂ)*Complex.I).im = (y:ℝ)
    simp

theorem prim_norm : Primrec (pair ∘ unpack) := Primrec.id.of_eq fun x => (right x).symm

instance : Primcodable AC := NumericCode.retract pair unpack left prim_norm

theorem prim_pair : Primrec pair := NumericCode.retract_to pair unpack left prim_norm
theorem prim_unpack : Primrec unpack := NumericCode.retract_of pair unpack left prim_norm

variable {α : Type} [Primcodable α]

@[fun_prop] theorem re_comp {f : α → AC} (h : Computable f) :
    Computable fun a => re (f a) := (Computable.fst.comp (prim_pair.to_comp.comp h)).of_eq fun _ => rfl

@[fun_prop] theorem im_comp {f : α → AC} (h : Computable f) :
    Computable fun a => im (f a) := (Computable.snd.comp (prim_pair.to_comp.comp h)).of_eq fun _ => rfl

theorem of_components {f : α → AC} (h : Computable fun a => re (f a))
    (g : Computable fun a => im (f a)) : Computable f :=
  (prim_unpack.to_comp.comp (h.pair g)).of_eq left_comp
where
  left_comp (a : α) : unpack (re (f a),im (f a)) = f a := left _

@[fun_prop] theorem ofReal_comp {f : α → AR} (h : Computable f) :
    Computable fun a => ofReal (f a) := by
  apply of_components
  · exact h.of_eq fun a => Subtype.ext (Complex.ofReal_re (f a)).symm
  · exact (Computable.const 0).of_eq fun a => Subtype.ext (Complex.ofReal_im (f a)).symm

theorem add_comp : Computable₂ ((· + ·) : AC → AC → AC) :=
  of_components (f := fun t : AC × AC => t.1 + t.2)
    ((show Computable (fun t : AC × AC => re t.1 + re t.2) by fun_prop).of_eq
      fun t => Subtype.ext (Complex.add_re t.1 t.2).symm)
    ((show Computable (fun t : AC × AC => im t.1 + im t.2) by fun_prop).of_eq
      fun t => Subtype.ext (Complex.add_im t.1 t.2).symm)

theorem mul_comp : Computable₂ ((· * ·) : AC → AC → AC) := by
  have hf : Computable (fun t : AC × AC => t.1) := Computable.fst
  have hg : Computable (fun t : AC × AC => t.2) := Computable.snd
  have h₁ := NumericCode.sub (AR.mul_comp.comp (re_comp hf) (re_comp hg))
    (AR.mul_comp.comp (im_comp hf) (im_comp hg))
  have h₂ := AR.add_comp.comp (AR.mul_comp.comp (re_comp hf) (im_comp hg))
    (AR.mul_comp.comp (im_comp hf) (re_comp hg))
  exact of_components (f := fun t : AC × AC => t.1 * t.2)
    (h₁.of_eq fun t => Subtype.ext (Complex.mul_re t.1 t.2).symm)
    (h₂.of_eq fun t => Subtype.ext (Complex.mul_im t.1 t.2).symm)

instance : NumericCode.Arithmetic AC := ⟨add_comp,mul_comp⟩

def square (z : AC) : AR := re z * re z + im z * im z

theorem square_val (z : AC) : (square z : ℝ) = ‖(z : ℂ)‖^2 :=
  (Complex.sq_norm _).symm

@[fun_prop] theorem square_comp {f : α → AC} (h : Computable f) :
    Computable fun a => square (f a) := by unfold square; fun_prop

end AC
end Effective13
