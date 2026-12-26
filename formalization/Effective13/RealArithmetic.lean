module

public import Effective13.ExactComparison
public import DegreeTools.ComputableRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Computability of real algebraic arithmetic for the canonical
encoding. The precision for products includes both input sizes. -/

@[expose] public section
noncomputable section

namespace Effective13.AR

open RootBounds

def size (t : AR × AR) := height t.1 + height t.2

def estimate (x : AR) (k : ℕ) := upper (code x) k

theorem error (x : AR) {k : ℕ} (hk : 0 < k) :
    |rational (estimate x k) - (x:ℝ)| ≤ (k:ℝ)⁻¹ := by
  obtain ⟨hl,hu⟩ := (names x).approx hk
  rw [estimate,abs_of_pos (sub_pos.mpr hl)]
  exact sub_le_iff_le_add'.mpr hu

theorem estimate_bound (x : AR) {k : ℕ} (hk : 0 < k) :
    |rational (estimate x k)| ≤ (height x:ℝ)+2 := by
  have hm : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  linarith [(named x).abs,abs_sub_abs_le_abs_sub (rational (estimate x k)) (x:ℝ),error x hk]

theorem product_error (x y : AR) {k : ℕ} (hk : 0 < k) :
    |rational (estimate x k)*rational (estimate y k) - (x:ℝ)*(y:ℝ)| ≤
      (↑(size (x,y) + 3):ℝ) * (k:ℝ)⁻¹ := by
  let a := rational (estimate x k)
  let b := rational (estimate y k)
  have he : a*b-(x:ℝ)*(y:ℝ) = (a-x)*b + (x:ℝ)*(b-y) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (error x hk) (estimate_bound y hk) (abs_nonneg _)
    (by positivity)) (mul_le_mul (named x).abs (error y hk) (abs_nonneg _) (by positivity))).trans ?_
  simp only [size]
  push_cast
  exact le_of_eq (by ring)

variable {α : Type} [Primcodable α]

@[fun_prop] theorem prim_estimate {f : α → AR} {k : α → ℕ} (h : Primrec f)
    (g : Primrec k) : Primrec fun a => estimate (f a) (k a) := prim_upper (prim_c h) g

@[fun_prop] theorem prim_size {f : α → AR × AR} (h : Primrec f) :
    Primrec fun a => size (f a) := by unfold size; fun_prop

theorem add_comp : Computable₂ ((· + ·) : AR → AR → AR) := by
  apply computable_of_estimate (b := fun t : AR × AR => binaryCap (size t))
    (m := fun _ => 2) (q := fun t k => Fraction.add (estimate t.1 k) (estimate t.2 k))
    (by fun_prop) (Primrec.const _) (by unfold Primrec₂; fun_prop)
  · exact fun t => ((named _).mono (Nat.le_add_right _ _)).add
      ((named _).mono (Nat.le_add_left _ _))
  · exact fun _ => Nat.succ_pos _
  · rintro ⟨x,y⟩ k hk
    simp only [Fraction.add_val,IntermediateField.coe_add,Nat.cast_ofNat,
      add_sub_add_comm (rational _) (rational _)]
    exact (abs_add_le _ _).trans (by linarith [error x hk,error y hk])

theorem mul_comp : Computable₂ ((· * ·) : AR → AR → AR) := by
  apply computable_of_estimate (b := fun t : AR × AR => binaryCap (size t))
    (m := fun t => size t + 3) (q := fun t k => Fraction.mul (estimate t.1 k) (estimate t.2 k))
    (by fun_prop) (by fun_prop) (by unfold Primrec₂; fun_prop)
  · exact fun t => ((named _).mono (Nat.le_add_right _ _)).mul
      ((named _).mono (Nat.le_add_left _ _))
  · exact fun _ => Nat.succ_pos _
  · rintro ⟨x,y⟩ k hk
    rw [Fraction.mul_val]
    exact product_error x y hk

instance : NumericCode.Arithmetic AR := ⟨add_comp,mul_comp⟩

@[fun_prop] theorem le_comp {f g : α → AR} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a ≤ g a) := prim_le.compPred.comp (hf.pair hg)

@[fun_prop] theorem lt_comp {f g : α → AR} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a < g a) :=
  (le_comp hg hf).not.of_eq fun _ => not_le

@[fun_prop] theorem code_comp {f : α → AR} (hf : Computable f) :
    Computable fun a => code (f a) := prim_code.to_comp.comp hf

@[fun_prop] theorem read_comp {f : α → RootCode} (hf : Computable f) :
    Computable fun a => read (f a) := prim_read.to_comp.comp hf

end Effective13.AR
