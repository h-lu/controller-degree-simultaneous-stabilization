module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-! An elementary lower bound for a nonzero member of an integral
multiset of roots, without a squarefree or primitive hypothesis.
The first surviving coefficient after removing zero roots is integral. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped ComplexConjugate

namespace RootBounds

def liftZ (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

theorem lift_ne {P : ℤ[X]} (h : P ≠ 0) : liftZ P ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr h

@[simp] theorem lift_degree (P : ℤ[X]) : (liftZ P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) P

@[simp] theorem lift_coeff (P : ℤ[X]) (k : ℕ) :
    (liftZ P).coeff k = (P.coeff k : ℂ) := coeff_map _ _

@[simp] theorem lift_lead (P : ℤ[X]) :
    (liftZ P).leadingCoeff = (P.leadingCoeff : ℂ) :=
  leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ)) P

theorem norm_natAbs (a : ℤ) : ‖(a:ℂ)‖ = (a.natAbs : ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

theorem one_le_norm {a : ℤ} (h : (a:ℂ) ≠ 0) : 1 ≤ ‖(a:ℂ)‖ := by
  rw [norm_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr (by exact_mod_cast h : a ≠ 0)

def rootProduct (L : Multiset ℂ) : ℂ[X] := (L.map (fun z => X-C z)).prod

theorem strip_zeros {B : ℝ} (hb : 1 ≤ B) (L : Multiset ℂ) (hl : ∀ z ∈ L, ‖z‖ ≤ B) :
    ∃ k : ℕ, ∃ F : ℂ[X], rootProduct L = X^k*F ∧ F.eval 0 ≠ 0 ∧ ‖F.eval 0‖ ≤ B^L.card := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0,1,by simp [rootProduct],by simp,by simp⟩
  | @cons z L ih =>
    obtain ⟨k,F,he,hn,hm⟩ := ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy))
    have hs : rootProduct (z ::ₘ L) = (X - C z)*rootProduct L := by simp [rootProduct]
    rw [Multiset.card_cons,hs,he,pow_succ']
    by_cases hz : z = 0
    · refine ⟨k+1,F,by simp [hz,pow_succ',mul_assoc],hn,?_⟩
      exact hm.trans (le_mul_of_one_le_left (by have := zero_lt_one.trans_le hb; positivity) hb)
    · refine ⟨k,(X-C z)*F,by ring,by simp [hz,hn],?_⟩
      rw [eval_mul,eval_sub,eval_C,eval_X,zero_sub,norm_mul,norm_neg]
      exact mul_le_mul (hl _ (Multiset.mem_cons_self _ _)) hm (norm_nonneg _)
        (zero_le_one.trans hb)

theorem product_floor {P : ℤ[X]} {a x : ℂ} {B : ℝ} {L : Multiset ℂ}
    (ha : a ≠ 0) (he : liftZ P = C a * rootProduct L)
    (hb : 1 ≤ B) (hl : ∀ z ∈ L, ‖z‖ ≤ B) (hx : x ∈ L) (hx' : x ≠ 0) :
    1 ≤ ‖a‖ * ‖x‖ * B^L.card := by
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨k,F,hf,hn,hm⟩ := strip_zeros hb M (fun y hy => hl y (Multiset.mem_cons_of_mem hy))
  have hs : rootProduct (x ::ₘ M) = (X - C x)*rootProduct M := by simp [rootProduct]
  have ht : (P.coeff k : ℂ) = a * (-x) * F.eval 0 := by
    have hi := coeff_X_pow_mul (C a * (X-C x) * F) k 0
    rw [zero_add] at hi
    rw [← lift_coeff,he,hs,hf,
      show C a * ((X - C x) * (X ^ k * F)) = X^k*(C a*(X-C x)*F) by ring,
      hi,coeff_zero_eq_eval_zero]
    simp
  have hc := one_le_norm (a := P.coeff k) (by rw [ht]; exact mul_ne_zero (mul_ne_zero ha (neg_ne_zero.mpr hx')) hn)
  rw [ht,norm_mul,norm_mul,norm_neg] at hc
  rw [Multiset.card_cons,pow_succ]
  exact hc.trans (mul_le_mul_of_nonneg_left (hm.trans (le_mul_of_one_le_right
    ((norm_nonneg _).trans hm) hb)) (by positivity))

end RootBounds
