module

public import DegreeTools.ProductHeight
import Mathlib.Tactic.Ring

/-! Simultaneous addition, subtraction and multiplication of algebraic
roots by an integral affine eliminant. The multiplier can vanish. -/

@[expose] public section
noncomputable section
open Polynomial

namespace RootBounds

theorem scaled_eval (Q : ℂ[X]) (s u : ℂ) :
    (Q.scaleRoots s).eval u =
      Q.leadingCoeff * (Q.roots.map fun y => u - s*y).prod := by
  by_cases hs : s = 0
  · subst s
    rw [scaleRoots_zero,eval_smul,eval_pow,eval_X,smul_eq_mul]
    simp only [zero_mul,sub_zero]
    rw [show (fun _ : ℂ => u) = Function.const ℂ u from rfl,Multiset.map_const,
      Multiset.prod_replicate,← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots,leadingCoeff_scaleRoots,
    roots_scaleRoots Q (isUnit_iff_ne_zero.mpr hs),Multiset.map_map]
  rfl

def affine (A B : ℤ[X]) (x y : ℂ) : ℂ := eval x (liftZ A) + eval x (liftZ B) * y

def homogeneous (Q A B : ℤ[X]) : ℤ[X][X] :=
  ∑ i ∈ Finset.range (Q.natDegree+1),
    C (C (Q.coeff i)) * (C X - A.map (C : ℤ →+* ℤ[X]))^i *
      (B.map (C : ℤ →+* ℤ[X]))^(Q.natDegree-i)

theorem homogeneous_degree (Q : ℤ[X]) {A B : ℤ[X]} (ha : A.natDegree ≤ 1)
    (hb : B.natDegree ≤ 1) : (homogeneous Q A B).natDegree ≤ Q.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ Q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : (C X - A.map (C : ℤ →+* ℤ[X])).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans ha))
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (show (C (C (Q.coeff i)) : ℤ[X][X]).natDegree ≤ 0 by simp)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ ht))))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_map_le.trans hb)))).trans
      (by simp [Nat.add_sub_of_le hi']))

theorem homogeneous_eval (Q A B : ℤ[X]) (t x : ℂ) :
    eval x ((homogeneous Q A B).map (eval₂RingHom (Int.castRingHom ℂ) t)) =
      (liftZ Q).leadingCoeff * ((liftZ Q).roots.map fun y => t - affine A B x y).prod := by
  have ht : (eval₂RingHom (Int.castRingHom ℂ) t) X = t := eval₂_X ..
  have hc (a : ℤ) : (eval₂RingHom (Int.castRingHom ℂ) t) (C a) = a := eval₂_C ..
  have hz : (fun y => t - affine A B x y) =
      (fun y => t - eval x (liftZ A) - eval x (liftZ B) * y) :=
    funext fun _ => (sub_add_eq_sub_sub _ _ _)
  rw [hz,← scaled_eval,Polynomial.eval_eq_sum_range (t - eval x (liftZ A)),natDegree_scaleRoots,lift_degree]
  simp only [homogeneous,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,hc,
    Polynomial.map_pow,Polynomial.map_sub,ht,eval_lift_C,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_sub,coeff_scaleRoots,lift_coeff,lift_degree]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem affine_product (L M : Multiset ℂ) (F : ℂ → ℂ → ℂ) (c t : ℂ) :
    (L.map (fun x => c * (M.map fun y => t-F x y).prod)).prod =
      c^L.card * (((L ×ˢ M).map (Function.uncurry F)).map (fun z => t-z)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ',
      Multiset.cons_product,Multiset.map_add,Multiset.map_add,Multiset.prod_add,
      Multiset.map_map,Multiset.map_map,Multiset.map_map]
    simp only [Function.comp_def,Function.uncurry_apply_pair]
    ring

def affinePoly (P Q A B : ℤ[X]) :=
  resultant (P.map (C : ℤ →+* ℤ[X])) (homogeneous Q A B) P.natDegree Q.natDegree

theorem affinePoly_eq (P Q : ℤ[X]) {A B : ℤ[X]} (ha : A.natDegree ≤ 1)
    (hb : B.natDegree ≤ 1) :
    liftZ (affinePoly P Q A B) =
      C ((liftZ P).leadingCoeff ^ Q.natDegree * (liftZ Q).leadingCoeff ^ P.natDegree) *
        rootProduct (((liftZ P).roots ×ˢ (liftZ Q).roots).map (Function.uncurry (affine A B))) := by
  apply Polynomial.funext
  intro t
  rw [show eval t (liftZ (affinePoly P Q A B)) =
    eval₂ (Int.castRingHom ℂ) t (affinePoly P Q A B) from eval_map ..]
  change (eval₂RingHom (Int.castRingHom ℂ) t) (affinePoly P Q A B) = _
  rw [affinePoly,← resultant_map_map,eval_lift_C,← lift_degree P,
    resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans (homogeneous_degree Q ha hb))
      (IsAlgClosed.splits _),eval_mul,eval_C,rootProduct_at,
      show (fun x => eval x ((homogeneous Q A B).map (eval₂RingHom (Int.castRingHom ℂ) t))) =
        _ from funext (homogeneous_eval Q A B t),
      affine_product,mul_assoc,← (IsAlgClosed.splits (liftZ P)).natDegree_eq_card_roots]

end RootBounds
