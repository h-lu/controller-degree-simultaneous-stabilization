module

public import DegreeTools.IntegralRoots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith

/-! Integer elimination of polynomial values, including a value that
also occurs at several other roots or at roots where the value is zero. -/

@[expose] public section
noncomputable section
open Polynomial

namespace RootBounds

theorem rootProduct_at (L : Multiset ℂ) (t : ℂ) :
    (rootProduct L).eval t = (L.map (fun v => t-v)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp [rootProduct]
  | @cons a L ih =>
    rw [show rootProduct (a ::ₘ L) = (X-C a)*rootProduct L by simp [rootProduct],eval_mul,
      eval_sub,eval_X,eval_C,ih,Multiset.map_cons,Multiset.prod_cons]

def valuePoly (P Q : ℤ[X]) : ℤ[X] :=
  resultant (P.map (C : ℤ →+* ℤ[X])) (C X - Q.map (C : ℤ →+* ℤ[X])) P.natDegree Q.natDegree

theorem eval_lift_C (t : ℂ) (P : ℤ[X]) :
    (P.map (C : ℤ →+* ℤ[X])).map (eval₂RingHom (Int.castRingHom ℂ) t) = liftZ P := by
  rw [Polynomial.map_map]
  have h : (eval₂RingHom (Int.castRingHom ℂ) t).comp (C : ℤ →+* ℤ[X]) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [h]; rfl

theorem valuePoly_eq (P Q : ℤ[X]) :
    liftZ (valuePoly P Q) = C ((liftZ P).leadingCoeff ^ Q.natDegree) *
      rootProduct ((liftZ P).roots.map (liftZ Q).eval) := by
  apply Polynomial.funext
  intro t
  have hd : (C t - liftZ Q).natDegree ≤ Q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (lift_degree Q).le)
  have ht : (eval₂RingHom (Int.castRingHom ℂ) t) X = t := eval₂_X ..
  rw [show eval t (liftZ (valuePoly P Q)) = eval₂ (Int.castRingHom ℂ) t (valuePoly P Q) from eval_map ..]
  change (eval₂RingHom (Int.castRingHom ℂ) t) (valuePoly P Q) = _
  rw [valuePoly,← resultant_map_map,Polynomial.map_sub,Polynomial.map_C,ht,
    eval_lift_C,eval_lift_C,← lift_degree P,resultant_eq_prod_eval _ _ _ hd (IsAlgClosed.splits _),
    eval_mul,eval_C,rootProduct_at,Multiset.map_map]
  simp only [Function.comp_def,eval_sub,eval_C]

theorem value_floor {P Q : ℤ[X]} {x : ℂ} {B : ℝ}
    (hp : P ≠ 0) (hx : (liftZ P).IsRoot x) (hq : (liftZ Q).eval x ≠ 0)
    (hb : 1 ≤ B) (h : ∀ y ∈ (liftZ P).roots, ‖(liftZ Q).eval y‖ ≤ B) :
    1 ≤ ‖(liftZ P).leadingCoeff‖ ^ Q.natDegree * ‖(liftZ Q).eval x‖ * B^P.natDegree := by
  have hp' := lift_ne hp
  have hx' := (mem_roots hp').mpr hx
  have hi := product_floor (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp')) (valuePoly_eq P Q)
    hb (by intro z hz; obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz; exact h y hy) (Multiset.mem_map_of_mem _ hx') hq
  rwa [norm_pow,Multiset.card_map,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    lift_degree] at hi

end RootBounds
