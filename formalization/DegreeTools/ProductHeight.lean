module

public import DegreeTools.IntervalHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary height bounds for the integral eliminants. The input
roots may occur with multiplicity and the eliminants may have zero roots. -/

@[expose] public section
noncomputable section
open Polynomial

namespace RootBounds

theorem product_coeff {L : Multiset ℂ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ z ∈ L, ‖z‖ ≤ B) (j : ℕ) :
    ‖(rootProduct L).coeff j‖ ≤ (1+B)^L.card := by
  induction L using Multiset.induction_on generalizing j with
  | empty =>
    simp only [rootProduct,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      pow_zero,coeff_one]
    split <;> simp
  | @cons x L ih =>
    have ht := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    have h₁ : ‖(X * rootProduct L).coeff j‖ ≤ (1+B)^L.card := by
      cases j with
      | zero => rw [coeff_X_mul_zero,norm_zero]; positivity
      | succ j => rw [coeff_X_mul]; exact ht j
    rw [show rootProduct (x ::ₘ L) = (X-C x)*rootProduct L by simp [rootProduct],
      sub_mul,coeff_sub,coeff_C_mul,Multiset.card_cons,pow_succ',add_mul,one_mul]
    refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul]
    exact mul_le_mul (h x (Multiset.mem_cons_self _ _)) (ht j) (norm_nonneg _) hb

def rootCap (k a b : ℕ) : ℕ := k + a * (1+b)^k

theorem named_product {x : ℝ} {P : ℤ[X]} {L : Multiset ℂ} {c : ℂ} {k a b : ℕ}
    (he : liftZ P = C c * rootProduct L) (hc : c ≠ 0) (hk : L.card ≤ k)
    (ha : ‖c‖ ≤ (a:ℝ)) (hb : ∀ z ∈ L, ‖z‖ ≤ (b:ℝ)) (hx : (x : ℂ) ∈ L) :
    Named (rootCap k a b) x := by
  have hn : liftZ P ≠ 0 := by
    rw [he]
    exact mul_ne_zero (C_ne_zero.mpr hc) (monic_multisetProd_X_sub_C L).ne_zero
  refine ⟨P,⟨?_,fun j => ?_⟩,fun h => hn (by simp [h,liftZ]),?_⟩
  · rw [← lift_degree,he,natDegree_C_mul hc,rootProduct,
      natDegree_multiset_prod_X_sub_C_eq_card]
    exact hk.trans (Nat.le_add_right _ _)
  · suffices ‖(liftZ P).coeff j‖ ≤ (↑(rootCap k a b):ℝ) by
      rw [lift_coeff,norm_natAbs] at this
      exact_mod_cast this
    rw [he,coeff_C_mul,norm_mul,rootCap]
    push_cast
    exact (mul_le_mul ha ((product_coeff (Nat.cast_nonneg _) hb j).trans
      (pow_le_pow_right₀ (by simp) hk)) (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  · have ht : (liftZ P).eval (x:ℂ) = 0 := by
      obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hx
      simp [he,rootProduct_at]
    rw [eval_real,Complex.ofReal_eq_zero] at ht
    exact ht

theorem lift_roots_card (P : ℤ[X]) : (liftZ P).roots.card = P.natDegree := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,lift_degree]

theorem lift_mem_root {P : ℤ[X]} {x : ℝ} (hp : P ≠ 0)
    (hx : realEval P x = 0) : (x : ℂ) ∈ (liftZ P).roots :=
  (mem_roots (lift_ne hp)).mpr (by rw [IsRoot.def,eval_real,hx,Complex.ofReal_zero])

theorem Fits.house {P : ℤ[X]} {n : ℕ} (h : Fits P n) (hp : P ≠ 0)
    {x : ℂ} (hx : x ∈ (liftZ P).roots) : ‖x‖ ≤ (n:ℝ)+1 :=
  h.root hp ((mem_roots (lift_ne hp)).mp hx)

def unaryCap (n : ℕ) := rootCap n ((n+1)^n) (valueCap n)

theorem Named.eval {n : ℕ} {x : ℝ} (h : Named n x) {Q : ℤ[X]} (hq : Fits Q n) :
    Named (unaryCap n) (realEval Q x) := by
  obtain ⟨P,hf,hp,hx⟩ := h
  refine named_product (valuePoly_eq P Q)
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (lift_ne hp))) ?_ ?_ ?_ ?_
  · rw [Multiset.card_map,lift_roots_card]; exact hf.degree
  · rw [norm_pow,Nat.cast_pow,Nat.cast_add_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf.lead.trans (by linarith : (n:ℝ) ≤ n+1)) _).trans
      (pow_le_pow_right₀ (by simp) hq.degree)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact hq.eval_bound (hf.house hp hy)
  · rw [← eval_real]
    exact Multiset.mem_map_of_mem _ (lift_mem_root hp hx)

end RootBounds
