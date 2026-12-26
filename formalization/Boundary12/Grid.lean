module

public import Boundary12.Strict
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith

/-! Nearest-grid rounding and one-unit repair of the denominator. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Metric

namespace Boundary12

def grid (N : ℕ) (s : ℝ) (P : ℝ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (N+1), monomial k (round (s * P.coeff k))

def repair (e : ℝ) (P : ℤ[X]) : ℤ[X] :=
  if (P.map (Int.castRingHom ℝ)).eval e = 0 then P + 1 else P

variable {P : ℝ[X]} {N : ℕ} {s : ℝ}

theorem grid_coeff (N : ℕ) (s : ℝ) (P : ℝ[X]) (k : ℕ) :
    (grid N s P).coeff k = if k ≤ N then round (s * P.coeff k) else 0 := by
  unfold grid
  rw [finsetSum_coeff]
  simp [coeff_monomial,Finsupp.single_apply]

theorem grid_degree (N : ℕ) (s : ℝ) (P : ℝ[X]) : (grid N s P).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => by rw [grid_coeff,ite_eq_right (not_le.mpr hk)]

theorem repair_proper (e : ℝ) (P : ℤ[X]) :
    ((repair e P).map (Int.castRingHom ℝ)).eval e ≠ 0 := by
  unfold repair
  split <;> simp_all

theorem repair_degree (e : ℝ) (P : ℤ[X]) : (repair e P).natDegree ≤ P.natDegree := by
  unfold repair
  split
  · exact natDegree_add_le _ _ |>.trans (by simp)
  · exact le_rfl

theorem repair_error (e : ℝ) (P : ℤ[X]) (k : ℕ) :
    |((repair e P).coeff k : ℝ) - (P.coeff k : ℝ)| ≤ 1 := by
  unfold repair
  by_cases h : k = 0 <;> split <;> simp [coeff_one,h]

theorem grid_error (hP : P.natDegree ≤ N) (s : ℝ) (k : ℕ) :
    |((grid N s P).coeff k : ℝ) - s * P.coeff k| ≤ 1/2 := by
  rw [grid_coeff]
  split
  · rw [abs_sub_comm]
    exact abs_sub_round _
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (not_le.mp h))]
    norm_num

theorem exists_grid (hP : P.natDegree ≤ N) (e s : ℝ) :
    ∃ Q : ℤ[X], Q.natDegree ≤ N ∧ (Q.map (Int.castRingHom ℝ)).eval e ≠ 0 ∧
      ∀ k : ℕ, |(Q.coeff k : ℝ) - s * P.coeff k| ≤ 2 := by
  refine ⟨repair e (grid N s P),(repair_degree _ _).trans (grid_degree _ _ _),
    repair_proper _ _,fun k => ?_⟩
  refine (abs_sub_le _ ((grid N s P).coeff k : ℝ) _).trans ?_
  linarith [repair_error e (grid N s P) k,grid_error hP s k]

theorem coeff_bits {x : ℤ} {a B : ℝ} {b : ℕ} (hs : 0 ≤ s) (ha : |a| ≤ B)
    (he : |(x:ℝ) - s*a| ≤ 2) (hb : s*B + 4 ≤ (2:ℝ)^b) : bits x ≤ b := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have ht : |(x:ℝ)| ≤ 2 + s*B := by
    have hh := abs_add_le ((x:ℝ)-s*a) (s*a)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg hs] at hh
    exact hh.trans (add_le_add he (mul_le_mul_of_nonneg_left ha hs))
  have h : ((2+x.natAbs : ℕ):ℝ) ≤ ((2^b : ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    push_cast
    linarith
  exact_mod_cast h

theorem grid_disk_error {Q : ℤ[X]} (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N)
    (he : ∀ k, |(Q.coeff k : ℝ) - s * P.coeff k| ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖atC (Q.map (Int.castRingHom ℝ)) z - s * atC P z‖ ≤ 2 * (N+1 : ℝ) := by
  let f := fun i : ℕ => ((↑(Q.coeff i) : ℂ) - s * ↑(P.coeff i)) * z ^ i
  have hsum : atC (Q.map (Int.castRingHom ℝ)) z - s * atC P z =
      ∑ i ∈ Finset.range (N+1), f i := by
    unfold atC
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_map_le.trans hQ)),
      eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP),Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [coeff_map,f,sub_mul,mul_assoc]
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 ?_).trans ?_)
  · intro i _
    have hc : ‖(↑(Q.coeff i) : ℂ) - s * ↑(P.coeff i)‖ ≤ 2 := by
      rw [← Complex.ofReal_intCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
      exact he i
    rw [show f i = _ from rfl,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans hc
  · simp [nsmul_eq_mul,mul_comm]

end Boundary12
