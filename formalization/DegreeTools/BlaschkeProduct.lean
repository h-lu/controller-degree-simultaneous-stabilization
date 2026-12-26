module

public import DegreeTools.CenteredPair
public import DegreeTools.DiskIndex
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith

/-! Numerator and denominator polynomials for a finite Blaschke product,
with explicit multiplicities. -/

@[expose] public section
noncomputable section
open DiskIndex Polynomial Metric
open scoped ComplexConjugate

namespace DiskBounds

def linearProduct (n : ℕ) (m : ℕ → ℕ) (L : ℕ → ℂ[X]) : ℂ[X] :=
  ∏ j ∈ Finset.range n, (L j) ^ m j

def numeratorB (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℂ) :=
  linearProduct n m (fun j => X - C (a j))

def denominatorB (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℂ) :=
  linearProduct n m (fun j => 1 - X*C (conj (a j)))

variable {n : ℕ} {m : ℕ → ℕ} {a : ℕ → ℂ} {L : ℕ → ℂ[X]} {x : ℂ}

theorem linear_degree (h : ∀ j, (L j).natDegree ≤ 1) (n : ℕ) (m : ℕ → ℕ) :
    (linearProduct n m L).natDegree ≤ ∑ j ∈ Finset.range n, m j := by
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (h j)).trans_eq (Nat.mul_one _))

theorem numeratorB_degree (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℂ) :
    (numeratorB n m a).natDegree ≤ ∑ j ∈ Finset.range n, m j :=
  linear_degree (fun _ => (natDegree_X_sub_C_le _)) n m

theorem denominatorB_degree (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℂ) :
    (denominatorB n m a).natDegree ≤ ∑ j ∈ Finset.range n, m j := by
  refine linear_degree (fun j => natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)) n m
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem linear_log (h : ∀ j, (L j).eval x ≠ 0) (n : ℕ) (m : ℕ → ℕ) :
    Real.log ‖(linearProduct n m L).eval x‖ =
      ∑ j ∈ Finset.range n, (m j : ℝ) * Real.log ‖(L j).eval x‖ := by
  rw [linearProduct,eval_prod,norm_prod,Real.log_prod]
  · simp only [eval_pow,norm_pow,Real.log_pow]
  · intro j _
    rw [eval_pow]
    exact norm_ne_zero_iff.mpr (pow_ne_zero _ (h j))

theorem numeratorB_ne (h : ∀ j, x ≠ a j) (n : ℕ) (m : ℕ → ℕ) :
    (numeratorB n m a).eval x ≠ 0 := by
  simp only [numeratorB,linearProduct,eval_prod,eval_pow,eval_sub,eval_X,eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (h j))

theorem kernel_closed (ha : ‖x‖ < 1) {z : ℂ} (hz : z ∈ E) : kernel x z ≠ 0 := by
  have hl := (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp hz)).trans_lt ha
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  rw [norm_one,norm_mul,Complex.norm_conj] at hn
  linarith

theorem denominatorB_ne (ha : ∀ j, ‖a j‖ < 1) (hx : x ∈ E) (n : ℕ) (m : ℕ → ℕ) :
    (denominatorB n m a).eval x ≠ 0 := by
  simp only [denominatorB,linearProduct,eval_prod,eval_pow,eval_sub,eval_one,eval_X,eval_mul,eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (kernel_closed (ha j) hx)

theorem numeratorB_log (h : ∀ j, x ≠ a j) (n : ℕ) (m : ℕ → ℕ) :
    Real.log ‖(numeratorB n m a).eval x‖ =
      ∑ j ∈ Finset.range n, (m j : ℝ) * Real.log ‖x - a j‖ := by
  rw [numeratorB,linear_log]
  · simp
  · intro j
    simp [sub_ne_zero.mpr (h j)]

theorem denominatorB_log (ha : ∀ j, ‖a j‖ < 1) (hx : x ∈ E) (n : ℕ) (m : ℕ → ℕ) :
    Real.log ‖(denominatorB n m a).eval x‖ =
      ∑ j ∈ Finset.range n, (m j : ℝ) * Real.log ‖kernel (a j) x‖ := by
  rw [denominatorB,linear_log]
  · simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C,kernel]
  · intro j
    simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C]
    exact kernel_closed (ha j) hx

theorem blaschke_boundary (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℂ) (hx : x ∈ T) :
    ‖(numeratorB n m a).eval x‖ = ‖(denominatorB n m a).eval x‖ := by
  have he (j) : ‖x-a j‖ = ‖kernel (a j) x‖ := by
    have h := depth_mul (a j) x
    rw [show depth x = 0 by simp [depth,mem_sphere_zero_iff_norm.mp hx],zero_mul] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h.symm).symm
  simp only [numeratorB,denominatorB,linearProduct,eval_prod,norm_prod,eval_pow,eval_sub,eval_mul,
    eval_C,eval_X,eval_one,norm_pow,he,kernel]

end DiskBounds

namespace DiskBounds

structure BlaschkeData (P Q : ℂ[X]) (N : ℕ) : Prop where
  num_degree : P.natDegree ≤ N
  den_degree : Q.natDegree ≤ N
  zeros : ∀ x : ℂ, 1 ≤ ‖x‖ → P.eval x ≠ 0
  den_ne : ∀ x ∈ E, Q.eval x ≠ 0
  unit : ∀ x ∈ T, ‖P.eval x‖ = ‖Q.eval x‖

theorem blaschke_data {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ < 1) (n : ℕ) (m : ℕ → ℕ) :
    BlaschkeData (numeratorB n m a) (denominatorB n m a) (∑ j ∈ Finset.range n, m j) where
  num_degree := numeratorB_degree _ _ _
  den_degree := denominatorB_degree _ _ _
  zeros x hx := numeratorB_ne (x := x) (a := a) (fun j he => (not_le.mpr (ha j)) (he ▸ hx)) n m
  den_ne _ hx := denominatorB_ne ha hx n m
  unit _ hx := blaschke_boundary n m a hx

def doublePoly (P : ℂ[X]) := P * P.map (conj : ℂ →+* ℂ)

theorem double_at (P : ℂ[X]) (x : ℂ) :
    (doublePoly P).eval x = P.eval x * conj (P.eval (conj x)) := by
  rw [doublePoly,eval_mul,← eval_map_apply (conj : ℂ →+* ℂ),starRingEnd_self_apply]

theorem double_symm (P : ℂ[X]) (x : ℂ) :
    (doublePoly P).eval (conj x) = conj ((doublePoly P).eval x) := by
  rw [double_at,double_at,starRingEnd_self_apply,map_mul,starRingEnd_self_apply,mul_comm]

theorem double_norm (P : ℂ[X]) (x : ℂ) :
    ‖(doublePoly P).eval x‖ = ‖P.eval x‖ * ‖P.eval (conj x)‖ := by
  rw [double_at,norm_mul,Complex.norm_conj]

theorem double_degree (P : ℂ[X]) : (doublePoly P).natDegree ≤ 2*P.natDegree := by
  rw [two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_map_le _)

theorem BlaschkeData.double {P Q : ℂ[X]} {N : ℕ} (h : BlaschkeData P Q N) :
    BlaschkeData (doublePoly P) (doublePoly Q) (2*N) where
  num_degree := (double_degree _).trans (Nat.mul_le_mul_left _ h.num_degree)
  den_degree := (double_degree _).trans (Nat.mul_le_mul_left _ h.den_degree)
  zeros x hx := by
    rw [double_at]
    exact mul_ne_zero (h.zeros x hx) ((_root_.map_ne_zero conj).mpr (h.zeros (conj x) (by simpa using hx)))
  den_ne x hx := by
    rw [double_at]
    exact mul_ne_zero (h.den_ne x hx) ((_root_.map_ne_zero conj).mpr (h.den_ne (conj x) (by simpa [E,mem_closedBall_zero_iff] using hx)))
  unit x hx := by
    rw [double_norm,double_norm,h.unit x hx,h.unit (conj x) (by simpa [T,mem_sphere_zero_iff_norm] using hx)]

end DiskBounds
