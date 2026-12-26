module

public import Boundary12.IntegerExistence
public import Boundary12.Dilation
public import DegreeTools.RootDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Logarithmic bit cost whenever one polynomial column already avoids
the kernels on the open disk. Boundary zeros are retained with their multiplicities. -/

@[expose] public section
noncomputable section
open Polynomial Metric DiskIndex DiskBounds Set

namespace Boundary12

def compose (u : PairR) (r : ℝ) : PairR := (u.1.comp (C r*X),u.2.comp (C r*X))

theorem compose_at (u : PairR) (r : ℝ) (z : ℂ) :
    values (compose u r) z = values u (r*z) := by
  simp [values,compose,atC,eval₂_comp,eval₂_mul]

theorem compose_degree (u : PairR) {r : ℝ} (hr : 0 < r) :
    max (compose u r).1.natDegree (compose u r).2.natDegree =
      max u.1.natDegree u.2.natDegree := by
  simp [compose,natDegree_comp,natDegree_C_mul_X _ hr.ne']

theorem log_loss {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    1 ≤ Real.log (2/δ) := by
  have h : 2*2 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) h
  rw [Real.log_mul two_ne_zero two_ne_zero] at hl
  linarith [Real.log_two_gt_d9]

theorem leading_loss (P : ℂ[X]) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hp : P ≠ 0) (hA : |Real.log ‖P.leadingCoeff‖| + P.natDegree ≤ A) :
    1 ≤ Real.exp (A * Real.log (2/δ)) * (‖P.leadingCoeff‖ * δ ^ P.natDegree) := by
  have hc := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ht := log_loss hδ hδ'
  have hl := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ Real.log (2/δ))
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg (Real.log ‖P.leadingCoeff‖))
  rw [Real.log_div two_ne_zero hδ.ne'] at hl hh
  rw [← div_le_iff₀ (by positivity : 0 < ‖P.leadingCoeff‖ * δ ^ P.natDegree),
    ← Real.log_le_iff_le_exp (by positivity),Real.log_div one_ne_zero (by positivity),Real.log_one,
    Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_div two_ne_zero hδ.ne']
  linarith [neg_le_abs (Real.log ‖P.leadingCoeff‖),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) P.natDegree) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

def testPoly (v u : PairR) : ℂ[X] :=
  (v.1 * u.1 + v.2 * u.2).map (algebraMap ℝ ℂ)

theorem testPoly_eval (v u : PairR) (z : ℂ) :
    (testPoly v u).eval z = product (values v z) (values u z) := by
  rw [testPoly,eval_map]
  change atC _ z = _
  simp [product,values]

variable {p : ℕ} {V : Fin p → PairR} {u : PairR}

theorem polynomial_loss (h : ∀ i, ∀ z ∈ D, product (rows V i z) (values u z) ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ e : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      ∀ r : ℝ, 0 < r → r ≤ 1-δ →
        ∃ v : PairZ, Works e (radial V r) (toRealPair v) ∧ SizeAtMost v (A * Real.log (2/δ)) := by
  let P := fun i => testPoly (V i) u
  let n := max u.1.natDegree u.2.natDegree
  have hp (i) (z) (hz : ‖z‖ < 1) : (P i).eval z ≠ 0 := by
    rw [show P i = _ from rfl,testPoly_eval]
    exact h i z (zero_disk.mpr hz)
  obtain ⟨C,hC⟩ := (finite_range fun i =>
    |Real.log ‖(P i).leadingCoeff‖| + ((P i).natDegree : ℝ)).bddAbove
  obtain ⟨M,hM⟩ := uniform_upper (f := rows V) (fun i => (values_cont _).continuousOn)
  obtain ⟨U,hU⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image (values_cont u).norm.continuousOn
  let A := max (max 1 (n:ℝ)) (max (max U M) C)
  have ha : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨8*A+12,by linarith,fun e δ hδ hδ' r hr hr' => ?_⟩
  have hlog := log_loss hδ hδ'
  let t := A * Real.log (2/δ)
  have ht : A ≤ t := le_mul_of_one_le_right (by linarith) hlog
  have ht' : A ≤ Real.exp t := ht.trans (by linarith [Real.add_one_le_exp t])
  have hd : ((max (compose u r).1.natDegree (compose u r).2.natDegree : ℕ) : ℝ) ≤ t := by
    rw [compose_degree _ hr]
    exact le_trans (le_max_right _ _) ((le_max_left _ _).trans ht)
  have hK (z : ℂ) (hz : z ∈ E) : ‖(r:ℂ)*z‖ ≤ 1-δ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans hr'
  have he (z : ℂ) (hz : z ∈ E) : (r:ℂ)*z ∈ E :=
    mem_closedBall_zero_iff.mpr ((hK z hz).trans (by linarith))
  have hl := (show max (max U M) C ≤ A from le_max_right _ _).trans ht'
  obtain ⟨hU',hM'⟩ := max_le_iff.mp (max_le_iff.mp hl).1
  have hc (z) (hz : z ∈ E) : ‖values (compose u r) z‖ ≤ Real.exp t := by
    rw [compose_at]
    exact (hU (mem_image_of_mem _ (he z hz))).trans hU'
  have hw (i) (z) (hz : z ∈ E) : ‖radial V r i z‖ ≤ Real.exp t :=
    (hM i _ (he z hz)).trans hM'
  have hm (i) (z) (hz : z ∈ E) :
      1 ≤ Real.exp t * ‖product (radial V r i z) (values (compose u r) z)‖ := by
    rw [compose_at,radial,← testPoly_eval]
    have h0 : P i ≠ 0 := fun h' => hp i 0 (by simp) (by rw [h',eval_zero])
    have hA : C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    exact (leading_loss (P i) hδ hδ' h0 ((hC (mem_range_self i)).trans hA)).trans
      (mul_le_mul_of_nonneg_left (eval_lower_disk (hp i) hδ.le (hK z hz)) (Real.exp_pos t).le)
  obtain ⟨v,hv,hs⟩ := integer_exponential e hd hc hw hm
  exact ⟨v,hv,hs.mono (by unfold t; linarith)⟩

end Boundary12
