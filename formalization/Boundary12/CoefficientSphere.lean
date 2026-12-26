module

public import Boundary12.StrictShift
import Mathlib.Tactic.FieldSimp

/-! Projective compactness of polynomial columns of a prescribed maximum
degree via the unit sphere in coefficient space. -/

@[expose] public section
noncomputable section
open Polynomial Set Metric Filter DiskBounds
open scoped Topology

namespace Boundary12

variable {n : ℕ}

abbrev CoeffPair (n : ℕ) := (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)

def assemble (a : Fin (n+1) → ℝ) : ℝ[X] := ∑ i, C (a i) * X^(i:ℕ)

def column (a : CoeffPair n) : PairR := (assemble a.1,assemble a.2)

theorem assemble_coeff (a : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    (assemble a).coeff k = a k := by
  unfold assemble
  rw [finsetSum_coeff,Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_eq_of_ne]
    exact fun h => hj (Fin.ext h.symm)
  · simp

theorem column_nonzero {a : CoeffPair n} (ha : a ∈ sphere 0 1) :
    (column a).1 ≠ 0 ∨ (column a).2 ≠ 0 := by
  by_contra! h
  change assemble a.1 = 0 ∧ assemble a.2 = 0 at h
  have h0 : a = 0 := by
    ext1 <;> funext k
    · rw [← assemble_coeff a.1 k,h.1]; rfl
    · rw [← assemble_coeff a.2 k,h.2]; rfl
  simp [h0] at ha

theorem column_representation {u : PairR} (h : max u.1.natDegree u.2.natDegree ≤ n) :
    ∃ a : CoeffPair n, column a = u := by
  refine ⟨(fun k => u.1.coeff k,fun k => u.2.coeff k),?_⟩
  have ht (P : ℝ[X]) (hp : P.natDegree ≤ n) : assemble (n := n) (fun k => P.coeff k) = P :=
    (Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i) _).trans
      (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm
  exact Prod.ext (ht _ (max_le_iff.mp h).1) (ht _ (max_le_iff.mp h).2)

theorem assemble_eval (a : Fin (n+1) → ℝ) (z : ℂ) :
    atC (assemble a) z = ∑ i, (a i : ℂ) * z ^ (i:ℕ) := by
  simp [assemble,atC,eval₂_finsetSum,eval₂_pow,eval₂_mul]

theorem assemble_smul (t : ℝ) (a : Fin (n+1) → ℝ) (z : ℂ) :
    atC (assemble (t • a)) z = t * atC (assemble a) z := by
  simp [assemble_eval,Finset.mul_sum,mul_assoc]

theorem continuous_values_column :
    Continuous (fun t : CoeffPair n × ℂ => values (column t.1) t.2) := by
  simp only [values,column,assemble_eval]
  fun_prop

theorem joint_column {a : ℕ → CoeffPair n} {b : CoeffPair n}
    (ha : Tendsto a atTop (𝓝 b)) :
    JointOn (fun m => values (column (a m))) (values (column b)) D := by
  intro z _
  exact (continuous_values_column.tendsto (b,z)).comp
    ((ha.comp tendsto_fst).prodMk_nhds tendsto_snd)

theorem sphere_witness {p : ℕ} {W : Fin p → Row} {e : ℝ}
    (hn : nu e W ≤ (n : ℕ∞)) :
    ∃ a : CoeffPair n, a ∈ sphere 0 1 ∧
      ∀ i, ∀ z ∈ D, product (W i z) (values (column a) z) ≠ 0 := by
  obtain ⟨u,hu,hd⟩ := nu_le_iff.mp hn
  obtain ⟨a,ha⟩ := column_representation hd
  have hne : a ≠ 0 := by
    intro h0
    apply hu.1
    rw [← ha,h0]
    simp [column,assemble]
  let t := ‖a‖⁻¹
  have htp : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hne)
  have hb : t • a ∈ sphere (0 : CoeffPair n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg htp.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  refine ⟨t • a,hb,fun i z hz => ?_⟩
  have hid : product (W i z) (values (column (t • a)) z) =
      t * product (W i z) (values u z) := by
    rw [← ha]
    simp only [product,values,column,Prod.smul_fst,Prod.smul_snd,assemble_smul]
    ring
  rw [hid]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htp.ne') (hu.2 i z (zero_disk.mp hz).le)

end Boundary12
