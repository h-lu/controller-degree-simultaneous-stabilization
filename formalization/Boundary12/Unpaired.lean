module

public import Boundary12.Radial
import Mathlib.Tactic.Linarith

/-! A polynomial column on the whole open disk if an index has no partner.
The construction also works on any closed disk without a collision for that index. -/

@[expose] public section
noncomputable section
open Set Metric Polynomial DiskIndex

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e : ℝ}

def minorPoly (v w : PairR) : ℝ[X] := v.1 * w.2 - v.2 * w.1

@[simp] theorem minor_at (v w : PairR) (z : ℂ) :
    atC (minorPoly v w) z = det (values v z) (values w z) := by
  simp [minorPoly,det,values]

@[simp] theorem det_same (a : ℂ × ℂ) : det a a = 0 := by simp [det,mul_comm]
theorem det_swap (a b : ℂ × ℂ) : det a b = -det b a := by unfold det; ring

def Partner (V : Fin p → PairR) (j : Fin p) : Prop :=
  ∃ i, i ≠ j ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ det (rows V i z) (rows V j z) = 0

theorem uniform_small {ι : Type} [Finite ι] (P : ι → ℝ[X]) {K : Set ℂ} (hk : IsCompact K) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ∀ z ∈ K, 1 + t * atC (P i) z ≠ 0 := by
  choose M hM using fun i => hk.bddAbove_image (atC_cont (P i)).norm.continuousOn
  obtain ⟨B,hB⟩ := (finite_range M).bddAbove
  let D := max 1 B + 1
  have hp : 0 < D := by unfold D; positivity
  refine ⟨1/D,by positivity,fun i z hz hn => ?_⟩
  have h : ‖atC (P i) z‖ < D := lt_of_le_of_lt
    (((hM i (mem_image_of_mem _ hz)).trans (hB (mem_range_self i))).trans (le_max_right _ _))
    (lt_add_one _)
  have hs := congrArg norm (eq_neg_of_add_eq_zero_right hn)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 1/D),
    norm_neg,norm_one,one_div,inv_mul_eq_div] at hs
  exact (div_lt_one hp |>.mpr h).ne hs

/-- One fixed polynomial column for every point of a compact set except
possibly collisions involving the chosen row. -/
theorem unpaired_column (hv : ProperRows e V) (j : Fin p)
    {K : Set ℂ} (hk : IsCompact K) :
    ∃ u : PairR, ∀ z ∈ K, (∀ i, i ≠ j → det (rows V i z) (rows V j z) ≠ 0) →
      ∀ i, product (rows V i z) (values u z) ≠ 0 := by
  let S := Finset.univ.erase j
  let D := fun i => minorPoly (V i) (V j)
  let H := ∏ i ∈ S, D i
  obtain ⟨c,hc⟩ := bezout (hv j).1
  let A := fun i => (V i).1 * c.1 + (V i).2 * c.2
  let P := fun i => (∏ k ∈ S.erase i, D k) * A i
  obtain ⟨t,ht,hsmall⟩ := uniform_small P hk
  let u : PairR := ((V j).2 + C t * H * c.1, -(V j).1 + C t * H * c.2)
  refine ⟨u,fun z hz hdet i => ?_⟩
  have hD (k) (hk : k ∈ S) : atC (D k) z ≠ 0 := by
    rw [show D k = _ from rfl,minor_at]
    exact hdet k (Finset.mem_erase.mp hk).1
  have hprod : product (rows V i z) (values u z) =
      atC (D i) z + t * atC H z * atC (A i) z := by
    simp only [product,values,rows,u,A,D,minorPoly,atC_add,atC_mul,atC_neg,atC_C,atC_sub]
    ring
  rw [hprod]
  by_cases hij : i = j
  · subst i
    have hA : atC (A j) z = 1 := by simpa [A,product,values] using hc z
    have hH : atC H z ≠ 0 := by
      rw [show H = ∏ i ∈ S, D i from rfl,atC,eval₂_finsetProd]
      exact Finset.prod_ne_zero_iff.mpr hD
    rw [show atC (D j) z = 0 by simp [D],zero_add,hA,mul_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hH
  · have hi : i ∈ S := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
    have heq : H = D i * ∏ k ∈ S.erase i, D k := (Finset.mul_prod_erase S D hi).symm
    have hf : atC (D i) z + t * atC H z * atC (A i) z =
        atC (D i) z * (1 + t * atC (P i) z) := by
      rw [heq,atC_mul]
      unfold P
      rw [atC_mul]
      ring
    rw [hf]
    exact mul_ne_zero (hD i hi) (hsmall i z hz)

theorem feasible_unpaired (hv : ProperRows e V) {j : Fin p} (hj : ¬ Partner V j) :
    Feasible V 1 := by
  obtain ⟨u,hu⟩ := unpaired_column hv j (isCompact_closedBall 0 1)
  exact ⟨values u,(values_diff u).differentiableOn,fun z hz => ⟨by simp [values],
    hu z (mem_closedBall_zero_iff.mpr hz.le) fun i hi h => hj ⟨i,hi,z,hz,h⟩⟩⟩

theorem partner_of_not_stabilizable (hv : ProperRows e V) (hs : Separated V)
    (h : rows V ∉ S e p) (j : Fin p) : Partner V j := by
  by_contra hj
  obtain ⟨u,hu⟩ := unpaired_column hv j (isCompact_closedBall 0 1)
  apply h
  refine ⟨ambient_rows hv,proper_of_polynomial e (fun i => values_cont _) u ?_⟩
  intro i z hz
  apply hu z hz _ i
  intro k hk
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with he|hl
  · exact hs k j hk z he
  · exact fun hn => hj ⟨k,hk,z,hl,hn⟩

theorem Critical.partner (hv : ProperRows e V) (hs : Separated V)
    (h : Critical e V) (j : Fin p) : Partner V j :=
  partner_of_not_stabilizable hv hs (fun ha => (nu_finite.mpr ha.2).ne h.2) j

end Boundary12
