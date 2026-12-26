module

public import Boundary12.PolynomialLoss
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith

/-! Bézout selectors modulo a finite family with disjoint zero sets on E.
The common multiplier may vanish away from E. -/

@[expose] public section
noncomputable section
open Polynomial Metric Set DiskIndex

namespace Boundary12

def test (v u : PairR) : ℝ[X] := v.1 * u.1 + v.2 * u.2

@[simp] theorem test_at (v u : PairR) (z : ℂ) :
    atC (test v u) z = product (values v z) (values u z) := by simp [test,product,values]

theorem reduce_pair (v : PairR) (h : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∃ u : PairR, IsCoprime u.1 u.2 ∧ ∃ Q : ℝ[X], v.1 = Q * u.1 ∧ v.2 = Q * u.2 := by
  have hg : gcd v.1 v.2 ≠ 0 := fun hz => h.elim (fun h' => h' ((gcd_eq_zero_iff _ _).mp hz).1)
    (fun h' => h' ((gcd_eq_zero_iff _ _).mp hz).2)
  exact ⟨(v.1 / gcd v.1 v.2,v.2 / gcd v.1 v.2),isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg,gcd v.1 v.2,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)).symm⟩

variable {p : ℕ} {P : Fin p → ℝ[X]}

theorem atC_prod (s : Finset (Fin p)) (P : Fin p → ℝ[X]) (z : ℂ) :
    atC (∏ i ∈ s, P i) z = ∏ i ∈ s, atC (P i) z := eval₂_finsetProd _ _ _ _

theorem fixed_selector
    (h : ∀ i j, i ≠ j → ∀ z ∈ E, atC (P i) z = 0 → atC (P j) z ≠ 0) (i : Fin p) :
    ∃ G A : ℝ[X], (∀ z ∈ E, atC G z ≠ 0) ∧
      ∀ j, P j ∣ A - (if i = j then G else 0) := by
  classical
  let H := ∏ j ∈ Finset.univ.erase i, P j
  let G := EuclideanDomain.gcd (P i) H
  let A := H * EuclideanDomain.gcdB (P i) H
  refine ⟨G,A,?_,?_⟩
  · intro z hz h0
    obtain ⟨X,hX⟩ := (show G ∣ P i from EuclideanDomain.gcd_dvd_left _ _)
    obtain ⟨Y,hY⟩ := (show G ∣ H from EuclideanDomain.gcd_dvd_right _ _)
    have hi : atC (P i) z = 0 := by rw [hX,atC_mul,h0,zero_mul]
    have hh : atC H z ≠ 0 := by
      rw [show H = _ from rfl,atC_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        h i j (Finset.mem_erase.mp hj).1.symm z hz hi
    apply hh
    rw [hY,atC_mul,h0,zero_mul]
  · intro j
    by_cases hij : i = j
    · subst j
      refine ⟨-EuclideanDomain.gcdA (P i) H,?_⟩
      rw [ite_eq_left rfl]
      unfold A G
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      ring
    · rw [ite_eq_right hij,sub_zero]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P
        (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩)) _

theorem selectors
    (h : ∀ i j, i ≠ j → ∀ z ∈ E, atC (P i) z = 0 → atC (P j) z ≠ 0) :
    ∃ (G : ℝ[X]) (A : Fin p → ℝ[X]) (T : Fin p → Fin p → ℝ[X]),
      (∀ z ∈ E, atC G z ≠ 0) ∧ ∀ i j,
        A i = (if i = j then G else 0) + P j * T i j := by
  choose H B hn hb using fixed_selector h
  let G := ∏ i, H i
  let C := fun i => ∏ j ∈ Finset.univ.erase i, H j
  let A := fun i => B i * C i
  have ht (i j) : ∃ t, A i = (if i = j then G else 0) + P j * t := by
    obtain ⟨t,ht⟩ := hb i j
    refine ⟨t * C i,?_⟩
    have hg : G = H i * C i := (Finset.mul_prod_erase _ H (Finset.mem_univ i)).symm
    unfold A
    rw [sub_eq_iff_eq_add.mp ht,hg]
    split <;> ring
  choose T hT using ht
  refine ⟨G,A,T,fun z hz => ?_,hT⟩
  rw [show G = _ from rfl,atC_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i z hz

theorem test_disjoint {V : Fin p → PairR} {v : PairR} (hs : Separated V)
    (hc : IsCoprime v.1 v.2) (h : ∀ i, ∀ z ∈ D, product (rows V i z) (values v z) ≠ 0) :
    ∀ i j, i ≠ j → ∀ z ∈ E, atC (test (V i) v) z = 0 → atC (test (V j) v) z ≠ 0 := by
  intro i j hij z hz hi hj
  rw [test_at] at hi hj
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hl|he
  · exact h i z (zero_disk.mpr hl) hi
  have hh := solve_rows (values (V i) z) (values (V j) z) (values v z)
  rw [hi,hj,zero_smul,zero_smul,sub_zero] at hh
  have hv := (smul_eq_zero.mp hh).resolve_left (hs i j hij z he)
  exact row_ne_zero_aux hv
where
  row_ne_zero_aux {z : ℂ} (hv : values v z = 0) : False := by
    rcases no_common_zero hc z with h1|h2
    · exact h1 (congrArg Prod.fst hv)
    · exact h2 (congrArg Prod.snd hv)

end Boundary12
