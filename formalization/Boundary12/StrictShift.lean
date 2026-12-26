module

public import Boundary12.RootShift
import Mathlib.Tactic.Linarith

/-! At a separated family, a polynomial open-disk solution already implies
strict stabilization. Correct all boundary products at the same time. -/

@[expose] public section
noncomputable section
open Set Metric Filter Polynomial DiskIndex
open scoped Topology ComplexConjugate

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e : ℝ} {u : PairR}

theorem product_linear (a b : ℂ × ℂ) (x : ℂ) (f : Fin p → ℂ) (c : Fin p → ℂ × ℂ) :
    product a (x • b + ∑ i, f i • c i) =
      x * product a b + ∑ i, f i * product a (c i) := by
  simp only [product,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  simp only [mul_left_comm]
  ring

theorem strict_of_reduced (hv : ProperRows e V) (hs : Separated V)
    (hc : IsCoprime u.1 u.2) (h : ∀ i, ∀ z ∈ D, product (rows V i z) (values u z) ≠ 0) :
    rows V ∈ S e p := by
  let P := fun i => test (V i) u
  have hp (i) (z) : atC (P i) z = product (rows V i z) (values u z) := test_at _ _ _
  obtain ⟨G,A,T,hG,hT⟩ := selectors (P := P) (test_disjoint hs hc h)
  choose c hC using fun i => bezout (hv i).1
  let Δ := fun i (r : ℝ) (z : ℂ) => atC (P i) (r*z) - atC (P i) z
  let L := fun j r z =>
    ∑ i, atC (T i j) z * Δ i r z * product (rows V j z) (values (c i) z)
  have hsafe : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ j, ∀ z ∈ E,
      atC G z * atC (P j) (r*z) + atC (P j) z * L j r z ≠ 0 := by
    rw [eventually_all]
    intro j
    refine shift_safe _ _ (fun z hz => by rw [hp]; exact h j z hz) hG _ ?_ ?_
    · unfold L Δ rows product values
      fun_prop
    · intro z
      simp [L,Δ]
  obtain ⟨r,hr⟩ := hsafe.exists
  let v : Row := fun z => atC G z • values u z +
    ∑ i, (atC (A i) z * Δ i r z) • values (c i) z
  have hvd : Differentiable ℂ v := by
    unfold v Δ values
    fun_prop
  refine ⟨ambient_rows hv,polynomial_of_strict e (show (1:ℝ) < 2 by norm_num)
    (fun _ => values_cont _) hvd.differentiableOn ?_ ?_⟩
  · intro z _
    have hconj (i) : atC (P i) (r * conj z) = conj (atC (P i) (r*z)) := by
      simpa using atC_conj (P i) (r*z)
    ext1 <;> simp [v,Δ,values,Prod.fst_sum,Prod.snd_sum,hconj]
  intro j z hz
  have hx (i) : atC (A i) z * Δ i r z * product (rows V j z) (values (c i) z) =
      (if i = j then atC G z * Δ i r z else 0) +
        atC (P j) z * (atC (T i j) z * Δ i r z * product (rows V j z) (values (c i) z)) := by
    rw [hT i j]
    by_cases hij : i = j
    · subst i
      have h' : product (rows V j z) (values (c j) z) = 1 := hC j z
      rw [ite_eq_left rfl,ite_eq_left rfl,atC_add,atC_mul,h']
      ring
    · rw [ite_eq_right hij,ite_eq_right hij,zero_add,zero_add,atC_mul]
      ring
  unfold v
  rw [product_linear,← hp j z]
  simp_rw [hx]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),
    ← Finset.mul_sum,← add_assoc,← mul_add]
  have h' : atC (P j) z + Δ j r z = atC (P j) (r*z) := add_sub_cancel _ _
  rw [h']
  exact hr j z hz

theorem strict_of_polynomial (hv : ProperRows e V) (hs : Separated V)
    (h : ∀ i, ∀ z ∈ D, product (rows V i z) (values u z) ≠ 0) [NeZero p] :
    rows V ∈ S e p := by
  have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra! hh
    exact h 0 0 (mem_ball_self zero_lt_one) (by simp [values,product,hh])
  obtain ⟨v,hv',Q,h₁,h₂⟩ := reduce_pair _ hn
  refine strict_of_reduced hv hs hv' (fun i z hz h0 => h i z hz ?_)
  have he : product (rows V i z) (values u z) = atC Q z * product (rows V i z) (values v z) := by
    simp only [product,values,h₁,h₂,atC_mul]
    ring
  rw [he,h0,mul_zero]

theorem Critical.no_polynomial [NeZero p] (h : Critical e V) (hv : ProperRows e V)
    (hs : Separated V) (u : PairR) :
    ∃ i, ∃ z ∈ D, product (rows V i z) (values u z) = 0 := by
  by_contra! hn
  exact (nu_finite.mpr (strict_of_polynomial hv hs hn).2).ne h.2

end Boundary12
