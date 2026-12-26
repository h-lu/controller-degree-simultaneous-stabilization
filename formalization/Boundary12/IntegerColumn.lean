module

public import Boundary12.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer columns with explicit cost. No coprimeness or properness
of the tested rows, and no condition on their pairwise collisions. -/

@[expose] public section
noncomputable section
open Polynomial Metric DiskIndex

namespace Boundary12

variable {ι : Type} {W : ι → Row} {u : PairR}

theorem round_product {a b c : ℂ × ℂ} {s M ε : ℝ} (hs : 0 ≤ s)
    (ha : ‖a‖ ≤ M) (h₁ : ‖c.1 - s * b.1‖ ≤ ε) (h₂ : ‖c.2 - s * b.2‖ ≤ ε)
    (hl : 2 * M * ε < s * ‖product a b‖) : product a c ≠ 0 := by
  have he : product a c - s * product a b =
      a.1 * (c.1 - s * b.1) + a.2 * (c.2 - s * b.2) := by unfold product; ring
  have hp := (norm_nonneg _).trans ha
  rw [Prod.norm_def,max_le_iff] at ha
  have h : ‖product a c - s * product a b‖ ≤ 2 * M * ε := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul ha.1 h₁ (norm_nonneg _) hp)
      (mul_le_mul ha.2 h₂ (norm_nonneg _) hp)).trans ?_
    exact le_of_eq (by ring)
  intro h0
  rw [h0,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs] at h
  exact hl.not_ge h

theorem integer_at_scale (e : ℝ) {N b : ℕ} {s M B : ℝ}
    (hs : 0 ≤ s) (hd : max u.1.natDegree u.2.natDegree ≤ N)
    (hc : ∀ k, |u.1.coeff k| ≤ B ∧ |u.2.coeff k| ≤ B)
    (hw : ∀ i, ∀ z ∈ E, ‖W i z‖ ≤ M)
    (hm : ∀ i, ∀ z ∈ E, 4 * M * (N+1 : ℝ) < s * ‖product (W i z) (values u z)‖)
    (hb : s*B + 4 ≤ (2:ℝ)^b) :
    ∃ v : PairZ, Works e W (toRealPair v) ∧ SizeAtMost v (max N b : ℕ) := by
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  obtain ⟨Y,hY,hYe,hYc⟩ := exists_grid hd₁ e s
  obtain ⟨X,hX,_,hXc⟩ := exists_grid hd₂ e s
  refine ⟨(Y,X),⟨hYe,fun i z hz => ?_⟩,?_,fun k => ?_⟩
  · have hz' := mem_closedBall_zero_iff.mpr hz
    exact round_product (b := values u z) (ε := 2 * (N+1 : ℝ)) hs (hw i z hz') (grid_disk_error hd₁ hY hYc hz)
      (grid_disk_error hd₂ hX hXc hz) (by linarith only [hm i z hz'])
  · exact_mod_cast (max_le hY hX).trans (le_max_left N b)
  · have h₁ := (coeff_bits hs (hc k).1 (hYc k) hb).trans (le_max_right N b)
    have h₂ := (coeff_bits hs (hc k).2 (hXc k) hb).trans (le_max_right N b)
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem SizeAtMost.mono {u : PairZ} {A B : ℝ} (h : SizeAtMost u A) (hle : A ≤ B) :
    SizeAtMost u B :=
  ⟨h.1.trans hle,fun k => ⟨(h.2 k).1.trans hle,(h.2 k).2.trans hle⟩⟩

/-- Degree ≤ k and upper and inverse bounds ≤ 2^k give bit length
and degree ≤ 4k+4, with 8·2^(3k) as the common multiplier. -/
theorem integer_dyadic (e : ℝ) (k : ℕ) (hd : max u.1.natDegree u.2.natDegree ≤ k)
    (hc : ∀ j, |u.1.coeff j| ≤ (2:ℝ)^k ∧ |u.2.coeff j| ≤ (2:ℝ)^k)
    (hw : ∀ i, ∀ z ∈ E, ‖W i z‖ ≤ (2:ℝ)^k)
    (hm : ∀ i, ∀ z ∈ E, 1 ≤ (2:ℝ)^k * ‖product (W i z) (values u z)‖) :
    ∃ v : PairZ, Works e W (toRealPair v) ∧ SizeAtMost v (4 * (k:ℝ) + 4) := by
  let T := (2:ℝ)^k
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht' : 0 < T := by positivity
  have hn : (k:ℝ)+1 ≤ T := by unfold T; exact_mod_cast (show k + 1 ≤ 2^k from Nat.lt_two_pow_self)
  have hb : 8*T^3 * T + 4 ≤ (2:ℝ)^(4*k+4) := by
    rw [pow_add,mul_comm 4 k,pow_mul]
    change 8*T^3 * T + 4 ≤ T^4 * 2^4
    linarith [one_le_pow₀ ht (n := 4)]
  have hl (i) (z) (hz : z ∈ E) :
      4 * T * (k+1 : ℝ) < 8*T^3 * ‖product (W i z) (values u z)‖ := by
    calc
      _ ≤ 4*T*T := mul_le_mul_of_nonneg_left hn (by positivity)
      _ < 8*T^2 * 1 := by linarith [sq_pos_of_pos ht']
      _ ≤ 8*T^2 * (T * ‖product (W i z) (values u z)‖) :=
        mul_le_mul_of_nonneg_left (hm i z hz) (by positivity)
      _ = _ := by ring
  obtain ⟨v,hv,hs⟩ := integer_at_scale e (by positivity) hd hc hw hl hb
  exact ⟨v,hv,hs.mono (by exact_mod_cast (show max k (4*k+4) ≤ 4*k+4 by omega))⟩

end Boundary12
