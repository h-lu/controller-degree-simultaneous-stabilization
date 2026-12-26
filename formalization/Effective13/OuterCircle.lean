module

public import Effective13.AlgebraicChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The radius of comparison can avoid all auxiliary determinant roots.
This choice is made separately at each depth, including in a disk with
collisions arbitrarily close to its circumference. -/

@[expose] public section
noncomputable section
open Metric Set DiskBounds

namespace Effective13

variable {n : ℕ} {s t R : ℝ} {b : AR} {P : PA}

theorem outer_grid (l : List ℝ) (h : l.length ≤ n) (hs : s < 1) :
    ∃ t, s ≤ t ∧ t ≤ (1+s)/2 ∧ ∀ r ∈ l, (1-s)/(8*(n+1)) ≤ |t-r| := by
  let d := (1-s)/(8*((n:ℝ)+1))
  have hd : 0 < d := div_pos (sub_pos.mpr hs) (by positivity)
  let x := fun i : Fin (n+1) => s + 3*d*(i.val:ℝ)
  have hi (i) : s ≤ x i ∧ x i ≤ (1+s)/2 := by
    have hh : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have he : d*(n+1) = (1-s)/8 := by unfold d; field_simp
    exact ⟨le_add_of_nonneg_right (by positivity),by unfold x; nlinarith⟩
  have hg (i j) (hij : (i : Fin (n+1)) < j) : x i + 3*d ≤ x j := by
    have hm : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    unfold x
    nlinarith
  by_contra! he
  have ht (i) : ∃ j : Fin l.length, |x i - l.get j| < d := by
    obtain ⟨r,hr,hr'⟩ := he (x i) (hi i).1 (hi i).2
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨j,hr'⟩
  choose j hj using ht
  have hne {i k} (he : j i = j k) (hlt : i < k) : False := by
    have hi' := hj i
    rw [he] at hi'
    linarith [(abs_lt.mp hi').1,(abs_lt.mp (hj k)).2,hg i k hlt]
  have hinj : Function.Injective j := fun i k he =>
    le_antisymm (le_of_not_gt (hne he.symm)) (le_of_not_gt (hne he))
  have hh := Fintype.card_le_of_injective j hinj
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  omega

def rootCost (n : ℕ) := 8*n*(n+1)

def lossCost (n : ℕ) := n + n*(rootCost n + 1)

theorem rootCost_pos (hn : 2 ≤ n) : 1 ≤ (rootCost n:ℝ) := by
  have ht : 0 < n := by omega
  exact_mod_cast (show 0 < rootCost n by unfold rootCost; positivity)

theorem circle_root_gap (hn : 2 ≤ n) (hs' : s < 1)
    (hR : 0 < R) (hl : 1 ≤ n*R) (z r : ℂ)
    (h : (1-s)/(8*(n+1)) ≤ |‖z‖ - ‖r‖/R|) :
    ((rootCost n:ℝ)/(1-s))⁻¹ ≤ ‖(R:ℂ)*z - r‖ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd := sub_pos.mpr hs'
  have he : 0 < (1-s)/(8*(n+1:ℝ)) := by positivity
  have hm : (1-s)/(8*(n+1:ℝ))/n ≤ R*((1-s)/(8*(n+1:ℝ))) := by
    rw [div_le_iff₀ hn']
    convert le_mul_of_one_le_left he.le hl using 1
    ring
  apply le_trans _ (abs_norm_sub_norm_le _ _)
  rw [norm_scale hR.le,← show R*(‖z‖-‖r‖/R) = R*‖z‖ - ‖r‖ by field_simp,
    abs_mul,abs_of_pos hR]
  refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left h hR.le))
  unfold rootCost
  push_cast
  rw [inv_div]
  exact le_of_eq (by field_simp)

theorem root_log_bound (hn : 2 ≤ n) (hs : 1/2 ≤ s) (hs' : s < 1) {x : ℝ}
    (h : 1 ≤ n * ((rootCost n:ℝ)/(1-s))^n * x) :
    0 < x ∧ -Real.log x ≤ lossCost n * Real.log (2/(1-s)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := zero_lt_one.trans_le (rootCost_pos hn)
  have hd := sub_pos.mpr hs'
  have hx' := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  refine ⟨hx',?_⟩
  have hL := Boundary12.log_loss hd (by linarith)
  have h₁ := Real.log_le_log zero_lt_one h
  rw [Real.log_one,Real.log_mul (by positivity) hx'.ne',
    Real.log_mul hn'.ne' (by positivity),Real.log_pow,
    Real.log_div ha.ne' hd.ne'] at h₁
  have h₂ : Real.log (rootCost n) - Real.log (1-s) ≤
      ((rootCost n:ℝ)+1)*Real.log (2/(1-s)) := by
    have hl := mul_le_mul_of_nonneg_left hL ha.le
    rw [Real.log_div two_ne_zero hd.ne'] at hl ⊢
    linarith [Real.log_le_self ha.le,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hn'.le
  have h₄ := mul_le_mul_of_nonneg_left hL hn'.le
  unfold lossCost
  push_cast
  linarith [Real.log_le_self hn'.le]

theorem BPoly.outer (h : BPoly n b P) (hp : P ≠ 0) (hn : 2 ≤ n)
    (hs : 1/2 ≤ s) (hs' : s < 1) (hR : 0 < R) (hl : 1 ≤ n*R) :
    ∃ t, s ≤ t ∧ t ≤ (1+s)/2 ∧ ∀ z ∈ sphere (0:ℂ) t,
      atC (AR.realize P) (R*z) ≠ 0 ∧
      -Real.log ‖atC (AR.realize P) (R*z)‖ ≤ lossCost n * Real.log (2/(1-s)) := by
  let l := (AR.zeros P).map fun z : AC => ‖(z:ℂ)‖ / R
  obtain ⟨t,ht,ht',hr⟩ := outer_grid (n := n) l (by unfold l; rw [List.length_map,AR.zeros_length]; exact h.1) hs'
  refine ⟨t,ht,ht',fun z hz => ?_⟩
  have hd : 1 ≤ (rootCost n:ℝ)/(1-s) :=
    (le_div_iff₀ (sub_pos.mpr hs')).mpr (by linarith [rootCost_pos hn])
  have he := h.lower (z := (R:ℂ)*z) hp hd (fun r hm =>
    circle_root_gap hn hs' hR hl z r (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr _ (List.mem_map_of_mem hm)))
  obtain ⟨h₁,h₂⟩ := root_log_bound hn hs hs' he
  exact ⟨norm_pos_iff.mp h₁,h₂⟩

end Effective13
