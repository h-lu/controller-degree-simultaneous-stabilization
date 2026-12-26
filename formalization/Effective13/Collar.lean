module

public import Effective13.OpenSolution
public import DegreeTools.CircleEstimate
public import DegreeTools.RootDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A collar lying strictly inside the trial disk and at a controlled
distance from the entire finite collision locus. -/

@[expose] public section
noncomputable section
open Polynomial Metric DiskBounds

namespace Effective13

variable {n : ℕ} {L : Family} {P : PA} {a b s : AR} {v w : PairA}
  {t R ρ : ℝ} {z : ℂ}

theorem BPoly.lower (h : BPoly n b P) (hp : P ≠ 0) (ht : 1 ≤ t)
    (hr : ∀ r ∈ AR.zeros P, t⁻¹ ≤ ‖z-(r:ℂ)‖) :
    1 ≤ n * t^n * ‖atC (AR.realize P) z‖ := by
  let Q := (AR.realize P).map (algebraMap ℝ ℂ)
  have ht' := zero_lt_one.trans_le ht
  have hq : Q ≠ 0 := Polynomial.map_ne_zero (mt (AR.realize_zero P).mp hp)
  have hd : Q.natDegree = P.natDegree := by
    unfold Q
    rw [natDegree_map,AR.realize_degree]
  have hc : Q.leadingCoeff = ((P.leadingCoeff:ℝ):ℂ) := by
    unfold Q
    rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,
      AR.realize,leadingCoeff_map_of_injective AR.val.injective]
    rfl
  have hc' : 1 ≤ n * ‖Q.leadingCoeff‖ := by
    rw [hc,Complex.norm_real,Real.norm_eq_abs]
    exact h.2.2.1.2 (fun he => leadingCoeff_ne_zero.mpr hp (Subtype.ext he))
  have he := eval_lower hq (inv_nonneg.mpr ht'.le) (z := z) (fun x hx => by
    unfold Q at hx
    rw [eval_map] at hx
    obtain ⟨r,hr',rfl⟩ := (AR.roots_iff hp x).mp hx
    exact hr _ hr')
  change 1 ≤ n * t^n * ‖Boundary12.atC (AR.realize P) z‖
  rw [Boundary12.atC_map]
  change 1 ≤ n * t^n * ‖Q.eval z‖
  rw [hd,inv_pow] at he
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ n*t^P.natDegree)
  calc
    1 ≤ n * ‖Q.leadingCoeff‖ := hc'
    _ = n * t^P.natDegree * (‖Q.leadingCoeff‖ * (t^P.natDegree)⁻¹) := by field_simp
    _ ≤ _ := hm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht h.1) (Nat.cast_nonneg _)) (norm_nonneg _)

def width (n : ℕ) : ℝ := (4*(n:ℝ))⁻¹

def detCost (n : ℕ) := n * (4*n)^n

theorem width_pos (hn : 2 ≤ n) : 0 < width n := by
  have hn' : 0 < n := by omega
  unfold width
  positivity

theorem Limited.gap (hn : 2 ≤ n) {q r : AR} (h : Limited n (q-r)) (hlt : r < q) :
    (r:ℝ) + 4*width n ≤ (q:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < (q:ℝ) - (r:ℝ) := sub_pos.mpr hlt
  have hh := h.2 hs.ne'
  change 1 ≤ n * |(q:ℝ)-(r:ℝ)| at hh
  rw [abs_of_pos hs] at hh
  have hi := (inv_le_iff_one_le_mul₀ hn').mpr (show 1 ≤ ((q:ℝ)-(r:ℝ))*n by rwa [mul_comm])
  rw [show 4*width n = (n:ℝ)⁻¹ by unfold width; field_simp]
  linarith

structure Collar (n : ℕ) (L : Family) (R ρ : ℝ) : Prop where
  pos : 0 ≤ ρ
  hi : ρ + width n < R
  away : ∀ r ∈ collisions L, 2*width n ≤ |ρ-(r:ℝ)|

theorem AnchorCase.collar (h : AnchorCase L a b R v) (hc : Caps n L a b)
    (hv : v ∈ L) :
    ∃ ρ, Collar n L R ρ ∧ ∃ w ∈ L, w ≠ v ∧ ∃ z ∈ closedBall (0:ℂ) ρ,
      Boundary12.det (values (AR.row w) z) (values (AR.row v) z) = 0 := by
  obtain ⟨s,hs,hle,q,hq,he⟩ := h
  have hg := (hc.2.2.2.1.1 s hs).2
  have ht := (hg q (hq.mem hv)).gap hc.1 he
  have hw := width_pos hc.1
  obtain ⟨w,hm,hne,z,hz,rfl⟩ := hq
  have hz' : 0 ≤ (AC.modulus z : ℝ) := norm_nonneg (z:ℂ)
  refine ⟨(s:ℝ)-2*width n,⟨by linarith,by linarith,?_⟩,w,hm,hne,z,?_,?_⟩
  · intro r hr
    rcases lt_or_ge r s with h|h
    · exact (show _ ≤ (s:ℝ)-2*width n - (r:ℝ) by linarith [(hg _ hr).gap hc.1 h]).trans
        (le_abs_self _)
    · have he : (s:ℝ) ≤ (r:ℝ) := h
      exact (show _ ≤ -((s:ℝ)-2*width n - (r:ℝ)) by linarith).trans (neg_le_abs _)
  · rw [mem_closedBall_zero_iff]
    change (AC.modulus z : ℝ) ≤ _
    linarith
  · rw [← cross_at]
    by_cases hp : cross w v = 0
    · simp [hp,AR.realize,atC]
    exact (AR.roots_iff hp _).mpr ⟨z,hz,rfl⟩

theorem Collar.subset (h : Collar n L R ρ) {x : ℂ}
    (hx : x ∈ sphere (0:ℂ) ρ) : ball x (width n) ⊆ ball (0:ℂ) R := by
  intro y hy
  exact (dist_triangle y x 0).trans_lt (by
    rw [mem_sphere.mp hx,add_comm]
    exact (add_lt_add_right (mem_ball.mp hy) ρ).trans h.hi)

theorem Collar.cross_bound (h : Collar n L R ρ) (hc : Caps n L a b) (hd : simple L)
    (hb : R ≤ (b:ℝ)) {x : ℂ} (hx : x ∈ sphere (0:ℂ) ρ) (hz : z ∈ ball x (width n))
    (hv : v ∈ L) (hw : w ∈ L) (he : v ≠ w) :
    Encloses (detCost n) ‖Boundary12.det (values (AR.row v) z) (values (AR.row w) z)‖ := by
  rw [← cross_at]
  have hp := ((hc.2.2.1 w hw).2.2 v hv).1
  have ht : 1 ≤ 4*(n:ℝ) := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hc.1]
  have hz' := mem_ball_zero_iff.mp (h.subset hx hz)
  have hdet : (detCost n:ℝ) = n * (4*(n:ℝ))^n := by unfold detCost; push_cast; rfl
  rw [hdet]
  refine Encloses.mk' (norm_nonneg _) ((hp.eval (hz'.le.trans hb)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ht))) ?_
  apply hp.lower (hd v hv w hw he) ht
  intro r hr
  have hm : AC.modulus r ∈ collisions L := List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr
    ⟨w,hw,List.mem_map_of_mem hr⟩⟩
  have hh := h.away _ hm
  rw [← mem_sphere_zero_iff_norm.mp hx] at hh
  have h₁ : |‖x‖ - ‖(r:ℂ)‖| ≤ ‖x - (r:ℂ)‖ := abs_norm_sub_norm_le _ _
  have h₂ := norm_sub_le_norm_sub_add_norm_sub x z (r:ℂ)
  have h₃ : ‖x-z‖ < width n := by rwa [← dist_eq_norm,dist_comm,← mem_ball]
  change width n ≤ _
  change 2*width n ≤ |‖x‖ - ‖(r:ℂ)‖| at hh
  linarith

end Effective13
