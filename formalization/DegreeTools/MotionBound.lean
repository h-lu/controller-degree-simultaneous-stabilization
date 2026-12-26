module

public import DegreeTools.MotionBase
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith

/-! Uniform bounds on pinned motions by Schottky, and chord logarithms
on complex lines by the Borel–Carathéodory estimate. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r : ℝ} {t : X}

variable {F : X → ℂ → ℂ} {K : ℝ} {x y : ℂ}

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem radial_line (v : X) :
    ∃ u : X, ‖u‖ ≤ 1 ∧ (‖v‖:ℂ) • u = v := by
  by_cases hv : v = 0
  · exact ⟨0,by simp,by simp [hv]⟩
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨(‖v‖:ℂ)⁻¹ • v,?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn) v⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem line_mem {u : X} (hu : ‖u‖ ≤ 1) {z : ℂ} (hz : z ∈ ball 0 r) :
    z • u ∈ ball (0:X) r := by
  rw [mem_ball_zero_iff,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt (mem_ball_zero_iff.mp hz)

structure Bounded (r K : ℝ) (F : X → ℂ → ℂ) : Prop extends Motion r F where
  large : 2 < K
  bound : ∀ t ∈ ball 0 r, ∀ x ∈ E, ‖F t x‖ ≤ K/2

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Motion.shrink (h : Motion r F) {s : ℝ} (hs : 0 < s) (hs' : s ≤ r) :
    Motion s F := by
  have hi := ball_subset_ball (x := (0:X)) hs'
  exact ⟨hs,fun x hx => (h.diff x hx).mono hi,fun _ ht => h.zero _ (hi ht),h.base,
    fun _ ht => h.inj _ (hi ht),fun _ ht => h.pair _ (hi ht)⟩

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem uniform_bound (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] (hr : 0 < r) :
    ∃ K, ∀ F : X → ℂ → ℂ, Motion r F → (∀ t ∈ ball 0 r, F t 1 = 1) → Bounded (r/2) K F := by
  obtain ⟨B,hB,he⟩ := two_points (half_pos hr).le (half_lt_self hr) 1
  refine ⟨2*(B+1),fun F h hp => ⟨h.shrink (half_pos hr) (half_lt_self hr).le,by linarith,?_⟩⟩
  intro t ht x hx
  have ht' := (ball_subset_ball (half_lt_self hr).le) ht
  by_cases hx₀ : x = 0
  · rw [hx₀,h.zero _ ht',norm_zero]; linarith
  by_cases hx₁ : x = 1
  · rw [hx₁,hp _ ht',norm_one]; linarith
  obtain ⟨u,hu,hu'⟩ := radial_line t
  let f := fun z : ℂ => F (z • u) x
  have hd : DifferentiableOn ℂ f (ball 0 r) := (h.diff x hx).comp
    (differentiableOn_id.smul (differentiableOn_const _)) (fun _ hz => line_mem hu hz)
  have hn (z) (hz : z ∈ ball (0:ℂ) r) : f z ≠ 0 ∧ f z ≠ 1 := by
    have hi := line_mem hu hz
    exact ⟨h.ne hi hx hx₀,fun hf => hx₁ (h.inj _ hi hx one_E (hf.trans (hp _ hi).symm))⟩
  have hl := he f hd hn (by simpa [f,h.base _ hx] using mem_closedBall_zero_iff.mp hx)
    (‖t‖:ℂ) (by simpa [mem_closedBall_zero_iff] using (mem_ball_zero_iff.mp ht).le)
  rw [show f (‖t‖:ℂ) = F t x by simp [f,hu']] at hl
  linarith

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Bounded.lipschitz (h : Bounded r K F) (hx : x ∈ E)
    {s : X} (hs : s ∈ ball (0:X) (r/2)) (_ht : t ∈ ball 0 (r/2)) (hd : dist t s < r/2) :
    dist (F t x) (F s x) ≤ K/(r/2) * dist t s := by
  have hi : ball s (r/2) ⊆ ball (0:X) r :=
    ball_subset_ball' (by linarith [mem_ball.mp hs])
  have hs' := hi (mem_ball_self (half_pos h.pos))
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((h.diff _ hx).mono hi) _ (mem_ball.mpr hd)
  intro v hv
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [h.bound _ (hi hv) x hx,h.bound _ hs' x hx])

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Bounded.chord (h : Bounded r K F) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) :
    ∃ L : X → ℂ, DifferentiableOn ℂ L (ball 0 r) ∧ L 0 = 0 ∧
      (∀ t ∈ ball 0 r, Complex.exp (L t) = (F t x-F t y)/(x-y)) ∧
      ∀ t ∈ ball 0 r, ‖L t‖ ≤ 2 * Real.log (K/‖x-y‖) * ‖t‖ / (r-‖t‖) := by
  have hden := sub_ne_zero.mpr hn
  have hpos := norm_pos_iff.mpr hden
  have hK : 0 < K := by linarith [h.large]
  have hM : 0 < Real.log (K/‖x-y‖) := by
    apply Real.log_pos
    rw [one_lt_div hpos]
    linarith [norm_sub_le x y,mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy,h.large]
  let f := fun s => (F s x-F s y)/(x-y)
  have hf : DifferentiableOn ℂ f (ball 0 r) :=
    ratio_diff ((h.diff _ hx).sub (h.diff _ hy)) (differentiableOn_const _) (fun _ _ => hden)
  obtain ⟨L,hL,he,hexp⟩ := log_lift h.pos hf (fun _ ht =>
    div_ne_zero (sub_ne_zero.mpr fun e => hn (h.inj _ ht hx hy e)) hden)
  have h₀ : L 0 = 0 := by simp [he,f,h.base _ hx,h.base _ hy,div_self hden]
  refine ⟨L,hL,h₀,hexp,fun t ht => ?_⟩
  have hb (s) (hs : s ∈ ball (0:X) r) : (L s).re ≤ Real.log (K/‖x-y‖) := by
    rw [← Real.exp_le_exp,Real.exp_log (div_pos hK hpos),← Complex.norm_exp,hexp _ hs]
    unfold f
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact (norm_sub_le _ _).trans (by linarith [h.bound _ hs x hx,h.bound _ hs y hy])
  obtain ⟨u,hu,hu'⟩ := radial_line t
  have hd : DifferentiableOn ℂ (fun z : ℂ => L (z • u)) (ball 0 r) :=
    hL.comp (differentiableOn_id.smul (differentiableOn_const _)) (fun _ hz => line_mem hu hz)
  have hi := Complex.borelCaratheodory_zero hM hd (fun _ hz => hb _ (line_mem hu hz)) h.pos
    (show (‖t‖:ℂ) ∈ ball 0 r by simpa [mem_ball_zero_iff] using ht) (by simp [h₀])
  simpa [hu'] using hi

end Fiber
