module

public import DegreeTools.MotionBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Bi-Hölder chord estimates, uniform ball-inclusion, and normal-family
limit for holomorphic motions arising from finite-stage double covers. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds OAI.Brennan
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r K : ℝ} {t s : X}
    {F : X → ℂ → ℂ} {x y : ℂ}

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Uniform upper and lower chord estimates derived from `Bounded.chord`. -/
theorem Bounded.chord_bounds (h : Bounded r K F) (ht : t ∈ ball (0:X) r)
    (hx : x ∈ E) (hy : y ∈ E) :
    let α := 2 * ‖t‖ / (r - ‖t‖)
    ‖x - y‖ * (‖x - y‖ / K) ^ α ≤ ‖F t x - F t y‖ ∧
    ‖F t x - F t y‖ ≤ ‖x - y‖ * (K / ‖x - y‖) ^ α := by
  intro α
  by_cases hxy : x = y
  · subst hxy; simp
  have hden := sub_ne_zero.mpr hxy
  have hpos := norm_pos_iff.mpr hden
  have hK : 0 < K := by linarith [h.large]
  obtain ⟨L, _, _, hexp, hb⟩ := h.chord hx hy hxy
  have hre : |(L t).re| ≤ α * Real.log (K / ‖x - y‖) := by
    refine (Complex.abs_re_le_norm (L t)).trans ((hb t ht).trans_eq ?_)
    unfold α; ring
  have hne : ‖(F t x - F t y) / (x - y)‖ = Real.exp (L t).re := by
    rw [← hexp t ht, Complex.norm_exp]
  rw [norm_div] at hne
  have hlow : Real.exp (-(α * Real.log (K / ‖x - y‖))) ≤ ‖F t x - F t y‖ / ‖x - y‖ := by
    rw [hne]; exact Real.exp_le_exp.mpr (abs_le.mp hre).1
  have hup : ‖F t x - F t y‖ / ‖x - y‖ ≤ Real.exp (α * Real.log (K / ‖x - y‖)) := by
    rw [hne]; exact Real.exp_le_exp.mpr (abs_le.mp hre).2
  have hKpos : 0 < K / ‖x - y‖ := div_pos hK hpos
  have heq_up : Real.exp (α * Real.log (K / ‖x - y‖)) = (K / ‖x - y‖) ^ α := by
    rw [Real.rpow_def_of_pos hKpos, mul_comm]
  have heq_low : Real.exp (-(α * Real.log (K / ‖x - y‖))) = (‖x - y‖ / K) ^ α := by
    rw [Real.rpow_def_of_pos (div_pos hpos hK)]
    congr 1
    rw [Real.log_div hpos.ne' hK.ne', Real.log_div hK.ne' hpos.ne']
    ring
  rw [heq_low, le_div_iff₀ hpos] at hlow
  rw [heq_up, div_le_iff₀ hpos] at hup
  exact ⟨by rwa [mul_comm], by rwa [mul_comm]⟩

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Simplified uniform Hölder upper bound on `‖t‖ ≤ r / 4` (so `α ≤ 2/3`). -/
theorem Bounded.holder_upper (h : Bounded r K F) (ht : ‖t‖ ≤ r / 4)
    (hx : x ∈ E) (hy : y ∈ E) :
    ‖F t x - F t y‖ ≤ K * ‖x - y‖ ^ ((1 : ℝ) / 3) := by
  have ht' : t ∈ ball (0:X) r := mem_ball_zero_iff.mpr (by linarith [h.pos])
  have hK : 1 ≤ K := by linarith [h.large]
  by_cases hxy : x = y
  · subst hxy; simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle2 : ‖x - y‖ ≤ 2 := by
    linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
  have hα : 2 * ‖t‖ / (r - ‖t‖) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith [h.pos]) (by norm_num)]
    linarith
  have hratio : 1 ≤ K / ‖x - y‖ := (one_le_div hpos).mpr (by linarith [h.large])
  have hu := (h.chord_bounds ht' hx hy).2
  calc
    ‖F t x - F t y‖ ≤ ‖x - y‖ * (K / ‖x - y‖) ^ (2 * ‖t‖ / (r - ‖t‖)) := hu
    _ ≤ ‖x - y‖ * (K / ‖x - y‖) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio hα) hpos.le
    _ = K ^ ((2 : ℝ) / 3) * ‖x - y‖ ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow (by linarith) hpos.le, mul_div_left_comm]
      have hsub := Real.rpow_sub hpos (1 : ℝ) (2 / 3 : ℝ)
      simp only [Real.rpow_one, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hsub
      rw [← hsub]
    _ ≤ K * ‖x - y‖ ^ ((1 : ℝ) / 3) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
      calc K ^ ((2 : ℝ) / 3) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
        _ = K := Real.rpow_one K

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Simplified uniform lower bound on `‖t‖ ≤ r / 4` (so `α ≤ 2/3`). -/
theorem Bounded.holder_lower (h : Bounded r K F) (ht : ‖t‖ ≤ r / 4)
    (hx : x ∈ E) (hy : y ∈ E) :
    ‖x - y‖ ^ ((5 : ℝ) / 3) / K ≤ ‖F t x - F t y‖ := by
  have ht' : t ∈ ball (0:X) r := mem_ball_zero_iff.mpr (by linarith [h.pos])
  have hK : 1 ≤ K := by linarith [h.large]
  by_cases hxy : x = y
  · subst hxy; simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle2 : ‖x - y‖ ≤ 2 := by
    linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
  have hα : 2 * ‖t‖ / (r - ‖t‖) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith [h.pos]) (by norm_num)]
    linarith
  have hratio : ‖x - y‖ / K ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [h.large])
  have hl := (h.chord_bounds ht' hx hy).1
  calc
    ‖x - y‖ ^ ((5 : ℝ) / 3) / K
      ≤ ‖x - y‖ ^ ((5 : ℝ) / 3) / K ^ ((2 : ℝ) / 3) := by
        apply div_le_div_of_nonneg_left (Real.rpow_nonneg hpos.le _)
          (Real.rpow_pos_of_pos (by linarith) _)
        calc K ^ ((2 : ℝ) / 3) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
          _ = K := Real.rpow_one K
    _ = ‖x - y‖ * (‖x - y‖ / K) ^ ((2 : ℝ) / 3) := by
        rw [Real.div_rpow hpos.le (by linarith), mul_div_assoc',
          show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    _ ≤ ‖x - y‖ * (‖x - y‖ / K) ^ (2 * ‖t‖ / (r - ‖t‖)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (div_pos hpos (by linarith)) hratio hα) hpos.le
    _ ≤ ‖F t x - F t y‖ := hl

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Joint continuity of `(t, x) ↦ F t x` on `closedBall 0 (r/4) × E`. -/
theorem Bounded.continuousOn_joint (h : Bounded r K F) :
    ContinuousOn (fun u : X × ℂ => F u.1 u.2) (closedBall (0:X) (r/4) ×ˢ E) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩ ε hε
  have hK : 0 < K := by linarith [h.large]
  have hL : 0 < K / (r / 2) := div_pos hK (half_pos h.pos)
  set δ₁ := min (r / 4) ((ε / 2) / (K / (r / 2)))
  set δ₂ := (ε / (2 * K)) ^ (3 : ℕ)
  have hr4 : 0 < r / 4 := by linarith [h.pos]
  refine ⟨min δ₁ δ₂, by positivity, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hd₁ : dist t t₀ < δ₁ := hd.1.trans_le (min_le_left _ _)
  have hd₂ : dist x x₀ < δ₂ := hd.2.trans_le (min_le_right _ _)
  have ht_half : t ∈ ball (0:X) (r/2) :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt (by linarith [h.pos]))
  have ht₀_half : t₀ ∈ ball (0:X) (r/2) :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht₀).trans_lt (by linarith [h.pos]))
  have h1 : dist (F t x) (F t₀ x) < ε / 2 := by
    have := h.lipschitz hx ht₀_half ht_half
      (hd₁.trans_le ((min_le_left _ _).trans (by linarith [h.pos])))
    have hmul : K / (r / 2) * dist t t₀ < ε / 2 := by
      rw [← lt_div_iff₀' hL]
      exact hd₁.trans_le (min_le_right _ _)
    exact this.trans_lt hmul
  have h2 : dist (F t₀ x) (F t₀ x₀) < ε / 2 := by
    rw [dist_eq_norm] at hd₂ ⊢
    calc ‖F t₀ x - F t₀ x₀‖
        ≤ K * ‖x - x₀‖ ^ ((1 : ℝ) / 3) := h.holder_upper (mem_closedBall_zero_iff.mp ht₀) hx hx₀
      _ < K * δ₂ ^ ((1 : ℝ) / 3) := by
          apply mul_lt_mul_of_pos_left _ hK
          exact Real.rpow_lt_rpow (norm_nonneg _) hd₂ (by norm_num)
      _ = ε / 2 := by
          unfold δ₂
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          field_simp
  exact (dist_triangle _ (F t₀ x) _).trans_lt (by linarith)

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Winding-number proof of ball inclusion: for `‖t‖ ≤ r/4` and `closedBall x₀ ρ ⊆ E`,
every point at distance `< ρ^(5/3) / K` from `F t x₀` lies in `F t '' ball x₀ ρ`. -/
theorem Bounded.ball_subset_image (h : Bounded r K F) (ht : ‖t‖ ≤ r / 4)
    {x₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hsub : closedBall x₀ ρ ⊆ E) :
    ball (F t x₀) (ρ ^ ((5 : ℝ) / 3) / K) ⊆ F t '' ball x₀ ρ := by
  intro w hw
  set ε := ρ ^ ((5 : ℝ) / 3) / K
  have hx₀ : x₀ ∈ E := hsub (mem_closedBall_self hρ.le)
  have hK : 0 < K := by linarith [h.large]
  have hε : 0 < ε := by positivity
  by_contra hnot
  have hmap : ∀ u ∈ E, x₀ + (ρ : ℂ) * u ∈ closedBall x₀ ρ := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp hu)
  have hne_E : ∀ u ∈ E, F t (x₀ + (ρ : ℂ) * u) - w ≠ 0 := by
    intro u hu heq
    have hval := sub_eq_zero.mp heq
    by_cases hlt : ‖u‖ < 1
    · apply hnot
      refine ⟨x₀ + (ρ : ℂ) * u, ?_, hval⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hlt
    · have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hlt)
      have hlow := h.holder_lower ht (hsub (hmap u hu)) hx₀
      have hdiff : ‖x₀ + (ρ : ℂ) * u - x₀‖ = ρ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hu1, mul_one]
      rw [hdiff, hval] at hlow
      have hw' : ‖w - F t x₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hw
      linarith
  have hcont_t : ContinuousOn (fun u : ℂ => F t (x₀ + (ρ : ℂ) * u) - w) E := by
    have h1 : ContinuousOn (fun u : ℂ => (t, x₀ + (ρ : ℂ) * u)) E :=
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    have h2 : MapsTo (fun u : ℂ => (t, x₀ + (ρ : ℂ) * u)) E (closedBall (0:X) (r/4) ×ˢ E) :=
      fun u hu => ⟨mem_closedBall_zero_iff.mpr ht, hsub (hmap u hu)⟩
    exact (h.continuousOn_joint.comp h1 h2).sub continuousOn_const
  have hinc0 : Inc (fun u => F t (x₀ + (ρ : ℂ) * u) - w) 0 := inc_zero_of_disk hcont_t hne_E
  have hsmul_mem : ∀ s : unitInterval, ((s : ℝ) : ℂ) • t ∈ closedBall (0:X) (r/4) := by
    intro s
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans ht
  let Hfun : unitInterval × unitInterval → ℂ := fun p =>
    F ((p.1.1 : ℂ) • t) (x₀ + (ρ : ℂ) * circleLoop p.2) -
      (F ((p.1.1 : ℂ) • t) x₀ + (p.1.1 : ℂ) * (w - F t x₀))
  have hHcont : Continuous Hfun := by
    have hc1 : Continuous (fun p : unitInterval × unitInterval =>
        ((p.1.1 : ℂ) • t, x₀ + (ρ : ℂ) * circleLoop p.2)) :=
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).prodMk
        (continuous_const.add (continuous_const.mul (circleLoop.continuous.comp continuous_snd)))
    have hc2 : Continuous (fun p : unitInterval × unitInterval =>
        ((p.1.1 : ℂ) • t, x₀)) :=
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).prodMk continuous_const
    have hcomp1 : Continuous (fun p : unitInterval × unitInterval =>
        F ((p.1.1 : ℂ) • t) (x₀ + (ρ : ℂ) * circleLoop p.2)) :=
      h.continuousOn_joint.comp_continuous hc1 fun p =>
        ⟨hsmul_mem p.1, hsub (hmap _ (sphere_subset_closedBall (onT p.2)))⟩
    have hcomp2 : Continuous (fun p : unitInterval × unitInterval =>
        F ((p.1.1 : ℂ) • t) x₀) :=
      h.continuousOn_joint.comp_continuous hc2 fun p => ⟨hsmul_mem p.1, hx₀⟩
    exact hcomp1.sub (hcomp2.add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const))
  let H : C(unitInterval × unitInterval, ℂ) := ⟨Hfun, hHcont⟩
  have hHne : ∀ p, H p ≠ 0 := by
    rintro ⟨s, u⟩ heq
    have hval := sub_eq_zero.mp heq
    have hu_sph : circleLoop u ∈ T := onT u
    have hnorm_s : ‖(s.1 : ℂ) • t‖ ≤ r / 4 := mem_closedBall_zero_iff.mp (hsmul_mem s)
    have hlow := h.holder_lower hnorm_s (hsub (hmap _ (sphere_subset_closedBall hu_sph))) hx₀
    have hdiff : ‖x₀ + (ρ : ℂ) * circleLoop u - x₀‖ = ρ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        mem_sphere_zero_iff_norm.mp hu_sph, mul_one]
    rw [hdiff, hval] at hlow
    have hw' : ‖w - F t x₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hw
    have hup : ‖F ((s.1 : ℂ) • t) x₀ + (s.1 : ℂ) * (w - F t x₀) - F ((s.1 : ℂ) • t) x₀‖ < ε := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt hw'
    linarith
  have hHloop : ∀ s, H (s, 1) = H (s, 0) := by
    intro s
    simp [H, Hfun, circleLoop_one, circleLoop_zero]
  have hstart : HasLogIncrement ⟨fun u => H (0, u), by fun_prop⟩ (2 * Real.pi * Complex.I) := by
    have hc := circleLoop_logIncrement (ρ : ℂ) (Complex.ofReal_ne_zero.mpr hρ.ne')
    have heq : (⟨fun u => H (0, u), by fun_prop⟩ : C(unitInterval, ℂ)) =
        ⟨fun u => (ρ : ℂ) • circleLoop u, by fun_prop⟩ := by
      ext u
      simp [H, Hfun, smul_eq_mul,
        h.base _ (hsub (hmap _ (sphere_subset_closedBall (onT u)))), h.base _ hx₀]
    rwa [heq]
  have hend : HasLogIncrement ⟨fun u => H (1, u), by fun_prop⟩ (2 * Real.pi * Complex.I) :=
    hstart.homotopy hHne hHloop
  have hend' : HasLogIncrement ⟨fun u => H (1, u), by fun_prop⟩ 0 := by
    obtain ⟨A, hA, hAq⟩ := hinc0
    refine ⟨A, fun u => (hA u).trans ?_, hAq⟩
    simp [H, Hfun]
  exact OAI.Brennan.period_ne_zero (hend.unique hend')

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- For `‖t‖ ≤ r/4`, `F t '' U` is open in `ℂ`. -/
theorem Bounded.isOpen_image_U (h : Bounded r K F) (ht : ‖t‖ ≤ r / 4) :
    IsOpen (F t '' U) := by
  rw [Metric.isOpen_iff]
  rintro w ⟨x₀, hx₀, rfl⟩
  have hx' : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
  let ρ := (1 - ‖x₀‖) / 2
  have hρ : 0 < ρ := by show 0 < (1 - ‖x₀‖) / 2; linarith
  have hsub : closedBall x₀ ρ ⊆ E := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    have := mem_closedBall.mp hy
    rw [dist_eq_norm] at this
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by ring_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ρ + ‖x₀‖ := add_le_add_left this _
      _ ≤ 1 := by show (1 - ‖x₀‖) / 2 + ‖x₀‖ ≤ 1; linarith
  have hball : ball x₀ ρ ⊆ U := by
    intro y hy
    rw [mem_ball_zero_iff]
    have := mem_ball.mp hy
    rw [dist_eq_norm] at this
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by ring_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < ρ + ‖x₀‖ := add_lt_add_left this _
      _ < 1 := by show (1 - ‖x₀‖) / 2 + ‖x₀‖ < 1; linarith
  refine ⟨ρ ^ ((5 : ℝ) / 3) / K, by have := h.large; positivity, ?_⟩
  exact (h.ball_subset_image ht hρ hsub).trans (image_mono hball)

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- On the fixed slice `t = star t`, `Motion.pair` forces `‖F t x‖ = 1 ↔ ‖x‖ = 1`. -/
theorem Motion.norm_eq_one_iff_of_star (h : Motion r F) (ht : t ∈ ball (0:X) r)
    (hs : star t = t) (hx : x ∈ E) :
    ‖F t x‖ = 1 ↔ ‖x‖ = 1 := by
  have hp := h.pair t ht x hx x hx
  rw [hs] at hp
  have h1 : ∀ z : ℂ, z * conj z = 1 ↔ ‖z‖ = 1 := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    constructor
    · intro he
      have : ‖z‖ ^ 2 = 1 := by exact_mod_cast he
      nlinarith [norm_nonneg z]
    · intro he
      rw [he]; norm_num
  rw [← h1 (F t x), ← h1 x]
  exact hp

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- On the fixed slice `t = star t`, `F t '' U = U`. -/
theorem Bounded.image_U_eq_of_star (h : Bounded r K F) (ht : ‖t‖ ≤ r / 4) (hs : star t = t) :
    F t '' U = U := by
  have ht' : t ∈ ball (0:X) r := mem_ball_zero_iff.mpr (by linarith [h.pos])
  have hne_T : ∀ x ∈ U, ‖F t x‖ ≠ 1 := by
    intro x hx he
    have := (h.toMotion.norm_eq_one_iff_of_star ht' hs (ball_subset_closedBall hx)).mp he
    exact (mem_ball_zero_iff.mp hx).ne this
  have hsub_U : F t '' U ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff]
    by_contra! hge
    have hc : IsPreconnected U := (convex_ball (0:ℂ) 1).isPreconnected
    have hcont : ContinuousOn (fun z => ‖F t z‖) U :=
      continuous_norm.comp_continuousOn
        ((h.continuousOn_joint.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun z hz => ⟨mem_closedBall_zero_iff.mpr ht, ball_subset_closedBall hz⟩)))
    have h0 : ‖F t 0‖ = 0 := by simp [h.zero t ht']
    have hmem : (1 : ℝ) ∈ (fun z => ‖F t z‖) '' U :=
      hc.intermediate_value (mem_ball_self one_pos) hx hcont ⟨by linarith, hge⟩
    obtain ⟨z, hz, hzv⟩ := hmem
    exact hne_T z hz hzv
  refine Subset.antisymm hsub_U ?_
  have hcl : IsClosed (F t '' E) :=
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn
      (h.continuousOn_joint.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨mem_closedBall_zero_iff.mpr ht, hz⟩))).isClosed
  have hinter : F t '' U = U ∩ F t '' E := by
    ext w
    constructor
    · intro hw; exact ⟨hsub_U hw, image_mono ball_subset_closedBall hw⟩
    · rintro ⟨hwU, x, hxE, rfl⟩
      refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
      by_contra! hge
      have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hxE) hge
      have hF1 := (h.toMotion.norm_eq_one_iff_of_star ht' hs hxE).mpr hx1
      exact (mem_ball_zero_iff.mp hwU).ne hF1
  have hopen : IsOpen (F t '' U) := h.isOpen_image_U ht
  have hrel_cl : IsClosed ((Subtype.val : U → ℂ) ⁻¹' (F t '' U)) := by
    have : (Subtype.val : U → ℂ) ⁻¹' (F t '' U) = (Subtype.val : U → ℂ) ⁻¹' (F t '' E) := by
      ext ⟨w, hw⟩; simp [hinter]
    rw [this]
    exact hcl.preimage continuous_subtype_val
  have hrel_op : IsOpen ((Subtype.val : U → ℂ) ⁻¹' (F t '' U)) :=
    hopen.preimage continuous_subtype_val
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball (0:ℂ) 1).isPreconnected⟩
  have hclopen : IsClopen ((Subtype.val : U → ℂ) ⁻¹' (F t '' U)) := ⟨hrel_cl, hrel_op⟩
  have hne : ((Subtype.val : U → ℂ) ⁻¹' (F t '' U)).Nonempty :=
    ⟨⟨0, mem_ball_self one_pos⟩, ⟨0, mem_ball_self one_pos, h.zero t ht'⟩⟩
  have huniv := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  intro w hw
  have : (⟨w, hw⟩ : U) ∈ (Subtype.val : U → ℂ) ⁻¹' (F t '' U) := by rw [huniv]; trivial
  exact this

/-- Uniform limit on `closedBall 0 (r/4) × E` yields a bounded holomorphic motion. -/
theorem limit_motion [ProperSpace X] (hr : 0 < r) {K : ℝ} (hK : 2 < K)
    (F : ℕ → X → ℂ → ℂ) (hF : ∀ n, Bounded r K (F n)) :
    ∃ G : X → ℂ → ℂ, Bounded (r / 4) K G ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ closedBall (0:X) (r/4), ∀ x ∈ E,
          ‖F (φ n) t x - G t x‖ < ε := by
  let D : Set (X × ℂ) := closedBall (0:X) (r/4) ×ˢ E
  have hDc : IsCompact D := (isCompact_closedBall (0:X) (r/4)).prod (isCompact_closedBall (0:ℂ) 1)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  let : TopologicalSpace.SeparableSpace D := by
    have : SecondCountableTopology D := inferInstance
    infer_instance
  let f : ℕ → D → ℂ := fun n u => F n u.1.1 u.1.2
  have hequi : ∀ u : D, ∀ ε > 0, ∃ W : Set D, W ∈ 𝓝 u ∧
      ∀ᶠ n in atTop, ∀ v ∈ W, dist (f n v) (f n u) < ε := by
    rintro ⟨⟨t₀, x₀⟩, hmem₀⟩ ε hε
    have ht₀ : t₀ ∈ closedBall (0:X) (r/4) := hmem₀.1
    have hx₀ : x₀ ∈ E := hmem₀.2
    have hKp : 0 < K := by linarith
    have hL : 0 < K / (r / 2) := div_pos hKp (half_pos hr)
    set δ₁ := min (r / 4) ((ε / 2) / (K / (r / 2)))
    set δ₂ := (ε / (2 * K)) ^ (3 : ℕ)
    have hr4 : 0 < r / 4 := by linarith
    refine ⟨Metric.ball ⟨(t₀, x₀), hmem₀⟩ (min δ₁ δ₂), ball_mem_nhds _ (by positivity), ?_⟩
    refine Eventually.of_forall fun n ⟨⟨t, x⟩, hmem⟩ hd => ?_
    have ht : t ∈ closedBall (0:X) (r/4) := hmem.1
    have hx : x ∈ E := hmem.2
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hd
    have hd₁ : dist t t₀ < δ₁ := hd.1.trans_le (min_le_left _ _)
    have hd₂ : dist x x₀ < δ₂ := hd.2.trans_le (min_le_right _ _)
    have ht_half : t ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt (by linarith))
    have ht₀_half : t₀ ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht₀).trans_lt (by linarith))
    have h1 : dist (F n t x) (F n t₀ x) < ε / 2 := by
      have := (hF n).lipschitz hx ht₀_half ht_half
        (hd₁.trans_le ((min_le_left _ _).trans (by linarith)))
      have hmul : K / (r / 2) * dist t t₀ < ε / 2 := by
        rw [← lt_div_iff₀' hL]; exact hd₁.trans_le (min_le_right _ _)
      exact this.trans_lt hmul
    have h2 : dist (F n t₀ x) (F n t₀ x₀) < ε / 2 := by
      rw [dist_eq_norm] at hd₂ ⊢
      calc ‖F n t₀ x - F n t₀ x₀‖
          ≤ K * ‖x - x₀‖ ^ ((1 : ℝ) / 3) :=
            (hF n).holder_upper (mem_closedBall_zero_iff.mp ht₀) hx hx₀
        _ < K * δ₂ ^ ((1 : ℝ) / 3) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd₂ (by norm_num)) hKp
        _ = ε / 2 := by
            unfold δ₂
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num; field_simp
    change dist (F n t x) (F n t₀ x₀) < ε
    exact (dist_triangle _ (F n t₀ x) _).trans_lt (by linarith)
  have hcomp : ∀ u : D, ∃ C : Set ℂ, IsCompact C ∧ ∀ n, f n u ∈ C := by
    rintro ⟨⟨t, x⟩, hmem⟩
    exact ⟨closedBall (0:ℂ) (K/2), isCompact_closedBall _ _, fun n =>
      mem_closedBall_zero_iff.mpr ((hF n).bound t
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hmem.1).trans_lt (by linarith)))
        x hmem.2)⟩
  obtain ⟨g, hg, φ, hφ, hl⟩ := OAI.Release061.locally_uniform_subsequence_of_eventual_equicontinuity
    f hequi hcomp
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : D, dist (f (φ n) u) (g u) < ε := by
    intro ε hε
    have := Metric.tendstoLocallyUniformly_iff.mp hl ε hε
    have hopen : ∀ u : D, ∃ W : Set D, IsOpen W ∧ u ∈ W ∧
        ∀ᶠ n in atTop, ∀ v ∈ W, dist (g v) (f (φ n) v) < ε := by
      intro u
      obtain ⟨V, hV, hVn⟩ := this u
      obtain ⟨W, hWV, hWo, huW⟩ := _root_.mem_nhds_iff.mp hV
      exact ⟨W, hWo, huW, hVn.mono fun n hn v hv => hn v (hWV hv)⟩
    choose W hWo huW hWn using hopen
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
      (fun u _ => mem_iUnion.mpr ⟨u, huW u⟩)
    have hall : ∀ᶠ n in atTop, ∀ u ∈ s, ∀ v ∈ W u, dist (g v) (f (φ n) v) < ε :=
      s.eventually_all.mpr fun u _ => hWn u
    filter_upwards [hall] with n hn v
    have hv := hs (mem_univ v)
    simp only [mem_iUnion, exists_prop] at hv
    obtain ⟨u, hu, hvu⟩ := hv
    rw [dist_comm]
    exact hn u hu v hvu
  classical
  let G : X → ℂ → ℂ := fun t x => if h : (t, x) ∈ D then g ⟨(t, x), h⟩ else 0
  have hG_eq : ∀ {t x} (ht : t ∈ closedBall (0:X) (r/4)) (hx : x ∈ E),
      G t x = g ⟨(t, x), ⟨ht, hx⟩⟩ := fun ht hx => dite_eq_left ⟨ht, hx⟩
  have hG_tend : ∀ {t x} (ht : t ∈ closedBall (0:X) (r/4)) (hx : x ∈ E),
      Tendsto (fun n => F (φ n) t x) atTop (𝓝 (G t x)) := by
    intro t x ht hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif ε hε] with n hn
    rw [hG_eq ht hx]
    exact hn ⟨(t, x), ⟨ht, hx⟩⟩
  have hreflect_cl : ∀ {t : X}, t ∈ closedBall (0:X) (r/4) → star t ∈ closedBall (0:X) (r/4) := by
    intro t ht
    rw [mem_closedBall_zero_iff, norm_star]
    exact mem_closedBall_zero_iff.mp ht
  have hdiff_of_unif : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [ProperSpace Y]
      (fn : ℕ → Y → ℂ) (fl : Y → ℂ) (U₀ : Set Y), IsOpen U₀ →
      (∀ n, DifferentiableOn ℂ (fn n) U₀) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ U₀, dist (fn n y) (fl y) < ε) →
      DifferentiableOn ℂ fl U₀ := by
    intro Y _ _ _ fn fl U₀ hUo hfd hfu
    have htu : TendstoLocallyUniformlyOn fn fl atTop U₀ := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε y hy
      refine ⟨U₀, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hy), ?_⟩
      filter_upwards [hfu ε hε] with n hn z hz
      rw [dist_comm]
      exact hn z hz
    exact OAI.Release061.differentiableOn_of_locally_uniform_limit hUo htu fun y hy =>
      ⟨U₀, hUo.mem_nhds hy, Eventually.of_forall hfd⟩
  have hG_bdd : Bounded (r / 4) K G := by
    refine ⟨⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩, hK, ?_⟩
    · -- diff in `t` on `ball 0 (r/4)`
      intro x hx
      refine hdiff_of_unif (fun n t => F (φ n) t x) (fun t => G t x) (ball (0:X) (r/4))
        isOpen_ball (fun n => ((hF (φ n)).diff x hx).mono (ball_subset_ball (by linarith))) ?_
      intro ε hε
      filter_upwards [hunif ε hε] with n hn s hs
      rw [hG_eq (ball_subset_closedBall hs) hx]
      exact hn ⟨(s, x), ⟨ball_subset_closedBall hs, hx⟩⟩
    · -- zero
      intro t ht
      refine tendsto_nhds_unique (hG_tend (ball_subset_closedBall ht) zero_E) ?_
      exact tendsto_const_nhds.congr fun n =>
        ((hF (φ n)).zero t (ball_subset_ball (by linarith) ht)).symm
    · -- base
      intro x hx
      refine tendsto_nhds_unique (hG_tend (mem_closedBall_self (by linarith)) hx) ?_
      exact tendsto_const_nhds.congr fun n => ((hF (φ n)).base x hx).symm
    · -- inj via uniform chord lower bound
      intro t ht x hx y hy heq
      have hnorm : ‖t‖ ≤ r / 4 := (mem_ball_zero_iff.mp ht).le
      have hlow : ‖x - y‖ ^ ((5 : ℝ) / 3) / K ≤ ‖G t x - G t y‖ :=
        ge_of_tendsto ((hG_tend (ball_subset_closedBall ht) hx).sub
          (hG_tend (ball_subset_closedBall ht) hy)).norm
          (Eventually.of_forall fun n => (hF (φ n)).holder_lower hnorm hx hy)
      rw [heq, sub_self, norm_zero] at hlow
      by_contra hxy
      have hpos : 0 < ‖x - y‖ ^ ((5 : ℝ) / 3) / K :=
        div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _) (by linarith)
      linarith
    · -- pair via 1D Hurwitz on `z ↦ F (z • u) x * conj (F (star (z • u)) y) - 1`
      intro t ht x hx y hy
      have hfw : x * conj y = 1 → G t x * conj (G (star t) y) = 1 := by
        intro hxy
        have ht_cl := ball_subset_closedBall ht
        have hst_cl := hreflect_cl ht_cl
        refine tendsto_nhds_unique ((hG_tend ht_cl hx).mul
          (Complex.continuous_conj.continuousAt.tendsto.comp (hG_tend hst_cl hy))) ?_
        refine tendsto_const_nhds.congr fun n => ?_
        have hn := (hF (φ n)).pair t (ball_subset_ball (by linarith) ht) x hx y hy
        exact (hn.mpr hxy).symm
      refine ⟨fun hxy => ?_, hfw⟩
      by_contra hne
      obtain ⟨u, hu, hu'⟩ := radial_line t
      let Φ : ℕ → ℂ → ℂ := fun n z =>
        F (φ n) (z • u) x * conj (F (φ n) (star (z • u)) y) - 1
      let Ψ : ℂ → ℂ := fun z => G (z • u) x * conj (G (star (z • u)) y) - 1
      have hmap : ∀ z ∈ ball (0:ℂ) (r/4), z • u ∈ ball (0:X) (r/4) := fun _ hz => line_mem hu hz
      have hΦd : ∀ n, DifferentiableOn ℂ (Φ n) (ball (0:ℂ) (r/4)) := fun n => by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => F (φ n) (z • u) x) (ball (0:ℂ) (r/4)) :=
          ((hF (φ n)).diff x hx).comp (differentiableOn_id.smul (differentiableOn_const u))
            (fun z hz => ball_subset_ball (by linarith) (hmap z hz))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => conj (F (φ n) (star (z • u)) y))
            (ball (0:ℂ) (r/4)) :=
          (reflect_diff ((hF (φ n)).diff y hy)).comp
            (differentiableOn_id.smul (differentiableOn_const u))
            (fun z hz => ball_subset_ball (by linarith) (hmap z hz))
        exact (h1.mul h2).sub_const 1
      have hΨd : DifferentiableOn ℂ Ψ (ball (0:ℂ) (r/4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => G (z • u) x) (ball (0:ℂ) (r/4)) := by
          refine hdiff_of_unif (fun n z => F (φ n) (z • u) x) (fun z => G (z • u) x)
            (ball (0:ℂ) (r/4)) isOpen_ball
            (fun n => ((hF (φ n)).diff x hx).comp
              (differentiableOn_id.smul (differentiableOn_const u))
              (fun z hz => ball_subset_ball (by linarith) (hmap z hz))) ?_
          intro ε hε
          filter_upwards [hunif ε hε] with n hn w hw
          rw [hG_eq (ball_subset_closedBall (hmap w hw)) hx]
          exact hn ⟨(w • u, x), ⟨ball_subset_closedBall (hmap w hw), hx⟩⟩
        have h2 : DifferentiableOn ℂ (fun z : ℂ => conj (G (star (z • u)) y))
            (ball (0:ℂ) (r/4)) := by
          refine hdiff_of_unif (fun n z => conj (F (φ n) (star (z • u)) y))
            (fun z => conj (G (star (z • u)) y)) (ball (0:ℂ) (r/4)) isOpen_ball
            (fun n => (reflect_diff ((hF (φ n)).diff y hy)).comp
              (differentiableOn_id.smul (differentiableOn_const u))
              (fun z hz => ball_subset_ball (by linarith) (hmap z hz))) ?_
          intro ε hε
          filter_upwards [hunif ε hε] with n hn w hw
          have hsw := hreflect_cl (ball_subset_closedBall (hmap w hw))
          rw [hG_eq hsw hy, dist_eq_norm, ← map_sub, RCLike.norm_conj, ← dist_eq_norm]
          exact hn ⟨(star (w • u), y), ⟨hsw, hy⟩⟩
        exact (h1.mul h2).sub_const 1
      have hΦn : ∀ n z, z ∈ ball (0:ℂ) (r/4) → Φ n z ≠ 0 := by
        intro n z hz h0
        have hp := (hF (φ n)).pair (z • u) (ball_subset_ball (by linarith) (hmap z hz)) x hx y hy
        exact hne (hp.mp (sub_eq_zero.mp h0))
      have hjt : JointOn Φ Ψ (ball (0:ℂ) (r/4)) := by
        refine joint_limit isOpen_ball hΨd.continuousOn ?_
        rw [Metric.tendstoLocallyUniformlyOn_iff]
        intro ε hε z hz
        refine ⟨ball (0:ℂ) (r/4), mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), ?_⟩
        set δ := ε / (K + 1)
        filter_upwards [hunif δ (by positivity)] with n hn w hw
        have hw_cl := ball_subset_closedBall (hmap w hw)
        have hsw_cl := hreflect_cl hw_cl
        have h1 : ‖F (φ n) (w • u) x - G (w • u) x‖ < δ := by
          rw [hG_eq hw_cl hx]; simpa [dist_eq_norm] using hn ⟨(w • u, x), ⟨hw_cl, hx⟩⟩
        have h2 : ‖F (φ n) (star (w • u)) y - G (star (w • u)) y‖ < δ := by
          rw [hG_eq hsw_cl hy]; simpa [dist_eq_norm] using hn ⟨(star (w • u), y), ⟨hsw_cl, hy⟩⟩
        have hb1 : ‖F (φ n) (w • u) x‖ ≤ K / 2 :=
          (hF (φ n)).bound _ (ball_subset_ball (by linarith) (hmap w hw)) x hx
        have hb2 : ‖G (star (w • u)) y‖ ≤ K / 2 :=
          le_of_tendsto (hG_tend hsw_cl hy).norm
            (Eventually.of_forall fun m =>
              (hF (φ m)).bound _ (ball_subset_ball (by linarith) (reflect_mem (hmap w hw))) y hy)
        rw [dist_comm, dist_eq_norm]
        have hdiff : Φ n w - Ψ w =
            (F (φ n) (w • u) x - G (w • u) x) * conj (G (star (w • u)) y) +
              F (φ n) (w • u) x * conj (F (φ n) (star (w • u)) y - G (star (w • u)) y) := by
          unfold Φ Ψ; simp only [map_sub]; ring
        rw [hdiff]
        calc ‖(F (φ n) (w • u) x - G (w • u) x) * conj (G (star (w • u)) y) +
                F (φ n) (w • u) x * conj (F (φ n) (star (w • u)) y - G (star (w • u)) y)‖
            ≤ ‖F (φ n) (w • u) x - G (w • u) x‖ * ‖G (star (w • u)) y‖ +
              ‖F (φ n) (w • u) x‖ * ‖F (φ n) (star (w • u)) y - G (star (w • u)) y‖ := by
              refine (norm_add_le _ _).trans ?_
              simp only [norm_mul, RCLike.norm_conj]
              rfl
          _ ≤ δ * (K / 2) + (K / 2) * δ := by gcongr
          _ < ε := by
              unfold δ
              have hK1 : 0 < K + 1 := by linarith
              rw [show ε / (K + 1) * (K / 2) + K / 2 * (ε / (K + 1)) = ε * K / (K + 1) by ring]
              rw [div_lt_iff₀ hK1]; nlinarith
      have hz0 : (‖t‖ : ℂ) ∈ ball (0:ℂ) (r/4) := by simpa [mem_ball_zero_iff] using ht
      have hΨ0 : Ψ (‖t‖ : ℂ) = 0 := by
        change G ((‖t‖ : ℂ) • u) x * conj (G (star ((‖t‖ : ℂ) • u)) y) - 1 = 0
        rw [hu', hxy, sub_self]
      have hconst := hjt.hurwitz isOpen_ball (convex_ball (0:ℂ) (r/4)).isPreconnected
        hΨd hΦd hΦn hz0 hΨ0 (mem_ball_self (by linarith))
      have hzero_val : G 0 x * conj (G 0 y) = 1 := by
        simpa [Ψ, sub_eq_zero] using hconst
      have hG0 : ∀ z ∈ E, G 0 z = z := fun z hz =>
        tendsto_nhds_unique (hG_tend (mem_closedBall_self (by linarith)) hz)
          (tendsto_const_nhds.congr fun n => ((hF (φ n)).base z hz).symm)
      rw [hG0 x hx, hG0 y hy] at hzero_val
      exact hne hzero_val
    · -- bound
      intro t ht x hx
      refine le_of_tendsto (hG_tend (ball_subset_closedBall ht) hx).norm ?_
      exact Eventually.of_forall fun n =>
        (hF (φ n)).bound t (ball_subset_ball (by linarith) ht) x hx
  refine ⟨G, hG_bdd, φ, hφ, fun ε hε => ?_⟩
  filter_upwards [hunif ε hε] with n hn t ht x hx
  rw [hG_eq ht hx]
  simpa only [dist_eq_norm] using hn ⟨(t, x), ⟨ht, hx⟩⟩

end Fiber
