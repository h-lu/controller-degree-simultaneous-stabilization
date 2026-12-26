module

public import DegreeTools.MotionLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Limit of the moving projections `P_n(t, F_n t x) = H t (p_n x)` along a
convergent sequence of holomorphic motions, together with joint holomorphy,
nonvanishing fiber derivative, and fiber avoidance. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r R₀ K : ℝ}
    {S : Set ℂ} {H : X → ℂ → ℂ} {F : X → ℂ → ℂ}

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Uniform ball inclusion for a sequence converging uniformly to `G`. -/
theorem eventually_ball_subset_image {F : ℕ → X → ℂ → ℂ} {G : X → ℂ → ℂ}
    (hF : ∀ n, Bounded r K (F n)) (hG : Bounded (r / 4) K G)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ closedBall (0:X) (r/4), ∀ x ∈ E,
      ‖F n t x - G t x‖ < ε)
    {t₀ : X} (ht₀ : t₀ ∈ ball (0:X) (r/4)) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ 0 < η₂ ∧
      ball t₀ η₁ ⊆ ball (0:X) (r/4) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ closedBall x₀ ρ ⊆ U ∧
        ∀ᶠ n in atTop, ∀ t ∈ ball t₀ η₁, ∀ w ∈ ball (G t₀ x₀) η₂,
          ∃ x ∈ ball x₀ ρ, F n t x = w := by
  have hK : 0 < K := by linarith [hG.large]
  let ρ := (1 - ‖x₀‖) / 2
  have hρ : 0 < ρ := by show 0 < (1 - ‖x₀‖) / 2; linarith [mem_ball_zero_iff.mp hx₀]
  have hclU : closedBall x₀ ρ ⊆ U := by
    intro y hy
    rw [mem_ball_zero_iff]
    have hd : ‖y - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by ring_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ρ + ‖x₀‖ := add_le_add_left hd _
      _ < 1 := by show (1 - ‖x₀‖) / 2 + ‖x₀‖ < 1; linarith [mem_ball_zero_iff.mp hx₀]
  have hclE : closedBall x₀ ρ ⊆ E := hclU.trans ball_subset_closedBall
  let δ := ρ ^ ((5 : ℝ) / 3) / K
  have hδ : 0 < δ := by positivity
  have hL : 0 < K / (r / 2) := div_pos hK (by linarith [hG.pos])
  let η₁ := min (r / 4 - ‖t₀‖) ((δ / 3) / (K / (r / 2)))
  have hη₁ : 0 < η₁ := by
    have : 0 < r / 4 - ‖t₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp ht₀)
    exact lt_min this (by positivity)
  have hsub_t : ball t₀ η₁ ⊆ ball (0:X) (r/4) := by
    intro t ht
    rw [mem_ball_zero_iff]
    have hd : ‖t - t₀‖ < η₁ := by simpa [mem_ball, dist_eq_norm] using ht
    calc ‖t‖ = ‖(t - t₀) + t₀‖ := by abel_nf
      _ ≤ ‖t - t₀‖ + ‖t₀‖ := norm_add_le _ _
      _ < η₁ + ‖t₀‖ := add_lt_add_left hd _
      _ ≤ (r / 4 - ‖t₀‖) + ‖t₀‖ := add_le_add_left (min_le_left _ _) _
      _ = r / 4 := by ring
  refine ⟨η₁, δ / 3, hη₁, by positivity, hsub_t, ρ, hρ, hclU, ?_⟩
  filter_upwards [hunif (δ / 3) (by positivity)] with n hn t ht w hw
  have ht_b := hsub_t ht
  have ht₀_cl := ball_subset_closedBall ht₀
  have hclose_n : ‖F n t₀ x₀ - G t₀ x₀‖ < δ / 3 := hn t₀ ht₀_cl x₀ (ball_subset_closedBall hx₀)
  have hlip : ‖F n t x₀ - F n t₀ x₀‖ < δ / 3 := by
    have hd : dist t t₀ < η₁ := mem_ball.mp ht
    have ht_half : t ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht_b).trans (by linarith [hG.pos]))
    have ht₀_half : t₀ ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht₀).trans (by linarith [hG.pos]))
    have hd' : dist t t₀ < r / 2 :=
      hd.trans_le ((min_le_left _ _).trans (by linarith [norm_nonneg t₀, hG.pos]))
    have := (hF n).lipschitz (ball_subset_closedBall hx₀) ht₀_half ht_half hd'
    have hmul : K / (r / 2) * dist t t₀ < δ / 3 := by
      rw [← lt_div_iff₀' hL]; exact hd.trans_le (min_le_right _ _)
    rw [← dist_eq_norm]; exact this.trans_lt hmul
  have hdist : ‖w - F n t x₀‖ < δ := by
    have hw' : ‖w - G t₀ x₀‖ < δ / 3 := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w - F n t x₀‖
        = ‖(w - G t₀ x₀) - (F n t₀ x₀ - G t₀ x₀) - (F n t x₀ - F n t₀ x₀)‖ := by ring_nf
      _ ≤ ‖(w - G t₀ x₀) - (F n t₀ x₀ - G t₀ x₀)‖ + ‖F n t x₀ - F n t₀ x₀‖ := norm_sub_le _ _
      _ ≤ ‖w - G t₀ x₀‖ + ‖F n t₀ x₀ - G t₀ x₀‖ + ‖F n t x₀ - F n t₀ x₀‖ := by
          linarith [norm_sub_le (w - G t₀ x₀) (F n t₀ x₀ - G t₀ x₀)]
      _ < δ := by linarith
  exact (hF n).ball_subset_image (mem_ball_zero_iff.mp ht_b).le hρ hclE
    (mem_ball.mpr (by simpa [dist_eq_norm] using hdist))

/-- The open total domain `Ω = {(t, F t x) : t ∈ ball 0 s, x ∈ U}`. -/
def motionDomain (s : ℝ) (F : X → ℂ → ℂ) : Set (X × ℂ) :=
  {u | u.1 ∈ ball (0:X) s ∧ u.2 ∈ F u.1 '' U}

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Openness of `motionDomain` for a bounded motion. -/
theorem Bounded.isOpen_motionDomain (h : Bounded r K F) :
    IsOpen (motionDomain (r / 4) F) := by
  rw [Metric.isOpen_iff]
  rintro ⟨t₀, w₀⟩ ⟨ht₀, x₀, hx₀, hw₀⟩
  dsimp only at ht₀ hw₀
  subst w₀
  have hK : 0 < K := by linarith [h.large]
  let ρ := (1 - ‖x₀‖) / 2
  have hρ : 0 < ρ := by show 0 < (1 - ‖x₀‖) / 2; linarith [mem_ball_zero_iff.mp hx₀]
  have hclU : closedBall x₀ ρ ⊆ U := by
    intro y hy
    rw [mem_ball_zero_iff]
    have hd : ‖y - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by ring_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ρ + ‖x₀‖ := add_le_add_left hd _
      _ < 1 := by show (1 - ‖x₀‖) / 2 + ‖x₀‖ < 1; linarith [mem_ball_zero_iff.mp hx₀]
  let δ := ρ ^ ((5 : ℝ) / 3) / K
  have hδ : 0 < δ := by positivity
  have hL : 0 < K / (r / 2) := div_pos hK (half_pos h.pos)
  let η₁ := min (r / 4 - ‖t₀‖) ((δ / 2) / (K / (r / 2)))
  have hη₁ : 0 < η₁ := by
    have : 0 < r / 4 - ‖t₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp ht₀)
    exact lt_min this (by positivity)
  refine ⟨min η₁ (δ / 2), by positivity, ?_⟩
  rintro ⟨t, w⟩ hd
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hd
  have hd₁ : dist t t₀ < η₁ := hd.1.trans_le (min_le_left _ _)
  have hd₂ : dist w (F t₀ x₀) < δ / 2 := hd.2.trans_le (min_le_right _ _)
  have ht_b : t ∈ ball (0:X) (r/4) := by
    rw [mem_ball_zero_iff]
    have : ‖t - t₀‖ < η₁ := by simpa [dist_eq_norm] using hd₁
    calc ‖t‖ = ‖(t - t₀) + t₀‖ := by abel_nf
      _ ≤ ‖t - t₀‖ + ‖t₀‖ := norm_add_le _ _
      _ < η₁ + ‖t₀‖ := add_lt_add_left this _
      _ ≤ (r / 4 - ‖t₀‖) + ‖t₀‖ := add_le_add_left (min_le_left _ _) _
      _ = r / 4 := by ring
  refine ⟨ht_b, ?_⟩
  have hlip : ‖F t x₀ - F t₀ x₀‖ < δ / 2 := by
    have ht_half : t ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht_b).trans (by linarith [h.pos]))
    have ht₀_half : t₀ ∈ ball (0:X) (r/2) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht₀).trans (by linarith [h.pos]))
    have hd' : dist t t₀ < r / 2 :=
      hd₁.trans_le ((min_le_left _ _).trans (by linarith [norm_nonneg t₀, h.pos]))
    have := h.lipschitz (ball_subset_closedBall hx₀) ht₀_half ht_half hd'
    have hmul : K / (r / 2) * dist t t₀ < δ / 2 := by
      rw [← lt_div_iff₀' hL]; exact hd₁.trans_le (min_le_right _ _)
    rw [← dist_eq_norm]; exact this.trans_lt hmul
  have hw' : ‖w - F t x₀‖ < δ := by
    have h2 : ‖w - F t₀ x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hd₂
    calc ‖w - F t x₀‖ = ‖(w - F t₀ x₀) - (F t x₀ - F t₀ x₀)‖ := by ring_nf
      _ ≤ ‖w - F t₀ x₀‖ + ‖F t x₀ - F t₀ x₀‖ := norm_sub_le _ _
      _ < δ := by linarith
  exact image_mono (ball_subset_closedBall.trans hclU)
    (h.ball_subset_image (mem_ball_zero_iff.mp ht_b).le hρ (hclU.trans ball_subset_closedBall)
      (mem_ball.mpr (by simpa [dist_eq_norm] using hw')))

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Continuity of the fiber inverse `(t, w) ↦ F_t⁻¹(w)` on `motionDomain (r/4) F`. -/
theorem Bounded.continuousOn_inv (h : Bounded r K F) :
    ∀ {t₀ : X} {x₀ : ℂ}, t₀ ∈ ball (0:X) (r/4) → x₀ ∈ U →
      ∀ ε > 0, ∃ δ > 0, ∀ t ∈ ball (0:X) (r/4), ∀ x ∈ U,
        dist t t₀ < δ → dist (F t x) (F t₀ x₀) < δ → dist x x₀ < ε := by
  intro t₀ x₀ ht₀ hx₀ ε hε
  have hK : 0 < K := by linarith [h.large]
  have hL : 0 < K / (r / 2) := div_pos hK (half_pos h.pos)
  let η := ε ^ ((5 : ℝ) / 3) / K
  have hη : 0 < η := by positivity
  let δ := min (r / 4) (min (η / 2) ((η / 2) / (K / (r / 2))))
  have hδ_pos : 0 < δ := lt_min (by linarith [h.pos]) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun t ht x hx hdt hdw => ?_⟩
  have hdt' : dist t t₀ < r / 2 :=
    hdt.trans_le ((min_le_left _ _).trans (by linarith [h.pos]))
  have ht_half : t ∈ ball (0:X) (r/2) :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht).trans (by linarith [h.pos]))
  have ht₀_half : t₀ ∈ ball (0:X) (r/2) :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht₀).trans (by linarith [h.pos]))
  have hlip : dist (F t x₀) (F t₀ x₀) < η / 2 := by
    have := h.lipschitz (ball_subset_closedBall hx₀) ht₀_half ht_half hdt'
    have hmul : K / (r / 2) * dist t t₀ < η / 2 := by
      rw [← lt_div_iff₀' hL]
      exact hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact this.trans_lt hmul
  have hdiff : ‖F t x - F t x₀‖ < η := by
    have hd1 : dist (F t x) (F t₀ x₀) < η / 2 :=
      hdw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← dist_eq_norm]
    exact (dist_triangle _ (F t₀ x₀) _).trans_lt (by rw [dist_comm (F t₀ x₀)]; linarith)
  have hlow := h.holder_lower (mem_ball_zero_iff.mp ht).le
    (ball_subset_closedBall hx) (ball_subset_closedBall hx₀)
  have hlt : ‖x - x₀‖ ^ ((5 : ℝ) / 3) < ε ^ ((5 : ℝ) / 3) := by
    have : ‖x - x₀‖ ^ ((5 : ℝ) / 3) / K < ε ^ ((5 : ℝ) / 3) / K := hlow.trans_lt hdiff
    exact (div_lt_div_iff_of_pos_right hK).mp this
  rw [dist_eq_norm]
  by_contra! hge
  exact hlt.not_ge (Real.rpow_le_rpow hε.le hge (by norm_num))

omit [StarModule ℂ X] [NormedStarGroup X] in
/-- Rotate a bounded motion `F` by a unimodular constant `a`. -/
theorem Bounded.rotate_motion {F : X → ℂ → ℂ} (h : Bounded r K F) {a : ℂ} (ha : ‖a‖ = 1) :
    Bounded r K (fun t x => a⁻¹ * F t (a * x)) := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have ha_inv : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have hmul_E : ∀ {x : ℂ}, x ∈ E → a * x ∈ E := fun hx => by
    simpa [mem_closedBall_zero_iff, norm_mul, ha] using mem_closedBall_zero_iff.mp hx
  refine ⟨⟨h.pos, ?_, ?_, ?_, ?_, ?_⟩, h.large, ?_⟩
  · intro x hx
    exact (h.diff (a * x) (hmul_E hx)).const_mul a⁻¹
  · intro t ht
    simp [h.zero t ht]
  · intro x hx
    simp [h.base (a * x) (hmul_E hx), inv_mul_cancel_left₀ ha_ne]
  · intro t ht x hx y hy heq
    exact mul_left_cancel₀ ha_ne
      (h.inj t ht (hmul_E hx) (hmul_E hy) (mul_left_cancel₀ (inv_ne_zero ha_ne) heq))
  · intro t ht x hx y hy
    have hpair := h.pair t ht (a * x) (hmul_E hx) (a * y) (hmul_E hy)
    have hconj_a : a⁻¹ * conj a⁻¹ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_inv]; norm_num
    have haa : a * conj a = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
    have hl : a⁻¹ * F t (a * x) * conj (a⁻¹ * F (star t) (a * y)) =
        F t (a * x) * conj (F (star t) (a * y)) := by
      rw [map_mul]
      calc a⁻¹ * F t (a * x) * (conj a⁻¹ * conj (F (star t) (a * y)))
          = (a⁻¹ * conj a⁻¹) * (F t (a * x) * conj (F (star t) (a * y))) := by ring
        _ = F t (a * x) * conj (F (star t) (a * y)) := by rw [hconj_a, one_mul]
    have hr : (a * x) * conj (a * y) = x * conj y := by
      rw [map_mul]
      calc a * x * (conj a * conj y) = (a * conj a) * (x * conj y) := by ring
        _ = x * conj y := by rw [haa, one_mul]
    rw [hl, hpair, hr]
  · intro t ht x hx
    rw [norm_mul, ha_inv, one_mul]
    exact h.bound t ht (a * x) (hmul_E hx)

/-- Pointwise convergence + uniform bound on a ball implies holomorphic limit. -/
private theorem diff_of_bdd_pointwise {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [ProperSpace Y] {f : ℕ → Y → ℂ} {g : Y → ℂ} {c : Y} {R M : ℝ}
    (_hR : 0 < R) (hM : 0 < M)
    (he : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball c R) ∧ ∀ u ∈ ball c R, ‖f n u‖ ≤ M)
    (hp : ∀ u ∈ ball c R, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    DifferentiableOn ℂ g (ball c R) := by
  have hdiff_half : ∀ u ∈ ball c R, DifferentiableAt ℂ g u := by
    intro u₀ hu₀
    let ρ := R - dist u₀ c
    have hρ : 0 < ρ := sub_pos.mpr (mem_ball.mp hu₀)
    have hsub : ball u₀ ρ ⊆ ball c R := ball_subset_ball' (by linarith)
    have he' : ∀ᶠ n in atTop,
        DifferentiableOn ℂ (f n) (ball u₀ ρ) ∧ ∀ u ∈ ball u₀ ρ, ‖f n u‖ ≤ M :=
      he.mono fun n hn => ⟨hn.1.mono hsub, fun u hu => hn.2 u (hsub hu)⟩
    have hlu : TendstoLocallyUniformlyOn f g atTop (ball u₀ (ρ / 2)) := by
      have hlip' : ∀ᶠ n in atTop, ∀ u ∈ ball u₀ (ρ / 2), ∀ v ∈ ball u₀ (ρ / 2),
          dist v u < ρ / 2 → dist (f n v) (f n u) ≤ (2 * M / (ρ / 2)) * dist v u := by
        filter_upwards [he'] with n hn u hu v _ hvu
        have hsub' : ball u (ρ / 2) ⊆ ball u₀ ρ :=
          ball_subset_ball' (by linarith [mem_ball.mp hu])
        apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hn.1.mono hsub') _ (mem_ball.mpr hvu)
        intro w hw
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans
          (by linarith [hn.2 w (hsub' hw), hn.2 u (hsub' (mem_ball_self (half_pos hρ)))])
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε u hu
      have hL : 0 < 2 * M / (ρ / 2) := by positivity
      let δ := min (ρ / 2 - dist u u₀) ((ε / 3) / (2 * M / (ρ / 2)))
      have hδ : 0 < δ := lt_min (sub_pos.mpr (mem_ball.mp hu)) (by positivity)
      have hδ_le : δ ≤ ρ / 2 - dist u u₀ := min_le_left _ _
      have hball_sub : ball u (δ / 2) ⊆ ball u₀ (ρ / 2) := by
        intro v hv
        rw [mem_ball] at hv ⊢
        calc dist v u₀ ≤ dist v u + dist u u₀ := dist_triangle _ _ _
          _ < δ / 2 + dist u u₀ := add_lt_add_left hv _
          _ ≤ (ρ / 2 - dist u u₀) + dist u u₀ := by linarith
          _ = ρ / 2 := by ring
      refine ⟨ball u (δ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u (half_pos hδ)), ?_⟩
      have hpu : ∀ᶠ n in atTop, dist (g u) (f n u) < ε / 3 := by
        simpa only [dist_comm] using Metric.tendsto_nhds.mp
          (hp u (hsub (ball_subset_ball (half_lt_self hρ).le hu))) (ε / 3) (by positivity)
      filter_upwards [hlip', hpu] with n hn hnu v hv
      have hvu : dist v u < ρ / 2 := by
        have hv' : dist v u < δ / 2 := mem_ball.mp hv
        linarith [dist_nonneg (x := u) (y := u₀)]
      have hfv : dist (f n v) (f n u) < ε / 3 :=
        (hn u hu v (hball_sub hv) hvu).trans_lt (by
          rw [← lt_div_iff₀' hL]
          exact (mem_ball.mp hv).trans_le ((half_lt_self hδ).le.trans (min_le_right _ _)))
      have hgv : dist (g v) (g u) ≤ ε / 3 := by
        refine le_of_tendsto
          ((hp v (hsub (ball_subset_ball (half_lt_self hρ).le (hball_sub hv)))).dist
            (hp u (hsub (ball_subset_ball (half_lt_self hρ).le hu)))) ?_
        filter_upwards [hlip'] with m hm
        exact (hm u hu v (hball_sub hv) hvu).trans (by
          rw [← le_div_iff₀' hL]
          exact (mem_ball.mp hv).le.trans ((half_lt_self hδ).le.trans (min_le_right _ _)))
      calc dist (g v) (f n v)
          ≤ dist (g v) (g u) + dist (g u) (f n u) + dist (f n u) (f n v) := dist_triangle4 _ _ _ _
        _ < ε := by rw [dist_comm (f n u) (f n v)]; linarith
    exact (OAI.Release061.differentiableOn_of_locally_uniform_limit isOpen_ball hlu
      fun u hu => ⟨ball u₀ ρ, isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hρ).le hu),
        he'.mono fun n hn => hn.1⟩).differentiableAt (ball_mem_nhds u₀ (half_pos hρ))
  exact fun u hu => (hdiff_half u hu).differentiableWithinAt

/-- A locally injective holomorphic function on an open set has nonzero derivative,
proved via the local `n`-th root and inverse function theorem. -/
private theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {W : Set ℂ} {w₀ : ℂ}
    (hW : IsOpen W) (hw₀ : w₀ ∈ W) (hf : DifferentiableOn ℂ f W) (hinj : InjOn f W) :
    deriv f w₀ ≠ 0 := by
  intro hzero
  have han : AnalyticAt ℂ (fun z => f z - f w₀) w₀ :=
    ((hf.analyticOnNhd hW) w₀ hw₀).sub analyticAt_const
  have hnot_ev : ¬ (fun z => f z - f w₀) =ᶠ[𝓝 w₀] 0 := by
    intro hev
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp (hev.and (hW.mem_nhds hw₀))
    have h1 := hsub (show dist (w₀ + ((δ / 2 : ℝ) : ℂ)) w₀ < δ by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hδ)
    have h2 : f (w₀ + ((δ / 2 : ℝ) : ℂ)) = f w₀ := sub_eq_zero.mp h1.1
    have heq := hinj h1.2 hw₀ h2
    have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
    linarith [Complex.ofReal_eq_zero.mp this]
  obtain ⟨n, h, hh_an, hhnz, hfac⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev
  have hn2 : 2 ≤ n := by
    match n with
    | 0 =>
      have := hfac.self_of_nhds
      simp at this
      exact (hhnz this.symm).elim
    | 1 =>
      have hd : HasDerivAt (fun z => f z - f w₀) (h w₀) w₀ := by
        have h1 := ((hasDerivAt_id w₀).sub_const w₀).smul hh_an.differentiableAt.hasDerivAt
        have h1' : HasDerivAt ((fun x => id x - w₀) • h) (h w₀) w₀ := by
          simpa using h1
        exact h1'.congr_of_eventuallyEq (hfac.mono fun z hz => by simpa [smul_eq_mul] using hz)
      have hd' : HasDerivAt (fun z => f z - f w₀) 0 w₀ := by
        simpa [hzero] using (hf.differentiableAt (hW.mem_nhds hw₀)).hasDerivAt.sub_const (f w₀)
      exact (hhnz (hd.unique hd')).elim
    | m + 2 => omega
  have hhn : ∀ᶠ z in 𝓝 w₀, h z ≠ 0 := hh_an.continuousAt.eventually_ne hhnz
  have hh_diff : ∀ᶠ z in 𝓝 w₀, DifferentiableAt ℂ h z :=
    hh_an.eventually_analyticAt.mono fun _ ha => ha.differentiableAt
  obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff.mp
    (hfac.and (hhn.and (hh_diff.and (hW.mem_nhds hw₀))))
  have hball_W : ball w₀ ρ ⊆ W := fun z hz => (hsub (mem_ball.mp hz)).2.2.2
  have hball_h : DifferentiableOn ℂ h (ball w₀ ρ) := fun z hz =>
    (hsub (mem_ball.mp hz)).2.2.1.differentiableWithinAt
  have hball_hn : ∀ z ∈ ball w₀ ρ, h z ≠ 0 := fun z hz => (hsub (mem_ball.mp hz)).2.1
  obtain ⟨L, hL_diff, _, hL_exp⟩ := log_lift hρ hball_h hball_hn
  let g : ℂ → ℂ := fun z => (z - w₀) * Complex.exp (L z / (n : ℂ))
  have hgn_pow : ∀ z ∈ ball w₀ ρ, g z ^ n = f z - f w₀ := by
    intro z hz
    have hfac_z := (hsub (mem_ball.mp hz)).1
    dsimp only [g]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hnc, hL_exp z hz]
    simpa [smul_eq_mul] using hfac_z.symm
  have hgw₀ : g w₀ = 0 := by simp [g]
  have hL_an : AnalyticAt ℂ L w₀ :=
    (hL_diff.analyticOnNhd isOpen_ball) w₀ (mem_ball_self hρ)
  have hg_an : AnalyticAt ℂ g w₀ :=
    (analyticAt_id.sub analyticAt_const).mul ((hL_an.div_const (c := (n : ℂ))).cexp)
  have hg_strict : HasStrictDerivAt g (Complex.exp (L w₀ / (n : ℂ))) w₀ := by
    have h1 := ((hasDerivAt_id w₀).sub_const w₀).mul
      ((hL_an.differentiableAt.hasDerivAt.div_const (n : ℂ)).cexp)
    have hderiv : deriv g w₀ = Complex.exp (L w₀ / (n : ℂ)) := by
      have hd' : HasDerivAt g (Complex.exp (L w₀ / (n : ℂ))) w₀ := by
        simpa [g, Pi.mul_def] using h1
      exact hd'.deriv
    exact hderiv ▸ hg_an.hasStrictDerivAt
  have hne_d : Complex.exp (L w₀ / (n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrinv := hg_strict.eventually_right_inverse hne_d
  have hltend : Tendsto (hg_strict.localInverse g _ w₀ hne_d) (𝓝 (g w₀)) (𝓝 w₀) :=
    (hg_strict.hasStrictFDerivAt_equiv hne_d).localInverse_tendsto
  have hmem_inv : ∀ᶠ y in 𝓝 (g w₀),
      g (hg_strict.localInverse g _ w₀ hne_d y) = y ∧
      hg_strict.localInverse g _ w₀ hne_d y ∈ ball w₀ ρ :=
    hrinv.and (hltend.eventually (ball_mem_nhds w₀ hρ))
  rw [hgw₀] at hmem_inv
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hmem_inv
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    unfold ζ
    rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    have : 2 * Real.pi / (n : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hnp]
      nlinarith [Real.pi_pos]
    unfold ζ at heq
    rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hkr : 2 * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hdiv : 1 / (n : ℝ) = (k : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_right_cancel₀ h2pi (by rw [← hkr]; ring)
    have hk0 : (0 : ℝ) < k := by rw [← hdiv]; exact div_pos one_pos (by exact_mod_cast (by omega : 0 < n))
    have hk1 : (k : ℝ) < 1 := by
      rw [← hdiv]
      exact (div_lt_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mpr
        (by exact_mod_cast (by omega : 1 < n))
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < 1 := by exact_mod_cast hk1
    omega
  let y₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  let y₂ : ℂ := y₁ * ζ
  have hy₁_mem : dist y₁ 0 < δ := by
    rw [dist_zero_right]; unfold y₁
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hδ
  have hy₂_mem : dist y₂ 0 < δ := by
    rw [dist_zero_right]; unfold y₂
    rw [norm_mul, hζ_norm, mul_one]
    exact by simpa [dist_zero_right] using hy₁_mem
  obtain ⟨hgy₁, hz₁⟩ := hδ' hy₁_mem
  obtain ⟨hgy₂, hz₂⟩ := hδ' hy₂_mem
  set z₁ := hg_strict.localInverse g _ w₀ hne_d y₁
  set z₂ := hg_strict.localInverse g _ w₀ hne_d y₂
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have : y₁ = y₂ := by rw [← hgy₁, ← hgy₂, heq]
    have hy₁_ne : y₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hζ_ne (mul_left_cancel₀ hy₁_ne (by simpa [y₂] using this.symm))
  have hζ_pow : ζ ^ n = 1 := by
    unfold ζ
    rw [← Complex.exp_nat_mul]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hnc]
    exact Complex.exp_two_pi_mul_I
  have hfeq : f z₁ = f z₂ := by
    have h1 := hgn_pow z₁ hz₁
    have h2 := hgn_pow z₂ hz₂
    rw [hgy₁] at h1
    rw [hgy₂, show y₂ ^ n = y₁ ^ n by unfold y₂; rw [mul_pow, hζ_pow, mul_one]] at h2
    exact sub_left_inj.mp (h1.symm.trans h2)
  exact hz_ne (hinj (hball_W hz₁) (hball_W hz₂) hfeq)

/-- Build a jointly holomorphic moving cover from `Shift`, `Exhaust`, and `limit_motion`. -/
theorem moving_cover [ProperSpace X] [SecondCountableTopology X]
    (hs : Punctures S) (hH : Shift r R₀ H) (_hR₀ : 0 < R₀)
    (hH_cont : ContinuousOn (fun u : X × ℂ => H u.1 u.2) (ball (0:X) r ×ˢ univ)) :
    ∃ s > 0, s ≤ r ∧ ∃ K > 2, ∃ F : X → ℂ → ℂ, ∃ P : X × ℂ → ℂ, ∃ π : ℂ → ℂ,
      Centered S π ∧
      Bounded s K F ∧
      DifferentiableOn ℂ P (motionDomain s F) ∧
      (∀ t ∈ ball (0:X) s, ∀ x ∈ U, P (t, F t x) = H t (π x)) ∧
      (∀ t ∈ ball (0:X) s, ∀ w ∈ F t '' U, deriv (fun z => P (t, z)) w ≠ 0) ∧
      (∀ t ∈ ball (0:X) s, ∀ x ∈ U, P (t, F t x) ∉ H t '' S) := by
  obtain ⟨R, p, hex⟩ := hs.exhaust
  obtain ⟨π₀, hπ₀, φ, hφ, hlim⟩ := hex.limit hs
  have hex' := hex.subseq hφ
  have hcov₀ : Cover S π₀ :=
    ⟨hs.fin, hπ₀, hex'.avoids hs hπ₀ hlim,
      fun {c ρ f z x} => hex'.lift hs hlim (c := c) (r := ρ) (f := f) (z := z) (x := x)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hex'.grows.eventually (eventually_ge_atTop R₀))
  have hstage : ∀ n, ∃ F P, Moves r H (p (φ (n + N))) F P ∧ ∀ t ∈ ball (0:X) r, F t 1 = 1 :=
    fun n => (hex'.stage (n + N)).move (hex'.pos (n + N))
      (hH.mono (hN (n + N) (Nat.le_add_left _ _)))
  choose Fn Pn hMoves hpin using hstage
  obtain ⟨K, hKb⟩ := uniform_bound X hH.pos
  have hF_bdd : ∀ n, Bounded (r / 2) K (Fn n) := fun n => hKb (Fn n) (hMoves n).motion (hpin n)
  have hK2 : 2 < K := (hF_bdd 0).large
  obtain ⟨F₀, hF₀_bdd, ψ, hψ, hF_unif⟩ := limit_motion (half_pos hH.pos) hK2 Fn hF_bdd
  have hr32 : r / 32 = ((r / 2) / 4) / 4 := by ring
  have hΩ₀_open : IsOpen (motionDomain (r / 32) F₀) := by rw [hr32]; exact hF₀_bdd.isOpen_motionDomain
  classical
  let P₀ : X × ℂ → ℂ := fun u =>
    if h : u.1 ∈ ball (0:X) (r / 32) ∧ u.2 ∈ F₀ u.1 '' U then
      H u.1 (π₀ (Classical.choose h.2))
    else 0
  have hP₀_comm : ∀ t ∈ ball (0:X) (r / 32), ∀ x ∈ U, P₀ (t, F₀ t x) = H t (π₀ x) := by
    intro t ht x hx
    have hmem : t ∈ ball (0:X) (r / 32) ∧ F₀ t x ∈ F₀ t '' U := ⟨ht, x, hx, rfl⟩
    simp only [P₀, dite_eq_left hmem]
    have hspec := Classical.choose_spec hmem.2
    have heq := hF₀_bdd.inj t (ball_subset_ball (by linarith [hH.pos]) ht)
      (ball_subset_closedBall hspec.1) (ball_subset_closedBall hx) hspec.2
    rw [heq]
  have hP₀_diff : DifferentiableOn ℂ P₀ (motionDomain (r / 32) F₀) := by
    rintro ⟨t₀, w₀⟩ hu₀
    dsimp only [motionDomain, mem_ofPred_eq] at hu₀
    obtain ⟨ht₀, x₀, hx₀, hw₀⟩ := hu₀
    subst w₀
    have ht₀' : t₀ ∈ ball (0:X) ((r / 2) / 4) := ball_subset_ball (by linarith [hH.pos]) ht₀
    obtain ⟨η₁, η₂, hη₁, hη₂, hsub_t, ρ, hρ, hclU, hball_ev⟩ :=
      eventually_ball_subset_image (fun n => hF_bdd (ψ n)) hF₀_bdd hF_unif ht₀' hx₀
    have hr₁_lt : ‖x₀‖ + ρ < 1 := by
      by_cases hx0 : x₀ = 0
      · subst hx0
        have h1 := hclU (mem_closedBall.mpr (show dist (ρ : ℂ) 0 ≤ ρ by simp [abs_of_pos hρ]))
        simpa [abs_of_pos hρ] using mem_ball_zero_iff.mp h1
      · let y := ((1 + ρ / ‖x₀‖ : ℝ) : ℂ) * x₀
        have hy_mem : y ∈ closedBall x₀ ρ := by
          rw [mem_closedBall, dist_eq_norm]
          have : y - x₀ = ((ρ / ‖x₀‖ : ℝ) : ℂ) * x₀ := by unfold y; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
        have h1 := mem_ball_zero_iff.mp (hclU hy_mem)
        unfold y at h1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)] at h1
        exact h1
    have hρ_r₁ : closedBall x₀ ρ ⊆ closedBall (0:ℂ) (‖x₀‖ + ρ) := fun y hy => by
      rw [mem_closedBall_zero_iff]
      have hd : ‖y - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by ring_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + ρ := by linarith
    obtain ⟨B, _, hBp⟩ := hex'.bounds hs (by positivity : 0 ≤ ‖x₀‖ + ρ) hr₁_lt
    have hsub_cl : closedBall t₀ (η₁ / 2) ⊆ ball (0:X) r :=
      (closedBall_subset_ball (half_lt_self hη₁)).trans
        (hsub_t.trans (ball_subset_ball (by linarith [hH.pos])))
    have hK_half : IsCompact (closedBall t₀ (η₁ / 2) ×ˢ closedBall (0:ℂ) B) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M₀, hM₀⟩ := hK_half.bddAbove_image
      (continuous_norm.comp_continuousOn (hH_cont.mono (prod_mono hsub_cl (subset_univ _))))
    let M := max M₀ 1
    let R_V := min (η₁ / 2) η₂
    have hRV : 0 < R_V := lt_min (half_pos hη₁) hη₂
    have hV_ev : ∀ᶠ n in atTop,
        DifferentiableOn ℂ (Pn (ψ n)) (ball (t₀, F₀ t₀ x₀) R_V) ∧
        ∀ u ∈ ball (t₀, F₀ t₀ x₀) R_V, ‖Pn (ψ n) u‖ ≤ M := by
      have hψN : Tendsto (fun n => ψ n + N) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hψ.tendsto_atTop
      filter_upwards [hball_ev, hψN.eventually hBp] with n hn hpB
      have hpt : ∀ u ∈ ball (t₀, F₀ t₀ x₀) R_V, ∃ x ∈ ball x₀ ρ, Fn (ψ n) u.1 x = u.2 := by
        intro u hu
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hu
        exact hn u.1 (mem_ball.mpr (hu.1.trans_le ((min_le_left _ _).trans (half_lt_self hη₁).le)))
          u.2 (mem_ball.mpr (hu.2.trans_le (min_le_right _ _)))
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨x, hx, hxu⟩ := hpt u hu
        have hu1 : u.1 ∈ ball (0:X) r := hsub_cl (ball_subset_closedBall (mem_ball.mpr
          (((max_lt_iff.mp (by rwa [Metric.mem_ball, Prod.dist_eq] at hu)).1).trans_le
            (min_le_left _ _))))
        have hd := (hMoves (ψ n)).diff u.1 hu1 x (hclU (ball_subset_closedBall hx))
        rw [hxu] at hd
        exact hd.differentiableWithinAt
      · intro u hu
        obtain ⟨x, hx, hxu⟩ := hpt u hu
        have hu1_cl : u.1 ∈ closedBall t₀ (η₁ / 2) := ball_subset_closedBall (mem_ball.mpr
          (((max_lt_iff.mp (by rwa [Metric.mem_ball, Prod.dist_eq] at hu)).1).trans_le
            (min_le_left _ _)))
        have hu1 : u.1 ∈ ball (0:X) r := hsub_cl hu1_cl
        have heq : Pn (ψ n) u = H u.1 (p (φ (ψ n + N)) x) := by
          change Pn (ψ n) (u.1, u.2) = _
          rw [← hxu]
          exact (hMoves (ψ n)).comm u.1 hu1 x (hclU (ball_subset_closedBall hx))
        rw [heq]
        have hmem_K : (u.1, p (φ (ψ n + N)) x) ∈ closedBall t₀ (η₁ / 2) ×ˢ closedBall (0:ℂ) B :=
          ⟨hu1_cl, mem_closedBall_zero_iff.mpr (hpB x (hρ_r₁ (ball_subset_closedBall hx)))⟩
        exact (hM₀ (mem_image_of_mem _ hmem_K)).trans (le_max_left _ _)
    obtain ⟨δ_dom, hδ_dom, hsub_dom⟩ := Metric.isOpen_iff.mp hΩ₀_open (t₀, F₀ t₀ x₀)
      ⟨ht₀, x₀, hx₀, rfl⟩
    let R_W := min R_V δ_dom
    have hRW : 0 < R_W := lt_min hRV hδ_dom
    have hW_ev : ∀ᶠ n in atTop,
        DifferentiableOn ℂ (Pn (ψ n)) (ball (t₀, F₀ t₀ x₀) R_W) ∧
        ∀ u ∈ ball (t₀, F₀ t₀ x₀) R_W, ‖Pn (ψ n) u‖ ≤ M :=
      hV_ev.mono fun n hn => ⟨hn.1.mono (ball_subset_ball (min_le_left _ _)),
        fun u hu => hn.2 u (ball_subset_ball (min_le_left _ _) hu)⟩
    have hpt_W : ∀ u ∈ ball (t₀, F₀ t₀ x₀) R_W, Tendsto (fun n => Pn (ψ n) u) atTop (𝓝 (P₀ u)) := by
      intro u hu
      have hu_dom : u ∈ motionDomain (r / 32) F₀ := hsub_dom (ball_subset_ball (min_le_right _ _) hu)
      obtain ⟨hu_t, x, hx, hxu⟩ := hu_dom
      obtain ⟨a₁, a₂, ha₁, ha₂, _, _, _, hclU', hev_ex⟩ :=
        eventually_ball_subset_image (fun n => hF_bdd (ψ n)) hF₀_bdd hF_unif
          (ball_subset_ball (by linarith [hH.pos]) hu_t) hx
      have hev' : ∀ᶠ n in atTop, ∃ xn ∈ U, Fn (ψ n) u.1 xn = u.2 :=
        hev_ex.mono fun n hn => by
          obtain ⟨xn, hxn, hfxn⟩ := hn u.1 (mem_ball_self ha₁) u.2
            (by rw [hxu]; exact mem_ball_self ha₂)
          exact ⟨xn, hclU' (ball_subset_closedBall hxn), hfxn⟩
      let xn : ℕ → ℂ := fun n =>
        if h : ∃ y ∈ U, Fn (ψ n) u.1 y = u.2 then Classical.choose h else x
      have hxn_U : ∀ᶠ n in atTop, xn n ∈ U := hev'.mono fun n hn => by
        simp only [xn, dite_eq_left hn]; exact (Classical.choose_spec hn).1
      have hxn_eq : ∀ᶠ n in atTop, Fn (ψ n) u.1 (xn n) = u.2 := hev'.mono fun n hn => by
        simp only [xn, dite_eq_left hn]; exact (Classical.choose_spec hn).2
      have hxn_tend : Tendsto xn atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hK0 : 0 < K := by linarith [hF₀_bdd.large]
        have hu_norm : ‖u.1‖ ≤ (r / 2) / 4 :=
          (mem_ball_zero_iff.mp (ball_subset_ball (by linarith [hH.pos]) hu_t)).le
        filter_upwards [hxn_U, hxn_eq, hF_unif (ε ^ ((5 : ℝ) / 3) / K) (by positivity)]
          with n hU heq hfu
        have h1 : ‖Fn (ψ n) u.1 (xn n) - Fn (ψ n) u.1 x‖ < ε ^ ((5 : ℝ) / 3) / K := by
          rw [heq, ← hxu, norm_sub_rev]
          exact hfu u.1 (mem_closedBall_zero_iff.mpr hu_norm) x (ball_subset_closedBall hx)
        have hlow := (hF_bdd (ψ n)).holder_lower hu_norm
          (ball_subset_closedBall hU) (ball_subset_closedBall hx)
        have hlt : ‖xn n - x‖ ^ ((5 : ℝ) / 3) < ε ^ ((5 : ℝ) / 3) :=
          (div_lt_div_iff_of_pos_right hK0).mp (hlow.trans_lt h1)
        rw [dist_eq_norm]
        by_contra! hge
        exact hlt.not_ge (Real.rpow_le_rpow hε.le hge (by norm_num))
      have hψN : Tendsto (fun n => ψ n + N) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hψ.tendsto_atTop
      have hu1_r : u.1 ∈ ball (0:X) r := ball_subset_ball (by linarith [hH.pos]) hu_t
      have hH_cat : ContinuousAt (fun u' : X × ℂ => H u'.1 u'.2) (u.1, π₀ x) :=
        hH_cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hu1_r, mem_univ _⟩)
      have hp_t : Tendsto (fun n => p (φ (ψ n + N)) (xn n)) atTop (𝓝 (π₀ x)) :=
        (hlim x hx).comp (hψN.prodMk hxn_tend)
      have hH_tend : Tendsto (fun n => H u.1 (p (φ (ψ n + N)) (xn n))) atTop (𝓝 (H u.1 (π₀ x))) :=
        hH_cat.tendsto.comp (tendsto_const_nhds (x := u.1) |>.prodMk_nhds hp_t)
      have hval : P₀ u = H u.1 (π₀ x) := by
        rw [show u = (u.1, F₀ u.1 x) from Prod.ext rfl hxu.symm]
        exact hP₀_comm u.1 hu_t x hx
      rw [hval]
      refine hH_tend.congr' ?_
      filter_upwards [hxn_U, hxn_eq] with n hU heq
      have := (hMoves (ψ n)).comm u.1 hu1_r (xn n) hU
      rw [heq] at this
      exact this.symm
    exact ((diff_of_bdd_pointwise hRW (by positivity : 0 < M) hW_ev hpt_W).differentiableAt
      (ball_mem_nhds _ hRW)).differentiableWithinAt
  -- Normalize `π₀` to `Centered S π` by rotation `a = ‖π₀' 0‖ / π₀' 0`.
  have hz0 : (0:ℂ) ∈ U := mem_ball_self one_pos
  have hd_ne : deriv π₀ 0 ≠ 0 := hcov₀.deriv_ne hz0
  let a : ℂ := (‖deriv π₀ 0‖ : ℂ) / deriv π₀ 0
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hd_ne)]
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let π : ℂ → ℂ := fun z => π₀ (a * z)
  have hπ_cent : Centered S π := by
    refine ⟨hcov₀.rotate ha, by simpa [π] using hex'.center hlim, ?_⟩
    have hd := (hπ₀.differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt
    have hi : HasDerivAt (fun z : ℂ => a * z) a 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).const_mul a
    have hd' : HasDerivAt π₀ (deriv π₀ 0) (a * 0) := by rw [mul_zero]; exact hd
    have he : deriv π 0 = (‖deriv π₀ 0‖ : ℂ) := by
      refine (hd'.comp 0 hi).deriv.trans ?_
      unfold a; field_simp
    rw [he, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  let F : X → ℂ → ℂ := fun t x => a⁻¹ * F₀ t (a * x)
  let P : X × ℂ → ℂ := fun u => P₀ (u.1, a * u.2)
  have hF_bdd' : Bounded (r / 32) K F := by
    have h0 : Bounded (r / 32) K F₀ :=
      ⟨hF₀_bdd.toMotion.shrink (by linarith [hH.pos]) (by linarith [hH.pos]),
        hF₀_bdd.large, fun t ht x hx => hF₀_bdd.bound t (ball_subset_ball (by linarith [hH.pos]) ht) x hx⟩
    exact h0.rotate_motion ha
  have hdom_map : MapsTo (fun u : X × ℂ => (u.1, a * u.2))
      (motionDomain (r / 32) F) (motionDomain (r / 32) F₀) := by
    rintro ⟨t, w⟩ ⟨ht, x, hx, hw⟩
    dsimp only at ht hw ⊢
    subst w
    exact ⟨ht, a * x, rotate_mem ha hx, by simp [F, mul_inv_cancel_left₀ ha_ne]⟩
  have hP_diff : DifferentiableOn ℂ P (motionDomain (r / 32) F) :=
    hP₀_diff.comp (differentiableOn_fst.prodMk (differentiableOn_snd.const_mul a)) hdom_map
  have hP_comm : ∀ t ∈ ball (0:X) (r / 32), ∀ x ∈ U, P (t, F t x) = H t (π x) := by
    intro t ht x hx
    dsimp only [P, F, π]
    rw [mul_inv_cancel_left₀ ha_ne]
    exact hP₀_comm t ht (a * x) (rotate_mem ha hx)
  have hP_avoids : ∀ t ∈ ball (0:X) (r / 32), ∀ x ∈ U, P (t, F t x) ∉ H t '' S := by
    intro t ht x hx ⟨y, hy, heq⟩
    rw [hP_comm t ht x hx] at heq
    have := hH.inj t (ball_subset_ball (by linarith [hH.pos]) ht) heq
    exact hπ_cent.avoids x hx (this ▸ hy)
  have hP_deriv : ∀ t ∈ ball (0:X) (r / 128), ∀ w ∈ F t '' U, deriv (fun z => P (t, z)) w ≠ 0 := by
    rintro t ht w ⟨x₀, hx₀, rfl⟩
    have ht32 : t ∈ ball (0:X) (r / 32) := ball_subset_ball (by linarith [hH.pos]) ht
    have ht128 : ‖t‖ ≤ (r / 32) / 4 := by linarith [mem_ball_zero_iff.mp ht]
    have hΩ_op : IsOpen (motionDomain (r / 32) F) := by
      have hpre : motionDomain (r / 32) F =
          (fun u : X × ℂ => (u.1, a * u.2)) ⁻¹' motionDomain (r / 32) F₀ := by
        ext ⟨t', w'⟩
        constructor
        · exact fun hw => hdom_map hw
        · rintro ⟨ht', y, hy, heq⟩
          refine ⟨ht', a⁻¹ * y, rotate_mem (by rw [norm_inv, ha, inv_one]) hy, ?_⟩
          dsimp only [F]; rw [mul_inv_cancel_left₀ ha_ne, heq, inv_mul_cancel_left₀ ha_ne]
      rw [hpre]
      exact hΩ₀_open.preimage (continuous_fst.prodMk (continuous_const.mul continuous_snd))
    have hFt_open : IsOpen (F t '' U) := hF_bdd'.isOpen_image_U ht128
    have hπ_inj : ∃ δ₀ > 0, ball x₀ δ₀ ⊆ U ∧ InjOn π (ball x₀ δ₀) := by
      have han := (hπ_cent.diff.analyticOnNhd isOpen_ball _ hx₀).hasStrictDerivAt
      have hinv := han.eventually_left_inverse (hπ_cent.deriv_ne hx₀)
      obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.eventually_nhds_iff.mp (hinv.and (isOpen_ball.mem_nhds hx₀))
      refine ⟨δ₀, hδ₀, fun y hy => (hsub hy).2, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      have h1 := (hsub hy₁).1
      have h2 := (hsub hy₂).1
      change _ = y₁ at h1; change _ = y₂ at h2
      rw [heq] at h1
      exact h1.symm.trans h2
    obtain ⟨δ₀, hδ₀, _, hπ_inj'⟩ := hπ_inj
    have ht_q : t ∈ ball (0:X) ((r / 32) / 4) := by
      rwa [show (r / 32) / 4 = r / 128 by ring]
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hF_bdd'.continuousOn_inv ht_q hx₀ δ₀ hδ₀
    let W := ball (F t x₀) δ₁ ∩ F t '' U
    have hW_open : IsOpen W := isOpen_ball.inter hFt_open
    have hW_mem : F t x₀ ∈ W := ⟨mem_ball_self hδ₁, x₀, hx₀, rfl⟩
    have hW_diff : DifferentiableOn ℂ (fun z => P (t, z)) W := fun z hz =>
      ((hP_diff.differentiableAt (hΩ_op.mem_nhds ⟨ht32, hz.2⟩)).comp z
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt
    have hW_inj : InjOn (fun z => P (t, z)) W := by
      rintro w₁ ⟨hw₁, x₁, hx₁, rfl⟩ w₂ ⟨hw₂, x₂, hx₂, rfl⟩ heq
      have h1 := hδ₁' t ht_q x₁ hx₁ (by simpa using hδ₁) (mem_ball.mp hw₁)
      have h2 := hδ₁' t ht_q x₂ hx₂ (by simpa using hδ₁) (mem_ball.mp hw₂)
      dsimp only at heq
      rw [hP_comm t ht32 x₁ hx₁, hP_comm t ht32 x₂ hx₂] at heq
      have hπeq := hH.inj t (ball_subset_ball (by linarith [hH.pos]) ht32) heq
      rw [hπ_inj' (mem_ball.mpr h1) (mem_ball.mpr h2) hπeq]
    exact deriv_ne_zero_of_injOn hW_open hW_mem hW_diff hW_inj
  refine ⟨r / 128, by linarith [hH.pos], by linarith [hH.pos], K, hK2, F, P, π,
    hπ_cent, ⟨hF_bdd'.toMotion.shrink (by linarith [hH.pos]) (by linarith [hH.pos]),
      hF_bdd'.large, fun t ht x hx => hF_bdd'.bound t (ball_subset_ball (by linarith [hH.pos]) ht) x hx⟩,
    hP_diff.mono (fun u hu => ⟨ball_subset_ball (by linarith [hH.pos]) hu.1, hu.2⟩),
    fun t ht => hP_comm t (ball_subset_ball (by linarith [hH.pos]) ht),
    hP_deriv,
    fun t ht => hP_avoids t (ball_subset_ball (by linarith [hH.pos]) ht)⟩

end Fiber
