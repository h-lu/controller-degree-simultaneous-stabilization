module

public import DegreeTools.MotionProjection
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Normalization and local charts for moving universal covers of punctured
planes. Includes the explicit compactly supported piecewise-linear shift
moving finitely many holomorphic punctures, the square-root rotation
normalization so the cover is `Centered` on the totally real slice `t = star t`,
uniform chord and parameter-derivative bounds, and recentering by
right-composition. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X]

/-- Smooth-enough compactly supported tent cutoff `max 0 (1 - ‖y - c‖ / δ)`. -/
def tent (c : ℂ) (δ : ℝ) (y : ℂ) : ℝ := max 0 (1 - ‖y - c‖ / δ)

omit [NormedSpace ℂ X] [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem tent_nonneg (c : ℂ) (δ : ℝ) (y : ℂ) : 0 ≤ tent c δ y := le_max_left _ _

theorem tent_le_one (c : ℂ) {δ : ℝ} (hδ : 0 < δ) (y : ℂ) : tent c δ y ≤ 1 := by
  unfold tent
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem tent_eq_zero (c : ℂ) {δ : ℝ} (hδ : 0 < δ) {y : ℂ} (hy : δ ≤ ‖y - c‖) :
    tent c δ y = 0 := by
  unfold tent
  exact max_eq_left (by rw [sub_nonpos, one_le_div hδ]; exact hy)

theorem tent_self (c : ℂ) (δ : ℝ) : tent c δ c = 1 := by simp [tent]

theorem tent_lipschitz (c : ℂ) {δ : ℝ} (hδ : 0 < δ) (y₁ y₂ : ℂ) :
    |tent c δ y₁ - tent c δ y₂| ≤ ‖y₁ - y₂‖ / δ := by
  unfold tent
  have h1 : |max 0 (1 - ‖y₁ - c‖ / δ) - max 0 (1 - ‖y₂ - c‖ / δ)| ≤
      |(1 - ‖y₁ - c‖ / δ) - (1 - ‖y₂ - c‖ / δ)| := by
    have := abs_max_sub_max_le_max (0 : ℝ) (1 - ‖y₁ - c‖ / δ) 0 (1 - ‖y₂ - c‖ / δ)
    simpa [abs_of_nonneg] using this
  refine h1.trans ?_
  rw [show (1 - ‖y₁ - c‖ / δ) - (1 - ‖y₂ - c‖ / δ) = (‖y₂ - c‖ - ‖y₁ - c‖) / δ by ring,
    abs_div, abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  rw [abs_sub_comm]
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y₁ - c) (y₂ - c)

/-- Explicit compactly supported homeomorphism family moving finitely many
holomorphic points `a_i(t)` (with `a_i(0)` pairwise distinct and nonzero). -/
def tentShift {m : ℕ} (a : Fin m → X → ℂ) (δ : ℝ) (t : X) (y : ℂ) : ℂ :=
  y + ∑ i : Fin m, (tent (a i 0) δ y : ℂ) * (a i t - a i 0)

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
/-- The tent shift satisfies `Shift r R₀` and is uniformly bi-Lipschitz
whenever `δ` is smaller than half the separation and `‖a_i(t) - a_i(0)‖` is small. -/
theorem tentShift_shift [CompleteSpace X] {m : ℕ} (a : Fin m → X → ℂ)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (ha_diff : ∀ i, DifferentiableOn ℂ (a i) (ball (0:X) r₀))
    (_ha_nz : ∀ i, a i 0 ≠ 0)
    (ha_sep : ∀ i j, i ≠ j → 2 * δ ≤ ‖a i 0 - a j 0‖)
    (hδ_zero : ∀ i, δ ≤ ‖a i 0‖) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ R₀ > 0,
      Shift r R₀ (tentShift a δ) ∧
      ContinuousOn (fun u : X × ℂ => tentShift a δ u.1 u.2) (ball (0:X) r ×ˢ univ) ∧
      (∀ t ∈ ball (0:X) r, ∀ i, tentShift a δ t (a i 0) = a i t) ∧
      (∀ t ∈ ball (0:X) r, ∀ y₁ y₂ : ℂ,
        (1 / 2 : ℝ) * ‖y₁ - y₂‖ ≤ ‖tentShift a δ t y₁ - tentShift a δ t y₂‖ ∧
        ‖tentShift a δ t y₁ - tentShift a δ t y₂‖ ≤ (3 / 2 : ℝ) * ‖y₁ - y₂‖) ∧
      (∀ t ∈ ball (0:X) r, Function.Surjective (tentShift a δ t)) := by
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  let ε := δ / (2 * ((m : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hsmall_ev : ∀ i : Fin m, ∀ᶠ t in 𝓝 (0:X), ‖a i t - a i 0‖ < ε := fun i => by
    have hc : ContinuousAt (fun t => a i t - a i 0) 0 :=
      ((ha_diff i).continuousOn.continuousAt (ball_mem_nhds (0:X) hr₀)).sub continuousAt_const
    exact hc.norm.eventually (gt_mem_nhds (by simp [hε]))
  have hall : ∀ᶠ t in 𝓝 (0:X), t ∈ ball (0:X) r₀ ∧ ∀ i, ‖a i t - a i 0‖ < ε :=
    Filter.inter_mem (ball_mem_nhds (0:X) hr₀) (Filter.eventually_all.mpr hsmall_ev)
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hall
  let r' := min r r₀
  have hr' : 0 < r' := lt_min hr hr₀
  have hbound : ∀ t ∈ ball (0:X) r', ∀ i, ‖a i t - a i 0‖ < ε := fun t ht =>
    (hsub (by simpa [mem_ball] using (ball_subset_ball (min_le_left _ _) ht))).2
  let M : ℝ := ∑ i : Fin m, ‖a i 0‖
  let R₀ := M + δ + 1
  have hR₀ : 0 < R₀ := by unfold R₀ M; positivity
  -- Helper: perturbation `g t y = ∑ i, tent (a i 0) δ y * (a i t - a i 0)` is `(1/2)`-Lipschitz!
  let g : X → ℂ → ℂ := fun t y => ∑ i : Fin m, (tent (a i 0) δ y : ℂ) * (a i t - a i 0)
  have hg_lip : ∀ t ∈ ball (0:X) r', ∀ y₁ y₂ : ℂ,
      ‖g t y₁ - g t y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t ht y₁ y₂
    calc ‖g t y₁ - g t y₂‖
        = ‖∑ i : Fin m, ((tent (a i 0) δ y₁ - tent (a i 0) δ y₂ : ℝ) : ℂ) * (a i t - a i 0)‖ := by
            unfold g; rw [← Finset.sum_sub_distrib]
            congr 1; apply Finset.sum_congr rfl; intro i _; push_cast; ring
      _ ≤ ∑ i : Fin m, ‖((tent (a i 0) δ y₁ - tent (a i 0) δ y₂ : ℝ) : ℂ) * (a i t - a i 0)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (‖y₁ - y₂‖ / δ) * ε := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (tent_lipschitz _ hδ y₁ y₂) (hbound t ht i).le
              (norm_nonneg _) (by positivity)
      _ = ((m : ℝ) * ε / δ) * ‖y₁ - y₂‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            unfold ε
            rw [show (m : ℝ) * (δ / (2 * ((m : ℝ) + 1))) / δ = (m : ℝ) / (2 * ((m : ℝ) + 1)) by
              field_simp]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  have hbi : ∀ t ∈ ball (0:X) r', ∀ y₁ y₂ : ℂ,
      (1 / 2 : ℝ) * ‖y₁ - y₂‖ ≤ ‖tentShift a δ t y₁ - tentShift a δ t y₂‖ ∧
      ‖tentShift a δ t y₁ - tentShift a δ t y₂‖ ≤ (3 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t ht y₁ y₂
    have hdiff : tentShift a δ t y₁ - tentShift a δ t y₂ = (y₁ - y₂) + (g t y₁ - g t y₂) := by
      unfold tentShift g; ring
    have hl := hg_lip t ht y₁ y₂
    rw [hdiff]
    constructor
    · have := norm_sub_norm_le (y₁ - y₂) (-(g t y₁ - g t y₂))
      simp only [sub_neg_eq_add, norm_neg] at this
      linarith
    · linarith [norm_add_le (y₁ - y₂) (g t y₁ - g t y₂)]
  have hshift : Shift r' R₀ (tentShift a δ) := by
    refine ⟨hr', ?_, ?_, ?_, ?_, ?_⟩
    · intro y; simp [tentShift]
    · intro y
      have h1 : DifferentiableOn ℂ (fun _ : X => y) (ball (0:X) r') := differentiableOn_const y
      have h2 : DifferentiableOn ℂ (fun t => ∑ i : Fin m, (tent (a i 0) δ y : ℂ) * (a i t - a i 0))
          (ball (0:X) r') :=
        DifferentiableOn.fun_sum fun i _ =>
          (((ha_diff i).mono (ball_subset_ball (min_le_right _ _))).sub_const _).const_mul _
      exact h1.add h2
    · intro t _
      unfold tentShift
      simp only [zero_add]
      apply Finset.sum_eq_zero
      intro i _
      have ht0 : tent (a i 0) δ 0 = 0 := tent_eq_zero _ hδ (by simpa [norm_neg] using hδ_zero i)
      simp [ht0]
    · intro t ht y₁ y₂ heq
      have hlow := (hbi t ht y₁ y₂).1
      rw [heq, sub_self, norm_zero] at hlow
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    · intro t _ y hy
      unfold tentShift
      have hsum : ∑ i : Fin m, (tent (a i 0) δ y : ℂ) * (a i t - a i 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hle : ‖a i 0‖ ≤ M :=
          Finset.single_le_sum (fun j _ => norm_nonneg (a j 0)) (Finset.mem_univ i)
        have hdist : δ ≤ ‖y - a i 0‖ := by
          have := norm_sub_norm_le y (a i 0)
          unfold R₀ at hy; linarith
        simp [tent_eq_zero _ hδ hdist]
      simp [hsum]
  have hcont : ContinuousOn (fun u : X × ℂ => tentShift a δ u.1 u.2) (ball (0:X) r' ×ˢ univ) := by
    have htent_c : ∀ i, Continuous (fun y : ℂ => (tent (a i 0) δ y : ℂ)) := fun i =>
      Complex.continuous_ofReal.comp (continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const δ)))
    refine continuousOn_snd.add ?_
    have hsum : ∀ s : Finset (Fin m), ContinuousOn
        (fun u : X × ℂ => ∑ i ∈ s, (tent (a i 0) δ u.2 : ℂ) * (a i u.1 - a i 0))
        (ball (0:X) r' ×ˢ univ) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert i s hi ih =>
        have h1 : ContinuousOn (fun u : X × ℂ => (tent (a i 0) δ u.2 : ℂ)) (ball (0:X) r' ×ˢ univ) :=
          ((htent_c i).comp continuous_snd).continuousOn
        have h2 : ContinuousOn (fun u : X × ℂ => a i u.1 - a i 0) (ball (0:X) r' ×ˢ univ) :=
          (((ha_diff i).mono (ball_subset_ball (min_le_right _ _))).continuousOn.comp
            continuousOn_fst (fun (_ : X × ℂ) (hu : _ ∈ ball (0:X) r' ×ˢ (univ : Set ℂ)) => hu.1)).sub
            continuousOn_const
        have hmul : ContinuousOn (fun u : X × ℂ => (tent (a i 0) δ u.2 : ℂ) * (a i u.1 - a i 0))
            (ball (0:X) r' ×ˢ univ) := h1.mul h2
        have hadd := hmul.add ih
        simpa [Finset.sum_insert hi, Pi.add_def] using hadd
    exact hsum Finset.univ
  have hmove : ∀ t ∈ ball (0:X) r', ∀ i, tentShift a δ t (a i 0) = a i t := by
    intro t _ i
    unfold tentShift
    rw [Finset.sum_eq_single i]
    · simp [tent_self]
    · intro j _ hji
      have hdist : δ ≤ ‖a i 0 - a j 0‖ := by linarith [ha_sep i j (Ne.symm hji)]
      simp [tent_eq_zero _ hδ hdist]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsurj : ∀ t ∈ ball (0:X) r', Function.Surjective (tentShift a δ t) := by
    intro t ht z
    -- Fixed point of `y ↦ z - g t y`, which is `(1/2)`-contracting on `ℂ`!
    have hcon : ContractingWith (1 / 2 : NNReal) (fun y : ℂ => z - g t y) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, show (z - g t y₁) - (z - g t y₂) = -(g t y₁ - g t y₂) by ring,
        norm_neg]
      simpa using hg_lip t ht y₁ y₂
    obtain ⟨y, hy, _, _⟩ := hcon.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨y, by unfold tentShift; change z - g t y = y at hy; unfold g at hy; linear_combination -hy⟩
  exact ⟨r', hr', min_le_right _ _, R₀, hR₀, hshift, hcont, hmove, hbi, hsurj⟩

/-- Given a moving cover `(F, P, π)` on `ball 0 s`, normalize by
`χ(t) = (conj (a (star t)) / a t)^{1/2}` where `a(t) = ∂_w P (t, 0)`,
so that on the fixed slice `t = star t` the normalized cover is `Centered`. -/
theorem normalize_moving_cover [ProperSpace X] {s K : ℝ} {S : Set ℂ} {H : X → ℂ → ℂ}
    {F : X → ℂ → ℂ} {P : X × ℂ → ℂ} {π : ℂ → ℂ}
    (hπ : Centered S π) (hF : Bounded s K F)
    (hP_diff : DifferentiableOn ℂ P (motionDomain s F))
    (hP_comm : ∀ t ∈ ball (0:X) s, ∀ x ∈ U, P (t, F t x) = H t (π x))
    (hP_deriv : ∀ t ∈ ball (0:X) s, ∀ w ∈ F t '' U, deriv (fun z => P (t, z)) w ≠ 0)
    (hH_base : ∀ y, H 0 y = y) :
    ∃ s' > 0, s' ≤ s ∧ ∃ K' > 2, ∃ F' : X → ℂ → ℂ, ∃ P' : X × ℂ → ℂ,
      Bounded s' K' F' ∧
      DifferentiableOn ℂ P' (motionDomain s' F') ∧
      (∀ t ∈ ball (0:X) s', ∀ x ∈ U, P' (t, F' t x) = H t (π x)) ∧
      (∀ t ∈ ball (0:X) s', ∀ w ∈ F' t '' U, deriv (fun z => P' (t, z)) w ≠ 0) ∧
      (∀ t ∈ ball (0:X) s', star t = t →
        P' (t, 0) = H t (π 0) ∧ deriv (fun z => P' (t, z)) 0 = (‖deriv (fun z => P' (t, z)) 0‖ : ℂ)) := by
  have hs_pos : 0 < s := hF.pos
  have hs4_pos : 0 < s / 4 := by linarith
  have hΩ_open : IsOpen (motionDomain (s / 4) F) := hF.isOpen_motionDomain
  let a : X → ℂ := fun t => deriv (fun z => P (t, z)) 0
  have ha_diff : DifferentiableOn ℂ a (ball (0:X) (s / 4)) := by
    intro t ht
    -- Express `a(t')` as a 1D Cauchy circle integral on a small circle `sphere 0 ρ`!
    -- Even better: `P` is uniformly bounded on a small product ball `ball t δ × ball 0 (2ρ)`,
    -- so `t' ↦ (2πi)⁻¹ ∮_{sphere 0 ρ} P (t', w) / w^2 dw` equals `a t'` and is holomorphic in `t'`
    -- (by `diff_of_bdd_pointwise` on Riemann sums, or by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    -- on `(fderiv ℂ P (t', 0)) (0, 1)` directly via the 1D difference quotient `(P(t', h) - P(t', 0)) / h`!).
    have h0_mem : (t, (0 : ℂ)) ∈ motionDomain (s / 4) F :=
      ⟨ht, 0, mem_ball_self one_pos, hF.zero t (ball_subset_ball (by linarith) ht)⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hΩ_open (t, (0 : ℂ)) h0_mem
    have hsub_t : ball t δ ⊆ ball (0:X) (s / 4) := fun t' ht' =>
      (hsub (show (t', (0 : ℂ)) ∈ ball (t, (0 : ℂ)) δ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨mem_ball.mp ht', by simpa using hδ⟩)).1
    -- For each `n`, `t' ↦ (P (t', ρ/(n+2)) - P (t', 0)) / (ρ/(n+2))` is holomorphic on `ball t (δ/2)`,
    -- uniformly bounded by `2 M / (ρ/2)` (by Cauchy/Schwarz on `ball 0 ρ`), and converges pointwise to `a t'`!
    let ρ := δ / 2
    have hρ : 0 < ρ := half_pos hδ
    have hcl_mem : closedBall (t, (0 : ℂ)) (3 * ρ / 2) ⊆ motionDomain (s / 4) F := by
      intro u hu
      exact hsub (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by unfold ρ; linarith)))
    have hK_c : IsCompact (closedBall (t, (0 : ℂ)) (3 * ρ / 2)) := isCompact_closedBall _ _
    have hP_sub : DifferentiableOn ℂ P (motionDomain (s / 4) F) :=
      hP_diff.mono fun u hu => ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩
    obtain ⟨M₀, hM₀⟩ := hK_c.bddAbove_image
      (continuous_norm.comp_continuousOn (hP_sub.continuousOn.mono hcl_mem))
    let M := max M₀ 1
    have hM : 0 < M := by positivity
    let hseq : ℕ → ℂ := fun n => ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)
    let fn : ℕ → X → ℂ := fun n t' => (P (t', hseq n) - P (t', 0)) / hseq n
    have hfn_diff : ∀ n, DifferentiableOn ℂ (fn n) (ball t ρ) := fun n t' ht' => by
      have hm1 : (t', hseq n) ∈ motionDomain s F := by
        have hm := hsub (show (t', hseq n) ∈ ball (t, (0 : ℂ)) δ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨(mem_ball.mp ht').trans (by unfold ρ; linarith), ?_⟩
          rw [dist_zero_right]; unfold hseq
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have : ρ / (n + 2 : ℝ) < ρ := div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith [show ρ < δ by unfold ρ; linarith])
        exact ⟨ball_subset_ball (by linarith) hm.1, hm.2⟩
      have hm2 : (t', (0 : ℂ)) ∈ motionDomain s F := by
        have hm := hsub (show (t', (0 : ℂ)) ∈ ball (t, (0 : ℂ)) δ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨(mem_ball.mp ht').trans (by unfold ρ; linarith), by simpa using hδ⟩)
        exact ⟨ball_subset_ball (by linarith) hm.1, hm.2⟩
      have hΩs : motionDomain (s / 4) F ∈ 𝓝 (t', hseq n) :=
        hΩ_open.mem_nhds (hsub (show (t', hseq n) ∈ ball (t, (0 : ℂ)) δ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨(mem_ball.mp ht').trans (by unfold ρ; linarith), ?_⟩
          rw [dist_zero_right]; unfold hseq
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have : ρ / (n + 2 : ℝ) < ρ := div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith [show ρ < δ by unfold ρ; linarith]))
      have hΩs0 : motionDomain (s / 4) F ∈ 𝓝 (t', (0 : ℂ)) :=
        hΩ_open.mem_nhds (hsub (show (t', (0 : ℂ)) ∈ ball (t, (0 : ℂ)) δ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨(mem_ball.mp ht').trans (by unfold ρ; linarith), by simpa using hδ⟩))
      have hd1 : DifferentiableAt ℂ (fun x => P (x, hseq n)) t' :=
        (hP_diff.differentiableAt (Filter.mem_of_superset hΩs fun u hu =>
          ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)).comp t'
          (differentiableAt_id.prodMk (differentiableAt_const (hseq n)))
      have hd2 : DifferentiableAt ℂ (fun x => P (x, 0)) t' :=
        (hP_diff.differentiableAt (Filter.mem_of_superset hΩs0 fun u hu =>
          ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)).comp t'
          (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))
      have hd_sub : DifferentiableAt ℂ (fun x => P (x, hseq n) - P (x, 0)) t' := hd1.sub hd2
      exact (hd_sub.mul_const (hseq n)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [fn, div_eq_mul_inv]) |>.differentiableWithinAt
    have hfn_bdd : ∀ n, ∀ t' ∈ ball t ρ, ‖fn n t'‖ ≤ 2 * M / ρ := by
      intro n t' ht'
      have hmaps : MapsTo (fun w : ℂ => P (t', w)) (ball (0 : ℂ) ρ) (closedBall (P (t', 0)) (2 * M)) := by
        intro w hw
        have hm1 : (t', w) ∈ closedBall (t, (0 : ℂ)) (3 * ρ / 2) := by
          rw [mem_closedBall, Prod.dist_eq, max_le_iff]
          exact ⟨(mem_ball.mp ht').le.trans (by linarith), (mem_ball.mp hw).le.trans (by linarith)⟩
        have hm2 : (t', (0 : ℂ)) ∈ closedBall (t, (0 : ℂ)) (3 * ρ / 2) := by
          rw [mem_closedBall, Prod.dist_eq, max_le_iff]
          exact ⟨(mem_ball.mp ht').le.trans (by linarith), by simp [dist_self]; positivity⟩
        rw [mem_closedBall, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖P (t', w)‖ ≤ M := (hM₀ (mem_image_of_mem _ hm1)).trans (le_max_left _ _)
        have h2 : ‖P (t', 0)‖ ≤ M := (hM₀ (mem_image_of_mem _ hm2)).trans (le_max_left _ _)
        linarith
      have hdiff_w : DifferentiableOn ℂ (fun w : ℂ => P (t', w)) (ball (0 : ℂ) ρ) := fun w hw => by
        have hm : (t', w) ∈ motionDomain (s / 4) F := hcl_mem (by
          rw [mem_closedBall, Prod.dist_eq, max_le_iff]
          exact ⟨(mem_ball.mp ht').le.trans (by linarith), (mem_ball.mp hw).le.trans (by linarith)⟩)
        exact ((hP_diff.differentiableAt (Filter.mem_of_superset (hΩ_open.mem_nhds hm) fun u hu =>
          ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)).comp w
          ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
      have hmem_h : hseq n ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff]; unfold hseq
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff_w hmaps hmem_h
      rw [dist_eq_norm, dist_zero_right] at hdist
      have hpos_h : 0 < ‖hseq n‖ := by
        unfold hseq; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
      unfold fn; rw [norm_div, div_le_iff₀ hpos_h]
      exact hdist
    have hfn_pt : ∀ t' ∈ ball t ρ, Tendsto (fun n => fn n t') atTop (𝓝 (a t')) := by
      intro t' ht'
      have hm : (t', (0 : ℂ)) ∈ motionDomain (s / 4) F := hcl_mem (by
        rw [mem_closedBall, Prod.dist_eq, max_le_iff]
        exact ⟨(mem_ball.mp ht').le.trans (by linarith), by simp; positivity⟩)
      have hd := ((hP_diff.differentiableAt (Filter.mem_of_superset (hΩ_open.mem_nhds hm) fun u hu =>
        ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)).comp (0 : ℂ)
        ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
      have htend_h : Tendsto hseq atTop (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity))
        have hreal : Tendsto (fun n : ℕ => ρ / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun n => rfl
      have hslope := hd.tendsto_slope.comp htend_h
      exact hslope.congr fun n => by
        simp [fn, slope_def_field]
    -- Apply uniform boundedness + pointwise convergence!
    have hlip : ∀ n, ∀ u ∈ ball t (ρ / 2), ∀ v ∈ ball t (ρ / 2),
        dist v u < ρ / 2 → dist (fn n v) (fn n u) ≤ (2 * (2 * M / ρ) / (ρ / 2)) * dist v u := by
      intro n u hu v _ hvu
      have hsub' : ball u (ρ / 2) ⊆ ball t ρ := ball_subset_ball' (by linarith [mem_ball.mp hu])
      apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hfn_diff n).mono hsub') _ (mem_ball.mpr hvu)
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [hfn_bdd n w (hsub' hw), hfn_bdd n u (hsub' (mem_ball_self (half_pos hρ)))])
    have hlu : TendstoLocallyUniformlyOn fn a atTop (ball t (ρ / 2)) := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε u hu
      let L := 2 * (2 * M / ρ) / (ρ / 2)
      have hL : 0 < L := by positivity
      let η := min (ρ / 2 - dist u t) ((ε / 3) / L)
      have hη : 0 < η := lt_min (sub_pos.mpr (mem_ball.mp hu)) (by positivity)
      have hη_le : η ≤ ρ / 2 - dist u t := min_le_left _ _
      have hb_sub : ball u (η / 2) ⊆ ball t (ρ / 2) := fun v hv => by
        rw [mem_ball] at hv ⊢
        calc dist v t ≤ dist v u + dist u t := dist_triangle _ _ _
          _ < η / 2 + dist u t := add_lt_add_left hv _
          _ ≤ (ρ / 2 - dist u t) + dist u t := by linarith
          _ = ρ / 2 := by ring
      refine ⟨ball u (η / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u (half_pos hη)), ?_⟩
      have hpu : ∀ᶠ n in atTop, dist (a u) (fn n u) < ε / 3 := by
        simpa only [dist_comm] using Metric.tendsto_nhds.mp
          (hfn_pt u (ball_subset_ball (half_lt_self hρ).le hu)) (ε / 3) (by positivity)
      filter_upwards [hpu] with n hnu v hv
      have hvu : dist v u < ρ / 2 := by
        linarith [mem_ball.mp hv, dist_nonneg (x := u) (y := t)]
      have hfv : dist (fn n v) (fn n u) < ε / 3 :=
        (hlip n u hu v (hb_sub hv) hvu).trans_lt (by
          rw [← lt_div_iff₀' hL]
          exact (mem_ball.mp hv).trans_le ((half_lt_self hη).le.trans (min_le_right _ _)))
      have hgv : dist (a v) (a u) ≤ ε / 3 := by
        refine le_of_tendsto
          ((hfn_pt v (ball_subset_ball (half_lt_self hρ).le (hb_sub hv))).dist
            (hfn_pt u (ball_subset_ball (half_lt_self hρ).le hu))) ?_
        exact Eventually.of_forall fun m => (hlip m u hu v (hb_sub hv) hvu).trans (by
          rw [← le_div_iff₀' hL]
          exact (mem_ball.mp hv).le.trans ((half_lt_self hη).le.trans (min_le_right _ _)))
      calc dist (a v) (fn n v)
          ≤ dist (a v) (a u) + dist (a u) (fn n u) + dist (fn n u) (fn n v) := dist_triangle4 _ _ _ _
        _ < ε := by rw [dist_comm (fn n u) (fn n v)]; linarith
    exact ((OAI.Release061.differentiableOn_of_locally_uniform_limit isOpen_ball hlu
      fun u hu => ⟨ball t ρ, isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hρ).le hu),
        Eventually.of_forall hfn_diff⟩).differentiableAt (ball_mem_nhds t (half_pos hρ))).differentiableWithinAt
  have ha_ne : ∀ t ∈ ball (0:X) (s / 4), a t ≠ 0 := fun t ht =>
    hP_deriv t (ball_subset_ball (by linarith) ht) 0
      ⟨0, mem_ball_self one_pos, hF.zero t (ball_subset_ball (by linarith) ht)⟩
  have ha0 : a 0 = (‖a 0‖ : ℂ) := by
    have heq : (fun z => P (0, z)) =ᶠ[𝓝 (0 : ℂ)] π := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
      have := hP_comm 0 (mem_ball_self hs_pos) z hz
      rw [hF.base z (ball_subset_closedBall hz), hH_base] at this
      exact this
    change deriv (fun z => P (0, z)) 0 = (‖deriv (fun z => P (0, z)) 0‖ : ℂ)
    rw [heq.deriv_eq]
    exact hπ.positive
  -- Build `χ(t)` with `χ(t)^2 = conj(a(star t)) / a(t)` and `χ(0) = 1`.
  let q : X → ℂ := fun t => conj (a (star t)) / a t
  have hq_diff : DifferentiableOn ℂ q (ball (0:X) (s / 4)) :=
    ratio_diff (reflect_diff ha_diff) ha_diff ha_ne
  have hq_ne : ∀ t ∈ ball (0:X) (s / 4), q t ≠ 0 := fun t ht =>
    div_ne_zero (by simpa using (map_ne_zero (conj : ℂ →+* ℂ)).mpr (ha_ne _ (reflect_mem ht)))
      (ha_ne t ht)
  have hq0 : q 0 = 1 ^ 2 := by
    unfold q
    rw [star_zero, one_pow, ha0, Complex.conj_ofReal, div_self]
    rw [← ha0]; exact ha_ne 0 (mem_ball_self hs4_pos)
  obtain ⟨χ, hχ_diff, hχ0, hχ_sq⟩ := root_at hs4_pos hq_diff hq_ne hq0
  have hχ_ne : ∀ t ∈ ball (0:X) (s / 4), χ t ≠ 0 := fun t ht h0 =>
    hq_ne t ht (by rw [← hχ_sq t ht, h0, zero_pow (by decide)])
  -- Uniqueness of sign gives `χ(t) * conj (χ(star t)) = 1`!
  have hχ_unit : ∀ t ∈ ball (0:X) (s / 4), χ t * conj (χ (star t)) = 1 := by
    intro t ht
    have hprod_sq : ∀ t' ∈ ball (0:X) (s / 4), (χ t' * conj (χ (star t'))) ^ 2 = 1 := by
      intro t' ht'
      rw [mul_pow, ← map_pow, hχ_sq t' ht', hχ_sq (star t') (reflect_mem ht')]
      unfold q
      rw [star_star, map_div₀, starRingEnd_self_apply]
      have h1 := ha_ne t' ht'
      have h2 : conj (a (star t')) ≠ 0 := by
        simpa using (map_ne_zero (conj : ℂ →+* ℂ)).mpr (ha_ne _ (reflect_mem ht'))
      field_simp
    have hc := sign_constant (convex_ball (0:X) (s / 4)).isPreconnected
      (hχ_diff.mul (reflect_diff hχ_diff)).continuousOn hprod_sq ht (mem_ball_self hs4_pos)
    simpa [hχ0] using hc
  -- Shrink radius `s' ≤ s / 4` so `1/2 ≤ ‖χ t‖ ≤ 2`.
  have hχ_b_ev : ∀ᶠ t in 𝓝 (0:X), 1 / 2 ≤ ‖χ t‖ ∧ ‖χ t‖ ≤ 2 := by
    have hc := (hχ_diff.continuousOn.continuousAt (ball_mem_nhds (0:X) hs4_pos)).norm
    have h1 : ∀ᶠ t in 𝓝 (0:X), 1 / 2 ≤ ‖χ t‖ :=
      (hc.eventually (lt_mem_nhds (by rw [hχ0, norm_one]; norm_num : (1 / 2 : ℝ) < ‖χ 0‖))).mono fun _ => le_of_lt
    have h2 : ∀ᶠ t in 𝓝 (0:X), ‖χ t‖ ≤ 2 :=
      (hc.eventually (gt_mem_nhds (by simp [hχ0] : ‖χ 0‖ < 2))).mono fun _ => le_of_lt
    exact h1.and h2
  obtain ⟨s₁, hs₁, hs₁'⟩ := Metric.eventually_nhds_iff.mp hχ_b_ev
  let s' := min s₁ (s / 4)
  have hs' : 0 < s' := lt_min hs₁ hs4_pos
  have hχ_b : ∀ t ∈ ball (0:X) s', 1 / 2 ≤ ‖χ t‖ ∧ ‖χ t‖ ≤ 2 := fun t ht =>
    hs₁' (by simpa [mem_ball] using ball_subset_ball (min_le_left _ _) ht)
  let F' : X → ℂ → ℂ := fun t x => F t x / χ t
  let P' : X × ℂ → ℂ := fun u => P (u.1, χ u.1 * u.2)
  have hF'_bdd : Bounded s' (4 * K) F' := by
    refine ⟨⟨hs', ?_, ?_, ?_, ?_, ?_⟩, by linarith [hF.large], ?_⟩
    · intro x hx
      exact ratio_diff ((hF.diff x hx).mono (ball_subset_ball (by linarith [min_le_right s₁ (s / 4)])))
        (hχ_diff.mono (ball_subset_ball (min_le_right _ _)))
        (fun t ht => hχ_ne t (ball_subset_ball (min_le_right _ _) ht))
    · intro t ht
      simp [F', hF.zero t (ball_subset_ball (by linarith [min_le_right s₁ (s / 4)]) ht)]
    · intro x hx
      simp [F', hχ0, hF.base x hx]
    · intro t ht x hx y hy heq
      have hn := hχ_ne t (ball_subset_ball (min_le_right _ _) ht)
      exact hF.inj t (ball_subset_ball (by linarith [min_le_right s₁ (s / 4)]) ht) hx hy
        ((div_left_inj₀ hn).mp heq)
    · intro t ht x hx y hy
      have ht4 : t ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht
      have hts : t ∈ ball (0:X) s := ball_subset_ball (by linarith) ht4
      unfold F'
      rw [map_div₀, div_mul_div_comm, hχ_unit t ht4, div_one]
      exact hF.pair t hts x hx y hy
    · intro t ht x hx
      have ht_b := hχ_b t ht
      have ht_s : t ∈ ball (0:X) s := ball_subset_ball (by linarith [min_le_right s₁ (s / 4)]) ht
      unfold F'
      rw [norm_div]
      have h1 : ‖F t x‖ ≤ K / 2 := hF.bound t ht_s x hx
      have h2 : (1 / 2 : ℝ) ≤ ‖χ t‖ := ht_b.1
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hF.large]
  have hP'_dom : MapsTo (fun u : X × ℂ => (u.1, χ u.1 * u.2))
      (motionDomain s' F') (motionDomain s F) := by
    rintro ⟨t, w⟩ ⟨ht, x, hx, hw⟩
    dsimp only at ht hw ⊢
    subst w
    have ht4 : t ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht
    exact ⟨ball_subset_ball (by linarith) ht4, x, hx, by
      dsimp only [F']; rw [mul_div_cancel₀ _ (hχ_ne t ht4)]⟩
  have hP'_diff : DifferentiableOn ℂ P' (motionDomain s' F') := by
    refine hP_diff.comp ?_ hP'_dom
    intro u hu
    have ht4 : u.1 ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) hu.1
    exact (differentiableAt_fst.prodMk
      (((hχ_diff.differentiableAt (isOpen_ball.mem_nhds ht4)).comp u differentiableAt_fst).mul
        differentiableAt_snd)).differentiableWithinAt
  have hP'_comm : ∀ t ∈ ball (0:X) s', ∀ x ∈ U, P' (t, F' t x) = H t (π x) := by
    intro t ht x hx
    have ht4 : t ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht
    dsimp only [P', F']
    rw [mul_div_cancel₀ _ (hχ_ne t ht4)]
    exact hP_comm t (ball_subset_ball (by linarith) ht4) x hx
  have hP'_deriv : ∀ t ∈ ball (0:X) s', ∀ w ∈ F' t '' U, deriv (fun z => P' (t, z)) w ≠ 0 := by
    rintro t ht w ⟨x, hx, rfl⟩
    have ht4 : t ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht
    have hts : t ∈ ball (0:X) s := ball_subset_ball (by linarith) ht4
    have hmem4 : (t, F t x) ∈ motionDomain (s / 4) F := ⟨ht4, x, hx, rfl⟩
    have hd : deriv (fun z => P' (t, z)) (F' t x) = deriv (fun z => P (t, z)) (F t x) * χ t := by
      have hPd_at : DifferentiableAt ℂ P (t, F t x) :=
        hP_diff.differentiableAt
          (Filter.mem_of_superset (hΩ_open.mem_nhds hmem4) fun u hu =>
            ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)
      have h1 : HasDerivAt (fun z : ℂ => P (t, z)) (deriv (fun z => P (t, z)) (F t x)) (F t x) :=
        (hPd_at.comp (F t x) ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => χ t * z) (χ t) (F' t x) := by
        simpa using (hasDerivAt_id (F' t x)).const_mul (χ t)
      have heq_pt : χ t * F' t x = F t x := mul_div_cancel₀ _ (hχ_ne t ht4)
      have h1' : HasDerivAt (fun z : ℂ => P (t, z)) (deriv (fun z => P (t, z)) (F t x)) (χ t * F' t x) :=
        heq_pt.symm ▸ h1
      have hc := h1'.comp (F' t x) h2
      have hcd := hc.deriv
      rw [show (fun z => P (t, z)) ∘ (fun z => χ t * z) = fun z => P' (t, z) from rfl] at hcd
      exact hcd
    rw [hd]
    exact mul_ne_zero (hP_deriv t hts _ ⟨x, hx, rfl⟩) (hχ_ne t ht4)
  have hP'_pos : ∀ t ∈ ball (0:X) s', star t = t →
      P' (t, 0) = H t (π 0) ∧
      deriv (fun z => P' (t, z)) 0 = (‖deriv (fun z => P' (t, z)) 0‖ : ℂ) := by
    intro t ht hst
    have ht4 : t ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht
    have hts : t ∈ ball (0:X) s := ball_subset_ball (by linarith) ht4
    have h0 : P' (t, 0) = H t (π 0) := by
      simpa [P', F', hF.zero t hts] using hP'_comm t ht 0 (mem_ball_self one_pos)
    refine ⟨h0, ?_⟩
    have hmem0 : (t, (0 : ℂ)) ∈ motionDomain (s / 4) F :=
      ⟨ht4, 0, mem_ball_self one_pos, hF.zero t hts⟩
    have hPd_at : DifferentiableAt ℂ P (t, (0 : ℂ)) :=
      hP_diff.differentiableAt
        (Filter.mem_of_superset (hΩ_open.mem_nhds hmem0)
          fun u hu => ⟨ball_subset_ball (by linarith) hu.1, hu.2⟩)
    have h1 : HasDerivAt (fun z : ℂ => P (t, z)) (a t) 0 :=
      (hPd_at.comp (0 : ℂ) ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => χ t * z) (χ t) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (χ t)
    have h1' : HasDerivAt (fun z : ℂ => P (t, z)) (a t) (χ t * 0) := by simpa using h1
    have hder : deriv (fun z => P' (t, z)) 0 = a t * χ t := by
      have hc := h1'.comp (0 : ℂ) h2
      have hcd := hc.deriv
      rw [show (fun z => P (t, z)) ∘ (fun z => χ t * z) = fun z => P' (t, z) from rfl] at hcd
      exact hcd
    rw [hder]
    have hsq : (a t * χ t) ^ 2 = ((‖a t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, hχ_sq t ht4]
      unfold q
      rw [hst, sq, mul_assoc, mul_div_cancel₀ _ (ha_ne t ht4),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖a t * χ t‖ = ‖a t‖ := by
      have := congrArg norm hsq
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
      nlinarith [norm_nonneg (a t * χ t), norm_nonneg (a t)]
    have hreal_slice : IsPreconnected {t' ∈ ball (0:X) s' | star t' = t'} := by
      refine Convex.isPreconnected ?_
      intro u hu v hv α β hα hβ hab
      refine ⟨(convex_ball (0:X) s') hu.1 hv.1 hα hβ hab, ?_⟩
      have hsu : star u = u := hu.2
      have hsv : star v = v := hv.2
      rw [star_add, star_smul, star_smul, star_trivial α, star_trivial β, hsu, hsv]
    let sgn : X → ℂ := fun t' => (a t' * χ t') / (‖a t'‖ : ℂ)
    have hsgn_cont : ContinuousOn sgn {t' ∈ ball (0:X) s' | star t' = t'} := by
      refine ((ha_diff.mono (ball_subset_ball (min_le_right _ _))).mul
        (hχ_diff.mono (ball_subset_ball (min_le_right _ _)))).continuousOn.mono
          (fun (_ : X) (hx : _ ∈ {t' ∈ ball (0:X) s' | star t' = t'}) => hx.1) |>.div
        (Complex.continuous_ofReal.continuousOn.comp
          ((ha_diff.mono (ball_subset_ball (min_le_right _ _))).continuousOn.norm.mono
            (fun (_ : X) (hx : _ ∈ {t' ∈ ball (0:X) s' | star t' = t'}) => hx.1)) (fun _ _ => mem_univ _))
        (fun t' ht' => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (ha_ne t' (ball_subset_ball (min_le_right _ _) ht'.1))))
    have hsgn_sq : ∀ t' ∈ {t' ∈ ball (0:X) s' | star t' = t'}, sgn t' ^ 2 = 1 := by
      intro t' ht'
      have ht'4 : t' ∈ ball (0:X) (s / 4) := ball_subset_ball (min_le_right _ _) ht'.1
      have hsq' : (a t' * χ t') ^ 2 = ((‖a t'‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, hχ_sq t' ht'4]
        unfold q
        rw [ht'.2, sq, mul_assoc, mul_div_cancel₀ _ (ha_ne t' ht'4),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      unfold sgn
      rw [div_pow, hsq', ← Complex.ofReal_pow, div_self]
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha_ne t' ht'4)))
    have hsgn_eq := sign_constant hreal_slice hsgn_cont hsgn_sq ⟨ht, hst⟩
      ⟨mem_ball_self hs', star_zero X⟩
    have hsgn0 : sgn 0 = 1 := by
      unfold sgn
      rw [hχ0, mul_one, ha0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ha_ne 0 (mem_ball_self hs4_pos)))
    rw [hsgn0] at hsgn_eq
    have hval := (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (ha_ne t ht4)))).mp hsgn_eq
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact ⟨s', hs', (min_le_right _ _).trans (by linarith), 4 * K, by linarith [hF.large],
    F', P', hF'_bdd, hP'_diff, hP'_comm, hP'_deriv, hP'_pos⟩

end Fiber
