module

public import Boundary12.CoverFamily
public import DegreeTools.RadialHarnack
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Chord logarithm continuity, sharp derivative bound from the imaginary part,
boundary distance continuation, and Lemma 4.2 (`eq:depthweak` and `eq:inward`). -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup
open scoped ComplexConjugate Topology

namespace FiberSetup

variable {p : ℕ}

/-! ### 1. Compact uniform interior-ball lemma -/

/-- On any compact subset `K` of the open annulus `{z | C.r₀ < ‖z‖ ∧ ‖z‖ < 1}`,
`C.w z` stays uniformly bounded away from the boundary of `C.G z 0`. -/
theorem CoverFamily.compact_dist_boundary {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : ∀ z ∈ K, C.r₀ < ‖z‖ ∧ ‖z‖ < 1) :
    ∃ m > 0, ∀ z ∈ K, ball (C.w z) m ⊆ C.G z 0 := by
  by_cases hne : K.Nonempty
  · have hloc : ∀ z₀ ∈ K, ∃ ρ > 0, ∃ δ > 0,
        ∀ z ∈ ball z₀ ρ, ball (C.w z) (δ / 2) ⊆ C.G z 0 := by
      intro z₀ hz₀
      obtain ⟨h1, h2⟩ := hK_sub z₀ hz₀
      obtain ⟨hz0_ne, hl0⟩ := C.hr₀_log z₀ h1 h2
      have hmem : (z₀, C.w z₀) ∈ {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ q.2 ∈ C.G q.1 0} :=
        ⟨hz0_ne, hl0, C.hw_mem z₀ h1 h2⟩
      obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.mp C.hdom_z_open (z₀, C.w z₀) hmem
      have hA_open : IsOpen {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hwc : ContinuousAt C.w z₀ :=
        C.hw_diff.continuousOn.continuousAt (hA_open.mem_nhds ⟨h1, h2⟩)
      obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.continuousAt_iff.mp hwc (δ / 2) (half_pos hδ)
      refine ⟨min ρ₁ δ, lt_min hρ₁ hδ, δ, hδ, fun z hz y hy => ?_⟩
      have hdz_δ : dist z z₀ < δ := (mem_ball.mp hz).trans_le (min_le_right _ _)
      have hdw : dist (C.w z) (C.w z₀) < δ / 2 :=
        hρ₁' ((mem_ball.mp hz).trans_le (min_le_left _ _))
      have hdy : dist y (C.w z₀) < δ :=
        (dist_triangle y (C.w z) (C.w z₀)).trans_lt (by linarith [mem_ball.mp hy])
      have hpair : (z, y) ∈ ball (z₀, C.w z₀) δ := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hdz_δ, hdy⟩
      exact (hδ' hpair).2.2
    choose ρ hρ δ hδ hsub using fun z : K => hloc z.1 z.2
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun z : K => ball z.1 (ρ z))
      (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hρ ⟨z, hz⟩)⟩)
    have hSne : S.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hne
      obtain ⟨z, hzS, _⟩ := mem_iUnion₂.mp (hS hz₀)
      exact ⟨z, hzS⟩
    let m := (S.image fun z => δ z / 2).min' (hSne.image _)
    have hm : 0 < m := by
      rw [Finset.lt_min'_iff]; intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact half_pos (hδ z)
    refine ⟨m, hm, fun z hz => ?_⟩
    obtain ⟨z₀, hz₀S, hzb⟩ := mem_iUnion₂.mp (hS hz)
    have hle : m ≤ δ z₀ / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz₀S)
    exact (ball_subset_ball hle).trans (hsub z₀ z hzb)
  · rw [not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, one_pos, fun _ h => h.elim⟩

/-- Corollary: if `ball p m ⊆ C.G z 0`, then `p` is at distance at least `m` from every
boundary point `C.F ζ (mkParam 0 z 0) ξ` (`ξ ∈ T`). -/
theorem CoverFamily.dist_boundary_le_of_ball_subset {V : Fin p → PairR} {c₀ : PairR}
    {i₀ : Fin p} {u : Row} (C : CoverFamily V c₀ i₀ u)
    {z y : ℂ} {m : ℝ} (hz : z ≠ 0) (hl : |Real.log ‖z‖| < 4 * C.s₀)
    (hball : ball y m ⊆ C.G z 0) {ξ : ℂ} (hξ : ξ ∈ T) :
    let ζ := ((‖z‖ : ℂ)⁻¹) * z
    m ≤ ‖y - C.F ζ (mkParam 0 z 0) ξ‖ := by
  intro ζ
  have hζ : ζ ∈ T := unitDir_mem_T hz
  have hθ : ζ * Complex.exp (Complex.I * (0 : ℝ)) = ((‖z‖ : ℂ)⁻¹) * z := by simp [ζ]
  have hmem_t : mkParam 0 z 0 ∈ ball (0 : Param p) (4 * C.s₀) := by
    rw [mem_ball_zero_iff]
    exact (mkParam_norm_le (a := (4 * C.s₀ - |Real.log ‖z‖|) / 2)
      (b := (4 * C.s₀ + |Real.log ‖z‖|) / 2) (c := 4 * C.s₀)
      (by simp; linarith) (by linarith) (fun _ => by simp; linarith [C.hs₀])).trans_le (by
      rw [max_le_iff]; constructor <;> linarith)
  have hGeq := C.hG_eq ζ hζ (mkParam 0 z 0) hmem_t
  rw [paramZ_mkParam hz hθ 0, paramE_mkParam] at hGeq
  by_contra! hlt
  have hin : C.F ζ (mkParam 0 z 0) ξ ∈ C.G z 0 := hball (by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt)
  rw [hGeq] at hin
  obtain ⟨x, hxU, heq⟩ := hin
  have hxeq := (C.hF ζ hζ).inj (mkParam 0 z 0) hmem_t (ball_subset_closedBall hxU)
    (sphere_subset_closedBall hξ) heq
  have hxlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hxU
  rw [hxeq, mem_sphere_zero_iff_norm.mp hξ] at hxlt
  exact lt_irrefl 1 hxlt

/-! ### 2. Chord logarithm uniqueness and joint continuity -/

/-- A continuous logarithm of `1` on `[0, 1]` vanishing at `0` is identically `0`. -/
theorem exp_eq_const_zero {g : unitInterval → ℂ} (hc : Continuous g) (h0 : g 0 = 0)
    (hexp : ∀ u : unitInterval, Complex.exp (g u) = 1) : ∀ u : unitInterval, g u = 0 := by
  let S : Set unitInterval := {u | g u = 0}
  have hS_eq : S = {u | ‖g u‖ < 1} := by
    ext u; simp only [S, mem_ofPred_eq]
    constructor
    · intro h; simp [h]
    · intro hlt
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp u)
      by_cases hk0 : k = 0
      · simp [hk, hk0]
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          exact_mod_cast this
        have hge : 1 ≤ ‖g u‖ := by
          rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          nlinarith [Real.two_le_pi]
        linarith
  have hopen : IsOpen S := hS_eq ▸ isOpen_lt hc.norm continuous_const
  have hclosed : IsClosed S := isClosed_eq hc continuous_const
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  have hS_univ : S = univ := hclopen.eq_univ ⟨0, h0⟩
  intro u; change u ∈ S; rw [hS_univ]; trivial

/-- Choice of the chord logarithm `A_t(x, y)` from `Bounded.chord`. -/
def chordLog {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) : X → ℂ :=
  Classical.choose (h.chord hx hy hn)

theorem chordLog_spec {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) :
    DifferentiableOn ℂ (chordLog h hx hy hn) (ball (0 : X) r) ∧
    chordLog h hx hy hn 0 = 0 ∧
    (∀ t ∈ ball (0 : X) r, Complex.exp (chordLog h hx hy hn t) = (F t x - F t y) / (x - y)) ∧
    ∀ t ∈ ball (0 : X) r, ‖chordLog h hx hy hn t‖ ≤ 2 * Real.log (K / ‖x - y‖) * ‖t‖ / (r - ‖t‖) :=
  Classical.choose_spec (h.chord hx hy hn)

open scoped Classical in
/-- Joint continuity of `(t, x) ↦ chordLog h hx hξ t` on `ball 0 (r / 4) ×ˢ U` for fixed `ξ ∈ T`. -/
theorem chordLog_continuousAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F) {ξ : ℂ} (hξ : ξ ∈ T)
    {t₀ : X} (ht₀ : t₀ ∈ ball (0 : X) (r / 4)) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ContinuousAt (fun q : X × ℂ =>
      if hx : q.2 ∈ U then
        chordLog h (ball_subset_closedBall hx) (sphere_subset_closedBall hξ)
          (fun he => (mem_ball_zero_iff.mp hx).ne (by rw [he, mem_sphere_zero_iff_norm.mp hξ])) q.1
      else 0) (t₀, x₀) := by
  classical
  have hne : ∀ {x : ℂ}, x ∈ U → x ≠ ξ := fun hx he =>
    (mem_ball_zero_iff.mp hx).ne (by rw [he, mem_sphere_zero_iff_norm.mp hξ])
  let g : X × ℂ → ℂ := fun q => (F q.1 q.2 - F q.1 ξ) / (q.2 - ξ)
  have hg_cont : ContinuousOn g (closedBall (0 : X) (r / 4) ×ˢ U) := by
    have h1 : ContinuousOn (fun q : X × ℂ => F q.1 q.2) (closedBall (0 : X) (r / 4) ×ˢ U) :=
      h.continuousOn_joint.mono (prod_mono Subset.rfl ball_subset_closedBall)
    have h2 : ContinuousOn (fun q : X × ℂ => F q.1 ξ) (closedBall (0 : X) (r / 4) ×ˢ U) :=
      h.continuousOn_joint.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun q hq => ⟨hq.1, sphere_subset_closedBall hξ⟩
    exact (h1.sub h2).div (continuous_snd.sub continuous_const).continuousOn
      fun q hq => sub_ne_zero.mpr (hne hq.2)
  have hg_ne : ∀ q ∈ closedBall (0 : X) (r / 4) ×ˢ U, g q ≠ 0 := fun q hq =>
    div_ne_zero (sub_ne_zero.mpr fun he =>
      hne hq.2 (h.inj q.1 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq.1).trans_lt
        (by linarith [h.pos]))) (ball_subset_closedBall hq.2) (sphere_subset_closedBall hξ) he))
      (sub_ne_zero.mpr (hne hq.2))
  let qmap : unitInterval × (X × ℂ) → ℂ := fun p =>
    g ((p.1.1 : ℝ) • p.2.1, p.2.2) / g ((p.1.1 : ℝ) • t₀, x₀)
  have hseg_mem : ∀ (u : unitInterval) {t : X}, t ∈ ball (0 : X) (r / 4) →
      (u.1 : ℝ) • t ∈ ball (0 : X) (r / 4) := fun u {t} ht => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg u.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.2.2).trans_lt (mem_ball_zero_iff.mp ht)
  have hq_cont : ContinuousOn qmap (univ ×ˢ (ball (0 : X) (r / 4) ×ˢ U)) := by
    have h1 : ContinuousOn (fun p : unitInterval × (X × ℂ) => g ((p.1.1 : ℝ) • p.2.1, p.2.2))
        (univ ×ˢ (ball (0 : X) (r / 4) ×ˢ U)) :=
      hg_cont.comp ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_fst.comp continuous_snd) |>.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p hp => ⟨ball_subset_closedBall (hseg_mem p.1 hp.2.1), hp.2.2⟩
    have h2 : ContinuousOn (fun p : unitInterval × (X × ℂ) => g ((p.1.1 : ℝ) • t₀, x₀))
        (univ ×ˢ (ball (0 : X) (r / 4) ×ˢ U)) :=
      hg_cont.comp (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
        continuous_const).continuousOn
        fun p _ => ⟨ball_subset_closedBall (hseg_mem p.1 ht₀), hx₀⟩
    exact h1.div h2 fun p _ => hg_ne _ ⟨ball_subset_closedBall (hseg_mem p.1 ht₀), hx₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hq_one : ∀ u : unitInterval, qmap (u, (t₀, x₀)) = 1 := fun u =>
    div_self (hg_ne _ ⟨ball_subset_closedBall (hseg_mem u ht₀), hx₀⟩)
  -- Tube lemma on compact `unitInterval` to keep `‖qmap (u, (t, x)) - 1‖ < min (1/2) (ε/2)`.
  let η := min (1 / 2 : ℝ) (ε / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hε)
  have htube : ∃ δ > 0, ∀ t ∈ ball t₀ δ, ∀ x ∈ ball x₀ δ,
      t ∈ ball (0 : X) (r / 4) ∧ x ∈ U ∧ ∀ u : unitInterval, ‖qmap (u, (t, x)) - 1‖ < η := by
    have hopen_q : IsOpen {p : unitInterval × (X × ℂ) |
        p.2 ∈ ball (0 : X) (r / 4) ×ˢ U ∧ ‖qmap p - 1‖ < η} := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, t, x⟩ ⟨htx, hlt⟩
      have hopen_base : IsOpen ((univ : Set unitInterval) ×ˢ (ball (0 : X) (r / 4) ×ˢ U)) :=
        isOpen_univ.prod (isOpen_ball.prod isOpen_ball)
      have hc : ContinuousAt (fun p => ‖qmap p - 1‖) (u, (t, x)) :=
        ((hq_cont.continuousAt (hopen_base.mem_nhds ⟨mem_univ u, htx⟩)).sub continuousAt_const).norm
      filter_upwards [hopen_base.mem_nhds ⟨mem_univ u, htx⟩, hc.eventually (gt_mem_nhds hlt)] with p hp hpl
      exact ⟨hp.2, hpl⟩
    have hcov : ∀ u : unitInterval, ∃ γ > 0,
        ball u γ ×ˢ ball (t₀, x₀) γ ⊆
          {p : unitInterval × (X × ℂ) | p.2 ∈ ball (0 : X) (r / 4) ×ˢ U ∧ ‖qmap p - 1‖ < η} := by
      intro u
      have hmem : (u, (t₀, x₀)) ∈ {p : unitInterval × (X × ℂ) |
          p.2 ∈ ball (0 : X) (r / 4) ×ˢ U ∧ ‖qmap p - 1‖ < η} :=
        ⟨⟨ht₀, hx₀⟩, by rw [hq_one u, sub_self, norm_zero]; exact hη⟩
      obtain ⟨γ, hγ, hγ'⟩ := Metric.isOpen_iff.mp hopen_q (u, (t₀, x₀)) hmem
      exact ⟨γ, hγ, fun p hp => hγ' (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hp.1, hp.2⟩)⟩
    choose γ hγ hγ' using hcov
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun u : unitInterval => ball u (γ u))
      (fun _ => isOpen_ball) (fun u _ => mem_iUnion.mpr ⟨u, mem_ball_self (hγ u)⟩)
    have hSne : S.Nonempty := by
      obtain ⟨u, huS, _⟩ := mem_iUnion₂.mp (hS (mem_univ 0))
      exact ⟨u, huS⟩
    let δ := (S.image γ).min' (hSne.image _)
    have hδ : 0 < δ := by
      rw [Finset.lt_min'_iff]; intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact hγ u
    refine ⟨δ, hδ, fun t ht x hx => ?_⟩
    obtain ⟨u₀, hu₀S, hu₀b⟩ := mem_iUnion₂.mp (hS (mem_univ 0))
    have hδ_le : δ ≤ γ u₀ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu₀S)
    have htx0 := (hγ' u₀ (a := (0, (t, x))) ⟨hu₀b, by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp ht).trans_le hδ_le, (mem_ball.mp hx).trans_le hδ_le⟩⟩).1
    refine ⟨htx0.1, htx0.2, fun u => ?_⟩
    obtain ⟨u₁, hu₁S, hu₁b⟩ := mem_iUnion₂.mp (hS (mem_univ u))
    have hδ_le1 : δ ≤ γ u₁ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu₁S)
    exact (hγ' u₁ (a := (u, (t, x))) ⟨hu₁b, by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp ht).trans_le hδ_le1, (mem_ball.mp hx).trans_le hδ_le1⟩⟩).2
  obtain ⟨δ, hδ, hδ'⟩ := htube
  refine ⟨δ, hδ, fun ⟨t, x⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨ht, hx, hq_lt⟩ := hδ' t hdist.1 x hdist.2
  rw [dite_eq_left hx, dite_eq_left hx₀]
  have hsp1 := chordLog_spec h (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne hx)
  have hsp0 := chordLog_spec h (ball_subset_closedBall hx₀) (sphere_subset_closedBall hξ) (hne hx₀)
  let diff : unitInterval → ℂ := fun u =>
    chordLog h (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne hx) (u.1 • t) -
    chordLog h (ball_subset_closedBall hx₀) (sphere_subset_closedBall hξ) (hne hx₀) (u.1 • t₀) -
    Complex.log (qmap (u, (t, x)))
  have hseg_r : ∀ (u : unitInterval) {s : X}, s ∈ ball (0 : X) (r / 4) → s ∈ ball (0 : X) r →
      u.1 • s ∈ ball (0 : X) r := fun u {s} hs _ =>
    ball_subset_ball (by linarith [h.pos] : r / 4 ≤ r) (hseg_mem u hs)
  have hslit : ∀ u : unitInterval, qmap (u, (t, x)) ∈ Complex.slitPlane := fun u => by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : |(qmap (u, (t, x)) - 1).re| < 1 / 2 :=
      (Complex.abs_re_le_norm _).trans_lt ((hq_lt u).trans_le (min_le_left _ _))
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_lt.mp hre).1]
  have hdiff_cont : Continuous diff := by
    have hc1 : Continuous (fun u : unitInterval =>
        chordLog h (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne hx) (u.1 • t)) :=
      hsp1.1.continuousOn.comp_continuous (continuous_subtype_val.smul continuous_const)
        fun u => ball_subset_ball (by linarith [h.pos]) (hseg_mem u ht)
    have hc2 : Continuous (fun u : unitInterval =>
        chordLog h (ball_subset_closedBall hx₀) (sphere_subset_closedBall hξ) (hne hx₀) (u.1 • t₀)) :=
      hsp0.1.continuousOn.comp_continuous (continuous_subtype_val.smul continuous_const)
        fun u => ball_subset_ball (by linarith [h.pos]) (hseg_mem u ht₀)
    have hc3 : Continuous (fun u : unitInterval => Complex.log (qmap (u, (t, x)))) :=
      (hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun u => ⟨mem_univ u, ht, hx⟩).clog fun u => hslit u
    exact (hc1.sub hc2).sub hc3
  have hdiff_0 : diff 0 = 0 := by
    have hq0 : qmap (0, (t, x)) = 1 := by
      simp [qmap, g, h.base _ (ball_subset_closedBall hx), h.base _ (ball_subset_closedBall hx₀),
        h.base _ (sphere_subset_closedBall hξ), div_self (sub_ne_zero.mpr (hne hx)),
        div_self (sub_ne_zero.mpr (hne hx₀))]
    simp [diff, hsp1.2.1, hsp0.2.1, hq0]
  have hdiff_exp : ∀ u : unitInterval, Complex.exp (diff u) = 1 := fun u => by
    have ht_u : u.1 • t ∈ ball (0 : X) r := ball_subset_ball (by linarith [h.pos]) (hseg_mem u ht)
    have ht0_u : u.1 • t₀ ∈ ball (0 : X) r := ball_subset_ball (by linarith [h.pos]) (hseg_mem u ht₀)
    have hq_ne : qmap (u, (t, x)) ≠ 0 := Complex.slitPlane_ne_zero (hslit u)
    dsimp only [diff]
    rw [Complex.exp_sub, Complex.exp_sub, hsp1.2.2.1 _ ht_u, hsp0.2.2.1 _ ht0_u,
      Complex.exp_log hq_ne]
    exact div_self hq_ne
  have hdiff_1 : diff 1 = 0 := exp_eq_const_zero hdiff_cont hdiff_0 hdiff_exp 1
  have heq : chordLog h (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne hx) t -
      chordLog h (ball_subset_closedBall hx₀) (sphere_subset_closedBall hξ) (hne hx₀) t₀ =
      Complex.log (qmap (1, (t, x))) := by
    dsimp only [diff] at hdiff_1
    simp only [Set.Icc.coe_one, one_smul] at hdiff_1
    exact sub_eq_zero.mp hdiff_1
  rw [dist_eq_norm, heq]
  -- Bound `‖Complex.log w‖ ≤ 2 * ‖w - 1‖` for `‖w - 1‖ ≤ 1 / 2`.
  have hlog_bnd : ∀ w : ℂ, ‖w - 1‖ ≤ 1 / 2 → ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := fun w hw => by
    have hsub_slit : ∀ u ∈ closedBall (1 : ℂ) (1 / 2), u ∈ Complex.slitPlane := fun u hu => by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |(u - 1).re| ≤ 1 / 2 :=
        (Complex.abs_re_le_norm _).trans (by simpa [mem_closedBall, dist_eq_norm] using hu)
      rw [Complex.sub_re, Complex.one_re] at hre
      linarith [(abs_le.mp hre).1]
    have hderiv_bnd : ∀ u ∈ closedBall (1 : ℂ) (1 / 2), ‖deriv Complex.log u‖ ≤ 2 := fun u hu => by
      rw [(Complex.hasDerivAt_log (hsub_slit u hu)).deriv, norm_inv]
      have hge : 1 / 2 ≤ ‖u‖ := by
        have h1 : ‖u - 1‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hu
        have htri := norm_add_le u (1 - u)
        rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
        linarith
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    have hmvt := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (Complex.hasDerivAt_log (hsub_slit u hu)).differentiableAt)
      hderiv_bnd (mem_closedBall_self (by norm_num))
      (by simpa [mem_closedBall, dist_eq_norm] using hw)
    simpa [Complex.log_one] using hmvt
  have h1_lt : ‖qmap (1, (t, x)) - 1‖ < η := hq_lt 1
  calc ‖Complex.log (qmap (1, (t, x)))‖
      ≤ 2 * ‖qmap (1, (t, x)) - 1‖ := hlog_bnd _ (h1_lt.le.trans (min_le_left _ _))
    _ < 2 * η := by linarith
    _ ≤ ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]

/-- Elementary bound `‖Complex.log w‖ ≤ 2 * ‖w - 1‖` for `‖w - 1‖ ≤ 1 / 2`. -/
theorem norm_log_le_two_mul_norm_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
  have hsub_slit : ∀ u ∈ closedBall (1 : ℂ) (1 / 2), u ∈ Complex.slitPlane := fun u hu => by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : |(u - 1).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans (by simpa [mem_closedBall, dist_eq_norm] using hu)
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  have hderiv_bnd : ∀ u ∈ closedBall (1 : ℂ) (1 / 2), ‖deriv Complex.log u‖ ≤ 2 := fun u hu => by
    rw [(Complex.hasDerivAt_log (hsub_slit u hu)).deriv, norm_inv]
    have hge : 1 / 2 ≤ ‖u‖ := by
      have h1 : ‖u - 1‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hu
      have htri := norm_add_le u (1 - u)
      rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
      linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    exact (inv_le_iff_one_le_mul₀ hu_pos).mpr (by linarith)
  have hmvt := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (Complex.hasDerivAt_log (hsub_slit u hu)).differentiableAt)
    hderiv_bnd (mem_closedBall_self (by norm_num))
    (by simpa [mem_closedBall, dist_eq_norm] using hw)
  simpa [Complex.log_one] using hmvt

/-! ### 3. Sharp derivative bound from the imaginary part -/

/-- If `g` is continuous on `closedBall c ρ`, holomorphic on `ball c ρ`, and satisfies
`|(g (c + ρ e^{iθ})).im| ≤ M` on the boundary circle, then `‖deriv g c‖ ≤ 2 * M / ρ`. -/
theorem deriv_norm_le_of_im_bound {g : ℂ → ℂ} {c : ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (_hM : 0 ≤ M)
    (hc : ContinuousOn g (closedBall c ρ))
    (hd : ∀ z ∈ ball c ρ, DifferentiableAt ℂ g z)
    (him : ∀ θ : ℝ, |(g (circleMap c ρ θ)).im| ≤ M) :
    ‖deriv g c‖ ≤ 2 * M / ρ := by
  have hci : CircleIntegrable g c ρ :=
    (hc.mono sphere_subset_closedBall).circleIntegrable hρ.le
  have hnot_s : c ∉ sphere c |ρ| := by rw [abs_of_pos hρ, mem_sphere, dist_self]; linarith
  -- Cauchy formula for `deriv g c`.
  have hder_eq : deriv g c = (2 * Real.pi * Complex.I)⁻¹ * ∮ u in C(c, ρ), (u - c) ^ (-2 : ℤ) • g u := by
    have hd_cauchy := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hnot_s).const_mul
      ((2 * Real.pi * Complex.I)⁻¹)
    have hev : g =ᶠ[𝓝 c] fun w => (2 * Real.pi * Complex.I)⁻¹ * ∮ u in C(c, ρ), (u - w)⁻¹ • g u := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
      have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hw hc (fun u hu => hd u hu.1)
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [h, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    exact (hd_cauchy.congr_of_eventuallyEq hev).deriv
  -- Rewrite the Cauchy derivative integral as `(2πρ)⁻¹ ∫_0^{2π} g(c + ρe^{iθ}) e^{-iθ} dθ`.
  have hpos_int : deriv g c = (2 * Real.pi * ρ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap c ρ θ) * Complex.exp (-Complex.I * θ) := by
    rw [hder_eq]; unfold circleIntegral
    have heq_f : ∀ θ : ℝ, deriv (circleMap c ρ) θ • ((circleMap c ρ θ - c) ^ (-2 : ℤ) • g (circleMap c ρ θ)) =
        (Complex.I / (ρ : ℂ)) * (g (circleMap c ρ θ) * Complex.exp (-Complex.I * θ)) := fun θ => by
      rw [deriv_circleMap, circleMap_sub_center]
      simp only [smul_eq_mul, circleMap, zero_add]
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [show (-(Complex.I) * (θ : ℂ)) = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg,
        show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
      field_simp [hρc, hexp]
    simp_rw [heq_f, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp [hρc, hpi, hI]
  -- Cauchy-Goursat gives `∫_0^{2π} g(c + ρe^{iθ}) e^{iθ} dθ = 0`.
  have hzero_int : (∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap c ρ θ) * Complex.exp (Complex.I * θ)) = 0 := by
    have hz := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
      (s := ∅) countable_empty hc (fun u hu => hd u hu.1)
    unfold circleIntegral at hz
    have heq_z : ∀ θ : ℝ, deriv (circleMap c ρ) θ • g (circleMap c ρ θ) =
        ((ρ : ℂ) * Complex.I) * (g (circleMap c ρ θ) * Complex.exp (Complex.I * θ)) := fun θ => by
      rw [deriv_circleMap]; simp only [smul_eq_mul, circleMap, zero_add]
      rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]; ring
    simp_rw [heq_z, intervalIntegral.integral_const_mul] at hz
    have hne : (ρ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') Complex.I_ne_zero
    exact (mul_eq_zero.mp hz).resolve_left hne
  -- Conjugating gives `∫_0^{2π} conj (g(c + ρe^{iθ})) e^{-iθ} dθ = 0`.
  have hconj_int : (∫ θ in (0 : ℝ)..2 * Real.pi,
      conj (g (circleMap c ρ θ)) * Complex.exp (-Complex.I * θ)) = 0 := by
    have hc_eq := congrArg conj hzero_int
    rw [map_zero, ← intervalIntegral.intervalIntegral_conj] at hc_eq
    refine hc_eq.symm.trans ?_ |> Eq.symm
    congr 1; ext θ
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  -- Subtract to replace `g` with `2i Im g`.
  have hint1 : IntervalIntegrable (fun θ => g (circleMap c ρ θ) * Complex.exp (-Complex.I * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by
      exact (hc.comp_continuous (continuous_circleMap c ρ) fun θ =>
        sphere_subset_closedBall (by
          rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ])).mul
        (by fun_prop)) 0 (2 * Real.pi))
  have hint2 : IntervalIntegrable (fun θ => conj (g (circleMap c ρ θ)) * Complex.exp (-Complex.I * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by
      exact (Complex.continuous_conj.comp_continuousOn hc |>.comp_continuous (continuous_circleMap c ρ)
        fun θ => sphere_subset_closedBall (by
          rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ])).mul
        (by fun_prop)) 0 (2 * Real.pi))
  have him_int : deriv g c = (2 * Real.pi * ρ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (2 * Complex.I * ((g (circleMap c ρ θ)).im : ℂ)) * Complex.exp (-Complex.I * θ) := by
    rw [hpos_int, ← sub_zero (∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap c ρ θ) * Complex.exp (-Complex.I * θ)),
      ← hconj_int, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; congr 1; ext θ
    rw [← sub_mul, Complex.sub_conj]; push_cast; ring
  rw [him_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hbnd : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Complex.I * ((g (circleMap c ρ θ)).im : ℂ)) * Complex.exp (-Complex.I * θ)‖ ≤
      (2 * M) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith [him θ]
  rw [sub_zero, abs_of_pos (by positivity)] at hbnd
  have hpi : 0 < 2 * Real.pi * ρ := by positivity
  calc (2 * Real.pi * ρ)⁻¹ *
        ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (2 * Complex.I * ((g (circleMap c ρ θ)).im : ℂ)) * Complex.exp (-Complex.I * θ)‖
      ≤ (2 * Real.pi * ρ)⁻¹ * ((2 * M) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hpi.le)
    _ = 2 * M / ρ := by field_simp [Real.pi_ne_zero, hρ.ne']

/-! ### 4. Boundary distance inclusion and segment continuation -/

/-- If `p ∈ F t '' U` and `p` is at distance at least `R` from every boundary point
`F t ξ` (`ξ ∈ T`), then `ball p R ⊆ F t '' U`. -/
theorem ball_subset_image_of_dist_boundary {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {t : X} (ht : ‖t‖ ≤ r / 4) {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ F t '' U) (hdist : ∀ ξ ∈ T, R ≤ ‖p - F t ξ‖) :
    ball p R ⊆ F t '' U := by
  have hopen : IsOpen (F t '' U) := h.isOpen_image_U ht
  have hcont_t : ContinuousOn (F t) E :=
    h.continuousOn_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨mem_closedBall_zero_iff.mpr ht, hx⟩
  have hclosed_E : IsClosed (F t '' E) := (isCompact_closedBall (0 : ℂ) 1 |>.image_of_continuousOn hcont_t).isClosed
  have hsub_EU : F t '' U ⊆ F t '' E := image_mono ball_subset_closedBall
  have hcl_diff : F t '' E \ F t '' U ⊆ F t '' T := by
    rintro w ⟨⟨x, hxE, rfl⟩, hnot⟩
    refine ⟨x, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact (mem_closedBall_zero_iff.mp hxE).eq_or_lt.resolve_right
      (fun hlt => hnot ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩)
  let S : Set (ball p R) := {w | w.1 ∈ F t '' U}
  have hS_open : IsOpen S := hopen.preimage continuous_subtype_val
  have hS_eq : S = {w : ball p R | w.1 ∈ F t '' E} := by
    ext w; simp only [S, mem_ofPred_eq]
    refine ⟨fun hw => hsub_EU hw, fun hwE => ?_⟩
    by_contra hnot
    obtain ⟨ξ, hξ, hξ_eq⟩ := hcl_diff ⟨hwE, hnot⟩
    have hlt : ‖p - w.1‖ < R := by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp w.2
    rw [← hξ_eq] at hlt
    linarith [hdist ξ hξ]
  have hS_closed : IsClosed S := hS_eq ▸ hclosed_E.preimage continuous_subtype_val
  have : PreconnectedSpace (ball p R) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball p R).isPreconnected
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨p, mem_ball_self hR⟩, hp⟩
  intro w hw
  change (⟨w, hw⟩ : ball p R) ∈ S
  rw [hS_univ]; trivial

/-- If `p ∈ F t₀ '' U` and the boundary `F (seg τ) '' T` never hits `p` along the
segment connecting `t₀` and `t₁` inside `ball 0 (r / 4)`, then `p ∈ F t₁ '' U`. -/
theorem mem_image_of_segment_avoids_boundary {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {t₀ t₁ : X} (ht₀ : t₀ ∈ ball (0 : X) (r / 4)) (ht₁ : t₁ ∈ ball (0 : X) (r / 4))
    {p : ℂ} (hp : p ∈ F t₀ '' U)
    (havoid : ∀ τ : unitInterval, ∀ ξ ∈ T,
      p ≠ F (((1 - τ.1 : ℝ) : ℂ) • t₀ + (τ.1 : ℂ) • t₁) ξ) :
    p ∈ F t₁ '' U := by
  let seg : unitInterval → X := fun τ => ((1 - τ.1 : ℝ) : ℂ) • t₀ + (τ.1 : ℂ) • t₁
  have hseg_cont : Continuous seg :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const).add
    ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  have hseg_ball : ∀ τ : unitInterval, seg τ ∈ ball (0 : X) (r / 4) := fun τ => by
    rw [mem_ball_zero_iff]
    calc ‖((1 - τ.1 : ℝ) : ℂ) • t₀ + (τ.1 : ℂ) • t₁‖
        ≤ ‖((1 - τ.1 : ℝ) : ℂ) • t₀‖ + ‖(τ.1 : ℂ) • t₁‖ := norm_add_le _ _
      _ = (1 - τ.1) * ‖t₀‖ + τ.1 * ‖t₁‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2), Real.norm_of_nonneg τ.2.1]
      _ < (1 - τ.1) * (r / 4) + τ.1 * (r / 4) := by
          have h0 : ‖t₀‖ < r / 4 := mem_ball_zero_iff.mp ht₀
          have h1 : ‖t₁‖ < r / 4 := mem_ball_zero_iff.mp ht₁
          by_cases hτ : τ.1 = 0
          · simp [hτ, h0]
          · have hpos : 0 < τ.1 := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
            have := mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr τ.2.2)
            have := mul_lt_mul_of_pos_left h1 hpos
            linarith
      _ = r / 4 := by ring
  let S : Set unitInterval := {τ | p ∈ F (seg τ) '' U}
  have hS_open : IsOpen S := by
    have hpre : S = (fun τ : unitInterval => (seg τ, p)) ⁻¹' motionDomain (r / 4) F := by
      ext τ; exact ⟨fun hp' => ⟨hseg_ball τ, hp'⟩, fun hp' => hp'.2⟩
    rw [hpre]
    exact h.isOpen_motionDomain.preimage (hseg_cont.prodMk continuous_const)
  have hS_eq : S = {τ : unitInterval | p ∈ F (seg τ) '' E} := by
    ext τ; simp only [S, mem_ofPred_eq]
    refine ⟨fun hτ => image_mono ball_subset_closedBall hτ, fun ⟨x, hxE, hfx⟩ => ?_⟩
    rcases (mem_closedBall_zero_iff.mp hxE).lt_or_eq with hlt | heq
    · exact ⟨x, mem_ball_zero_iff.mpr hlt, hfx⟩
    · exact (havoid τ x (mem_sphere_zero_iff_norm.mpr heq) hfx.symm).elim
  have hS_closed : IsClosed S := by
    rw [hS_eq, ← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun τ₀ hτ₀ => ?_
    have hcont_seg : ContinuousOn (fun q : unitInterval × ℂ => ‖F (seg q.1) q.2 - p‖) (univ ×ˢ E) :=
      ((h.continuousOn_joint.comp (hseg_cont.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        fun (q : unitInterval × ℂ) (hq : q ∈ univ ×ˢ E) =>
          ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hseg_ball q.1)).le, hq.2⟩).sub
        continuousOn_const).norm
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
      (hcont_seg.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨mem_univ τ₀, hx⟩)
    have hpos : 0 < ‖F (seg τ₀) x₀ - p‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hτ₀ ⟨x₀, hx₀, heq⟩)
    have htube : ∀ x ∈ E, ∃ γ > 0, ∀ τ ∈ ball τ₀ γ, ∀ y ∈ ball x γ ∩ E,
        0 < ‖F (seg τ) y - p‖ := fun x hx => by
      have hc : ContinuousWithinAt (fun q : unitInterval × ℂ => ‖F (seg q.1) q.2 - p‖)
          (univ ×ˢ E) (τ₀, x) := hcont_seg.continuousWithinAt ⟨mem_univ τ₀, hx⟩
      have hge : ‖F (seg τ₀) x₀ - p‖ ≤ ‖F (seg τ₀) x - p‖ := hmin hx
      obtain ⟨γ, hγ, hγ'⟩ := Metric.continuousWithinAt_iff.mp hc (‖F (seg τ₀) x₀ - p‖ / 2) (half_pos hpos)
      refine ⟨γ, hγ, fun τ hτ y ⟨hy, hyE⟩ => ?_⟩
      have hd := hγ' (x := (τ, y)) ⟨mem_univ τ, hyE⟩ (by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.mp hτ, mem_ball.mp hy⟩)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    choose γ hγ hγ' using fun x : E => htube x.1 x.2
    obtain ⟨Tfin, hTfin⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover
      (fun x : E => ball x.1 (γ x)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hγ ⟨x, hx⟩)⟩)
    have hTne : Tfin.Nonempty := by
      obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hTfin (mem_closedBall_self zero_le_one))
      exact ⟨x, hx⟩
    let δ := (Tfin.image γ).min' (hTne.image _)
    have hδ : 0 < δ := by
      rw [Finset.lt_min'_iff]; intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact hγ x
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun τ hτ ⟨x, hxE, hfx⟩ => ?_
    obtain ⟨x₁, hx₁, hxb⟩ := mem_iUnion₂.mp (hTfin hxE)
    have hlt := hγ' x₁ τ (ball_subset_ball (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx₁)) hτ) x ⟨hxb, hxE⟩
    rw [hfx, sub_self, norm_zero] at hlt
    exact lt_irrefl 0 hlt
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, by simpa [S, seg] using hp⟩
  have h1 : (1 : unitInterval) ∈ S := hS_univ ▸ mem_univ 1
  simpa [S, seg] using h1

/-! ### 5. Helper: `tzOf` for radial/local parameterizations -/

/-- Holomorphic parameter map `(z ↦ (-I * log (z / ζ), 0, ...))` for a chart centered at `ζ ∈ T`. -/
def tzOf (ζ z : ℂ) : Param p := fun k =>
  if k.val = 0 then -Complex.I * Complex.log (z / ζ) else 0

theorem paramE_tzOf (ζ z : ℂ) : paramE (tzOf (p := p) ζ z) = 0 := by
  ext i <;> simp [paramE, tzOf]

theorem paramZ_tzOf {ζ z : ℂ} (hζ : ζ ≠ 0) (hz : z ≠ 0) : paramZ ζ (tzOf (p := p) ζ z) = z := by
  unfold paramZ tzOf
  simp only [Fin.val_zero, ↓reduceIte,
    show Complex.I * (-Complex.I * Complex.log (z / ζ)) = Complex.log (z / ζ) by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  rw [Complex.exp_log (div_ne_zero hz hζ), mul_div_cancel₀ _ hζ]

theorem tzOf_eq_mkParam {ζ z : ℂ} (_hζ : ‖ζ‖ = 1) (hz : z ≠ 0)
    (hdir : ζ = ((‖z‖ : ℂ)⁻¹) * z) :
    tzOf (p := p) ζ z = mkParam 0 z 0 := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hdiv : z / ζ = (‖z‖ : ℂ) := by rw [hdir]; field_simp [hz, hnz]
  ext k; unfold tzOf mkParam
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, ↓reduceDIte, hdiv, ← Complex.ofReal_log (norm_nonneg z),
      Complex.ofReal_zero, zero_sub]
    ring
  · simp only [hk, ↓reduceIte, ↓reduceDIte]; split_ifs <;> rfl

theorem tzOf_norm_le {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hd : ‖z - ζ‖ ≤ 1 / 2) :
    ‖tzOf (p := p) ζ z‖ ≤ 2 * ‖z - ζ‖ := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hd1 : ‖z / ζ - 1‖ ≤ 1 / 2 := by
    rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp [hζ_ne], norm_div, hζ, div_one]; exact hd
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  unfold tzOf
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_log_le_two_mul_norm_sub_one hd1).trans_eq (by
      rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp [hζ_ne], norm_div, hζ, div_one])
  · simp only [hk, ↓reduceIte, norm_zero]; positivity

theorem tzOf_continuousAt {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hd : ‖z - ζ‖ ≤ 1 / 2) :
    ContinuousAt (tzOf (p := p) ζ) z := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hslit : z / ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : |(z / ζ - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans (by
      rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp [hζ_ne], norm_div, hζ, div_one]; exact hd)
    rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
  rw [continuousAt_pi]
  intro k; unfold tzOf
  split_ifs
  · exact (((continuousAt_id.div_const ζ).clog hslit).const_mul (-Complex.I))
  · exact continuousAt_const

/-! ### 6. Lemma 4.2: Weak depth bound (`eq:depthweak`) and inward displacement (`eq:inward`) -/

/-- **Lemma 4.2, Step 1 (`eq:depthweak`)**: Near `T` inside `D`, `C.w z` stays at distance
at least `c * (1 - ‖z‖) ^ L` from the boundary of `C.G z 0`. -/
theorem inward_depth_weak {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) :
    ∃ c > 0, ∃ L : ℝ, 0 < L ∧ ∃ r₂ ∈ Ioo C.r₀ 1,
      ∀ z : ℂ, r₂ ≤ ‖z‖ → ‖z‖ < 1 →
        ball (C.w z) (c * (1 - ‖z‖) ^ L) ⊆ C.G z 0 ∧
        ∀ ξ ∈ T, c * (1 - ‖z‖) ^ L ≤ ‖C.w z - C.F (((‖z‖ : ℂ)⁻¹) * z) (mkParam 0 z 0) ξ‖ := by
  let ρ₀ := min (1 / 2 : ℝ) (min ((1 - C.r₀) / 2) (C.s₀ / 4))
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by linarith [C.hr₀_lt]) (by linarith [C.hs₀]))
  have hρ₀_half : ρ₀ ≤ 1 / 2 := min_le_left _ _
  have hρ₀_r : ρ₀ ≤ (1 - C.r₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀_s : ρ₀ ≤ C.s₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let s_init := 1 - ρ₀ / 4
  have hs_init_gt : C.r₀ < s_init := by unfold s_init; linarith
  have hs_init_lt : s_init < 1 := by unfold s_init; linarith
  have hs_init_pos : 0 < s_init := C.hr₀.trans hs_init_gt
  obtain ⟨m₀, hm₀, hm₀_sub⟩ := C.compact_dist_boundary (isCompact_sphere (0 : ℂ) s_init)
    (fun z hz => by rw [mem_sphere_zero_iff_norm.mp hz]; exact ⟨hs_init_gt, hs_init_lt⟩)
  let K₁ := C.K₀ * Real.exp 1
  have hK₁_pos : 0 < K₁ := by have := C.hK₀; positivity
  let C₁ : ℝ := 8 * Real.pi
  let C₂ : ℝ := 72 / C.s₀
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by have := C.hs₀; positivity
  let C_unif : ℝ := Real.exp C₂ * (max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁)
  have hC_unif_pos : 0 < C_unif := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let L : ℝ := C_unif
  let c : ℝ := K₁ * (2 : ℝ) ^ (-L)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, L, hC_unif_pos, s_init, ⟨hs_init_gt, hs_init_lt⟩, fun z₀ hz₀_ge hz₀_lt => ?_⟩
  have hdist_bound : ∀ ξ ∈ T,
      c * (1 - ‖z₀‖) ^ L ≤ ‖C.w z₀ - C.F (((‖z₀‖ : ℂ)⁻¹) * z₀) (mkParam 0 z₀ 0) ξ‖ := by
    intro ξ hξ
    have hz₀_pos : 0 < ‖z₀‖ := hs_init_pos.trans_le hz₀_ge
    have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
    let ζ : ℂ := ((‖z₀‖ : ℂ)⁻¹) * z₀
    have hζ : ζ ∈ T := unitDir_mem_T hz₀_ne
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
    have hz₀_eq : ((‖z₀‖ : ℂ) * ζ) = z₀ := by
      dsimp only [ζ]; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz₀_pos.ne'), one_mul]
    let Ω := ball (0 : ℂ) 1 ∩ ball ζ ρ₀
    have hΩ_open : IsOpen Ω := isOpen_ball.inter isOpen_ball
    have hΩ_ann : ∀ z ∈ Ω, C.r₀ < ‖z‖ ∧ ‖z‖ < 1 := fun z hz => by
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      have h2 : ‖z - ζ‖ < ρ₀ := by simpa [mem_ball, dist_eq_norm] using hz.2
      have htri := norm_add_le (ζ - z) z
      rw [sub_add_cancel, hζ_norm, norm_sub_rev] at htri
      exact ⟨by linarith [hρ₀_r], h1⟩
    have hΩ_tz_norm : ∀ z ∈ Ω, ‖tzOf (p := p) ζ z‖ ≤ 2 * ‖z - ζ‖ ∧ ‖tzOf (p := p) ζ z‖ < C.s₀ := fun z hz => by
      have h2 : ‖z - ζ‖ < ρ₀ := by simpa [mem_ball, dist_eq_norm] using hz.2
      have hle := tzOf_norm_le (p := p) hζ_norm (h2.le.trans hρ₀_half)
      exact ⟨hle, hle.trans_lt (by linarith)⟩
    have hΩ_Geq : ∀ z ∈ Ω, C.G z 0 = C.F ζ (tzOf (p := p) ζ z) '' U := fun z hz => by
      obtain ⟨hz1, hz2⟩ := hΩ_ann z hz
      have hzn : z ≠ 0 := norm_pos_iff.mp (C.hr₀.trans hz1)
      have htm : tzOf (p := p) ζ z ∈ ball (0 : Param p) (4 * C.s₀) :=
        mem_ball_zero_iff.mpr ((hΩ_tz_norm z hz).2.trans (by linarith [C.hs₀]))
      have hg := C.hG_eq ζ hζ (tzOf (p := p) ζ z) htm
      rwa [paramZ_tzOf hζ_ne hzn, paramE_tzOf] at hg
    have hFζ := C.hF ζ hζ
    -- Preimage `x(z) ∈ U` with `F_ζ(tzOf ζ z)(x z) = C.w z`.
    have hx_ex : ∀ z ∈ Ω, ∃ x ∈ U, C.F ζ (tzOf (p := p) ζ z) x = C.w z := fun z hz => by
      obtain ⟨hz1, hz2⟩ := hΩ_ann z hz
      have hw : C.w z ∈ C.G z 0 := C.hw_mem z hz1 hz2
      rwa [hΩ_Geq z hz] at hw
    classical
    let x : ℂ → ℂ := fun z => if hz : z ∈ Ω then Classical.choose (hx_ex z hz) else 0
    have hx_U : ∀ z ∈ Ω, x z ∈ U := fun z hz => by
      dsimp only [x]; rw [dite_eq_left hz]; exact (Classical.choose_spec (hx_ex z hz)).1
    have hx_eq : ∀ z ∈ Ω, C.F ζ (tzOf (p := p) ζ z) (x z) = C.w z := fun z hz => by
      dsimp only [x]; rw [dite_eq_left hz]; exact (Classical.choose_spec (hx_ex z hz)).2
    have hx_cont : ContinuousOn x Ω := by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      have htz_s : tzOf (p := p) ζ z ∈ ball (0 : Param p) ((4 * C.s₀) / 4) := by
        rw [show (4 * C.s₀) / 4 = C.s₀ by ring]
        exact mem_ball_zero_iff.mpr (hΩ_tz_norm z hz).2
      obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hFζ.continuousOn_inv htz_s (hx_U z hz) ε hε
      have htz_c := tzOf_continuousAt (p := p) hζ_norm
        ((by simpa [mem_ball, dist_eq_norm] using hz.2 : ‖z - ζ‖ < ρ₀).le.trans hρ₀_half)
      have hwc : ContinuousAt C.w z :=
        C.hw_diff.continuousOn.continuousAt
          (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds (hΩ_ann z hz))
      obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.mp htz_c δ₁ hδ₁
      obtain ⟨δ₃, hδ₃, hδ₃'⟩ := Metric.continuousAt_iff.mp hwc δ₁ hδ₁
      obtain ⟨δ₄, hδ₄, hδ₄'⟩ := Metric.isOpen_iff.mp hΩ_open z hz
      refine ⟨min δ₂ (min δ₃ δ₄), lt_min hδ₂ (lt_min hδ₃ hδ₄), fun z' hz' => ?_⟩
      have hz'Ω : z' ∈ Ω := hδ₄' (hz'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have htz's : tzOf (p := p) ζ z' ∈ ball (0 : Param p) ((4 * C.s₀) / 4) := by
        rw [show (4 * C.s₀) / 4 = C.s₀ by ring]
        exact mem_ball_zero_iff.mpr (hΩ_tz_norm z' hz'Ω).2
      exact hδ₁' _ htz's (x z') (hx_U z' hz'Ω) (hδ₂' (hz'.trans_le (min_le_left _ _)))
        (by rw [hx_eq z' hz'Ω, hx_eq z hz]; exact hδ₃' (hz'.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hne_ξ : ∀ {y : ℂ}, y ∈ U → y ≠ ξ := fun hy he =>
      (mem_ball_zero_iff.mp hy).ne (by rw [he, mem_sphere_zero_iff_norm.mp hξ])
    -- Continuous logarithm `L₁(z)` of `x(z) - ξ` with `|(L₁ z).im| ≤ 2π`.
    let L₁ : ℂ → ℂ := fun z => Complex.log ((x z - ξ) / (-ξ)) + Complex.log (-ξ)
    have hL₁_slit : ∀ z ∈ Ω, (x z - ξ) / (-ξ) ∈ Complex.slitPlane := fun z hz => by
      rw [Complex.mem_slitPlane_iff]; left
      have heq : (x z - ξ) / (-ξ) = 1 - x z / ξ := by field_simp [norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξ]; exact one_ne_zero)]; ring
      rw [heq, Complex.sub_re, Complex.one_re]
      have : (x z / ξ).re ≤ ‖x z / ξ‖ := Complex.re_le_norm _
      rw [norm_div, mem_sphere_zero_iff_norm.mp hξ, div_one] at this
      linarith [mem_ball_zero_iff.mp (hx_U z hz)]
    have hL₁_cont : ContinuousOn L₁ Ω :=
      ((hx_cont.sub continuousOn_const).div_const (-ξ)).clog (fun z hz => hL₁_slit z hz) |>.add continuousOn_const
    have hL₁_exp : ∀ z ∈ Ω, Complex.exp (L₁ z) = x z - ξ := fun z hz => by
      dsimp only [L₁]; rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hL₁_slit z hz)),
        Complex.exp_log (neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξ]; exact one_ne_zero)))]
      field_simp [norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξ]; exact one_ne_zero)]
    have hL₁_im : ∀ z ∈ Ω, |(L₁ z).im| ≤ 2 * Real.pi := fun z _ => by
      dsimp only [L₁]; rw [Complex.add_im, Complex.log_im, Complex.log_im]
      exact (abs_add_le _ _).trans (by
        linarith [Complex.abs_arg_le_pi ((x z - ξ) / (-ξ)), Complex.abs_arg_le_pi (-ξ)])
    -- Full logarithm `B(z) = L₁(z) + chordLog (x z) ξ (tzOf ζ z)`.
    let Afn : ℂ → ℂ := fun z =>
      if hx : x z ∈ U then
        chordLog hFζ (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne_ξ hx) (tzOf (p := p) ζ z)
      else 0
    let B : ℂ → ℂ := fun z => L₁ z + Afn z
    have hA_cont : ContinuousOn Afn Ω := fun z hz => by
      have hct := chordLog_continuousAt hFζ hξ
        (by rw [show (4 * C.s₀) / 4 = C.s₀ by ring]; exact mem_ball_zero_iff.mpr (hΩ_tz_norm z hz).2)
        (hx_U z hz)
      have htz_c := tzOf_continuousAt (p := p) hζ_norm
        ((by simpa [mem_ball, dist_eq_norm] using hz.2 : ‖z - ζ‖ < ρ₀).le.trans hρ₀_half)
      exact (ContinuousAt.comp (g := fun q : Param p × ℂ =>
        if hx : q.2 ∈ U then chordLog hFζ (ball_subset_closedBall hx) (sphere_subset_closedBall hξ) (hne_ξ hx) q.1 else 0)
        (f := fun z => (tzOf (p := p) ζ z, x z))
        hct (htz_c.prodMk (hx_cont.continuousAt (hΩ_open.mem_nhds hz)))).continuousWithinAt
    have hB_exp : ∀ z ∈ Ω, Complex.exp (B z) = C.w z - C.F ζ (tzOf (p := p) ζ z) ξ := fun z hz => by
      have hsp := chordLog_spec hFζ (ball_subset_closedBall (hx_U z hz)) (sphere_subset_closedBall hξ) (hne_ξ (hx_U z hz))
      have htm : tzOf (p := p) ζ z ∈ ball (0 : Param p) (4 * C.s₀) :=
        mem_ball_zero_iff.mpr ((hΩ_tz_norm z hz).2.trans (by linarith [C.hs₀]))
      dsimp only [B, Afn]; rw [dite_eq_left (hx_U z hz), Complex.exp_add, hL₁_exp z hz, hsp.2.2.1 _ htm,
        mul_div_cancel₀ _ (sub_ne_zero.mpr (hne_ξ (hx_U z hz))), hx_eq z hz]
    have hdiff_F_diff : DifferentiableOn ℂ (fun z => C.w z - C.F ζ (tzOf (p := p) ζ z) ξ) Ω := by
      have h1 : DifferentiableOn ℂ C.w Ω :=
        C.hw_diff.mono fun z hz => hΩ_ann z hz
      have h2 : DifferentiableOn ℂ (fun z => C.F ζ (tzOf (p := p) ζ z) ξ) Ω := fun z hz => by
        have htm : tzOf (p := p) ζ z ∈ ball (0 : Param p) (4 * C.s₀) :=
          mem_ball_zero_iff.mpr ((hΩ_tz_norm z hz).2.trans (by linarith [C.hs₀]))
        have hslit : z / ζ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have hre : |(z / ζ - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans (by
            rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp [hζ_ne], norm_div, hζ_norm, div_one]
            exact (by simpa [mem_ball, dist_eq_norm] using hz.2 : ‖z - ζ‖ < ρ₀).le.trans hρ₀_half)
          rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
        have htz_d : DifferentiableAt ℂ (tzOf (p := p) ζ) z := by
          rw [differentiableAt_pi]; intro k; unfold tzOf
          split_ifs
          · exact ((differentiableAt_id.div_const ζ).clog hslit).const_mul (-Complex.I)
          · exact differentiableAt_const 0
        exact ((hFζ.diff ξ (sphere_subset_closedBall hξ)).differentiableAt
          (isOpen_ball.mem_nhds htm) |>.comp z htz_d).differentiableWithinAt
      exact h1.sub h2
    have hB_diff : DifferentiableOn ℂ B Ω :=
      DiskBounds.branch_diff hΩ_open hdiff_F_diff (hL₁_cont.add hA_cont) hB_exp
    -- Positive harmonic function `H(z) = log K₁ - Re B(z) ≥ 1`.
    let H : ℂ → ℝ := fun z => Real.log K₁ - (B z).re
    have hH_ge_one : ∀ z ∈ Ω, 1 ≤ H z := fun z hz => by
      have htm : tzOf (p := p) ζ z ∈ ball (0 : Param p) (4 * C.s₀) :=
        mem_ball_zero_iff.mpr ((hΩ_tz_norm z hz).2.trans (by linarith [C.hs₀]))
      have hbd : ‖C.w z - C.F ζ (tzOf (p := p) ζ z) ξ‖ ≤ C.K₀ := by
        rw [← hx_eq z hz]
        exact (norm_sub_le _ _).trans (by
          linarith [hFζ.bound _ htm (x z) (ball_subset_closedBall (hx_U z hz)),
            hFζ.bound _ htm ξ (sphere_subset_closedBall hξ)])
      have hnorm : Real.exp (B z).re ≤ C.K₀ := by
        rw [← Complex.norm_exp, hB_exp z hz]; exact hbd
      have hre_le : (B z).re ≤ Real.log C.K₀ :=
        (Real.le_log_iff_exp_le (by linarith [C.hK₀])).mpr hnorm
      dsimp only [H, K₁]
      rw [Real.log_mul (by linarith [C.hK₀]) (Real.exp_pos 1).ne', Real.log_exp]
      linarith
    have hH_harm : ∀ z ∈ Ω, InnerProductSpace.HarmonicAt H z := fun z hz => by
      have han : AnalyticAt ℂ (fun w => (Real.log K₁ : ℂ) - B w) z :=
        (analyticAt_const (v := (Real.log K₁ : ℂ))).sub (hB_diff.analyticOnNhd hΩ_open z hz)
      have hre : (fun w => ((Real.log K₁ : ℂ) - B w).re) = H := by
        ext w; simp [H]
      exact hre ▸ han.harmonicAt_re
    -- Chord upper bound: `log (K₀ / ‖x z - ξ‖) ≤ 2 * H z`.
    have hlog_x_le : ∀ z ∈ Ω, Real.log (C.K₀ / ‖x z - ξ‖) ≤ 2 * H z := fun z hz => by
      have htm : tzOf (p := p) ζ z ∈ ball (0 : Param p) (4 * C.s₀) :=
        mem_ball_zero_iff.mpr ((hΩ_tz_norm z hz).2.trans (by linarith [C.hs₀]))
      have hα : 2 * ‖tzOf (p := p) ζ z‖ / (4 * C.s₀ - ‖tzOf (p := p) ζ z‖) ≤ 1 / 2 := by
        have hlt := (hΩ_tz_norm z hz).2
        rw [div_le_div_iff₀ (by linarith [C.hs₀]) (by norm_num)]
        have : ‖tzOf (p := p) ζ z‖ ≤ 2 * ρ₀ := by
          have := (hΩ_tz_norm z hz).1
          have := (by simpa [mem_ball, dist_eq_norm] using hz.2 : ‖z - ζ‖ < ρ₀)
          linarith
        linarith
      have hpos : 0 < ‖x z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_ξ (hx_U z hz)))
      have hrat : 1 ≤ C.K₀ / ‖x z - ξ‖ := (one_le_div hpos).mpr (by
        have hle2 : ‖x z - ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by
          linarith [mem_ball_zero_iff.mp (hx_U z hz), mem_sphere_zero_iff_norm.mp hξ])
        linarith [C.hK₀])
      have hup := (hFζ.chord_bounds htm (ball_subset_closedBall (hx_U z hz)) (sphere_subset_closedBall hξ)).2
      rw [hx_eq z hz] at hup
      have hup' : ‖C.w z - C.F ζ (tzOf (p := p) ζ z) ξ‖ ≤ ‖x z - ξ‖ * (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) :=
        hup.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrat hα) hpos.le)
      have hsq : ‖x z - ξ‖ * (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) = C.K₀ / (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) := by
        have hK₀_pos : 0 < C.K₀ := by linarith [C.hK₀]
        have hmul : (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) * (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) = C.K₀ / ‖x z - ξ‖ := by
          rw [← Real.rpow_add (div_pos hK₀_pos hpos), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        have hne_p : (C.K₀ / ‖x z - ξ‖) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hK₀_pos hpos) _).ne'
        rw [eq_div_iff hne_p, mul_assoc, hmul, mul_div_cancel₀ _ hpos.ne']
      rw [hsq] at hup'
      have hlog_eq : Real.log ‖C.w z - C.F ζ (tzOf (p := p) ζ z) ξ‖ = (B z).re := by
        rw [← hB_exp z hz, Complex.norm_exp, Real.log_exp]
      have hpos_w : 0 < ‖C.w z - C.F ζ (tzOf (p := p) ζ z) ξ‖ := by
        rw [← hB_exp z hz, Complex.norm_exp]; exact Real.exp_pos _
      have hlog_le := Real.log_le_log hpos_w hup'
      rw [hlog_eq, Real.log_div (by linarith [C.hK₀]) (Real.rpow_pos_of_pos (div_pos (by linarith [C.hK₀]) hpos) _).ne',
        Real.log_rpow (div_pos (by linarith [C.hK₀]) hpos)] at hlog_le
      dsimp only [H, K₁]
      rw [Real.log_mul (by linarith [C.hK₀]) (Real.exp_pos 1).ne', Real.log_exp]
      linarith
    -- Derivative bound along the radial segment `s ↦ H (s * ζ)` for `s ∈ [s_init, 1)`.
    have hball_sub : ∀ s : ℝ, s_init ≤ s → s < 1 → ball ((s : ℂ) * ζ) (1 - s) ⊆ Ω := fun s h1 h2 w hw => by
      have hd : ‖w - (s : ℂ) * ζ‖ < 1 - s := by simpa [mem_ball, dist_eq_norm] using hw
      constructor
      · rw [mem_ball_zero_iff]
        have htri := norm_add_le (w - (s : ℂ) * ζ) ((s : ℂ) * ζ)
        rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_init_pos.le.trans h1),
          hζ_norm, mul_one] at htri
        linarith
      · rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (w - (s : ℂ) * ζ) ((s : ℂ) * ζ - ζ)
        rw [sub_add_sub_cancel, show (s : ℂ) * ζ - ζ = ((s - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), hζ_norm, mul_one] at htri
        unfold s_init at h1; linarith
    have hder_bound : ∀ s : ℝ, s_init ≤ s → s < 1 →
        |deriv (fun t : ℝ => H ((t : ℂ) * ζ)) s| ≤ C₁ / (1 - s) + C₂ * H ((s : ℂ) * ζ) := fun s h1 h2 => by
      have hr : 0 < 1 - s := sub_pos.mpr h2
      have hsub := hball_sub s h1 h2
      have hcl_sub : closedBall ((s : ℂ) * ζ) ((1 - s) / 2) ⊆ ball ((s : ℂ) * ζ) (1 - s) :=
        closedBall_subset_ball (half_lt_self hr)
      have hharnack : ∀ w ∈ closedBall ((s : ℂ) * ζ) ((1 - s) / 2), H w ≤ 3 * H ((s : ℂ) * ζ) := by
        intro w hw
        by_cases hw_eq : w = (s : ℂ) * ζ
        · subst hw_eq; linarith [hH_ge_one _ (hsub (mem_ball_self hr))]
        · let r := ‖w - (s : ℂ) * ζ‖
          have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hw_eq)
          have hr_le : r ≤ (1 - s) / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
          let η : ℂ := ((r : ℂ)⁻¹) * (w - (s : ℂ) * ζ)
          have hη : ‖η‖ = 1 := by
            dsimp only [η]; rw [norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
          have hweq : (s : ℂ) * ζ + (r : ℂ) * η = w := by
            dsimp only [η]; rw [← mul_assoc (r : ℂ) (r : ℂ)⁻¹,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
              one_mul, add_sub_cancel]
          have hray := DiskBounds.harnack_ray (q := 0) (r := r) (fun y hy => hH_harm y (hsub hy))
            (fun y hy => zero_lt_one.trans_le (hH_ge_one y (hsub hy))) hη le_rfl hr_pos.le (by linarith)
          simp only [Complex.ofReal_zero, zero_mul, add_zero, hweq, sub_zero] at hray
          have hfac : ((1 - s) + r) * (1 - s) / (((1 - s) - r) * (1 - s)) ≤ 3 := by
            rw [mul_div_mul_right _ _ hr.ne', div_le_iff₀ (by linarith)]; linarith
          exact hray.trans (mul_le_mul_of_nonneg_right hfac (by linarith [hH_ge_one _ (hsub (mem_ball_self hr))]))
      have him_bnd : ∀ θ : ℝ, |(B (circleMap ((s : ℂ) * ζ) ((1 - s) / 2) θ)).im| ≤
          2 * Real.pi + (18 / C.s₀) * (1 - s) * H ((s : ℂ) * ζ) := fun θ => by
        let w := circleMap ((s : ℂ) * ζ) ((1 - s) / 2) θ
        have hw_cl : w ∈ closedBall ((s : ℂ) * ζ) ((1 - s) / 2) :=
          sphere_subset_closedBall (by
            rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (half_pos hr)])
        have hw_Ω : w ∈ Ω := hsub (hcl_sub hw_cl)
        have hw_ζ : ‖w - ζ‖ ≤ (3 / 2 : ℝ) * (1 - s) := by
          have h1' : ‖w - (s : ℂ) * ζ‖ ≤ (1 - s) / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw_cl
          have htri := norm_add_le (w - (s : ℂ) * ζ) ((s : ℂ) * ζ - ζ)
          rw [sub_add_sub_cancel, show (s : ℂ) * ζ - ζ = ((s - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), hζ_norm, mul_one] at htri
          linarith
        have hsp := chordLog_spec hFζ (ball_subset_closedBall (hx_U w hw_Ω)) (sphere_subset_closedBall hξ) (hne_ξ (hx_U w hw_Ω))
        have htz_le := (hΩ_tz_norm w hw_Ω).1
        have htz_s := (hΩ_tz_norm w hw_Ω).2
        have htm : tzOf (p := p) ζ w ∈ ball (0 : Param p) (4 * C.s₀) :=
          mem_ball_zero_iff.mpr (htz_s.trans (by linarith [C.hs₀]))
        have hA_im : |(Afn w).im| ≤ (18 / C.s₀) * (1 - s) * H ((s : ℂ) * ζ) := by
          dsimp only [Afn]; rw [dite_eq_left (hx_U w hw_Ω)]
          calc |(chordLog hFζ _ _ _ (tzOf (p := p) ζ w)).im|
              ≤ ‖chordLog hFζ _ _ _ (tzOf (p := p) ζ w)‖ := Complex.abs_im_le_norm _
            _ ≤ 2 * Real.log (C.K₀ / ‖x w - ξ‖) * ‖tzOf (p := p) ζ w‖ / (4 * C.s₀ - ‖tzOf (p := p) ζ w‖) :=
                hsp.2.2.2 _ htm
            _ ≤ 2 * (2 * H w) * (2 * ‖w - ζ‖) / (2 * C.s₀) := by
                have hden : 2 * C.s₀ ≤ 4 * C.s₀ - ‖tzOf (p := p) ζ w‖ := by linarith [C.hs₀]
                have hlx := hlog_x_le w hw_Ω
                have hlx_nn : 0 ≤ Real.log (C.K₀ / ‖x w - ξ‖) := Real.log_nonneg ((one_le_div
                  (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_ξ (hx_U w hw_Ω))))).mpr (by
                    linarith [norm_sub_le (x w) ξ, mem_ball_zero_iff.mp (hx_U w hw_Ω),
                      mem_sphere_zero_iff_norm.mp hξ, C.hK₀]))
                have hnum : 2 * Real.log (C.K₀ / ‖x w - ξ‖) * ‖tzOf (p := p) ζ w‖ ≤
                    2 * (2 * H w) * (2 * ‖w - ζ‖) := by
                  nlinarith [norm_nonneg (tzOf (p := p) ζ w), norm_nonneg (w - ζ), hH_ge_one w hw_Ω]
                exact (div_le_div_of_nonneg_left (by nlinarith [hlx_nn, norm_nonneg (tzOf (p := p) ζ w)])
                  (by linarith [C.hs₀]) hden).trans
                  (div_le_div_of_nonneg_right hnum (by linarith [C.hs₀]))
            _ ≤ 2 * (2 * (3 * H ((s : ℂ) * ζ))) * (2 * ((3 / 2) * (1 - s))) / (2 * C.s₀) := by
                apply div_le_div_of_nonneg_right _ (by linarith [C.hs₀])
                have hHw := hharnack w hw_cl
                nlinarith [hH_ge_one w hw_Ω, norm_nonneg (w - ζ)]
            _ = (18 / C.s₀) * (1 - s) * H ((s : ℂ) * ζ) := by field_simp [C.hs₀.ne']; ring
        dsimp only [B]; rw [Complex.add_im]
        exact (abs_add_le _ _).trans (add_le_add (hL₁_im w hw_Ω) hA_im)
      have hB_im := deriv_norm_le_of_im_bound (half_pos hr)
        (by have := C.hs₀; have := hH_ge_one _ (hsub (mem_ball_self hr)); positivity)
        (hB_diff.continuousOn.mono (hcl_sub.trans hsub))
        (fun w hw => hB_diff.differentiableAt (hΩ_open.mem_nhds (hsub (hcl_sub (ball_subset_closedBall hw)))))
        him_bnd
      have hB_at : DifferentiableAt ℂ B ((s : ℂ) * ζ) :=
        hB_diff.differentiableAt (hΩ_open.mem_nhds (hsub (mem_ball_self hr)))
      have hline : HasDerivAt (fun t : ℝ => B ((t : ℂ) * ζ)) (deriv B ((s : ℂ) * ζ) * ζ) s := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ζ
        exact hB_at.hasDerivAt.comp s h1
      have hH_der : HasDerivAt (fun t : ℝ => H ((t : ℂ) * ζ)) (-(deriv B ((s : ℂ) * ζ) * ζ).re) s :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hline).const_sub (Real.log K₁)
      rw [hH_der.deriv, abs_neg]
      calc |(deriv B ((s : ℂ) * ζ) * ζ).re|
          ≤ ‖deriv B ((s : ℂ) * ζ) * ζ‖ := Complex.abs_re_le_norm _
        _ = ‖deriv B ((s : ℂ) * ζ)‖ := by rw [norm_mul, hζ_norm, mul_one]
        _ ≤ 2 * (2 * Real.pi + 18 / C.s₀ * (1 - s) * H ((s : ℂ) * ζ)) / ((1 - s) / 2) := hB_im
        _ = C₁ / (1 - s) + C₂ * H ((s : ℂ) * ζ) := by
            dsimp only [C₁, C₂]; field_simp [hr.ne', C.hs₀.ne']; ring
    -- Grönwall via `antitoneOn_of_deriv_nonpos`.
    let φ : ℝ → ℝ := fun s => Real.exp (-C₂ * s) * H ((s : ℂ) * ζ) + C₁ * Real.log (1 - s)
    have hφ_anti : AntitoneOn φ (Icc s_init ‖z₀‖) := by
      have hφ_der : ∀ s ∈ Icc s_init ‖z₀‖, DifferentiableAt ℝ (fun t : ℝ => H ((t : ℂ) * ζ)) s := by
        intro s hs
        have hmem := hball_sub s hs.1 (hs.2.trans_lt hz₀_lt) (mem_ball_self (sub_pos.mpr (hs.2.trans_lt hz₀_lt)))
        have hB_at := hB_diff.differentiableAt (hΩ_open.mem_nhds hmem)
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ζ
        exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hB_at.hasDerivAt.comp s h1)).const_sub _).differentiableAt
      have hφ_has : ∀ s ∈ Icc s_init ‖z₀‖, DifferentiableAt ℝ φ s := fun s hs => by
        have h1 : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-C₂ * t)) s :=
          ((differentiableAt_id.const_mul (-C₂)).exp)
        have h2 : DifferentiableAt ℝ (fun t : ℝ => C₁ * Real.log (1 - t)) s :=
          ((differentiableAt_const 1).sub differentiableAt_id |>.log
            (sub_pos.mpr (hs.2.trans_lt hz₀_lt)).ne').const_mul C₁
        exact (h1.mul (hφ_der s hs)).add h2
      refine antitoneOn_of_deriv_nonpos (convex_Icc s_init ‖z₀‖)
        (fun s hs => (hφ_has s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hφ_has s (interior_subset hs)).differentiableWithinAt)
        (fun s hs => ?_)
      have hs' := interior_subset hs
      have hlt1 : s < 1 := hs'.2.trans_lt hz₀_lt
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-C₂ * t)) (-C₂ * Real.exp (-C₂ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-C₂)).exp
      have h2 : HasDerivAt (fun t : ℝ => C₁ * Real.log (1 - t)) (-(C₁ / (1 - s))) s := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
        have hlog := hsub.log (sub_pos.mpr hlt1).ne'
        convert hlog.const_mul C₁ using 1; field_simp [(sub_pos.mpr hlt1).ne']
      have hd : HasDerivAt φ
          (-C₂ * Real.exp (-C₂ * s) * H ((s : ℂ) * ζ) +
            Real.exp (-C₂ * s) * deriv (fun t : ℝ => H ((t : ℂ) * ζ)) s + -(C₁ / (1 - s))) s :=
        (h1.mul (hφ_der s hs').hasDerivAt).add h2
      rw [hd.deriv]
      have hdb := (abs_le.mp (hder_bound s hs'.1 hlt1)).2
      have hexp_le : Real.exp (-C₂ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs_init_pos, hs'.1])
      have hexp_pos : 0 < Real.exp (-C₂ * s) := Real.exp_pos _
      calc -C₂ * Real.exp (-C₂ * s) * H ((s : ℂ) * ζ) +
            Real.exp (-C₂ * s) * deriv (fun t : ℝ => H ((t : ℂ) * ζ)) s + -(C₁ / (1 - s))
          ≤ -C₂ * Real.exp (-C₂ * s) * H ((s : ℂ) * ζ) +
            Real.exp (-C₂ * s) * (C₁ / (1 - s) + C₂ * H ((s : ℂ) * ζ)) + -(C₁ / (1 - s)) := by
            linarith [mul_le_mul_of_nonneg_left hdb hexp_pos.le]
        _ = (Real.exp (-C₂ * s) - 1) * (C₁ / (1 - s)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hC₁_pos.le (sub_pos.mpr hlt1).le)
    have hle_φ : φ ‖z₀‖ ≤ φ s_init :=
      hφ_anti (left_mem_Icc.mpr hz₀_ge) (right_mem_Icc.mpr hz₀_ge) hz₀_ge
    -- Compactness bound at `s_init`.
    have hH_init : H ((s_init : ℂ) * ζ) ≤ Real.log (K₁ / m₀) := by
      have hsi_mem : (s_init : ℂ) * ζ ∈ Ω :=
        hball_sub s_init le_rfl hs_init_lt (mem_ball_self (sub_pos.mpr hs_init_lt))
      have hsi_norm : ‖(s_init : ℂ) * ζ‖ = s_init := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_init_pos.le, hζ_norm, mul_one]
      have hsi_ne : (s_init : ℂ) * ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hsi_norm]; exact hs_init_pos.ne')
      have hdir_si : ζ = ((‖(s_init : ℂ) * ζ‖ : ℂ)⁻¹) * ((s_init : ℂ) * ζ) := by
        rw [hsi_norm, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_init_pos.ne'), one_mul]
      have hball_si := hm₀_sub ((s_init : ℂ) * ζ) (mem_sphere_zero_iff_norm.mpr hsi_norm)
      have hl_si : |Real.log ‖(s_init : ℂ) * ζ‖| < 4 * C.s₀ := by
        rw [hsi_norm, abs_of_neg (Real.log_neg hs_init_pos hs_init_lt)]
        have := (hΩ_tz_norm ((s_init : ℂ) * ζ) hsi_mem).2
        rw [tzOf_eq_mkParam hζ_norm hsi_ne hdir_si] at this
        have hmk : |Real.log s_init| ≤ ‖mkParam (p := p) 0 ((s_init : ℂ) * ζ) 0‖ := by
          have := norm_le_pi_norm (mkParam (p := p) 0 ((s_init : ℂ) * ζ) 0) 0
          rw [mkParam_zero_coord, Complex.ofReal_zero, zero_sub, norm_neg, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hsi_norm] at this
          exact this
        rw [abs_of_neg (Real.log_neg hs_init_pos hs_init_lt)] at hmk
        linarith [C.hs₀]
      have hm_le := C.dist_boundary_le_of_ball_subset hsi_ne hl_si hball_si hξ
      rw [← hdir_si, ← tzOf_eq_mkParam hζ_norm hsi_ne hdir_si] at hm_le
      have hre_ge : Real.log m₀ ≤ (B ((s_init : ℂ) * ζ)).re := by
        rw [← Real.exp_le_exp, Real.exp_log hm₀, ← Complex.norm_exp, hB_exp _ hsi_mem]; exact hm_le
      dsimp only [H]; rw [Real.log_div hK₁_pos.ne' hm₀.ne']; linarith
    -- Deduce `H z₀ ≤ L * log (2 / (1 - ‖z₀‖))` and exponentiate.
    have hH_z₀ : H z₀ ≤ L * Real.log (2 / (1 - ‖z₀‖)) := by
      conv_lhs => rw [← hz₀_eq]
      have hlog_sub : Real.log (1 - s_init) - Real.log (1 - ‖z₀‖) ≤ Real.log (2 / (1 - ‖z₀‖)) := by
        rw [← Real.log_div (sub_pos.mpr hs_init_lt).ne' (sub_pos.mpr hz₀_lt).ne']
        exact Real.log_le_log (div_pos (sub_pos.mpr hs_init_lt) (sub_pos.mpr hz₀_lt))
          (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hz₀_lt).le)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log (2 / (1 - ‖z₀‖)) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (sub_pos.mpr hz₀_lt)]; linarith)
      have h1 : Real.exp (-C₂ * ‖z₀‖) * H ((‖z₀‖ : ℂ) * ζ) ≤
          Real.exp (-C₂ * s_init) * H ((s_init : ℂ) * ζ) + C₁ * Real.log (2 / (1 - ‖z₀‖)) := by
        dsimp only [φ] at hle_φ; nlinarith [hC₁_pos, hlog_sub]
      have h2 : Real.exp (-C₂ * s_init) * H ((s_init : ℂ) * ζ) ≤
          (max 0 (Real.log (K₁ / m₀)) / Real.log 2) * Real.log (2 / (1 - ‖z₀‖)) := by
        have hle_m : Real.exp (-C₂ * s_init) * H ((s_init : ℂ) * ζ) ≤ max 0 (Real.log (K₁ / m₀)) := by
          have hexp1 : Real.exp (-C₂ * s_init) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          exact (mul_le_mul_of_nonneg_left (hH_init.trans (le_max_right _ _)) (Real.exp_pos _).le).trans
            (mul_le_of_le_one_left (le_max_left _ _) hexp1)
        exact hle_m.trans (by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          exact mul_le_mul_of_nonneg_left hlog2_le (le_max_left _ _))
      have hmul : H ((‖z₀‖ : ℂ) * ζ) ≤ Real.exp (C₂ * ‖z₀‖) *
          ((max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁) * Real.log (2 / (1 - ‖z₀‖))) := by
        have hcomb : Real.exp (-C₂ * ‖z₀‖) * H ((‖z₀‖ : ℂ) * ζ) ≤
            (max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁) * Real.log (2 / (1 - ‖z₀‖)) := by linarith
        have := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (C₂ * ‖z₀‖)).le
        rwa [← mul_assoc, ← Real.exp_add, show C₂ * ‖z₀‖ + -C₂ * ‖z₀‖ = 0 by ring, Real.exp_zero, one_mul] at this
      have hle_exp : Real.exp (C₂ * ‖z₀‖) ≤ Real.exp C₂ :=
        Real.exp_le_exp.mpr (by nlinarith [hz₀_lt, hC₂_pos])
      have hfac_nn : 0 ≤ max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁ := by positivity
      calc H ((‖z₀‖ : ℂ) * ζ)
          ≤ Real.exp (C₂ * ‖z₀‖) * ((max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁) * Real.log (2 / (1 - ‖z₀‖))) := hmul
        _ = (Real.exp (C₂ * ‖z₀‖) * (max 0 (Real.log (K₁ / m₀)) / Real.log 2 + C₁)) * Real.log (2 / (1 - ‖z₀‖)) := by ring
        _ ≤ L * Real.log (2 / (1 - ‖z₀‖)) := by
            dsimp only [L, C_unif]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_exp hfac_nn)
              (hlog2_pos.le.trans hlog2_le)
    have hz₀_Ω : z₀ ∈ Ω := by
      rw [← hz₀_eq]
      exact hball_sub ‖z₀‖ hz₀_ge hz₀_lt (mem_ball_self (sub_pos.mpr hz₀_lt))
    have hre_lb : Real.log K₁ - L * Real.log (2 / (1 - ‖z₀‖)) ≤ (B z₀).re := by
      dsimp only [H] at hH_z₀; linarith
    have hexp_lb := Real.exp_le_exp.mpr hre_lb
    rw [← Complex.norm_exp, hB_exp z₀ hz₀_Ω, tzOf_eq_mkParam hζ_norm hz₀_ne rfl] at hexp_lb
    have heq_lhs : Real.exp (Real.log K₁ - L * Real.log (2 / (1 - ‖z₀‖))) =
        c * (1 - ‖z₀‖) ^ L := by
      rw [Real.exp_sub, Real.exp_log hK₁_pos, mul_comm L, ← Real.rpow_def_of_pos (div_pos (by norm_num) (sub_pos.mpr hz₀_lt)),
        Real.div_rpow (by norm_num) (sub_pos.mpr hz₀_lt).le, div_div_eq_mul_div,
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      dsimp only [c]; ring
    rwa [heq_lhs] at hexp_lb
  have hz₀_pos : 0 < ‖z₀‖ := hs_init_pos.trans_le hz₀_ge
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  obtain ⟨_, hl₀⟩ := C.hr₀_log z₀ (hs_init_gt.trans_le hz₀_ge) hz₀_lt
  have hζ : ((‖z₀‖ : ℂ)⁻¹) * z₀ ∈ T := unitDir_mem_T hz₀_ne
  have hθ : (((‖z₀‖ : ℂ)⁻¹) * z₀) * Complex.exp (Complex.I * (0 : ℝ)) = ((‖z₀‖ : ℂ)⁻¹) * z₀ := by simp
  have hmk_le : ‖mkParam (p := p) 0 z₀ 0‖ ≤ C.s₀ := by
    refine (pi_norm_le_iff_of_nonneg C.hs₀.le).mpr fun k => ?_
    unfold mkParam; by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte, Complex.ofReal_zero, zero_sub, norm_neg, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [hl₀.le]
    · simp only [hk, ↓reduceDIte]; split_ifs <;> simp [C.hs₀.le]
  have hmem_t : mkParam 0 z₀ 0 ∈ ball (0 : Param p) (4 * C.s₀) :=
    mem_ball_zero_iff.mpr (hmk_le.trans_lt (by linarith [C.hs₀]))
  have hGeq := C.hG_eq _ hζ (mkParam 0 z₀ 0) hmem_t
  rw [paramZ_mkParam hz₀_ne hθ 0, paramE_mkParam] at hGeq
  refine ⟨?_, hdist_bound⟩
  rw [hGeq]
  exact ball_subset_image_of_dist_boundary (C.hF _ hζ)
    (hmk_le.trans (by linarith [C.hs₀]))
    (by positivity) (by rw [← hGeq]; exact C.hw_mem z₀ (hs_init_gt.trans_le hz₀_ge) hz₀_lt)
    hdist_bound

/-- Isolated helper for the boundary chord lower bound in `inward_displacement`. -/
private theorem chord_lower_bdry {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F) (hK : 2 < K)
    {t : X} (ht : t ∈ ball (0 : X) (r / 4)) {x' ξ : ℂ} (hx' : x' ∈ U) (hξ : ξ ∈ T)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hs1 : s < 1)
    (hxxi : κ * s ≤ ‖x' - ξ‖)
    (hlog_cond : (2 * ‖t‖ / (r - ‖t‖)) * Real.log (K / (κ * s)) ≤ Real.log 2) :
    κ * s / 2 ≤ ‖F t x' - F t ξ‖ := by
  have hK_pos : 0 < K := by linarith
  have hpos_x : 0 < ‖x' - ξ‖ := (mul_pos hκ hs).trans_le hxxi
  have hlo := (h.chord_bounds (ball_subset_ball (by linarith [h.pos]) ht)
    (ball_subset_closedBall hx') (sphere_subset_closedBall hξ)).1
  have hrat_le : ‖x' - ξ‖ / K ≤ 1 := (div_le_one hK_pos).mpr (by
    linarith [norm_sub_le x' ξ, mem_ball_zero_iff.mp hx', mem_sphere_zero_iff_norm.mp hξ, hK])
  have hrat_ge : κ * s / K ≤ ‖x' - ξ‖ / K := div_le_div_of_nonneg_right hxxi hK_pos.le
  have hα_nn : 0 ≤ 2 * ‖t‖ / (r - ‖t‖) :=
    div_nonneg (by positivity) (by linarith [mem_ball_zero_iff.mp ht, h.pos])
  have hpow_ge : (κ * s / K) ^ (2 * ‖t‖ / (r - ‖t‖)) ≤ (‖x' - ξ‖ / K) ^ (2 * ‖t‖ / (r - ‖t‖)) :=
    Real.rpow_le_rpow (by positivity) hrat_ge hα_nn
  have hexp_ge : 1 / 2 ≤ (κ * s / K) ^ (2 * ‖t‖ / (r - ‖t‖)) := by
    have hlog_eq : Real.log (κ * s / K) = -Real.log (K / (κ * s)) := by
      rw [← Real.log_inv, inv_div]
    rw [Real.rpow_def_of_pos (by positivity), hlog_eq, neg_mul, mul_comm (Real.log (K / (κ * s))),
      show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  calc κ * s / 2 = κ * s * (1 / 2) := by ring
    _ ≤ ‖x' - ξ‖ * (‖x' - ξ‖ / K) ^ (2 * ‖t‖ / (r - ‖t‖)) :=
        mul_le_mul hxxi (hexp_ge.trans hpow_ge) (by norm_num) hpos_x.le
    _ ≤ ‖F t x' - F t ξ‖ := hlo

/-- **Lemma 4.2, Step 2 (`eq:inward`)**: For any bounded function `v` with `‖v‖ ≤ 1 - κ`
near `T` and any `M ≥ 0`, putting `ρ = 1 - t^2`, we have
`(1 - t) * C.w (ρ * z) + t * v (ρ * z) + e ∈ C.G z 0` uniformly for `r ≤ ‖z‖ ≤ 1`
and `‖e‖ ≤ M * t^2` as `t ↓ 0`. -/
theorem inward_displacement {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {v : ℂ → ℂ} {r_v κ M : ℝ}
    (_hr_v : 0 < r_v) (hr_v_lt : r_v < 1) (hκ : 0 < κ) (hκ_le : κ ≤ 1) (hM : 0 ≤ M)
    (hv : ∀ z : ℂ, r_v < ‖z‖ → ‖z‖ < 1 → ‖v z‖ ≤ 1 - κ) :
    ∃ r ∈ Ioo (max C.r₀ r_v) 1, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 →
        ∀ e : ℂ, ‖e‖ ≤ M * t ^ 2 →
          (1 - (t : ℂ)) * C.w (((1 - t ^ 2 : ℝ) : ℂ) * z) +
            (t : ℂ) * v (((1 - t ^ 2 : ℝ) : ℂ) * z) + e ∈ C.G z 0 := by
  obtain ⟨c, hc, L, hL, r₂, ⟨hr₂_gt, hr₂_lt⟩, hdepth⟩ := inward_depth_weak C
  let r_base := max (max r₂ r_v) (max ((max C.r₀ r_v + 1) / 2) (Real.exp (-C.s₀ / 2)))
  have hr_base_lt : r_base < 1 :=
    max_lt (max_lt hr₂_lt hr_v_lt) (max_lt (by linarith [max_lt C.hr₀_lt hr_v_lt])
      (Real.exp_lt_one_iff.mpr (by linarith [C.hs₀])))
  let r := (r_base + 1) / 2
  have hr_gt_rbase : r_base < r := by dsimp only [r]; linarith
  have hr_gt_max : max C.r₀ r_v < r := by
    have : (max C.r₀ r_v + 1) / 2 ≤ r_base := (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [r]; linarith [max_lt C.hr₀_lt hr_v_lt]
  have hr_lt_1 : r < 1 := by dsimp only [r]; linarith
  have hr_gt_r₂ : r₂ < r := by
    have : r₂ ≤ r_base := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [r]; linarith
  have hr_gt_rv : r_v < r := by
    have : r_v ≤ r_base := (le_max_right _ _).trans (le_max_left _ _)
    dsimp only [r]; linarith
  have hr_pos : 0 < r := (C.hr₀.trans_le (le_max_left _ _)).trans hr_gt_max
  let β : ℝ := 1 / (2 * (L + 1))
  have hβ_pos : 0 < β := by positivity
  have hβ_lt_1 : β < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hβL_lt : β * L < 1 / 2 := by
    dsimp only [β]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let C_lip : ℝ := C.K₀ / (2 * C.s₀)
  have hC_lip : 0 < C_lip := by have := C.hK₀; have := C.hs₀; positivity
  -- Helper: `t ^ a * |log (B / t^b)| → 0` as `t ↓ 0` for `a > 0`.
  have htend_log_zero : ∀ {a B : ℝ} (_ha : 0 < a) (_hB : 0 < B),
      Tendsto (fun t : ℝ => t ^ a * Real.log (B / t ^ (2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    intro a B ha hB
    have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ t ^ a * Real.log (B / t ^ (2 : ℝ)) ∨ t ^ a * Real.log (B / t ^ (2 : ℝ)) ≤ 0 := fun _ _ _ => le_total _ _
    have hbd : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t ^ a * |Real.log (B / t ^ (2 : ℝ))| ≤ t ^ a * |Real.log B| + (4 / a) * t ^ (a / 2) := by
      intro t ht ht1
      have hlog_eq : Real.log (B / t ^ (2 : ℝ)) = Real.log B - 2 * Real.log t := by
        rw [Real.log_div hB.ne' (Real.rpow_pos_of_pos ht 2).ne', Real.log_rpow ht]
      rw [hlog_eq]
      have htri : |Real.log B - 2 * Real.log t| ≤ |Real.log B| + 2 * (-Real.log t) := by
        have hlt0 : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
        calc |Real.log B - 2 * Real.log t|
            ≤ |Real.log B| + |2 * Real.log t| := abs_sub _ _
          _ = |Real.log B| + 2 * (-Real.log t) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos hlt0]
      have hneg_log : -Real.log t ≤ (2 / a) * t ^ (-(a / 2)) := by
        have hle := Real.add_one_le_exp ((a / 2) * (-Real.log t))
        have hexp : Real.exp ((a / 2) * (-Real.log t)) = t ^ (-(a / 2)) := by
          rw [Real.rpow_def_of_pos ht]; congr 1; ring
        rw [hexp] at hle
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
      calc t ^ a * |Real.log B - 2 * Real.log t|
          ≤ t ^ a * (|Real.log B| + 2 * ((2 / a) * t ^ (-(a / 2)))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le a)
            linarith
        _ = t ^ a * |Real.log B| + (4 / a) * t ^ (a / 2) := by
            have hpow : t ^ a * t ^ (-(a / 2)) = t ^ (a / 2) := by
              rw [← Real.rpow_add ht]; congr 1; ring
            calc t ^ a * (|Real.log B| + 2 * (2 / a * t ^ (-(a / 2))))
                = t ^ a * |Real.log B| + (4 / a) * (t ^ a * t ^ (-(a / 2))) := by ring
              _ = t ^ a * |Real.log B| + (4 / a) * t ^ (a / 2) := by rw [hpow]
    have h0 : Tendsto (fun t : ℝ => t ^ a * |Real.log B| + (4 / a) * t ^ (a / 2)) (𝓝[>] 0) (𝓝 0) := by
      have ha1 : Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [Real.zero_rpow ha.ne'])
      have ha2 : Tendsto (fun t : ℝ => t ^ (a / 2)) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuousAt_rpow_const 0 (a / 2) (Or.inr (half_pos ha).le)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [Real.zero_rpow (half_pos ha).ne'])
      simpa using (ha1.mul_const |Real.log B|).add (ha2.const_mul (4 / a))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 a)]
    exact hbd t ht0 ht1.le
  -- Choose `t₀ ∈ (0, 1)` satisfying all smallness inequalities simultaneously.
  have hcond1 : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t ^ 2) * r ≥ max r₂ ((r_v + r) / 2) := by
    have hc' : Tendsto (fun t : ℝ => (1 - t ^ 2) * r) (𝓝[>] 0) (𝓝 r) := by
      have := (((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).mul (continuous_const (y := r))).tendsto 0
      exact (this.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    exact hc'.eventually (le_mem_nhds (max_lt hr_gt_r₂ (by linarith)))
  have hcond2 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (C.K₀ + 1 + M) * t + 2 * C_lip * t ^ 2 < c * t ^ (β * L) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (1 - β * L)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 (1 - β * L) (Or.inr (by linarith))).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [Real.zero_rpow (by linarith)])
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, (C.K₀ + 1 + M + 2 * C_lip) * t ^ (1 - β * L) < c :=
      (hpow.const_mul _).eventually (by simpa using gt_mem_nhds hc)
    filter_upwards [hsm, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht ⟨ht0, ht1⟩
    have hsq : t ^ 2 ≤ t := by nlinarith
    have heq : t = t ^ (1 - β * L) * t ^ (β * L) := by
      rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
    calc (C.K₀ + 1 + M) * t + 2 * C_lip * t ^ 2
        ≤ (C.K₀ + 1 + M + 2 * C_lip) * t := by nlinarith [hC_lip]
      _ = ((C.K₀ + 1 + M + 2 * C_lip) * t ^ (1 - β * L)) * t ^ (β * L) := by
          rw [mul_assoc, ← heq]
      _ < c * t ^ (β * L) := mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos ht0 _)
  have hcond3 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * C_lip * t ^ 2 < c * t ^ (β * L) := by
    filter_upwards [hcond2, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht ⟨ht0, _⟩
    nlinarith [C.hK₀, hM, ht0]
  have hcond4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t ^ β + 2 * t ^ 2 < C.s₀ / 2 := by
    have hp1 : Tendsto (fun t : ℝ => t ^ β) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [Real.zero_rpow hβ_pos.ne'])
    have hp2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    have hlim : Tendsto (fun t : ℝ => 2 * t ^ β + 2 * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hp1.const_mul 2).add (hp2.const_mul 2)
    exact hlim.eventually (gt_mem_nhds (half_pos C.hs₀))
  have hcond5 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (8 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))) < 1 ∧
      (8 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))) < κ / 16 := by
    have hlim : Tendsto (fun t : ℝ => (8 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (htend_log_zero hβ_pos (by linarith [C.hK₀] : 0 < C.K₀)).const_mul (8 / C.s₀)
    have h1 := hlim.eventually (gt_mem_nhds one_pos)
    have h2 := hlim.eventually (gt_mem_nhds (by positivity : 0 < κ / 16))
    exact Filter.inter_mem h1 h2
  have hcond6 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (4 / C.s₀) * (t ^ β * Real.log ((C.K₀ / κ) / t ^ (2 : ℝ))) < Real.log 2 := by
    have hlim : Tendsto (fun t : ℝ => (4 / C.s₀) * (t ^ β * Real.log ((C.K₀ / κ) / t ^ (2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (htend_log_zero hβ_pos (div_pos (by linarith [C.hK₀]) hκ)).const_mul (4 / C.s₀)
    exact hlim.eventually (gt_mem_nhds (Real.log_pos (by norm_num)))
  have hcond7 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * C_lip * t + 2 * C_lip * t ^ β + (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (1 / 2 : ℝ) + M * t < κ / 4 := by
    have hp1 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hp2 : Tendsto (fun t : ℝ => t ^ β) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [Real.zero_rpow hβ_pos.ne'])
    have hp3 : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [Real.zero_rpow (by norm_num)])
    have hlim : Tendsto (fun t : ℝ =>
        2 * C_lip * t + 2 * C_lip * t ^ β + (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (1 / 2 : ℝ) + M * t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hp1.const_mul (2 * C_lip)).add (hp2.const_mul (2 * C_lip))).add
        (hp3.const_mul (C.K₀ ^ (1 / 4 : ℝ) + 1))).add (hp1.const_mul M)
    exact hlim.eventually (gt_mem_nhds (by positivity : 0 < κ / 4))
  have hcond8 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t ^ β < C.s₀ / 4 ∧ t ^ β < 1 / 2 ∧ t ^ 2 < 1 / 4 := by
    have hp1 : Tendsto (fun t : ℝ => t ^ β) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [Real.zero_rpow hβ_pos.ne'])
    have hp2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    have hlim1 : Tendsto (fun t : ℝ => 2 * t ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp1.const_mul 2
    exact Filter.inter_mem (hlim1.eventually (gt_mem_nhds (by linarith [C.hs₀] : (0 : ℝ) < C.s₀ / 4)))
      (Filter.inter_mem (hp1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        (hp2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  have hall := Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    (Filter.inter_mem hcond1 (Filter.inter_mem hcond2 (Filter.inter_mem hcond3
      (Filter.inter_mem hcond4 (Filter.inter_mem hcond5 (Filter.inter_mem hcond6
        (Filter.inter_mem hcond7 hcond8)))))))
  obtain ⟨t₀, ht₀_pos, ht₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hall
  let t₀' := min t₀ (1 / 2) / 2
  have ht₀'_pos : 0 < t₀' := by positivity
  have ht₀'_lt : t₀' < 1 := by dsimp only [t₀']; linarith [min_le_right t₀ (1 / 2)]
  refine ⟨r, ⟨hr_gt_max, hr_lt_1⟩, t₀', ⟨ht₀'_pos, ht₀'_lt⟩, fun t ⟨ht_pos, ht_le⟩ z hz_ge hz_le e he => ?_⟩
  have ht_mem : t ∈ ball (0 : ℝ) t₀ ∩ Ioi 0 :=
    ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
        exact ht_le.trans_lt (by unfold t₀'; linarith [min_le_left t₀ (1 / 2)]), ht_pos⟩
  obtain ⟨⟨_, ht_half⟩, hc1, hc2, hc3, hc4, ⟨hc5a, hc5b⟩, hc6, hc7, hc8a, hc8b, hc8c⟩ := ht₀_sub ht_mem
  dsimp only [mem_ofPred_eq] at hc1 hc2 hc3 hc4 hc6 hc7
  clear hall ht₀_sub hcond1 hcond2 hcond3 hcond4 hcond5 hcond6 hcond7 hcond8 htend_log_zero
  let ρ : ℝ := 1 - t ^ 2
  have hρ_pos : 0 < ρ := by unfold ρ; nlinarith
  have hρ_lt_1 : ρ < 1 := by unfold ρ; nlinarith
  let zρ : ℂ := (ρ : ℂ) * z
  have hzρ_norm : ‖zρ‖ = ρ * ‖z‖ := by
    dsimp only [zρ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hzρ_ge_r₂ : r₂ ≤ ‖zρ‖ := by rw [hzρ_norm]; dsimp only [ρ]; nlinarith [(le_max_left r₂ _).trans hc1]
  have hzρ_lt_1 : ‖zρ‖ < 1 := by rw [hzρ_norm]; dsimp only [ρ]; nlinarith
  have hzρ_gt_rv : r_v < ‖zρ‖ := by
    have h1 : (r_v + r) / 2 ≤ ‖zρ‖ := by rw [hzρ_norm]; dsimp only [ρ]; nlinarith [(le_max_right r₂ _).trans hc1]
    linarith
  have hz_pos : 0 < ‖z‖ := hr_pos.trans_le hz_ge
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hzρ_ne : zρ ≠ 0 := norm_pos_iff.mp ((C.hr₀.trans hr₂_gt).trans_le hzρ_ge_r₂)
  let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
  have hζ : ζ ∈ T := unitDir_mem_T hz_ne
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ρ : ((‖zρ‖ : ℂ)⁻¹) * zρ = ζ := by
    dsimp only [zρ, ζ]; rw [hzρ_norm]
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have hnzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    push_cast; field_simp [hρc, hnzc]
  have hlog_z : |Real.log ‖z‖| < C.s₀ := by
    have hge : Real.exp (-C.s₀ / 2) < ‖z‖ := by
      have h1 : Real.exp (-C.s₀ / 2) ≤ r_base := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [h1, hr_gt_rbase, hz_ge]
    have h1 := (Real.lt_log_iff_exp_lt hz_pos).mpr hge
    have h2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz_pos.le hz_le
    rw [abs_of_nonpos h2]; linarith
  have hlog_zρ : |Real.log ‖zρ‖| < C.s₀ := by
    have h1 : |Real.log ρ| ≤ 2 * t ^ 2 := by
      rw [abs_of_neg (Real.log_neg hρ_pos hρ_lt_1)]
      have h := norm_log_le_two_mul_norm_sub_one (w := (ρ : ℂ)) (by
        rw [show (ρ : ℂ) - 1 = ((-t ^ 2 : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)]
        exact hc8c.le.trans (by norm_num))
      rw [← Complex.ofReal_log hρ_pos.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (Real.log_neg hρ_pos hρ_lt_1),
        show (ρ : ℂ) - 1 = ((-t ^ 2 : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)] at h
      exact h
    rw [hzρ_norm, Real.log_mul hρ_pos.ne' hz_pos.ne']
    have htri := abs_add_le (Real.log ρ) (Real.log ‖z‖)
    have hge_s : |Real.log ‖z‖| < C.s₀ / 2 := by
      have h1' : Real.exp (-C.s₀ / 2) < ‖z‖ := by
        have hrb : Real.exp (-C.s₀ / 2) ≤ r_base := (le_max_right _ _).trans (le_max_right _ _)
        linarith only [hrb, hr_gt_rbase, hz_ge]
      have h2' := (Real.lt_log_iff_exp_lt hz_pos).mpr h1'
      have h3' : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz_pos.le hz_le
      rw [abs_of_nonpos h3']; linarith
    linarith [hc4, Real.rpow_pos_of_pos ht_pos β]
  let tz : Param p := mkParam 0 z 0
  let tρ : Param p := mkParam 0 zρ 0
  have htz_norm : ‖tz‖ = |Real.log ‖z‖| := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
      unfold tz mkParam; by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; split_ifs <;> simp
    · have := norm_le_pi_norm tz 0
      rw [show tz 0 = -Complex.I * (Real.log ‖z‖ : ℂ) by simp [tz, mkParam],
        norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
  have htρ_norm : ‖tρ‖ = |Real.log ‖zρ‖| := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
      unfold tρ mkParam; by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; split_ifs <;> simp
    · have := norm_le_pi_norm tρ 0
      rw [show tρ 0 = -Complex.I * (Real.log ‖zρ‖ : ℂ) by simp [tρ, mkParam],
        norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
  have htz_s : tz ∈ ball (0 : Param p) C.s₀ := mem_ball_zero_iff.mpr (htz_norm.trans_lt hlog_z)
  have htρ_s : tρ ∈ ball (0 : Param p) C.s₀ := mem_ball_zero_iff.mpr (htρ_norm.trans_lt hlog_zρ)
  have htz_2s : tz ∈ ball (0 : Param p) (2 * C.s₀) := ball_subset_ball (by linarith [C.hs₀]) htz_s
  have htρ_2s : tρ ∈ ball (0 : Param p) (2 * C.s₀) := ball_subset_ball (by linarith [C.hs₀]) htρ_s
  have hFζ := C.hF ζ hζ
  have hGz_eq : C.G z 0 = C.F ζ tz '' U := by
    have h := C.hG_eq ζ hζ tz (ball_subset_ball (by linarith [C.hs₀]) htz_s)
    rwa [paramZ_mkParam hz_ne (by simp [ζ]) 0, paramE_mkParam] at h
  have hGzρ_eq : C.G zρ 0 = C.F ζ tρ '' U := by
    have h := C.hG_eq ζ hζ tρ (ball_subset_ball (by linarith [C.hs₀]) htρ_s)
    rwa [paramZ_mkParam hzρ_ne (by simp [hζ_ρ]) 0, paramE_mkParam] at h
  have hdist_t : dist tρ tz ≤ 2 * t ^ 2 := by
    rw [dist_eq_norm]
    have hle : ‖tρ - tz‖ = |Real.log ρ| := by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
        rw [Pi.sub_apply]; unfold tρ tz mkParam
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte, Complex.ofReal_zero, zero_sub, sub_neg_eq_add]
          rw [show -(Complex.I * (Real.log ‖zρ‖ : ℂ)) + Complex.I * (Real.log ‖z‖ : ℂ) =
            -Complex.I * (Real.log ρ : ℂ) by
              rw [hzρ_norm, Real.log_mul hρ_pos.ne' hz_pos.ne']; push_cast; ring,
            norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        · simp only [hk, ↓reduceDIte]; split_ifs <;> simp
      · have := norm_le_pi_norm (tρ - tz) 0
        rw [Pi.sub_apply, show tρ 0 = -Complex.I * (Real.log ‖zρ‖ : ℂ) by simp [tρ, mkParam],
          show tz 0 = -Complex.I * (Real.log ‖z‖ : ℂ) by simp [tz, mkParam],
          show -Complex.I * (Real.log ‖zρ‖ : ℂ) - -Complex.I * (Real.log ‖z‖ : ℂ) =
            -Complex.I * (Real.log ρ : ℂ) by
              rw [hzρ_norm, Real.log_mul hρ_pos.ne' hz_pos.ne']; push_cast; ring,
          norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
    rw [hle, abs_of_neg (Real.log_neg hρ_pos hρ_lt_1)]
    have h := norm_log_le_two_mul_norm_sub_one (w := (ρ : ℂ)) (by
      rw [show (ρ : ℂ) - 1 = ((-t ^ 2 : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)]
      exact hc8c.le.trans (by norm_num))
    rw [← Complex.ofReal_log hρ_pos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (Real.log_neg hρ_pos hρ_lt_1),
      show (ρ : ℂ) - 1 = ((-t ^ 2 : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)] at h
    exact h
  have hlip_F : ∀ s₁ ∈ ball (0 : Param p) (2 * C.s₀), ∀ s₂ ∈ ball (0 : Param p) (2 * C.s₀),
      ∀ y ∈ E, ‖C.F ζ s₁ y - C.F ζ s₂ y‖ ≤ C_lip * ‖s₁ - s₂‖ := fun s₁ hs₁ s₂ hs₂ y hy => by
    by_cases hds : dist s₁ s₂ < 2 * C.s₀
    · simpa [dist_eq_norm, C_lip, show (4 * C.s₀) / 2 = 2 * C.s₀ by ring] using
        hFζ.lipschitz hy
          (by rwa [show (4 * C.s₀) / 2 = 2 * C.s₀ by ring])
          (by rwa [show (4 * C.s₀) / 2 = 2 * C.s₀ by ring])
          (by rwa [show (4 * C.s₀) / 2 = 2 * C.s₀ by ring])
    · push Not at hds
      have hbd : ‖C.F ζ s₁ y - C.F ζ s₂ y‖ ≤ C.K₀ := (norm_sub_le _ _).trans (by
        linarith [hFζ.bound s₁ (ball_subset_ball (by linarith [C.hs₀]) hs₁) y hy,
          hFζ.bound s₂ (ball_subset_ball (by linarith [C.hs₀]) hs₂) y hy])
      calc ‖C.F ζ s₁ y - C.F ζ s₂ y‖ ≤ C.K₀ := hbd
        _ = C_lip * (2 * C.s₀) := by dsimp only [C_lip]; field_simp [C.hs₀.ne']
        _ ≤ C_lip * ‖s₁ - s₂‖ := mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hC_lip.le
  have hlip_t : ∀ y ∈ E, ‖C.F ζ tρ y - C.F ζ tz y‖ ≤ 2 * C_lip * t ^ 2 := fun y hy =>
    calc ‖C.F ζ tρ y - C.F ζ tz y‖
        ≤ C_lip * ‖tρ - tz‖ := hlip_F tρ htρ_2s tz htz_2s y hy
      _ = C_lip * dist tρ tz := by rw [dist_eq_norm]
      _ ≤ C_lip * (2 * t ^ 2) := mul_le_mul_of_nonneg_left hdist_t hC_lip.le
      _ = 2 * C_lip * t ^ 2 := by ring
  have hw_mem_ρ : C.w zρ ∈ C.F ζ tρ '' U := by
    rw [← hGzρ_eq]; exact C.hw_mem zρ (hr₂_gt.trans_le hzρ_ge_r₂) hzρ_lt_1
  have hv_le : ‖v zρ‖ ≤ 1 - κ := hv zρ hzρ_gt_rv hzρ_lt_1
  have hw_le : ‖C.w zρ‖ ≤ C.K₀ / 2 := by
    obtain ⟨x, hx, hfx⟩ := hw_mem_ρ
    rw [← hfx]
    exact hFζ.bound tρ (ball_subset_ball (by linarith [C.hs₀]) htρ_s) x (ball_subset_closedBall hx)
  let p_tgt := (1 - (t : ℂ)) * C.w zρ + (t : ℂ) * v zρ + e
  rw [hGz_eq]
  -- Case split on `d = 1 - ‖z‖`.
  by_cases hd_ge : t ^ β ≤ 1 - ‖z‖
  · -- Case 1: `d ≥ t ^ β`, so `1 - ‖zρ‖ ≥ t ^ β`.
    have h1_zρ : t ^ β ≤ 1 - ‖zρ‖ := by rw [hzρ_norm]; nlinarith
    have hdepth_ρ : ∀ ξ ∈ T, c * t ^ (β * L) ≤ ‖C.w zρ - C.F ζ tρ ξ‖ := fun ξ hξ => by
      have h := (hdepth zρ hzρ_ge_r₂ hzρ_lt_1).2 ξ hξ
      rw [hζ_ρ] at h
      exact (mul_le_mul_of_nonneg_left (by
        rw [Real.rpow_mul ht_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le β) h1_zρ hL.le) hc.le).trans h
    have hmem_tz : C.w zρ ∈ C.F ζ tz '' U := by
      refine mem_image_of_segment_avoids_boundary hFζ
        (by rwa [show (4 * C.s₀) / 4 = C.s₀ by ring])
        (by rwa [show (4 * C.s₀) / 4 = C.s₀ by ring]) hw_mem_ρ fun τ ξ hξ heq => ?_
      let sτ := ((1 - τ.1 : ℝ) : ℂ) • tρ + (τ.1 : ℂ) • tz
      have hsτ_2s : sτ ∈ ball (0 : Param p) (2 * C.s₀) := by
        rw [mem_ball_zero_iff]
        have h1 : ‖tρ‖ < 2 * C.s₀ := mem_ball_zero_iff.mp htρ_2s
        have h2 : ‖tz‖ < 2 * C.s₀ := mem_ball_zero_iff.mp htz_2s
        calc ‖sτ‖ ≤ (1 - τ.1) * ‖tρ‖ + τ.1 * ‖tz‖ :=
              (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2), Real.norm_of_nonneg τ.2.1])
          _ < (1 - τ.1) * (2 * C.s₀) + τ.1 * (2 * C.s₀) := by
              by_cases hτ0 : τ.1 = 0
              · rw [hτ0]; linarith only [h1]
              · have hτp : 0 < τ.1 := lt_of_le_of_ne τ.2.1 (Ne.symm hτ0)
                have ha := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr τ.2.2)
                have hb := mul_lt_mul_of_pos_left h2 hτp
                linarith only [ha, hb]
          _ = 2 * C.s₀ := by ring
      have hdsτ : ‖sτ - tρ‖ ≤ ‖tz - tρ‖ := by
        have hsub : sτ - tρ = (τ.1 : ℂ) • (tz - tρ) := by
          ext k
          simp only [sτ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast; ring
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg τ.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) τ.2.2
      have hbd : ‖C.w zρ - C.F ζ tρ ξ‖ ≤ 2 * C_lip * t ^ 2 := by
        rw [heq]
        calc ‖C.F ζ sτ ξ - C.F ζ tρ ξ‖
            ≤ C_lip * ‖sτ - tρ‖ := hlip_F sτ hsτ_2s tρ htρ_2s ξ (sphere_subset_closedBall hξ)
          _ ≤ C_lip * ‖tz - tρ‖ := mul_le_mul_of_nonneg_left hdsτ hC_lip.le
          _ = C_lip * dist tρ tz := by rw [norm_sub_rev, ← dist_eq_norm]
          _ ≤ C_lip * (2 * t ^ 2) := mul_le_mul_of_nonneg_left hdist_t hC_lip.le
          _ = 2 * C_lip * t ^ 2 := by ring
      linarith only [hbd, hdepth_ρ ξ hξ, hc3]
    have hball_tz : ball (C.w zρ) (c * t ^ (β * L) - 2 * C_lip * t ^ 2) ⊆ C.F ζ tz '' U := by
      refine ball_subset_image_of_dist_boundary hFζ (by
        have := mem_ball_zero_iff.mp htz_s; linarith only [this, C.hs₀]) (by linarith only [hc3]) hmem_tz fun ξ hξ => ?_
      have htri := norm_sub_le (C.w zρ - C.F ζ tz ξ) (C.F ζ tρ ξ - C.F ζ tz ξ)
      rw [show (C.w zρ - C.F ζ tz ξ) - (C.F ζ tρ ξ - C.F ζ tz ξ) = C.w zρ - C.F ζ tρ ξ by ring] at htri
      linarith only [htri, hdepth_ρ ξ hξ, hlip_t ξ (sphere_subset_closedBall hξ)]
    apply hball_tz
    rw [mem_ball, dist_eq_norm]
    have hdiff : p_tgt - C.w zρ = (t : ℂ) * (v zρ - C.w zρ) + e := by dsimp only [p_tgt]; ring
    rw [hdiff]
    have hnorm_p : ‖(t : ℂ) * (v zρ - C.w zρ) + e‖ ≤ (C.K₀ + 1 + M) * t := by
      calc ‖(t : ℂ) * (v zρ - C.w zρ) + e‖
          ≤ t * (‖v zρ‖ + ‖C.w zρ‖) + ‖e‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht_pos.le
        _ ≤ t * ((1 - κ) + C.K₀ / 2) + M * t ^ 2 := by nlinarith only [ht_pos, hv_le, hw_le, he]
        _ ≤ (C.K₀ + 1 + M) * t := by
            have hMt : M * t ^ 2 ≤ M * t := by
              rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (by linarith only [ht_half])) ht_pos.le
            have ht1 : t * (1 - κ + C.K₀ / 2) ≤ (C.K₀ + 1) * t := by
              nlinarith only [C.hK₀, hκ, ht_pos]
            linarith only [hMt, ht1]
    linarith only [hnorm_p, hc2]
  · -- Case 2: `d = 1 - ‖z‖ < t ^ β`.
    push Not at hd_ge
    obtain ⟨x, hxU, hfx⟩ := hw_mem_ρ
    let x' : ℂ := (1 - (t : ℂ)) * x + (t : ℂ) * v zρ
    have hx'_norm : ‖x'‖ ≤ 1 - κ * t := by
      have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hxU
      calc ‖(1 - (t : ℂ)) * x + (t : ℂ) * v zρ‖
          ≤ (1 - t) * ‖x‖ + t * ‖v zρ‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht_half])]
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (1 - t) * 1 + t * (1 - κ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_lt.le (by linarith only [ht_half]))
              (mul_le_mul_of_nonneg_left hv_le ht_pos.le)
        _ = 1 - κ * t := by ring
    have hx'U : x' ∈ U := mem_ball_zero_iff.mpr (by nlinarith only [hx'_norm, hκ, ht_pos])
    have hlog_z_lt : |Real.log ‖z‖| ≤ 2 * t ^ β := by
      rw [abs_of_nonpos (Real.log_nonpos hz_pos.le hz_le)]
      have h := norm_log_le_two_mul_norm_sub_one (w := (‖z‖ : ℂ)) (by
        rw [show (‖z‖ : ℂ) - 1 = ((‖z‖ - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hz_le])]
        linarith only [hd_ge, hc8b])
      rw [← Complex.ofReal_log hz_pos.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (Real.log_nonpos hz_pos.le hz_le),
        show (‖z‖ : ℂ) - 1 = ((‖z‖ - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hz_le])] at h
      linarith only [h, hd_ge]
    have htz_le_2β : ‖tz‖ ≤ 2 * t ^ β := htz_norm.trans_le hlog_z_lt
    have hα_le : 2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖) ≤ (2 / C.s₀) * t ^ β := by
      have hden : 2 * C.s₀ ≤ 4 * C.s₀ - ‖tz‖ := by linarith [hc8a, C.hs₀]
      calc 2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖)
          ≤ 2 * ‖tz‖ / (2 * C.s₀) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith [C.hs₀]) hden
        _ ≤ 2 * (2 * t ^ β) / (2 * C.s₀) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith [C.hs₀])
        _ = (2 / C.s₀) * t ^ β := by field_simp [C.hs₀.ne']
    -- Lower bound on `‖F_ζ tz x' - F_ζ tz ξ‖ ≥ κ * t / 2` for all `ξ ∈ T`.
    have hdist_x' : ∀ ξ ∈ T, κ * t / 2 ≤ ‖C.F ζ tz x' - C.F ζ tz ξ‖ := fun ξ hξ => by
      have hxxi : κ * t ≤ ‖x' - ξ‖ := by
        have htri := norm_add_le x' (ξ - x')
        rw [add_sub_cancel, mem_sphere_zero_iff_norm.mp hξ, norm_sub_rev] at htri
        linarith only [htri, hx'_norm]
      have h1_log : Real.log (C.K₀ / (κ * t)) ≤ Real.log ((C.K₀ / κ) / t ^ (2 : ℝ)) := by
        have hK₀_pos : 0 < C.K₀ := by linarith only [C.hK₀]
        apply Real.log_le_log (div_pos hK₀_pos (mul_pos hκ ht_pos))
        have ht2 : t ^ (2 : ℝ) ≤ t := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith only [ht_pos, ht_half]
        rw [div_div]
        exact div_le_div_of_nonneg_left hK₀_pos.le (mul_pos hκ (Real.rpow_pos_of_pos ht_pos 2))
          (mul_le_mul_of_nonneg_left ht2 hκ.le)
      have hlog_cond : (2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖)) * Real.log (C.K₀ / (κ * t)) ≤ Real.log 2 := by
        have hα_nn : 0 ≤ 2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖) :=
          div_nonneg (by positivity) (by linarith only [mem_ball_zero_iff.mp htz_s, C.hs₀])
        have hlog_nn : 0 ≤ Real.log (C.K₀ / (κ * t)) :=
          Real.log_nonneg ((one_le_div (mul_pos hκ ht_pos)).mpr (by nlinarith only [C.hK₀, hκ_le, ht_half, ht_pos]))
        calc (2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖)) * Real.log (C.K₀ / (κ * t))
            ≤ ((2 / C.s₀) * t ^ β) * Real.log ((C.K₀ / κ) / t ^ (2 : ℝ)) :=
              mul_le_mul hα_le h1_log hlog_nn (by have := C.hs₀; positivity)
          _ ≤ (4 / C.s₀) * (t ^ β * Real.log ((C.K₀ / κ) / t ^ (2 : ℝ))) := by
              have hnn : 0 ≤ t ^ β * Real.log ((C.K₀ / κ) / t ^ (2 : ℝ)) :=
                mul_nonneg (Real.rpow_nonneg ht_pos.le β) (hlog_nn.trans h1_log)
              have h24 : 2 / C.s₀ ≤ 4 / C.s₀ := div_le_div_of_nonneg_right (by norm_num) C.hs₀.le
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right h24 hnn
          _ ≤ Real.log 2 := hc6.le
      exact chord_lower_bdry hFζ C.hK₀ (by rwa [show (4 * C.s₀) / 4 = C.s₀ by ring])
        hx'U hξ hκ ht_pos (by linarith only [ht_half]) hxxi hlog_cond
    have hball_x' : ball (C.F ζ tz x') (κ * t / 2) ⊆ C.F ζ tz '' U :=
      ball_subset_image_of_dist_boundary hFζ (by
        have := mem_ball_zero_iff.mp htz_s; linarith only [this, C.hs₀]) (by positivity) ⟨x', hx'U, rfl⟩ hdist_x'
    -- Bound `‖p_tgt - F_ζ tz x'‖ < κ * t / 2` using the 4-term identity.
    apply hball_x'
    rw [mem_ball, dist_eq_norm]
    have h4 : p_tgt - C.F ζ tz x' =
        (1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) +
        (t : ℂ) * (x - C.F ζ tz x) -
        (C.F ζ tz x' - C.F ζ tz x - (x' - x)) + e := by
      dsimp only [p_tgt, x']; rw [← hfx]; ring
    rw [h4]
    have ht1_le : ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x)‖ ≤ 2 * C_lip * t ^ 2 := by
      rw [norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht_half])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht_pos])).trans
        (hlip_t x (ball_subset_closedBall hxU))
    have ht2_le : ‖(t : ℂ) * (x - C.F ζ tz x)‖ ≤ 2 * C_lip * t * t ^ β := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
      have h0 := hlip_F tz htz_2s 0 (mem_ball_self (by linarith only [C.hs₀])) x (ball_subset_closedBall hxU)
      rw [sub_zero, hFζ.base x (ball_subset_closedBall hxU)] at h0
      calc t * ‖C.F ζ tz x - x‖
          ≤ t * (C_lip * ‖tz‖) := mul_le_mul_of_nonneg_left h0 ht_pos.le
        _ ≤ t * (C_lip * (2 * t ^ β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htz_le_2β hC_lip.le) ht_pos.le
        _ = 2 * C_lip * t * t ^ β := by ring
    have ht3_le : ‖C.F ζ tz x' - C.F ζ tz x - (x' - x)‖ ≤
        (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (3 / 2 : ℝ) + κ / 4 * t := by
      by_cases hxx : x' = x
      · simp only [hxx, sub_self, norm_zero]
        have hK₀_nn : 0 ≤ C.K₀ := by linarith only [C.hK₀]
        positivity
      have hdiff_le : ‖x' - x‖ ≤ 2 * t := by
        rw [show x' - x = (t : ℂ) * (v zρ - x) by dsimp only [x']; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have htri := norm_sub_le (v zρ) x
        have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hxU
        nlinarith only [htri, hv_le, hx1, hκ, ht_pos]
      by_cases hshort : ‖x' - x‖ < t ^ 2
      · have hpos_d : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
        have hα4 : 2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖) ≤ 1 / 4 := by
          have : ‖tz‖ ≤ C.s₀ / 4 := by linarith only [htz_le_2β, hc8a]
          rw [div_le_div_iff₀ (by linarith only [this, C.hs₀]) (by norm_num)]; linarith only [this, C.hs₀]
        have hrat : 1 ≤ C.K₀ / ‖x' - x‖ := (one_le_div hpos_d).mpr (by
          linarith only [norm_sub_le x' x, mem_ball_zero_iff.mp hx'U, mem_ball_zero_iff.mp hxU, C.hK₀])
        have hup := (hFζ.chord_bounds (ball_subset_ball (by linarith only [C.hs₀]) htz_s)
          (ball_subset_closedBall hx'U) (ball_subset_closedBall hxU)).2
        have hch : ‖C.F ζ tz x' - C.F ζ tz x‖ ≤ C.K₀ ^ (1 / 4 : ℝ) * ‖x' - x‖ ^ (3 / 4 : ℝ) := by
          calc ‖C.F ζ tz x' - C.F ζ tz x‖
              ≤ ‖x' - x‖ * (C.K₀ / ‖x' - x‖) ^ (2 * ‖tz‖ / (4 * C.s₀ - ‖tz‖)) := hup
            _ ≤ ‖x' - x‖ * (C.K₀ / ‖x' - x‖) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrat hα4) hpos_d.le
            _ = C.K₀ ^ (1 / 4 : ℝ) * ‖x' - x‖ ^ (3 / 4 : ℝ) := by
                rw [Real.div_rpow (by linarith only [C.hK₀]) hpos_d.le, mul_div_left_comm]
                have := Real.rpow_sub hpos_d (1 : ℝ) (1 / 4 : ℝ)
                simp only [Real.rpow_one, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at this
                rw [← this]
        have hpow_t : ‖x' - x‖ ^ (3 / 4 : ℝ) ≤ t ^ (3 / 2 : ℝ) := by
          have := Real.rpow_le_rpow hpos_d.le hshort.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
          rwa [show t ^ 2 = t ^ (2 : ℝ) by norm_num, ← Real.rpow_mul ht_pos.le,
            show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num] at this
        have ht2_le_32 : t ^ 2 ≤ t ^ (3 / 2 : ℝ) := by
          rw [show t ^ 2 = t ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith only [ht_half]) (by norm_num)
        calc ‖C.F ζ tz x' - C.F ζ tz x - (x' - x)‖
            ≤ ‖C.F ζ tz x' - C.F ζ tz x‖ + ‖x' - x‖ := norm_sub_le _ _
          _ ≤ C.K₀ ^ (1 / 4 : ℝ) * t ^ (3 / 2 : ℝ) + t ^ 2 := by
              exact add_le_add (hch.trans (mul_le_mul_of_nonneg_left hpow_t (Real.rpow_nonneg (by linarith only [C.hK₀]) _))) hshort.le
          _ ≤ (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (3 / 2 : ℝ) + κ / 4 * t := by
              have hnn : 0 ≤ κ / 4 * t := by positivity
              linarith only [ht2_le_32, hnn]
      · push Not at hshort
        have hsp := chordLog_spec hFζ (ball_subset_closedBall hx'U) (ball_subset_closedBall hxU) hxx
        have hL_le : ‖chordLog hFζ (ball_subset_closedBall hx'U) (ball_subset_closedBall hxU) hxx tz‖ ≤
            (2 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))) := by
          have h1 := hsp.2.2.2 tz (ball_subset_ball (by linarith only [C.hs₀]) htz_s)
          have hden : 2 * C.s₀ ≤ 4 * C.s₀ - ‖tz‖ := by linarith only [htz_le_2β, hc8a, C.hs₀]
          have hpos_d : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
          have hlog_le : Real.log (C.K₀ / ‖x' - x‖) ≤ Real.log (C.K₀ / t ^ (2 : ℝ)) :=
            Real.log_le_log (div_pos (by linarith only [C.hK₀]) hpos_d)
              (div_le_div_of_nonneg_left (by linarith only [C.hK₀]) (Real.rpow_pos_of_pos ht_pos 2)
                (by rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))
          have hlog_nn : 0 ≤ Real.log (C.K₀ / ‖x' - x‖) := Real.log_nonneg ((one_le_div hpos_d).mpr (by
              linarith only [norm_sub_le x' x, mem_ball_zero_iff.mp hx'U, mem_ball_zero_iff.mp hxU, C.hK₀]))
          calc ‖chordLog hFζ _ _ _ tz‖
              ≤ 2 * Real.log (C.K₀ / ‖x' - x‖) * ‖tz‖ / (4 * C.s₀ - ‖tz‖) := h1
            _ ≤ 2 * Real.log (C.K₀ / ‖x' - x‖) * ‖tz‖ / (2 * C.s₀) :=
                div_le_div_of_nonneg_left (by nlinarith only [hlog_nn, norm_nonneg tz]) (by linarith only [C.hs₀]) hden
            _ ≤ 2 * Real.log (C.K₀ / t ^ (2 : ℝ)) * (2 * t ^ β) / (2 * C.s₀) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) htz_le_2β
                    (norm_nonneg tz) (by linarith only [hlog_nn, hlog_le]))
                  (by linarith only [C.hs₀])
            _ = (2 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))) := by field_simp [C.hs₀.ne']
        have hL_nn : 0 ≤ t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ)) := by
          have hpos_d : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
          have hl1 : 0 ≤ Real.log (C.K₀ / ‖x' - x‖) := Real.log_nonneg ((one_le_div hpos_d).mpr (by
            linarith only [norm_sub_le x' x, mem_ball_zero_iff.mp hx'U, mem_ball_zero_iff.mp hxU, C.hK₀]))
          have hl2 : Real.log (C.K₀ / ‖x' - x‖) ≤ Real.log (C.K₀ / t ^ (2 : ℝ)) :=
            Real.log_le_log (div_pos (by linarith only [C.hK₀]) hpos_d)
              (div_le_div_of_nonneg_left (by linarith only [C.hK₀]) (Real.rpow_pos_of_pos ht_pos 2)
                (by rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))
          exact mul_nonneg (Real.rpow_nonneg ht_pos.le β) (hl1.trans hl2)
        let Lch := chordLog hFζ (ball_subset_closedBall hx'U) (ball_subset_closedBall hxU) hxx tz
        have hL_lt1 : ‖Lch‖ ≤ 1 := by
          have h28 : 2 / C.s₀ ≤ 8 / C.s₀ := div_le_div_of_nonneg_right (by norm_num) C.hs₀.le
          exact (hL_le.trans (mul_le_mul_of_nonneg_right h28 hL_nn)).trans hc5a.le
        have hexp_sub : ‖Complex.exp Lch - 1‖ ≤ 2 * ‖Lch‖ :=
          (Complex.norm_exp_sub_one_le hL_lt1).trans_eq (by ring)
        have hfac : C.F ζ tz x' - C.F ζ tz x - (x' - x) = (x' - x) * (Complex.exp Lch - 1) := by
          dsimp only [Lch]
          rw [hsp.2.2.1 tz (ball_subset_ball (by linarith only [C.hs₀]) htz_s)]
          field_simp [sub_ne_zero.mpr hxx]
        rw [hfac, norm_mul]
        calc ‖x' - x‖ * ‖Complex.exp Lch - 1‖
            ≤ (2 * t) * (2 * ((2 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))))) :=
              mul_le_mul hdiff_le (hexp_sub.trans (by linarith only [hL_le])) (norm_nonneg _) (by positivity)
          _ = ((8 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ)))) * t := by ring
          _ ≤ κ / 4 * t := by
              have hle : (8 / C.s₀) * (t ^ β * Real.log (C.K₀ / t ^ (2 : ℝ))) ≤ κ / 4 := by
                linarith only [hc5b, hκ]
              exact mul_le_mul_of_nonneg_right hle ht_pos.le
          _ ≤ (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (3 / 2 : ℝ) + κ / 4 * t := by
              have hnn : 0 ≤ (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (3 / 2 : ℝ) := by
                have hK₀_nn : 0 ≤ C.K₀ := by linarith only [C.hK₀]
                positivity
              linarith only [hnn]
    have hsum_le : ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) + (t : ℂ) * (x - C.F ζ tz x) -
        (C.F ζ tz x' - C.F ζ tz x - (x' - x)) + e‖ ≤
        (2 * C_lip * t + 2 * C_lip * t ^ β + (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (1 / 2 : ℝ) + M * t) * t + κ / 4 * t := by
      have htri : ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) + (t : ℂ) * (x - C.F ζ tz x) -
          (C.F ζ tz x' - C.F ζ tz x - (x' - x)) + e‖ ≤
          ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x)‖ + ‖(t : ℂ) * (x - C.F ζ tz x)‖ +
          ‖C.F ζ tz x' - C.F ζ tz x - (x' - x)‖ + ‖e‖ := by
        calc _ ≤ ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) + (t : ℂ) * (x - C.F ζ tz x) -
                (C.F ζ tz x' - C.F ζ tz x - (x' - x))‖ + ‖e‖ := norm_add_le _ _
          _ ≤ ‖(1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) + (t : ℂ) * (x - C.F ζ tz x)‖ +
                ‖C.F ζ tz x' - C.F ζ tz x - (x' - x)‖ + ‖e‖ := by
              linarith only [norm_sub_le ((1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x) + (t : ℂ) * (x - C.F ζ tz x))
                (C.F ζ tz x' - C.F ζ tz x - (x' - x))]
          _ ≤ _ := by
              linarith only [norm_add_le ((1 - (t : ℂ)) * (C.F ζ tρ x - C.F ζ tz x))
                ((t : ℂ) * (x - C.F ζ tz x))]
      have ht3_pow : t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t := by
        rw [← Real.rpow_add_one ht_pos.ne', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      rw [ht3_pow] at ht3_le
      linarith only [htri, ht1_le, ht2_le, ht3_le, he]
    calc _ ≤ (2 * C_lip * t + 2 * C_lip * t ^ β + (C.K₀ ^ (1 / 4 : ℝ) + 1) * t ^ (1 / 2 : ℝ) + M * t) * t + κ / 4 * t := hsum_le
      _ < κ / 4 * t + κ / 4 * t := by linarith only [mul_lt_mul_of_pos_right hc7 ht_pos]
      _ = κ * t / 2 := by ring

end FiberSetup
