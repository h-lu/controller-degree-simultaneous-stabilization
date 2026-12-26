module

public import Boundary12.CoverFamily
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Additive transport upgrade for `CoverFamily`: attaches the local target
homeomorphisms `h ζ t` satisfying eq. (4.1) (`π_λ(F_λ(x)) = h_λ(π_ζ(x))`) with
uniform bi-Lipschitz bounds and uniform continuity as `t → 0`, plus a direct
`radial_lift` helper along any continuous path in a single parameter chart. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup
open scoped ComplexConjugate Topology

namespace FiberSetup

variable {p : ℕ}

/-- Target-homeomorphism transport data attached to a `CoverFamily` (eq. 4.1). -/
structure CoverTransport {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) where
  s₁ : ℝ
  hs₁ : 0 < s₁
  hs₁_le : s₁ ≤ C.s₀
  K₁ : ℝ
  hK₁ : 2 < K₁
  F : ℂ → Param p → ℂ → ℂ
  hF : ∀ ζ ∈ T, Bounded (4 * s₁) K₁ (F ζ)
  hG_eq : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₁),
    C.G (paramZ ζ t) (paramE t) = F ζ t '' U
  h : ℂ → Param p → ℂ → ℂ
  hh_bij : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₁), Function.Bijective (h ζ t)
  hh_zero : ∀ ζ ∈ T, ∀ y : ℂ, h ζ 0 y = y
  hh_cont : ∀ ζ ∈ T, ContinuousOn (fun q : Param p × ℂ => h ζ q.1 q.2)
    (ball (0 : Param p) (4 * s₁) ×ˢ univ)
  hh_lip : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ y₁ y₂ : ℂ,
    (1 / 3 : ℝ) * ‖y₁ - y₂‖ ≤ ‖h ζ t y₁ - h ζ t y₂‖ ∧
    ‖h ζ t y₁ - h ζ t y₂‖ ≤ 3 * ‖y₁ - y₂‖
  hh_unif_t : ∀ M : ℝ, 0 ≤ M → ∀ ε > 0, ∃ δ > 0,
    ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (min (4 * s₁) δ), ∀ y : ℂ, ‖y‖ ≤ M →
      ‖h ζ t y - y‖ < ε
  hh_map : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₁),
    h ζ t '' punctureSet V c₀ i₀ ζ 0 = punctureSet V c₀ i₀ (paramZ ζ t) (paramE t)
  hh_comm : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ x ∈ U,
    C.π (paramZ ζ t) (paramE t) (F ζ t x) = h ζ t (C.π ζ 0 x)

/-- Homeomorphism wrapper for `T_cov.h ζ t`. -/
def CoverTransport.targetHomeomorph {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T) {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * T_cov.s₁)) : ℂ ≃ₜ ℂ :=
  let e := Equiv.ofBijective (T_cov.h ζ t) (T_cov.hh_bij ζ hζ t ht)
  { toEquiv := e
    continuous_toFun := T_cov.hh_cont ζ hζ |>.comp_continuous
      (continuous_const.prodMk continuous_id) fun y => ⟨ht, mem_univ y⟩
    continuous_invFun := by
      refine (LipschitzWith.of_dist_le_mul (K := 3) fun y₁ y₂ => ?_).continuous
      have hlow := (T_cov.hh_lip ζ hζ t ht (e.symm y₁) (e.symm y₂)).1
      have h1 : T_cov.h ζ t (e.symm y₁) = y₁ := e.apply_symm_apply y₁
      have h2 : T_cov.h ζ t (e.symm y₂) = y₂ := e.apply_symm_apply y₂
      rw [h1, h2] at hlow
      rw [dist_eq_norm, dist_eq_norm]
      change ‖e.symm y₁ - e.symm y₂‖ ≤ (3 : ℝ) * ‖y₁ - y₂‖
      linarith }

/-- Total inverse function `(t, y) ↦ (h ζ t)⁻¹ y` (identity outside the chart domain). -/
def CoverTransport.invH {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    (ζ : ℂ) (t : Param p) (y : ℂ) : ℂ := by
  classical
  exact if h : ζ ∈ T ∧ t ∈ ball (0 : Param p) (4 * T_cov.s₁) then
    (T_cov.targetHomeomorph h.1 h.2).symm y
  else y

theorem CoverTransport.h_invH {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T) {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * T_cov.s₁)) (y : ℂ) :
    T_cov.h ζ t (T_cov.invH ζ t y) = y := by
  dsimp only [CoverTransport.invH]; rw [dite_eq_left ⟨hζ, ht⟩]
  exact (T_cov.targetHomeomorph hζ ht).apply_symm_apply y

theorem CoverTransport.invH_h {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T) {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * T_cov.s₁)) (y : ℂ) :
    T_cov.invH ζ t (T_cov.h ζ t y) = y := by
  dsimp only [CoverTransport.invH]; rw [dite_eq_left ⟨hζ, ht⟩]
  exact (T_cov.targetHomeomorph hζ ht).symm_apply_apply y

/-- Inverse bi-Lipschitz bounds for `T_cov.targetHomeomorph`. -/
theorem CoverTransport.inv_lip {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T) {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * T_cov.s₁))
    (y₁ y₂ : ℂ) :
    (1 / 3 : ℝ) * ‖y₁ - y₂‖ ≤ ‖T_cov.invH ζ t y₁ - T_cov.invH ζ t y₂‖ ∧
    ‖T_cov.invH ζ t y₁ - T_cov.invH ζ t y₂‖ ≤ 3 * ‖y₁ - y₂‖ := by
  have hb := T_cov.hh_lip ζ hζ t ht (T_cov.invH ζ t y₁) (T_cov.invH ζ t y₂)
  rw [T_cov.h_invH hζ ht y₁, T_cov.h_invH hζ ht y₂] at hb
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Joint continuity of the inverse transport map `(t, y) ↦ (h ζ t)⁻¹ y`. -/
theorem CoverTransport.hh_inv_cont {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T) :
    ContinuousOn (fun q : Param p × ℂ => T_cov.invH ζ q.1 q.2)
      (ball (0 : Param p) (4 * T_cov.s₁) ×ˢ univ) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let x₀ := T_cov.invH ζ t₀ y₀
  have hx₀ : T_cov.h ζ t₀ x₀ = y₀ := T_cov.h_invH hζ ht₀ y₀
  have hc : ContinuousAt (fun t : Param p => T_cov.h ζ t x₀) t₀ := by
    have h1 : ContinuousAt (fun q : Param p × ℂ => T_cov.h ζ q.1 q.2) (t₀, x₀) :=
      (T_cov.hh_cont ζ hζ).continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩)
    exact ContinuousAt.comp (g := fun q : Param p × ℂ => T_cov.h ζ q.1 q.2)
      (f := fun t : Param p => (t, x₀)) h1
      (continuousAt_id.prodMk (continuousAt_const (y := x₀)))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hc (ε / 6) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.mp (isOpen_ball (x := (0 : Param p)) (ε := 4 * T_cov.s₁)) t₀ ht₀
  refine ⟨min δ₁ (min δ₂ (ε / 6)), lt_min hδ₁ (lt_min hδ₂ (by positivity)), fun q hq => ?_⟩
  have hdt : dist q.1 t₀ < min δ₁ (min δ₂ (ε / 6)) :=
    (le_max_left (dist q.1 t₀) (dist q.2 y₀)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hdy : dist q.2 y₀ < min δ₁ (min δ₂ (ε / 6)) :=
    (le_max_right (dist q.1 t₀) (dist q.2 y₀)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hqt : q.1 ∈ ball (0 : Param p) (4 * T_cov.s₁) :=
    hδ₂' (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlow := (T_cov.hh_lip ζ hζ q.1 hqt (T_cov.invH ζ q.1 q.2) x₀).1
  rw [T_cov.h_invH hζ hqt q.2] at hlow
  have hHt : ‖T_cov.h ζ q.1 x₀ - y₀‖ < ε / 6 := by
    rw [← hx₀, ← dist_eq_norm]
    exact hδ₁' (hdt.trans_le (min_le_left _ _))
  have hdy' : ‖q.2 - y₀‖ < ε / 6 := by
    rw [← dist_eq_norm]; exact hdy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htri : ‖q.2 - T_cov.h ζ q.1 x₀‖ ≤ ‖q.2 - y₀‖ + ‖T_cov.h ζ q.1 x₀ - y₀‖ := by
    have := norm_sub_le (q.2 - y₀) (T_cov.h ζ q.1 x₀ - y₀)
    simpa [sub_sub_sub_cancel_right] using this
  rw [dist_eq_norm]; linarith

/-- Unique path lifting along a continuous path in a single parameter chart using eq. (4.1). -/
theorem CoverTransport.radial_lift {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} (T_cov : CoverTransport C)
    {ζ : ℂ} (hζ : ζ ∈ T)
    {t_path : unitInterval → Param p} (ht_cont : Continuous t_path)
    (ht_mem : ∀ s : unitInterval, t_path s ∈ ball (0 : Param p) T_cov.s₁)
    {y_path : unitInterval → ℂ} (hy_cont : Continuous y_path)
    (hy_av : ∀ s : unitInterval,
      y_path s ∉ punctureSet V c₀ i₀ (paramZ ζ (t_path s)) (paramE (t_path s)))
    {w₀ : ℂ} (hw₀_mem : w₀ ∈ C.G (paramZ ζ (t_path 0)) (paramE (t_path 0)))
    (hw₀_proj : C.π (paramZ ζ (t_path 0)) (paramE (t_path 0)) w₀ = y_path 0) :
    ∃! w_path : unitInterval → ℂ,
      Continuous w_path ∧
      w_path 0 = w₀ ∧
      (∀ s : unitInterval, w_path s ∈ C.G (paramZ ζ (t_path s)) (paramE (t_path s))) ∧
      (∀ s : unitInterval, C.π (paramZ ζ (t_path s)) (paramE (t_path s)) (w_path s) = y_path s) := by
  have ht_mem4 : ∀ s : unitInterval, t_path s ∈ ball (0 : Param p) (4 * T_cov.s₁) :=
    fun s => ball_subset_ball (by linarith [T_cov.hs₁]) (ht_mem s)
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hlog0 : |Real.log ‖ζ‖| < C.s₀ := by rw [hζ_norm, Real.log_one, abs_zero]; exact C.hs₀
  have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hG0U : C.G ζ 0 = U := C.hG_unit ζ 0 hζ_norm hE0 (fun _ => by simp)
  let hinv : unitInterval → ℂ := fun s => T_cov.invH ζ (t_path s) (y_path s)
  have hhinv_cont : Continuous hinv :=
    (T_cov.hh_inv_cont hζ).comp_continuous (ht_cont.prodMk hy_cont)
      fun s => ⟨ht_mem4 s, mem_univ _⟩
  have hhinv_av : ∀ s : unitInterval, hinv s ∈ (punctureSet V c₀ i₀ ζ 0)ᶜ := fun s hs => by
    apply hy_av s
    rw [← T_cov.hh_map ζ hζ (t_path s) (ht_mem4 s)]
    exact ⟨hinv s, hs, T_cov.h_invH hζ (ht_mem4 s) (y_path s)⟩
  let eF0 : U ≃ₜ (C.G ζ 0 : Set ℂ) := Homeomorph.setCongr hG0U.symm
  have ht_0_le : ‖t_path 0‖ ≤ 4 * T_cov.s₁ / 4 := by
    have := mem_ball_zero_iff.mp (ht_mem 0); linarith
  let eF_start : U ≃ₜ (C.G (paramZ ζ (t_path 0)) (paramE (t_path 0)) : Set ℂ) :=
    ((T_cov.hF ζ hζ).fiberHomeomorph ht_0_le).trans
      (Homeomorph.setCongr (T_cov.hG_eq ζ hζ (t_path 0) (ht_mem4 0)).symm)
  let x₀_U : U := eF_start.symm ⟨w₀, hw₀_mem⟩
  have hF0_eq : T_cov.F ζ (t_path 0) x₀_U.1 = w₀ :=
    congrArg Subtype.val (eF_start.apply_symm_apply ⟨w₀, hw₀_mem⟩)
  have hx₀_proj : C.π ζ 0 (eF0 x₀_U).1 = hinv 0 := by
    have hc0 := T_cov.hh_comm ζ hζ (t_path 0) (ht_mem4 0) x₀_U.1 x₀_U.2
    rw [hF0_eq, hw₀_proj] at hc0
    exact (T_cov.hh_bij ζ hζ (t_path 0) (ht_mem4 0)).1
      (by change T_cov.h ζ (t_path 0) (C.π ζ 0 x₀_U.1) = _; rw [← hc0, T_cov.h_invH hζ (ht_mem4 0) (y_path 0)])
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have : SimplyConnectedSpace unitInterval := inferInstance
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let hP : C(unitInterval, ℂ) := ⟨hinv, hhinv_cont⟩
  obtain ⟨L, ⟨hL0, hLl⟩, hLuniq⟩ := (C.hπ_cov ζ 0 hζ_ne hlog0 hE0).existsUnique_continuousMap_lifts hP
    (a₀ := 0) (e₀ := eF0 x₀_U) hx₀_proj hhinv_av
  let w_path : unitInterval → ℂ := fun s => T_cov.F ζ (t_path s) (L s).1
  have hL_U : ∀ s : unitInterval, (L s).1 ∈ U := fun s => hG0U ▸ (L s).2
  have hw_cont : Continuous w_path :=
    (T_cov.hF ζ hζ).continuousOn_joint.comp_continuous
      (ht_cont.prodMk (continuous_subtype_val.comp L.continuous))
      fun s => ⟨ball_subset_closedBall (by simpa [show 4 * T_cov.s₁ / 4 = T_cov.s₁ by ring] using ht_mem s),
        ball_subset_closedBall (hL_U s)⟩
  have hw_0 : w_path 0 = w₀ := by dsimp only [w_path]; rw [hL0]; exact hF0_eq
  have hw_mem : ∀ s, w_path s ∈ C.G (paramZ ζ (t_path s)) (paramE (t_path s)) := fun s => by
    rw [T_cov.hG_eq ζ hζ (t_path s) (ht_mem4 s)]
    exact ⟨(L s).1, hL_U s, rfl⟩
  have hw_proj : ∀ s, C.π (paramZ ζ (t_path s)) (paramE (t_path s)) (w_path s) = y_path s := fun s => by
    dsimp only [w_path]
    rw [T_cov.hh_comm ζ hζ (t_path s) (ht_mem4 s) (L s).1 (hL_U s)]
    have hs := congrFun hLl s
    change C.π ζ 0 (L s).1 = hinv s at hs
    rw [hs]; exact T_cov.h_invH hζ (ht_mem4 s) (y_path s)
  refine ⟨w_path, ⟨hw_cont, hw_0, hw_mem, hw_proj⟩, ?_⟩
  rintro w' ⟨hw'_cont, hw'_0, hw'_mem, hw'_proj⟩
  have hinv_mem : ∀ s : unitInterval, ∃ x : U, T_cov.F ζ (t_path s) x.1 = w' s := fun s => by
    have hm : w' s ∈ T_cov.F ζ (t_path s) '' U :=
      (T_cov.hG_eq ζ hζ (t_path s) (ht_mem4 s)) ▸ hw'_mem s
    obtain ⟨x, hx, heq⟩ := hm; exact ⟨⟨x, hx⟩, heq⟩
  let x' : unitInterval → U := fun s => Classical.choose (hinv_mem s)
  have hx'_eq : ∀ s, T_cov.F ζ (t_path s) (x' s).1 = w' s := fun s => Classical.choose_spec (hinv_mem s)
  have hx'_cont : Continuous x' := by
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun s₀ => ?_)
    by_contra hnc
    rw [Metric.continuousAt_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hbad⟩ := hnc
    choose sn hsn_d hsn_e using fun n : ℕ => hbad (1 / (n + 1 : ℝ)) (by positivity)
    have hsn_t : Tendsto sn atTop (𝓝 s₀) := Metric.tendsto_atTop.mpr fun δ hδ => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => (hsn_d n).trans ?_⟩
      rw [one_div_lt (by positivity) hδ]
      exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
    obtain ⟨x_lim, hx_lim_E, φ, hφ, hlim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun n => ball_subset_closedBall (x' (sn n)).2)
    have hFt_lim : Tendsto (fun n => T_cov.F ζ (t_path (sn (φ n))) (x' (sn (φ n))).1) atTop
        (𝓝 (T_cov.F ζ (t_path s₀) x_lim)) :=
      ((T_cov.hF ζ hζ).continuousOn_joint.continuousWithinAt
        ⟨ball_subset_closedBall (by simpa [show 4 * T_cov.s₁ / 4 = T_cov.s₁ by ring] using ht_mem s₀),
          hx_lim_E⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((ht_cont.continuousAt.tendsto.comp (hsn_t.comp hφ.tendsto_atTop)).prodMk_nhds hlim)
          (Eventually.of_forall fun n => ⟨ball_subset_closedBall (by simpa [show 4 * T_cov.s₁ / 4 = T_cov.s₁ by ring] using ht_mem _),
            ball_subset_closedBall (x' _).2⟩))
    have hFt_w : Tendsto (fun n => T_cov.F ζ (t_path (sn (φ n))) (x' (sn (φ n))).1) atTop
        (𝓝 (w' s₀)) := by
      simp_rw [hx'_eq]; exact hw'_cont.continuousAt.tendsto.comp (hsn_t.comp hφ.tendsto_atTop)
    have heq_w : T_cov.F ζ (t_path s₀) x_lim = T_cov.F ζ (t_path s₀) (x' s₀).1 := by
      rw [hx'_eq s₀]; exact tendsto_nhds_unique hFt_lim hFt_w
    have heq_x : x_lim = (x' s₀).1 :=
      (T_cov.hF ζ hζ).inj (t_path s₀) (ht_mem4 s₀) hx_lim_E (ball_subset_closedBall (x' s₀).2) heq_w
    rw [heq_x] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact (not_lt.mpr (hsn_e (φ N))) (hN N le_rfl)
  let L' : C(unitInterval, C.G ζ 0) :=
    ⟨fun s => eF0 (x' s), eF0.continuous.comp hx'_cont⟩
  have hL'_0 : L' 0 = eF0 x₀_U := by
    apply Subtype.ext; change (x' 0).1 = x₀_U.1
    exact (T_cov.hF ζ hζ).inj (t_path 0) (ht_mem4 0)
      (ball_subset_closedBall (x' 0).2) (ball_subset_closedBall x₀_U.2)
      ((hx'_eq 0).trans (hw'_0.trans hF0_eq.symm))
  have hL'_l : (fun w : C.G ζ 0 => C.π ζ 0 w.1) ∘ L' = hP := by
    funext s
    change C.π ζ 0 (x' s).1 = hinv s
    have hc := T_cov.hh_comm ζ hζ (t_path s) (ht_mem4 s) (x' s).1 (x' s).2
    rw [hx'_eq s, hw'_proj s] at hc
    exact (T_cov.hh_bij ζ hζ (t_path s) (ht_mem4 s)).1
      (by rw [← hc, T_cov.h_invH hζ (ht_mem4 s)])
  have hL'_eq : L' = L := hLuniq L' ⟨hL'_0, hL'_l⟩
  funext s
  rw [← hx'_eq s]
  dsimp only [w_path]
  have := congrArg (fun M : C(unitInterval, C.G ζ 0) => (M s).1) hL'_eq
  exact congrArg (T_cov.F ζ (t_path s)) this

/-- Agreement of a `CoverFamily` with any `LocalChart` centered at `ζ ∈ T`. -/
private theorem cover_localChart_agree {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {ζ : ℂ} (hζ : ζ ∈ T)
    (LC : LocalChart V c₀ i₀ C.ψ ζ) :
    let s_ov := min (LC.s / 4) (C.s₀ / 4)
    ∀ t ∈ ball (0 : Param p) s_ov,
      C.G (paramZ ζ t) (paramE t) = LC.F t '' U ∧
      ∀ w ∈ C.G (paramZ ζ t) (paramE t), C.π (paramZ ζ t) (paramE t) w = LC.P (t, w) := by
  intro s_ov
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hs_ov : 0 < s_ov := lt_min (by linarith [LC.hs]) (by linarith [C.hs₀])
  let c : Fin (1 + 2 * p) → ℝ := fun _ => 0
  let r : Fin (1 + 2 * p) → ℝ := fun _ => s_ov
  have hΩ_eq : (Set.univ.pi fun k => ball (c k : ℂ) (r k)) = ball (0 : Param p) s_ov := by
    ext t; simp only [Set.mem_pi, mem_univ, forall_const, c, Complex.ofReal_zero,
      mem_ball, dist_zero_right, r, pi_norm_lt_iff hs_ov]
  have hΩ_LC : ∀ t ∈ ball (0 : Param p) s_ov, t ∈ ball (0 : Param p) (LC.s / 4) :=
    fun t ht => ball_subset_ball (min_le_left _ _) ht
  have hΩ_C : ∀ t ∈ ball (0 : Param p) s_ov, t ∈ ball (0 : Param p) C.s₀ :=
    fun t ht => ball_subset_ball ((min_le_right _ _).trans (by linarith [C.hs₀])) ht
  have hΩ_C4 : ∀ t ∈ ball (0 : Param p) s_ov, t ∈ ball (0 : Param p) (4 * C.s₀ / 4) :=
    fun t ht => by rw [show 4 * C.s₀ / 4 = C.s₀ by ring]; exact hΩ_C t ht
  have hΩ_C4' : ∀ t ∈ ball (0 : Param p) s_ov, t ∈ ball (0 : Param p) (4 * C.s₀) :=
    fun t ht => ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht)
  have hE_lt : ∀ t ∈ ball (0 : Param p) s_ov, ∀ i : Fin p, ‖paramE t i‖ < C.s₀ := fun t ht i => by
    have htn : ‖t‖ < C.s₀ := mem_ball_zero_iff.mp (hΩ_C t ht)
    rw [paramE, Prod.norm_def, max_lt_iff]
    exact ⟨(norm_le_pi_norm t _).trans_lt htn, (norm_le_pi_norm t _).trans_lt htn⟩
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := (C.hF ζ hζ).zero_ball_subset_image
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := LC.hF.zero_ball_subset_image
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hres := overlap_unique_cover (c := c) (r := r) (fun _ => hs_ov)
    (S := fun t => punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))
    (G₁ := fun t => C.F ζ t '' U)
    (G₂ := fun t => LC.F t '' U)
    (P₁ := fun q => C.π (paramZ ζ q.1) (paramE q.1) q.2)
    (P₂ := LC.P)
    (base := fun t => C.ψ.eval (paramZ ζ t))
    (fun t ht => (C.hF ζ hζ).fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_C4 t (hΩ_eq ▸ ht))).le)
    (fun t ht => LC.hF.fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_LC t (hΩ_eq ▸ ht))).le)
    (fun t ht => (C.hF ζ hζ).isOpen_image_U (mem_ball_zero_iff.mp (hΩ_C4 t (hΩ_eq ▸ ht))).le)
    (fun t ht => LC.hF.isOpen_image_U (mem_ball_zero_iff.mp (hΩ_LC t (hΩ_eq ▸ ht))).le)
    (fun t ht => ⟨0, mem_ball_self one_pos, (C.hF ζ hζ).zero t (hΩ_C4' t (hΩ_eq ▸ ht))⟩)
    (fun t ht => ⟨0, mem_ball_self one_pos, LC.hF.zero t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht)))⟩)
    hρ
    (fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hΩ_C4 t (hΩ_eq ▸ ht))))
    (fun t ht => (ball_subset_ball (min_le_right _ _)).trans (hb₂ t (hΩ_LC t (hΩ_eq ▸ ht))))
    (fun w hw t ht => by
      have htC := hΩ_C t (hΩ_eq ▸ ht)
      have htC4 := hΩ_C4 t (hΩ_eq ▸ ht)
      have hopen : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
        simpa [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ).isOpen_motionDomain
      exact ((C.hπ_diff ζ hζ).differentiableAt
        (hopen.mem_nhds ⟨htC, (ball_subset_ball (min_le_left _ _)).trans (hb₁ t htC4) hw⟩) |>.comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun w hw t ht => by
      have htL := hΩ_LC t (hΩ_eq ▸ ht)
      exact ((LC.hP_diff.differentiableAt (Filter.mem_of_superset
        (LC.hF.isOpen_motionDomain.mem_nhds ⟨htL, (ball_subset_ball (min_le_right _ _)).trans (hb₂ t htL) hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [LC.hs]) hu.1, hu.2⟩)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun t ht w hw => by
      have htC := hΩ_C t (hΩ_eq ▸ ht)
      have hopen : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
        simpa [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ).isOpen_motionDomain
      exact ((C.hπ_diff ζ hζ).differentiableAt (hopen.mem_nhds ⟨htC, hw⟩) |>.comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht w hw => by
      have htL := hΩ_LC t (hΩ_eq ▸ ht)
      exact ((LC.hP_diff.differentiableAt (Filter.mem_of_superset
        (LC.hF.isOpen_motionDomain.mem_nhds ⟨htL, hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [LC.hs]) hu.1, hu.2⟩)).comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht => by
      have ht' := hΩ_eq ▸ ht
      have hG := C.hG_eq ζ hζ t (ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht'))
      have hcov := C.hπ_cov (paramZ ζ t) (paramE t) (paramZ_ne_zero hζ_norm t)
        (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht')
      exact hcov.comp_homeomorph (Homeomorph.setCongr hG.symm))
    (fun t ht => LC.isCoveringMapOn (hΩ_LC t (hΩ_eq ▸ ht)))
    (fun t ht w hw => by
      have ht' := hΩ_eq ▸ ht
      have hG := C.hG_eq ζ hζ t (ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht'))
      exact C.hπ_avoids (paramZ ζ t) (paramE t) (paramZ_ne_zero hζ_norm t)
        (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht') w (hG.symm ▸ hw))
    (fun t ht => LC.hP_avoids t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht))))
    (fun t ht w hw => by
      have ht' := hΩ_eq ▸ ht
      have hG := C.hG_eq ζ hζ t (ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht'))
      exact C.hπ_deriv (paramZ ζ t) (paramE t) (paramZ_ne_zero hζ_norm t)
        (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht') w (hG.symm ▸ hw))
    (fun t ht => LC.hP_deriv t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht))))
    (fun t ht => by
      have ht' := hΩ_eq ▸ ht
      exact C.hπ_zero (paramZ ζ t) (paramE t) (paramZ_ne_zero hζ_norm t)
        (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht'))
    (fun t ht => by
      have h2 := LC.hP_comm t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht))) 0 (mem_ball_self one_pos)
      rw [LC.hF.zero t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht))), LC.hπ₀.zero,
        LC.hH_zero t (ball_subset_ball (by linarith [LC.hs]) (hΩ_LC t (hΩ_eq ▸ ht))), zero_add] at h2
      exact h2)
    (fun t ht him => by
      have ht' := hΩ_eq ▸ ht
      have hst : star t = t := by ext k; simp [Pi.star_apply, Complex.conj_eq_iff_im.mpr (him k)]
      have hG1U := (C.hF ζ hζ).image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_C4 t ht')).le hst
      have hG2U := LC.hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_LC t ht')).le hst
      have hzn : ‖paramZ ζ t‖ = 1 := by rw [paramZ_norm hζ_norm t, him 0, neg_zero, Real.exp_zero]
      have hEr : ∀ i, conj (paramE t i).1 = (paramE t i).1 ∧ conj (paramE t i).2 = (paramE t i).2 :=
        fun i => ⟨Complex.conj_eq_iff_im.mpr (him _), Complex.conj_eq_iff_im.mpr (him _)⟩
      have hG_eq_t := C.hG_eq ζ hζ t (ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht'))
      let b := C.ψ.eval (paramZ ζ t)
      let e_sub : ℂ ≃ₜ ℂ := Homeomorph.addRight (-b)
      have hS_sub : e_sub.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ =
          ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
        ext y; simp only [mem_preimage, mem_compl_iff, mem_image, e_sub, Homeomorph.addRight_symm,
          Homeomorph.coe_addRight, neg_neg]
        constructor
        · rintro hnot ⟨x, hx, heq⟩; exact hnot (by convert hx using 1; linear_combination -heq)
        · intro hnot hx; exact hnot ⟨y + b, hx, by ring⟩
      have hcm1 := (C.hπ_cov (paramZ ζ t) (paramE t) (paramZ_ne_zero hζ_norm t)
        (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht')).homeomorph_comp e_sub
      rw [hS_sub] at hcm1
      have hGU_t : C.G (paramZ ζ t) (paramE t) = U := C.hG_unit _ _ hzn (hE_lt t ht') hEr
      have hcm2 : IsCoveringMapOn (fun w : U => C.π (paramZ ζ t) (paramE t) w.1 - b)
          ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
        have hcm' := hcm1.comp_homeomorph (Homeomorph.setCongr hGU_t.symm)
        convert hcm' using 1; ext w
        change C.π (paramZ ζ t) (paramE t) w.1 - b = C.π (paramZ ζ t) (paramE t) w.1 + (-b); ring
      have hc1 : Centered ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))
          (fun w => C.π (paramZ ζ t) (paramE t) w - b) := by
        have hopen : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
          simpa [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ).isOpen_motionDomain
        exact centered_of_isCoveringMapOn ((punctureSet_finite ..).image _)
          (fun w hw => (((C.hπ_diff ζ hζ).differentiableAt
            (hopen.mem_nhds ⟨hΩ_C t ht', hG1U.symm ▸ hw⟩) |>.comp w
            ((differentiableAt_const t).prodMk differentiableAt_id)).sub (differentiableAt_const b)).differentiableWithinAt)
          (fun w hw ⟨x, hx, heq⟩ => C.hπ_avoids _ _ (paramZ_ne_zero hζ_norm t)
            (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht') w (hGU_t.symm ▸ hw)
            (by have : x = C.π (paramZ ζ t) (paramE t) w := by dsimp only at heq; linear_combination heq
                exact this ▸ hx))
          hcm2
          (by rw [C.hπ_zero _ _ (paramZ_ne_zero hζ_norm t) (paramZ_log_lt hζ_norm (hΩ_C t ht')) (hE_lt t ht'), sub_self])
          (by rw [deriv_sub_const]; exact C.hπ_pos _ _ hzn (hE_lt t ht') hEr)
      have hc2 := LC.centered_slice (hΩ_LC t ht') hst hG2U
      exact ⟨hG1U, hG2U, hc1, hc2⟩)
  intro t ht
  have hG_eq_t := C.hG_eq ζ hζ t (ball_subset_ball (by linarith [C.hs₀]) (hΩ_C t ht))
  obtain ⟨hdom, hval⟩ := hres t (hΩ_eq.symm ▸ ht)
  exact ⟨hG_eq_t.trans hdom, fun w hw => hval w (hG_eq_t ▸ hw)⟩

/-- Uniform continuity of recentered target homeomorphism around a single `LocalChart`. -/
private theorem localChart_unif_t {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ_m : ℂ} (hζ_m : ‖ζ_m‖ = 1) (LC : LocalChart V c₀ i₀ ψ ζ_m)
    (invH : Param p → ℂ → ℂ)
    (hinv : ∀ t ∈ ball (0 : Param p) LC.s, ∀ y : ℂ, LC.H t (invH t y) = y)
    {r_a s₁ M ε : ℝ} (hr_a : 0 < r_a) (hr_a_le : r_a ≤ LC.s / 16)
    (hs₁ : 0 < s₁) (hs₁_le : 4 * s₁ ≤ LC.s / 16) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ θ₀ : ℝ, |θ₀| ≤ r_a →
      ∀ t ∈ ball (0 : Param p) (min (4 * s₁) δ), ∀ y : ℂ, ‖y‖ ≤ M →
        let ζ := ζ_m * Complex.exp (Complex.I * θ₀)
        let t₀ := mkParam θ₀ ζ 0
        ‖LC.H (t₀ + t) (invH t₀ (y - ψ.eval ζ)) + ψ.eval (paramZ ζ t) - y‖ < ε := by
  let K_dom : Set ((ℝ × Param p) × ℂ) :=
    (closedBall (0 : ℝ) r_a ×ˢ closedBall (0 : Param p) (4 * s₁)) ×ˢ closedBall (0 : ℂ) M
  have hK_comp : IsCompact K_dom :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  let ζOf : ℝ → ℂ := fun θ₀ => ζ_m * Complex.exp (Complex.I * θ₀)
  let t0Of : ℝ → Param p := fun θ₀ => mkParam θ₀ (ζOf θ₀) 0
  let Φ : (ℝ × Param p) × ℂ → ℂ := fun q =>
    LC.H (t0Of q.1.1 + q.1.2) (invH (t0Of q.1.1) (q.2 - ψ.eval (ζOf q.1.1))) +
      ψ.eval (paramZ (ζOf q.1.1) q.1.2) - q.2
  have hζOf_norm : ∀ θ₀ : ℝ, ‖ζOf θ₀‖ = 1 := fun θ₀ => by
    dsimp only [ζOf]; rw [norm_mul, hζ_m, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have ht0_norm : ∀ θ₀ ∈ closedBall (0 : ℝ) r_a, ‖t0Of θ₀‖ ≤ LC.s / 16 := fun θ₀ hθ => by
    have hle : |θ₀| ≤ r_a := by simpa [mem_closedBall, Real.dist_eq] using hθ
    have hlt : |θ₀| ≤ LC.s / 16 := hle.trans hr_a_le
    have hs_nn : 0 ≤ LC.s / 16 := by linarith [LC.hs]
    rw [pi_norm_le_iff_of_nonneg hs_nn]
    intro k; unfold t0Of mkParam
    by_cases hk : k.val = 0
    · simp [hk, hζOf_norm, hlt]
    · simp only [hk, ↓reduceDIte]; split_ifs <;> simp [hs_nn]
  have ht0_s : ∀ θ₀ ∈ closedBall (0 : ℝ) r_a, t0Of θ₀ ∈ ball (0 : Param p) LC.s :=
    fun θ₀ hθ => mem_ball_zero_iff.mpr ((ht0_norm θ₀ hθ).trans_lt (by linarith [LC.hs]))
  have ht0t_s : ∀ θ₀ ∈ closedBall (0 : ℝ) r_a, ∀ t ∈ closedBall (0 : Param p) (4 * s₁),
      t0Of θ₀ + t ∈ ball (0 : Param p) LC.s := fun θ₀ hθ t ht => by
    rw [mem_ball_zero_iff]
    calc ‖t0Of θ₀ + t‖ ≤ ‖t0Of θ₀‖ + ‖t‖ := norm_add_le _ _
      _ ≤ LC.s / 16 + 4 * s₁ := add_le_add (ht0_norm θ₀ hθ) (mem_closedBall_zero_iff.mp ht)
      _ ≤ LC.s / 8 := by linarith
      _ < LC.s := by linarith [LC.hs]
  have ht0_cont : Continuous t0Of := by
    refine continuous_pi fun k => ?_
    unfold t0Of mkParam
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte, hζOf_norm, Real.log_one, Complex.ofReal_zero, mul_zero, sub_zero]
      exact Complex.continuous_ofReal
    · simp only [hk, ↓reduceDIte]; split_ifs <;> exact continuous_const
  have hζOf_cont : Continuous ζOf := by dsimp only [ζOf]; fun_prop
  have hψζ_cont : Continuous (fun θ₀ : ℝ => ψ.eval (ζOf θ₀)) :=
    ψ.diff.continuousOn.comp_continuous hζOf_cont fun θ₀ =>
      norm_ne_zero_iff.mp (by rw [hζOf_norm]; exact one_ne_zero)
  have hinv_cont : ContinuousOn (fun q : (ℝ × Param p) × ℂ =>
      invH (t0Of q.1.1) (q.2 - ψ.eval (ζOf q.1.1))) K_dom := by
    rintro ⟨⟨θ₀, t⟩, y⟩ ⟨⟨hθ, _⟩, _⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := LC.invH_continuousAt invH hinv (ht0_s θ₀ hθ) (y - ψ.eval (ζOf θ₀))
    have h2 : ContinuousAt (fun q : (ℝ × Param p) × ℂ =>
        (t0Of q.1.1, q.2 - ψ.eval (ζOf q.1.1))) ((θ₀, t), y) :=
      (ht0_cont.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.sub (hψζ_cont.comp (continuous_fst.comp continuous_fst))) |>.continuousAt
    exact h1.comp_of_eq h2 rfl
  have hH_c : ContinuousOn (fun q : (ℝ × Param p) × ℂ =>
      LC.H (t0Of q.1.1 + q.1.2) (invH (t0Of q.1.1) (q.2 - ψ.eval (ζOf q.1.1)))) K_dom :=
    LC.hH_cont.comp
      (((ht0_cont.comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.comp continuous_fst)).continuousOn.prodMk hinv_cont)
      fun q hq => ⟨ht0t_s q.1.1 hq.1.1 q.1.2 hq.1.2, mem_univ _⟩
  have hψ_c : ContinuousOn (fun q : (ℝ × Param p) × ℂ => ψ.eval (paramZ (ζOf q.1.1) q.1.2)) K_dom :=
    (ψ.diff.continuousOn.comp_continuous
      (hζOf_cont.comp (continuous_fst.comp continuous_fst) |>.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          ((continuous_apply 0).comp (continuous_snd.comp continuous_fst)))))
      fun q => mul_ne_zero (norm_ne_zero_iff.mp (by change ‖ζOf q.1.1‖ ≠ 0; rw [hζOf_norm]; exact one_ne_zero))
        (Complex.exp_ne_zero _)).continuousOn
  have hΦ_cont : ContinuousOn Φ K_dom := (hH_c.add hψ_c).sub continuousOn_snd
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hΦ_cont) ε hε
  refine ⟨δ, hδ, fun θ₀ hθ t ht y hy => ?_⟩
  have hmem1 : ((θ₀, t), y) ∈ K_dom :=
    ⟨⟨by simpa [mem_closedBall, Real.dist_eq] using hθ,
      ball_subset_closedBall (ball_subset_ball (min_le_left _ _) ht)⟩,
     mem_closedBall_zero_iff.mpr hy⟩
  have hmem2 : ((θ₀, 0), y) ∈ K_dom :=
    ⟨⟨by simpa [mem_closedBall, Real.dist_eq] using hθ,
      mem_closedBall_self (by linarith)⟩,
     mem_closedBall_zero_iff.mpr hy⟩
  have hd : dist ((θ₀, t), y) ((θ₀, 0), y) < δ := by
    simp only [Prod.dist_eq, dist_self, dist_zero_right]
    have := (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
    exact max_lt (max_lt hδ this) hδ
  have h0 : Φ ((θ₀, 0), y) = 0 := by
    dsimp only [Φ]; rw [add_zero, paramZ_zero, hinv (t0Of θ₀) (ht0_s θ₀ (by simpa [mem_closedBall, Real.dist_eq] using hθ))]; ring
  simpa [h0, dist_eq_norm, Φ, t0Of, ζOf] using hδ' ((θ₀, t), y) hmem1 ((θ₀, 0), y) hmem2 hd

/-- Every `CoverFamily` on a separated family (`p ≥ 3`) admits `CoverTransport` data. -/
theorem CoverFamily.exists_transport (hp : 3 ≤ p) {V : Fin p → PairR} {c₀ : PairR}
    {i₀ : Fin p} {u : Row} (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (C : CoverFamily V c₀ i₀ u) :
    Nonempty (CoverTransport C) := by
  obtain ⟨δ₀, hδ₀, hδ₀_half, η₀, hη₀, hsep_unif⟩ := uniform_separation hsep hc
  let δ₁ := min δ₀ (min (C.s₀ / 4) (1 / 4))
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min (by linarith [C.hs₀]) (by norm_num))
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hψ_av : ∀ z : ℂ, |‖z‖ - 1| ≤ δ₁ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₁) →
      C.ψ.eval z ∉ punctureSet V c₀ i₀ z E := by
    intro z hz E hE
    have hd_q : |‖z‖ - 1| ≤ 1 / 4 := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hzp : 0 < ‖z‖ := by linarith [(abs_le.mp hd_q).1]
    have hzne : z ≠ 0 := norm_pos_iff.mp hzp
    have hlog_le : |Real.log ‖z‖| ≤ 2 * |‖z‖ - 1| := by
      rw [abs_le]; constructor
      · have h1 : ‖z‖ ≥ 3 / 4 := by linarith [(abs_le.mp hd_q).1]
        have h2 : Real.log ‖z‖ ≥ 1 - ‖z‖⁻¹ := Real.one_sub_inv_le_log_of_pos hzp
        have h3 : ‖z‖⁻¹ - 1 = (1 - ‖z‖) / ‖z‖ := by field_simp [hzp.ne']
        have h4 : (1 - ‖z‖) / ‖z‖ ≤ 2 * |‖z‖ - 1| := by
          rw [div_le_iff₀ hzp]
          have : 1 - ‖z‖ ≤ |‖z‖ - 1| := by rw [abs_sub_comm]; exact le_abs_self _
          nlinarith [abs_nonneg (‖z‖ - 1)]
        linarith
      · have h1 : Real.log ‖z‖ ≤ ‖z‖ - 1 := Real.log_le_sub_one_of_pos hzp
        linarith [le_abs_self (‖z‖ - 1), abs_nonneg (‖z‖ - 1)]
    have hl : |Real.log ‖z‖| < C.s₀ := by
      have : δ₁ ≤ C.s₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [C.hs₀]
    have hE' : ∀ i, ‖E i‖ < C.s₀ := fun i =>
      (hE i).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [C.hs₀]))
    rw [← C.hπ_zero z E hzne hl hE']
    exact C.hπ_avoids z E hzne hl hE' 0 (C.hG_zero z E hzne hl hE')
  have hchart_ex : ∀ ζ : T, ∃ LC : LocalChart V c₀ i₀ C.ψ ζ.1, LC.s ≤ δ₁ / 2 :=
    fun ζ => mkLocalChart hp hδ₀ hδ₀_half hη₀ hδ₁ hδ₁_le hsep_unif hψ_av ζ.2
  choose chart hchart_s using hchart_ex
  let r_arc : T → ℝ := fun ζ => min ((chart ζ).s / 16) (C.s₀ / 16)
  have hr_arc_pos : ∀ ζ : T, 0 < r_arc ζ := fun ζ =>
    lt_min (by linarith [(chart ζ).hs]) (by linarith [C.hs₀])
  let arc : T → Set T := fun ζ =>
    {z : T | ∃ θ : ℝ, |θ| < r_arc ζ ∧ ζ.1 * Complex.exp (Complex.I * θ) = z.1}
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover arc
    (fun ζ => isOpen_shortArc ζ.2 (hr_arc_pos ζ))
    (fun z _ => mem_iUnion.mpr ⟨z, 0, by simp [hr_arc_pos z], by simp⟩)
  let s_vals : Finset ℝ := insert (C.s₀ / 32) (S_fin.image fun ζ => (chart ζ).s / 64)
  let s₁ : ℝ := s_vals.min' (Finset.insert_nonempty _ _)
  have hs₁ : 0 < s₁ := by
    change 0 < s_vals.min' _; rw [Finset.lt_min'_iff]; intro x hx
    simp only [s_vals, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨ζ, _, rfl⟩
    · linarith [C.hs₀]
    · linarith [(chart ζ).hs]
  have hs₁_C : 4 * s₁ ≤ C.s₀ / 8 := by
    have : s₁ ≤ C.s₀ / 32 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    linarith
  have hs₁_le : s₁ ≤ C.s₀ := by linarith [C.hs₀]
  have hs₁_chart : ∀ ζ ∈ S_fin, 4 * s₁ ≤ (chart ζ).s / 16 := fun ζ hζ => by
    have : s₁ ≤ (chart ζ).s / 64 := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hζ))
    linarith
  let K_vals : Finset ℝ := insert 3 (S_fin.image fun ζ => (chart ζ).K)
  let K₁ : ℝ := K_vals.max' (Finset.insert_nonempty _ _)
  have hK₁ : 2 < K₁ :=
    (by norm_num : (2 : ℝ) < 3).trans_le (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  have hK₁_ge : ∀ ζ ∈ S_fin, (chart ζ).K ≤ K₁ := fun ζ hζ => by
    change _ ≤ K_vals.max' _
    exact Finset.le_max' K_vals (chart ζ).K (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hζ))
  -- Total inverse of `(chart ζ).H` for clean definitions.
  classical
  let invH_chart : ∀ ζ : T, Param p → ℂ → ℂ := fun ζ t y =>
    if ht : t ∈ ball (0 : Param p) (chart ζ).s then ((chart ζ).targetHomeomorph ht).symm y else y
  have hinvH_spec : ∀ ζ : T, ∀ t ∈ ball (0 : Param p) (chart ζ).s, ∀ y : ℂ,
      (chart ζ).H t (invH_chart ζ t y) = y := fun ζ t ht y => by
    dsimp only [invH_chart]; rw [dite_eq_left ht]
    exact ((chart ζ).targetHomeomorph ht).apply_symm_apply y
  have hpick : ∀ ζ ∈ T, ∃ ζ_m ∈ S_fin, ∃ θ₀ : ℝ, |θ₀| < r_arc ζ_m ∧
      ζ_m.1 * Complex.exp (Complex.I * θ₀) = ζ := fun ζ hζ => by
    obtain ⟨ζ_m, hζ_m, θ₀, hθ₀, heq⟩ := mem_iUnion₂.mp (hS_cov (mem_univ ⟨ζ, hζ⟩))
    exact ⟨ζ_m, hζ_m, θ₀, hθ₀, heq⟩
  -- For each `ζ ∈ T`, build `(Fζ, hζ)` by recentering the chosen chart `chart ζ_m` at `t₀ = mkParam θ₀ ζ 0`.
  have hpair_ex : ∀ ζ : ℂ, ∃ Fh : (Param p → ℂ → ℂ) × (Param p → ℂ → ℂ), ζ ∈ T →
      ∃ ζ_m ∈ S_fin, ∃ θ₀ : ℝ, |θ₀| < r_arc ζ_m ∧
        ζ_m.1 * Complex.exp (Complex.I * θ₀) = ζ ∧
        (let t₀ := mkParam θ₀ ζ 0
         Bounded (4 * s₁) K₁ Fh.1 ∧
         (∀ t ∈ ball (0 : Param p) (4 * s₁), C.G (paramZ ζ t) (paramE t) = Fh.1 t '' U) ∧
         (∀ t y, Fh.2 t y = (chart ζ_m).H (t₀ + t) (invH_chart ζ_m t₀ (y - C.ψ.eval ζ)) +
           C.ψ.eval (paramZ ζ t)) ∧
         Function.Bijective (fun q : Param p × ℂ => (q.1, q.2)) ∧
         (∀ t ∈ ball (0 : Param p) (4 * s₁), Function.Bijective (Fh.2 t)) ∧
         (∀ y, Fh.2 0 y = y) ∧
         ContinuousOn (fun q : Param p × ℂ => Fh.2 q.1 q.2) (ball (0 : Param p) (4 * s₁) ×ˢ univ) ∧
         (∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ y₁ y₂ : ℂ,
           (1 / 3 : ℝ) * ‖y₁ - y₂‖ ≤ ‖Fh.2 t y₁ - Fh.2 t y₂‖ ∧
           ‖Fh.2 t y₁ - Fh.2 t y₂‖ ≤ 3 * ‖y₁ - y₂‖) ∧
         (∀ t ∈ ball (0 : Param p) (4 * s₁),
           Fh.2 t '' punctureSet V c₀ i₀ ζ 0 = punctureSet V c₀ i₀ (paramZ ζ t) (paramE t)) ∧
         (∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ x ∈ U,
           C.π (paramZ ζ t) (paramE t) (Fh.1 t x) = Fh.2 t (C.π ζ 0 x))) := fun ζ => by
    by_cases hζ : ζ ∈ T
    · obtain ⟨ζ_m, hζ_m, θ₀, hθ₀, hθ₀_eq⟩ := hpick ζ hζ
      have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      let t₀ : Param p := mkParam θ₀ ζ 0
      have ht₀_star : star t₀ = t₀ := by
        ext k; unfold t₀ mkParam
        by_cases hk : k.val = 0
        · rw [show k = 0 from Fin.ext hk]; simp [Pi.star_apply, hζ_norm]
        · simp only [Pi.star_apply, hk, ↓reduceDIte]; split_ifs <;> simp
      have ht₀_0 : t₀ 0 = (θ₀ : ℂ) := by simp [t₀, mkParam, hζ_norm]
      have ht₀_norm_lt : ∀ r_bd : ℝ, |θ₀| < r_bd → ‖t₀‖ < r_bd := fun r_bd hlt => by
        have hr_pos : 0 < r_bd := (abs_nonneg θ₀).trans_lt hlt
        rw [pi_norm_lt_iff hr_pos]; intro k; unfold t₀ mkParam
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte, hζ_norm, Real.log_one, Complex.ofReal_zero, mul_zero, sub_zero,
            Complex.norm_real, Real.norm_eq_abs]; exact hlt
        · simp only [hk, ↓reduceDIte]; split_ifs <;> simpa using hr_pos
      have ht₀_norm : ‖t₀‖ < (chart ζ_m).s / 16 :=
        ht₀_norm_lt _ (hθ₀.trans_le (min_le_left _ _))
      have ht₀_8 : t₀ ∈ ball (0 : Param p) ((chart ζ_m).s / 8) :=
        mem_ball_zero_iff.mpr (ht₀_norm.trans (by linarith [(chart ζ_m).hs]))
      have ht₀_s : t₀ ∈ ball (0 : Param p) (chart ζ_m).s :=
        ball_subset_ball (by linarith [(chart ζ_m).hs]) ht₀_8
      have hadd_ov : ∀ t ∈ ball (0 : Param p) (4 * s₁),
          t₀ + t ∈ ball (0 : Param p) (min ((chart ζ_m).s / 4) (C.s₀ / 4)) := fun t ht => by
        have h1 : ‖t₀ + t‖ < (chart ζ_m).s / 8 := by
          calc ‖t₀ + t‖ ≤ ‖t₀‖ + ‖t‖ := norm_add_le _ _
            _ < (chart ζ_m).s / 16 + 4 * s₁ := add_lt_add ht₀_norm (mem_ball_zero_iff.mp ht)
            _ ≤ (chart ζ_m).s / 8 := by linarith [hs₁_chart ζ_m hζ_m]
        have h2 : ‖t₀ + t‖ < C.s₀ / 4 := by
          have ht0_C : ‖t₀‖ < C.s₀ / 16 :=
            ht₀_norm_lt _ (hθ₀.trans_le (min_le_right _ _))
          calc ‖t₀ + t‖ ≤ ‖t₀‖ + ‖t‖ := norm_add_le _ _
            _ < C.s₀ / 16 + 4 * s₁ := add_lt_add ht0_C (mem_ball_zero_iff.mp ht)
            _ ≤ C.s₀ / 4 := by linarith [hs₁_C, C.hs₀]
        exact mem_ball_zero_iff.mpr (lt_min (h1.trans (by linarith [(chart ζ_m).hs])) h2)
      have hadd_s : ∀ t ∈ ball (0 : Param p) (4 * s₁), t₀ + t ∈ ball (0 : Param p) (chart ζ_m).s :=
        fun t ht => ball_subset_ball ((min_le_left _ _).trans (by linarith [(chart ζ_m).hs])) (hadd_ov t ht)
      have hparam_eq : ∀ t : Param p,
          paramZ ζ_m.1 (t₀ + t) = paramZ ζ t ∧ paramE (t₀ + t) = paramE t := fun t => by
        constructor
        · unfold paramZ; rw [Pi.add_apply, ht₀_0, mul_add, Complex.exp_add, ← mul_assoc, hθ₀_eq]
        · ext i <;> simp [paramE, t₀, mkParam]
      obtain ⟨G_m, hG_m_bdd, hG_m_comp, hG_m_img⟩ := recenter_bounded (chart ζ_m).hF ht₀_8 ht₀_star
      have h4s_le : 4 * s₁ ≤ (chart ζ_m).s / 8 := by linarith [hs₁_chart ζ_m hζ_m, (chart ζ_m).hs]
      have hG_m_s : Bounded (4 * s₁) K₁ G_m :=
        ⟨hG_m_bdd.toMotion.shrink (by positivity : 0 < 4 * s₁) h4s_le, hK₁, fun t ht x hx =>
          (hG_m_bdd.bound t (ball_subset_ball h4s_le ht) x hx).trans
            (div_le_div_of_nonneg_right (hK₁_ge ζ_m hζ_m) (by norm_num))⟩
      have hag_m := cover_localChart_agree C ζ_m.2 (chart ζ_m)
      have hG_eq_t : ∀ t ∈ ball (0 : Param p) (4 * s₁), C.G (paramZ ζ t) (paramE t) = G_m t '' U :=
        fun t ht => by
          have := (hag_m (t₀ + t) (hadd_ov t ht)).1
          rw [(hparam_eq t).1, (hparam_eq t).2] at this
          exact this.trans (hG_m_img t (ball_subset_ball h4s_le ht)).symm
      let hζ_fn : Param p → ℂ → ℂ := fun t y =>
        (chart ζ_m).H (t₀ + t) (invH_chart ζ_m t₀ (y - C.ψ.eval ζ)) + C.ψ.eval (paramZ ζ t)
      have hh_bij_t : ∀ t ∈ ball (0 : Param p) (4 * s₁), Function.Bijective (hζ_fn t) := fun t ht =>
        ((Equiv.addRight (C.ψ.eval (paramZ ζ t))).bijective.comp
          (((chart ζ_m).hH_bij _ (hadd_s t ht)).comp
            ((((chart ζ_m).targetHomeomorph ht₀_s).symm.bijective.comp
              (Equiv.addRight (-C.ψ.eval ζ)).bijective)))) |> fun hb => by
          convert hb using 1; ext y
          simp only [hζ_fn, invH_chart, Function.comp_apply, Equiv.coe_addRight, dite_eq_left ht₀_s]
          ring_nf
      have hh_zero_t : ∀ y, hζ_fn 0 y = y := fun y => by
        dsimp only [hζ_fn]; rw [add_zero, paramZ_zero, hinvH_spec ζ_m t₀ ht₀_s]; ring
      have hh_cont_t : ContinuousOn (fun q : Param p × ℂ => hζ_fn q.1 q.2)
          (ball (0 : Param p) (4 * s₁) ×ˢ univ) := by
        have h1 : Continuous (fun y : ℂ => invH_chart ζ_m t₀ (y - C.ψ.eval ζ)) := by
          have heq : (fun y : ℂ => invH_chart ζ_m t₀ (y - C.ψ.eval ζ)) =
              fun y => ((chart ζ_m).targetHomeomorph ht₀_s).symm (y - C.ψ.eval ζ) := by
            ext y; dsimp only [invH_chart]; rw [dite_eq_left ht₀_s]
          rw [heq]; exact ((chart ζ_m).targetHomeomorph ht₀_s).symm.continuous.comp (continuous_id.sub continuous_const)
        have h2 : ContinuousOn (fun q : Param p × ℂ => (chart ζ_m).H (t₀ + q.1) (invH_chart ζ_m t₀ (q.2 - C.ψ.eval ζ)))
            (ball (0 : Param p) (4 * s₁) ×ˢ univ) :=
          (chart ζ_m).hH_cont.comp
            (((continuous_const.add continuous_fst).prodMk (h1.comp continuous_snd)).continuousOn)
            (fun q hq => ⟨hadd_s q.1 hq.1, mem_univ _⟩)
        have h3 : ContinuousOn (fun q : Param p × ℂ => C.ψ.eval (paramZ ζ q.1))
            (ball (0 : Param p) (4 * s₁) ×ˢ univ) :=
          (C.ψ.diff.continuousOn.comp ((paramZ_diff ζ).continuous.comp continuous_fst).continuousOn
            (fun q _ => paramZ_ne_zero hζ_norm q.1))
        exact h2.add h3
      have hh_lip_t : ∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ y₁ y₂ : ℂ,
          (1 / 3 : ℝ) * ‖y₁ - y₂‖ ≤ ‖hζ_fn t y₁ - hζ_fn t y₂‖ ∧
          ‖hζ_fn t y₁ - hζ_fn t y₂‖ ≤ 3 * ‖y₁ - y₂‖ := fun t ht y₁ y₂ => by
        let x₁ := invH_chart ζ_m t₀ (y₁ - C.ψ.eval ζ)
        let x₂ := invH_chart ζ_m t₀ (y₂ - C.ψ.eval ζ)
        have h0 := (chart ζ_m).hH_lip t₀ ht₀_s x₁ x₂
        rw [hinvH_spec ζ_m t₀ ht₀_s, hinvH_spec ζ_m t₀ ht₀_s, sub_sub_sub_cancel_right] at h0
        have h1 := (chart ζ_m).hH_lip (t₀ + t) (hadd_s t ht) x₁ x₂
        have hd : hζ_fn t y₁ - hζ_fn t y₂ = (chart ζ_m).H (t₀ + t) x₁ - (chart ζ_m).H (t₀ + t) x₂ := by
          dsimp only [hζ_fn, x₁, x₂]; ring
        rw [hd]; exact ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
      have hh_map_t : ∀ t ∈ ball (0 : Param p) (4 * s₁),
          hζ_fn t '' punctureSet V c₀ i₀ ζ 0 = punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := fun t ht => by
        have h0_eq : (paramZ ζ_m.1 t₀ = ζ ∧ paramE t₀ = 0) := by
          have := hparam_eq 0; rwa [add_zero, paramZ_zero, show paramE (0 : Param p) = 0 by ext i <;> simp [paramE]] at this
        have hmap0 := (chart ζ_m).hH_map t₀ ht₀_s
        rw [h0_eq.1, h0_eq.2] at hmap0
        have hmap1 := (chart ζ_m).hH_map (t₀ + t) (hadd_s t ht)
        rw [(hparam_eq t).1, (hparam_eq t).2] at hmap1
        ext y; simp only [mem_image, hζ_fn]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : w - C.ψ.eval ζ ∈ (chart ζ_m).H t₀ ''
              ((· - C.ψ.eval ζ_m.1) '' punctureSet V c₀ i₀ ζ_m.1 0) := hmap0.symm ▸ ⟨w, hw, rfl⟩
          obtain ⟨u, hu, hu_eq⟩ := hw'
          have hinv_u : invH_chart ζ_m t₀ (w - C.ψ.eval ζ) = u :=
            ((chart ζ_m).hH_bij t₀ ht₀_s).1 (by rw [hinvH_spec ζ_m t₀ ht₀_s, hu_eq])
          rw [hinv_u]
          have hm : (chart ζ_m).H (t₀ + t) u ∈
              (· - C.ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) :=
            hmap1 ▸ ⟨u, hu, rfl⟩
          obtain ⟨v, hv, hv_eq⟩ := hm
          have : (chart ζ_m).H (t₀ + t) u + C.ψ.eval (paramZ ζ t) = v := by
            dsimp only at hv_eq; linear_combination -hv_eq
          exact this ▸ hv
        · intro hy
          have hy' : y - C.ψ.eval (paramZ ζ t) ∈ (chart ζ_m).H (t₀ + t) ''
              ((· - C.ψ.eval ζ_m.1) '' punctureSet V c₀ i₀ ζ_m.1 0) := hmap1.symm ▸ ⟨y, hy, rfl⟩
          obtain ⟨u, hu, hu_eq⟩ := hy'
          have hm : (chart ζ_m).H t₀ u ∈ (· - C.ψ.eval ζ) '' punctureSet V c₀ i₀ ζ 0 :=
            hmap0 ▸ ⟨u, hu, rfl⟩
          obtain ⟨w, hw, hw_eq⟩ := hm
          refine ⟨w, hw, ?_⟩
          have hinv_u : invH_chart ζ_m t₀ (w - C.ψ.eval ζ) = u :=
            ((chart ζ_m).hH_bij t₀ ht₀_s).1 (by rw [hinvH_spec ζ_m t₀ ht₀_s, ← hw_eq])
          rw [hinv_u, hu_eq]; ring
      have hh_comm_t : ∀ t ∈ ball (0 : Param p) (4 * s₁), ∀ x ∈ U,
          C.π (paramZ ζ t) (paramE t) (G_m t x) = hζ_fn t (C.π ζ 0 x) := fun t ht x hx => by
        have hG0U : (chart ζ_m).F t₀ '' U = U :=
          (chart ζ_m).hF.image_U_eq_of_star
            ((mem_ball_zero_iff.mp ht₀_8).le.trans (by linarith [(chart ζ_m).hs])) ht₀_star
        obtain ⟨y, hy, rfl⟩ : ∃ y ∈ U, (chart ζ_m).F t₀ y = x := by
          change x ∈ (chart ζ_m).F t₀ '' U; rwa [hG0U]
        have hcomp := hG_m_comp t (ball_subset_ball h4s_le ht) y hy
        rw [hcomp]
        have hπ1 : C.π (paramZ ζ t) (paramE t) ((chart ζ_m).F (t₀ + t) y) =
            (chart ζ_m).P (t₀ + t, (chart ζ_m).F (t₀ + t) y) := by
          have := (hag_m (t₀ + t) (hadd_ov t ht)).2 ((chart ζ_m).F (t₀ + t) y)
            (by rw [(hag_m (t₀ + t) (hadd_ov t ht)).1]; exact ⟨y, hy, rfl⟩)
          rwa [(hparam_eq t).1, (hparam_eq t).2] at this
        have hπ0 : C.π ζ 0 ((chart ζ_m).F t₀ y) = (chart ζ_m).P (t₀, (chart ζ_m).F t₀ y) := by
          have h0_ov := hadd_ov 0 (mem_ball_self (by positivity))
          rw [add_zero] at h0_ov
          have := (hag_m t₀ h0_ov).2 ((chart ζ_m).F t₀ y)
            (by rw [(hag_m t₀ h0_ov).1]; exact ⟨y, hy, rfl⟩)
          have h0_eq := hparam_eq 0
          rw [add_zero, paramZ_zero, show paramE (0 : Param p) = 0 by ext i <;> simp [paramE]] at h0_eq
          rwa [h0_eq.1, h0_eq.2] at this
        rw [hπ1, hπ0, (chart ζ_m).hP_comm (t₀ + t) (hadd_s t ht) y hy,
          (chart ζ_m).hP_comm t₀ ht₀_s y hy]
        have h0_eq := hparam_eq 0
        rw [add_zero, paramZ_zero] at h0_eq
        rw [h0_eq.1, (hparam_eq t).1]
        dsimp only [hζ_fn]
        have hinv_eq : invH_chart ζ_m t₀ ((chart ζ_m).H t₀ ((chart ζ_m).π₀ y) + C.ψ.eval ζ - C.ψ.eval ζ) =
            (chart ζ_m).π₀ y := by
          rw [add_sub_cancel_right]
          exact ((chart ζ_m).hH_bij t₀ ht₀_s).1 (hinvH_spec ζ_m t₀ ht₀_s _)
        rw [hinv_eq]
      exact ⟨(G_m, hζ_fn), fun _ => ⟨ζ_m, hζ_m, θ₀, hθ₀, hθ₀_eq, hG_m_s, hG_eq_t,
        fun _ _ => rfl, Function.bijective_id, hh_bij_t, hh_zero_t, hh_cont_t, hh_lip_t,
        hh_map_t, hh_comm_t⟩⟩
    · exact ⟨(fun _ x => x, fun _ y => y), fun h => (hζ h).elim⟩
  choose pair hpair using hpair_ex
  -- Uniform continuity as `t → 0` over the finite cover `S_fin`.
  have hh_unif_t : ∀ M : ℝ, 0 ≤ M → ∀ ε > 0, ∃ δ > 0,
      ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (min (4 * s₁) δ), ∀ y : ℂ, ‖y‖ ≤ M →
        ‖(pair ζ).2 t y - y‖ < ε := by
    intro M hM ε hε
    have hper : ∀ ζ_m ∈ S_fin, ∃ δ > 0,
        ∀ θ₀ : ℝ, |θ₀| ≤ r_arc ζ_m →
        ∀ t ∈ ball (0 : Param p) (min (4 * s₁) δ), ∀ y : ℂ, ‖y‖ ≤ M →
          let ζ := ζ_m.1 * Complex.exp (Complex.I * θ₀)
          let t₀ := mkParam θ₀ ζ 0
          ‖(chart ζ_m).H (t₀ + t) (invH_chart ζ_m t₀ (y - C.ψ.eval ζ)) +
            C.ψ.eval (paramZ ζ t) - y‖ < ε := fun ζ_m hζ_m =>
      localChart_unif_t (mem_sphere_zero_iff_norm.mp ζ_m.2) (chart ζ_m) (invH_chart ζ_m)
        (hinvH_spec ζ_m) (hr_arc_pos ζ_m) (min_le_left _ _) hs₁ (hs₁_chart ζ_m hζ_m) hM hε
    by_cases hSne : S_fin.Nonempty
    · choose δ_of hδ_of_pos hδ_of_spec using fun ζ_m : S_fin => hper ζ_m.1 ζ_m.2
      let δ_set : Finset ℝ := S_fin.attach.image δ_of
      let δ := δ_set.min' (hSne.attach.image δ_of)
      have hδ_pos : 0 < δ := by
        change 0 < δ_set.min' _; rw [Finset.lt_min'_iff]; intro x hx
        simp only [δ_set, Finset.mem_image] at hx
        obtain ⟨ζ_m, _, rfl⟩ := hx; exact hδ_of_pos ζ_m
      refine ⟨δ, hδ_pos, fun ζ hζ t ht y hy => ?_⟩
      obtain ⟨ζ_m, hζ_m, θ₀, hθ₀, hθ₀_eq, _, _, hh_def, _, _, _, _, _, _, _⟩ := hpair ζ hζ
      have hδ_le : δ ≤ δ_of ⟨ζ_m, hζ_m⟩ :=
        Finset.min'_le δ_set _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
      have ht' : t ∈ ball (0 : Param p) (min (4 * s₁) (δ_of ⟨ζ_m, hζ_m⟩)) :=
        ball_subset_ball (min_le_min_left _ hδ_le) ht
      rw [hh_def t y]
      have hres := hδ_of_spec ⟨ζ_m, hζ_m⟩ θ₀ hθ₀.le t ht' y hy
      rwa [hθ₀_eq] at hres
    · refine ⟨1, one_pos, fun ζ hζ => ?_⟩
      obtain ⟨ζ_m, hζ_m, _⟩ := hpick ζ hζ
      exact (hSne ⟨ζ_m, hζ_m⟩).elim
  exact ⟨{
    s₁ := s₁
    hs₁ := hs₁
    hs₁_le := hs₁_le
    K₁ := K₁
    hK₁ := hK₁
    F := fun ζ => (pair ζ).1
    hF := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.1
    hG_eq := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.1
    h := fun ζ => (pair ζ).2
    hh_bij := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.1
    hh_zero := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.2.1
    hh_cont := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.2.2.1
    hh_lip := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.2.2.2.1
    hh_unif_t := hh_unif_t
    hh_map := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.2.2.2.2.1
    hh_comm := fun ζ hζ => (hpair ζ hζ).choose_spec.2.choose_spec.2.2.2.2.2.2.2.2.2.2.2
  }⟩

end FiberSetup
