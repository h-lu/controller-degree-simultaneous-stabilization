module

public import DegreeTools.CoverOverlap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Overlap uniqueness, conjugation symmetry, and real-point recentering for
normalized bounded holomorphic moving covers. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds
open scoped ComplexConjugate Topology

namespace Fiber

/-- For a bounded motion `F` on `ball 0 r`, `ball 0 ρ ⊆ F t '' U` for all `t ∈ ball 0 (r/4)`
where `ρ = (1 / K) ^ (5/3)`. Wait: `MotionLimit` provides `Bounded.ball_subset_image`;
this helper extracts a uniform radius `ρ > 0` around `0`. -/
theorem Bounded.zero_ball_subset_image {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F) :
    ∃ ρ > 0, ∀ t ∈ ball (0:X) (r / 4), ball (0 : ℂ) ρ ⊆ F t '' U := by
  have hK : 0 < K := by linarith [h.large]
  refine ⟨(1 / 2 : ℝ) ^ ((5 : ℝ) / 3) / K, by positivity, fun t ht => ?_⟩
  have hsub := h.ball_subset_image (mem_ball_zero_iff.mp ht).le (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y hy => mem_closedBall_zero_iff.mpr (by
      have := mem_closedBall.mp hy; rw [dist_zero_right] at this; linarith))
  rw [h.zero t (ball_subset_ball (by linarith [h.pos]) ht)] at hsub
  exact hsub.trans (image_mono (ball_subset_ball (by norm_num)))

/-- On a polydisk `Ω = univ.pi (ball (c i) (r i)) ⊆ (Fin d → ℂ)` with real centers,
two normalized holomorphic covering families over the same family of punctured planes
`(H t '' S)ᶜ` that are `Centered` on the real slice must have the same fiber domains
and identical projections on `Ω`. -/
theorem overlap_unique {d : ℕ} {c r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {S : Set ℂ} {H : (Fin d → ℂ) → ℂ → ℂ}
    {π₁ π₂ : ℂ → ℂ} {G₁ G₂ : (Fin d → ℂ) → Set ℂ} {P₁ P₂ : (Fin d → ℂ) × ℂ → ℂ}
    (hcov₁_base : Cover S π₁) (hcov₂_base : Cover S π₂)
    (eF₁ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), U ≃ₜ G₁ t)
    (eF₂ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), U ≃ₜ G₂ t)
    (eH : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ℂ ≃ₜ ℂ)
    (heH_eq : ∀ t (ht : t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i))), ∀ y, eH t ht y = H t y)
    (hG₁_open : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), IsOpen (G₁ t))
    (hG₂_open : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), IsOpen (G₂ t))
    (hG₁_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), (0 : ℂ) ∈ G₁ t)
    (hG₂_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), (0 : ℂ) ∈ G₂ t)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball₁ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ball (0 : ℂ) ρ ⊆ G₁ t)
    (hball₂ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ball (0 : ℂ) ρ ⊆ G₂ t)
    (hP₁_diff : ∀ w ∈ ball (0 : ℂ) ρ,
      DifferentiableOn ℂ (fun t => P₁ (t, w)) (Set.univ.pi fun i => ball (c i : ℂ) (r i)))
    (hP₂_diff : ∀ w ∈ ball (0 : ℂ) ρ,
      DifferentiableOn ℂ (fun t => P₂ (t, w)) (Set.univ.pi fun i => ball (c i : ℂ) (r i)))
    (hP₁_w : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      DifferentiableOn ℂ (fun w => P₁ (t, w)) (G₁ t))
    (hP₂_w : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      DifferentiableOn ℂ (fun w => P₂ (t, w)) (G₂ t))
    (hP₁_comm : ∀ t (ht : t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i))), ∀ x : U,
      P₁ (t, (eF₁ t ht x).1) = H t (π₁ x.1))
    (hP₂_comm : ∀ t (ht : t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i))), ∀ x : U,
      P₂ (t, (eF₂ t ht x).1) = H t (π₂ x.1))
    (hP₁_deriv : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      ∀ w ∈ G₁ t, deriv (fun z => P₁ (t, z)) w ≠ 0)
    (hP₂_deriv : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      ∀ w ∈ G₂ t, deriv (fun z => P₂ (t, z)) w ≠ 0)
    (hP₁_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      P₁ (t, 0) = P₂ (t, 0))
    (hreal : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      (∀ i, (t i).im = 0) →
      G₁ t = U ∧ G₂ t = U ∧
      Centered (H t '' S) (fun w => P₁ (t, w)) ∧
      Centered (H t '' S) (fun w => P₂ (t, w))) :
    ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      G₁ t = G₂ t ∧ ∀ w ∈ G₁ t, P₁ (t, w) = P₂ (t, w) := by
  let Ω := Set.univ.pi fun i => ball (c i : ℂ) (r i)
  -- Step 1: On `ball 0 ρ`, `P₁ (t, w) = P₂ (t, w)` for all `t ∈ Ω` by analytic continuation from real slice.
  have hagree_ball : ∀ t ∈ Ω, ∀ w ∈ ball (0 : ℂ) ρ, P₁ (t, w) = P₂ (t, w) := by
    intro t ht w hw
    have hdiff : DifferentiableOn ℂ (fun t' => P₁ (t', w) - P₂ (t', w)) Ω :=
      (hP₁_diff w hw).sub (hP₂_diff w hw)
    have hkill : ∀ t' ∈ Ω, (∀ i, (t' i).im = 0) → P₁ (t', w) - P₂ (t', w) = 0 := by
      intro t' ht' him
      obtain ⟨hG₁U, _, hc₁, hc₂⟩ := hreal t' ht' him
      have hwU : w ∈ U := hG₁U ▸ hball₁ t' ht' hw
      exact sub_eq_zero.mpr (hc₁.unique hc₂ hwU)
    exact sub_eq_zero.mp (eq_zero_of_real_eq_zero d hr hdiff hkill t ht)
  -- Step 2: Helper showing one-sided inclusion and agreement via covering lift + 1D identity theorem.
  have hone_side : ∀ {t} (ht : t ∈ Ω)
      {GA GB : Set ℂ} {PA PB : ℂ → ℂ} {πA πB : ℂ → ℂ}
      (hcovA : Cover S πA) (hcovB : Cover S πB)
      (eA : U ≃ₜ GA) (eB : U ≃ₜ GB)
      (hGA_open : IsOpen GA) (hGB_open : IsOpen GB)
      (hGA_0 : (0 : ℂ) ∈ GA) (hGB_0 : (0 : ℂ) ∈ GB)
      (hbA : ball (0 : ℂ) ρ ⊆ GA) (hbB : ball (0 : ℂ) ρ ⊆ GB)
      (hPA_diff : DifferentiableOn ℂ PA GA) (hPB_diff : DifferentiableOn ℂ PB GB)
      (hPA_comm : ∀ x : U, PA (eA x).1 = H t (πA x.1))
      (hPB_comm : ∀ x : U, PB (eB x).1 = H t (πB x.1))
      (hPB_der : ∀ w ∈ GB, deriv PB w ≠ 0)
      (h0 : PA 0 = PB 0)
      (heq_ball : ∀ w ∈ ball (0 : ℂ) ρ, PA w = PB w),
      GA ⊆ GB ∧ ∀ w ∈ GA, PA w = PB w := by
    intro t ht GA GB PA PB πA πB hcovA hcovB eA eB hGA_open hGB_open hGA_0 hGB_0 hbA hbB
      hPA_diff hPB_diff hPA_comm hPB_comm hPB_der h0 heq_ball
    have hS_eq : (eH t ht).symm ⁻¹' Sᶜ = (H t '' S)ᶜ := by
      ext y; simp only [mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
      constructor
      · intro hne x hx heq
        apply hne
        have : (eH t ht).symm y = x := by
          apply (eH t ht).injective; rw [(eH t ht).apply_symm_apply, heH_eq t ht, heq]
        exact this ▸ hx
      · intro hall hmem
        exact hall ((eH t ht).symm y) hmem (by rw [← heH_eq t ht, (eH t ht).apply_symm_apply])
    have hcovB_t : IsCoveringMapOn (fun w : GB => PB w.1) (H t '' S)ᶜ :=
      isCoveringMapOn_transport hcovB eB (eH t ht) hS_eq fun x => by rw [heH_eq t ht]; exact hPB_comm x
    have hPA_maps : ∀ w : GA, PA w.1 ∈ (H t '' S)ᶜ := by
      intro w ⟨x, hx, heq⟩
      have h1 := hPA_comm (eA.symm w)
      rw [eA.apply_symm_apply] at h1
      rw [h1] at heq
      have h2 : H t (πA (eA.symm w).1) = H t x := heq.symm
      rw [← heH_eq t ht, ← heH_eq t ht] at h2
      exact hcovA.avoids _ (eA.symm w).2 ((eH t ht).injective h2 ▸ hx)
    have : ContractibleSpace U := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    have : ContractibleSpace GA := eA.symm.contractibleSpace
    have : SimplyConnectedSpace GA := inferInstance
    have : LocallyPathConnectedSpace U := (convex_ball (0 : ℂ) 1).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace GA := eA.locallyPathConnectedSpace
    let fC : C(GA, ℂ) := ⟨fun w => PA w.1, continuousOn_iff_continuous_domRestrict.mp hPA_diff.continuousOn⟩
    obtain ⟨ψ, ⟨hψ0, hψl⟩, _⟩ := hcovB_t.existsUnique_continuousMap_lifts fC
      (a₀ := ⟨0, hGA_0⟩) (e₀ := ⟨0, hGB_0⟩) h0.symm hPA_maps
    -- On `ball 0 ρ`, `ψ w = w` by uniqueness of lifts on the contractible ball!
    have hψ_ball : ∀ w (hw : w ∈ ball (0 : ℂ) ρ), (ψ ⟨w, hbA hw⟩).1 = w := by
      have : ContractibleSpace (ball (0 : ℂ) ρ) :=
        (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0, mem_ball_self hρ⟩
      have : SimplyConnectedSpace (ball (0 : ℂ) ρ) := inferInstance
      have : LocallyPathConnectedSpace (ball (0 : ℂ) ρ) :=
        (convex_ball (0 : ℂ) ρ).locallyPathConnectedSpace
      let fB : C(ball (0 : ℂ) ρ, ℂ) :=
        ⟨fun w => PA w.1, (continuousOn_iff_continuous_domRestrict.mp (hPA_diff.mono hbA).continuousOn)⟩
      let g₁ : C(ball (0 : ℂ) ρ, GB) :=
        ⟨fun w => ψ ⟨w.1, hbA w.2⟩,
          ψ.continuous.comp (continuous_subtype_val.subtype_mk (fun w => hbA w.2))⟩
      let g₂ : C(ball (0 : ℂ) ρ, GB) :=
        ⟨fun w => ⟨w.1, hbB w.2⟩, continuous_subtype_val.subtype_mk (fun w => hbB w.2)⟩
      obtain ⟨_, _, huniq⟩ := hcovB_t.existsUnique_continuousMap_lifts fB
        (a₀ := ⟨0, mem_ball_self hρ⟩) (e₀ := ⟨0, hGB_0⟩) h0.symm
        (fun w => hPA_maps ⟨w.1, hbA w.2⟩)
      have he1 : g₁ = g₂ := (huniq g₁ ⟨hψ0, by ext w; exact congrFun hψl ⟨w.1, hbA w.2⟩⟩).trans
        (huniq g₂ ⟨rfl, by ext w; exact (heq_ball w.1 w.2).symm⟩).symm
      intro w hw
      exact congrArg (fun u : GB => u.1) (congrFun (congrArg DFunLike.coe he1) ⟨w, hw⟩)
    -- `ψ` is holomorphic on `GA` (local inverse of `PB` composed with `PA`).
    classical
    let Ψ : ℂ → ℂ := fun w => if hw : w ∈ GA then (ψ ⟨w, hw⟩).1 else 0
    have hΨ_eq : ∀ {w} (hw : w ∈ GA), Ψ w = (ψ ⟨w, hw⟩).1 := fun hw => dite_eq_left hw
    have hΨ_diff : DifferentiableOn ℂ Ψ GA := by
      intro w hw
      have hψw : (ψ ⟨w, hw⟩).1 ∈ GB := (ψ ⟨w, hw⟩).2
      have hne : deriv PB (ψ ⟨w, hw⟩).1 ≠ 0 := hPB_der _ hψw
      have han := (hPB_diff.analyticOnNhd hGB_open _ hψw).hasStrictDerivAt
      have hlinv := han.eventually_left_inverse hne
      have hΨ_cont : ContinuousAt Ψ w := by
        have : ContinuousOn Ψ GA := continuousOn_iff_continuous_domRestrict.mpr
          ((continuous_subtype_val.comp ψ.continuous).congr fun u => (hΨ_eq u.2).symm)
        exact this.continuousAt (hGA_open.mem_nhds hw)
      have hev : Ψ =ᶠ[𝓝 w] fun u => han.localInverse PB _ _ hne (PA u) := by
        have htend : Tendsto Ψ (𝓝 w) (𝓝 (ψ ⟨w, hw⟩).1) := by
          have := hΨ_cont.tendsto; rwa [hΨ_eq hw] at this
        filter_upwards [htend.eventually hlinv, hGA_open.mem_nhds hw] with u hu huA
        have heq : PB (Ψ u) = PA u := by rw [hΨ_eq huA]; exact congrFun hψl ⟨u, huA⟩
        rw [← heq]; exact hu.symm
      have hd_inv : DifferentiableAt ℂ (han.localInverse PB _ _ hne) (PA w) := by
        have hpw : PB (ψ ⟨w, hw⟩).1 = PA w := congrFun hψl ⟨w, hw⟩
        rw [← hpw]; exact HasStrictFDerivAt.differentiableAt (han.to_localInverse hne)
      exact ((hd_inv.comp w (hPA_diff.differentiableAt (hGA_open.mem_nhds hw))).congr_of_eventuallyEq hev).differentiableWithinAt
    -- By the 1D identity theorem on the connected open set `GA`, `Ψ = id` on all of `GA`.
    have hGA_conn : IsPreconnected GA :=
      (isConnected_iff_connectedSpace.mpr (by
        have : ConnectedSpace U := (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩ |> isConnected_iff_connectedSpace.mp
        exact eA.surjective.connectedSpace eA.continuous)).isPreconnected
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), Ψ w = w := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.mp hV
      let η := min δ ρ / 2
      have hη : 0 < η := by positivity
      have hη_ρ : ((η : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
      refine ⟨(η : ℂ), hδV ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
      · exact Complex.ofReal_ne_zero.mpr hη.ne'
      · rw [hΨ_eq (hbA hη_ρ)]; exact hψ_ball _ hη_ρ
    have hid_eq : EqOn Ψ id GA :=
      ((hΨ_diff.analyticOnNhd hGA_open).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_id hGA_conn hGA_0 hfreq)
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have : (ψ ⟨w, hw⟩).1 = w := by rw [← hΨ_eq hw]; exact hid_eq hw
      exact this ▸ (ψ ⟨w, hw⟩).2
    · have h1 : (ψ ⟨w, hw⟩).1 = w := by rw [← hΨ_eq hw]; exact hid_eq hw
      have h2 : PB (ψ ⟨w, hw⟩).1 = PA w := congrFun hψl ⟨w, hw⟩
      rw [h1] at h2; exact h2.symm
  -- Step 3: Apply `hone_side` in both directions.
  intro t ht
  have h12 := hone_side ht hcov₁_base hcov₂_base (eF₁ t ht) (eF₂ t ht)
    (hG₁_open t ht) (hG₂_open t ht) (hG₁_zero t ht) (hG₂_zero t ht)
    (hball₁ t ht) (hball₂ t ht) (hP₁_w t ht) (hP₂_w t ht)
    (hP₁_comm t ht) (hP₂_comm t ht) (hP₂_deriv t ht) (hP₁_zero t ht) (hagree_ball t ht)
  have h21 := hone_side ht hcov₂_base hcov₁_base (eF₂ t ht) (eF₁ t ht)
    (hG₂_open t ht) (hG₁_open t ht) (hG₂_zero t ht) (hG₁_zero t ht)
    (hball₂ t ht) (hball₁ t ht) (hP₂_w t ht) (hP₁_w t ht)
    (hP₂_comm t ht) (hP₁_comm t ht) (hP₁_deriv t ht) (hP₁_zero t ht).symm
    (fun w hw => (hagree_ball t ht w hw).symm)
  exact ⟨Subset.antisymm h12.1 h21.1, h12.2⟩

/-- If `f` is `ℂ`-differentiable at `star t`, then `u ↦ conj (f (star u))` is `ℂ`-differentiable at `t`. -/
theorem differentiableAt_conj_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] [NormedStarGroup E]
    {f : E → ℂ} {t : E} (hf : DifferentiableAt ℂ f (star t)) :
    DifferentiableAt ℂ (fun u => conj (f (star u))) t := by
  let L := fderiv ℂ f (star t)
  let L' : E →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v => conj (L (star v))
      map_add' := fun u v => by simp [star_add, map_add]
      map_smul' := fun c v => by simp [star_smul, map_smul] }
    ‖L‖ (fun v => by
      change ‖conj (L (star v))‖ ≤ ‖L‖ * ‖v‖
      rw [Complex.norm_conj]
      calc ‖L (star v)‖ ≤ ‖L‖ * ‖star v‖ := L.le_opNorm (star v)
        _ = ‖L‖ * ‖v‖ := by rw [norm_star])
  refine (show HasFDerivAt (fun u => conj (f (star u))) L' t from ?_).differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  rw [Asymptotics.isLittleO_iff] at h0 ⊢
  intro c hc
  have hstar_tend : Tendsto (star : E → E) (𝓝 0) (𝓝 0) := by
    simpa [star_zero] using ((continuous_star (R := E)).continuousAt (x := (0 : E))).tendsto
  filter_upwards [hstar_tend.eventually (h0 hc)] with h hh
  have heq : conj (f (star (t + h))) - conj (f (star t)) - L' h =
      conj (f (star t + star h) - f (star t) - L (star h)) := by
    simp [L', star_add, map_sub]
  rw [heq, Complex.norm_conj]
  simpa [norm_star] using hh

/-- Conjugation symmetry of a normalized moving cover on a polydisk centered at a real point. -/
theorem conj_symmetry_of_overlap {d : ℕ} {c r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {s K : ℝ} {S : Set ℂ} {H : (Fin d → ℂ) → ℂ → ℂ}
    {π : ℂ → ℂ} {F : (Fin d → ℂ) → ℂ → ℂ} {P : (Fin d → ℂ) × ℂ → ℂ}
    (hsub : Set.univ.pi (fun i => ball (c i : ℂ) (r i)) ⊆ ball (0 : Fin d → ℂ) (s / 4))
    (hF : Bounded s K F) (hπ : Cover S π)
    (hP_diff : DifferentiableOn ℂ P (motionDomain s F))
    (hP_comm : ∀ t ∈ ball (0 : Fin d → ℂ) s, ∀ x ∈ U, P (t, F t x) = H t (π x))
    (hP_deriv : ∀ t ∈ ball (0 : Fin d → ℂ) s, ∀ w ∈ F t '' U, deriv (fun z => P (t, z)) w ≠ 0)
    (hH_sym : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ∀ y,
      conj (H (star t) (conj y)) = H t y)
    (hS_sym : conj '' S = S)
    (hπ_sym : ∀ x ∈ U, conj (π (conj x)) = π x)
    (hH_homeo : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      ∃ e : ℂ ≃ₜ ℂ, ∀ y, e y = H t y)
    (hP_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), P (t, 0) = H t (π 0))
    (hreal : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      (∀ i, (t i).im = 0) → Centered (H t '' S) (fun w => P (t, w))) :
    ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      conj '' (F (star t) '' U) = F t '' U ∧
      ∀ w ∈ F t '' U, conj (P (star t, conj w)) = P (t, w) := by
  let Ω := Set.univ.pi fun i => ball (c i : ℂ) (r i)
  have hΩ_star : ∀ t ∈ Ω, star t ∈ Ω := by
    intro t ht i _
    have := mem_ball.mp (ht i (mem_univ i))
    rw [mem_ball, dist_eq_norm]
    have heq : (star t) i - (c i : ℂ) = conj (t i - (c i : ℂ)) := by
      simp [Pi.star_apply, Complex.conj_ofReal]
    rw [heq, Complex.norm_conj]
    simpa [dist_eq_norm] using this
  have hs_sub : ∀ t ∈ Ω, t ∈ ball (0 : Fin d → ℂ) s := fun t ht =>
    ball_subset_ball (by linarith [hF.pos]) (hsub ht)
  let F₂ : (Fin d → ℂ) → ℂ → ℂ := fun t x => conj (F (star t) (conj x))
  let P₂ : (Fin d → ℂ) × ℂ → ℂ := fun u => conj (P (star u.1, conj u.2))
  have hF₂ : Bounded s K F₂ := by
    refine ⟨⟨hF.pos, ?_, ?_, ?_, ?_, ?_⟩, hF.large, ?_⟩
    · intro x hx t ht
      have hcx : conj x ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
      have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp ht
      exact (differentiableAt_conj_star ((hF.diff (conj x) hcx).differentiableAt (isOpen_ball.mem_nhds hst))).differentiableWithinAt
    · intro t ht
      have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp ht
      simp [F₂, hF.zero (star t) hst]
    · intro x hx
      have hcx : conj x ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
      simp [F₂, hF.base (conj x) hcx]
    · intro t ht x hx y hy heq
      have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp ht
      have hcx : conj x ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
      have hcy : conj y ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hy
      have := hF.inj (star t) hst hcx hcy ((starRingEnd ℂ).injective heq)
      exact (starRingEnd ℂ).injective this
    · intro t ht x hx y hy
      have hcx : conj x ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
      have hcy : conj y ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hy
      have hp := hF.pair t ht (conj y) hcy (conj x) hcx
      dsimp only [F₂]
      rw [star_star, Complex.conj_conj]
      rw [Complex.conj_conj] at hp
      rw [mul_comm (conj _), hp, mul_comm]
    · intro t ht x hx
      have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp ht
      have hcx : conj x ∈ E := by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
      dsimp only [F₂]; rw [Complex.norm_conj]
      exact hF.bound (star t) hst (conj x) hcx
  have himg₂ : ∀ t, F₂ t '' U = conj '' (F (star t) '' U) := by
    intro t; ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F (star t) (conj x), ⟨conj x, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨conj y, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hy, ?_⟩
      simp [F₂]
  have hΩ_open_1 : IsOpen (motionDomain (s / 4) F) := hF.isOpen_motionDomain
  have hΩ_open_2 : IsOpen (motionDomain (s / 4) F₂) := hF₂.isOpen_motionDomain
  have hP₂_diff : DifferentiableOn ℂ P₂ (motionDomain (s / 4) F₂) := by
    rintro ⟨t, w⟩ ⟨ht, x, hx, hw⟩
    have hst : star t ∈ ball (0 : Fin d → ℂ) (s / 4) := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp ht
    have hcw : conj w ∈ F (star t) '' U := by
      dsimp only at hw; subst w
      exact ⟨conj x, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hx, by simp [F₂]⟩
    have hP_at : DifferentiableAt ℂ P (star t, conj w) :=
      hP_diff.differentiableAt (Filter.mem_of_superset (hΩ_open_1.mem_nhds ⟨hst, hcw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [hF.pos]) hu.1, hu.2⟩)
    exact (differentiableAt_conj_star (f := P) (t := (t, w)) hP_at).differentiableWithinAt
  have hP₂_comm : ∀ t ∈ Ω, ∀ x ∈ U, P₂ (t, F₂ t x) = H t (π x) := by
    intro t ht x hx
    have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (hs_sub t ht)
    have hcx : conj x ∈ U := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hx
    dsimp only [P₂, F₂]
    rw [Complex.conj_conj, hP_comm (star t) hst (conj x) hcx,
      show π (conj x) = conj (π x) by rw [← hπ_sym x hx, Complex.conj_conj],
      hH_sym t ht (π x)]
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := hF.zero_ball_subset_image
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := hF₂.zero_ball_subset_image
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  choose eH heH_eq using fun t (ht : t ∈ Ω) => hH_homeo t ht
  have hres := overlap_unique hr hπ hπ
    (fun t ht => hF.fiberHomeomorph (mem_ball_zero_iff.mp (hsub ht)).le)
    (fun t ht => hF₂.fiberHomeomorph (mem_ball_zero_iff.mp (hsub ht)).le)
    eH heH_eq
    (fun t ht => hF.isOpen_image_U (mem_ball_zero_iff.mp (hsub ht)).le)
    (fun t ht => hF₂.isOpen_image_U (mem_ball_zero_iff.mp (hsub ht)).le)
    (fun t ht => ⟨0, mem_ball_self one_pos, hF.zero t (hs_sub t ht)⟩)
    (fun t ht => ⟨0, mem_ball_self one_pos, hF₂.zero t (hs_sub t ht)⟩)
    hρ
    (fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hsub ht)))
    (fun t ht => (ball_subset_ball (min_le_right _ _)).trans (hb₂ t (hsub ht)))
    (fun w hw t ht =>
      ((hP_diff.differentiableAt (Filter.mem_of_superset
        (hΩ_open_1.mem_nhds ⟨hsub ht, (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hsub ht)) hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [hF.pos]) hu.1, hu.2⟩)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun w hw t ht =>
      ((hP₂_diff.differentiableAt (hΩ_open_2.mem_nhds
        ⟨hsub ht, (ball_subset_ball (min_le_right _ _)).trans (hb₂ t (hsub ht)) hw⟩)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun t ht w hw =>
      ((hP_diff.differentiableAt (Filter.mem_of_superset
        (hΩ_open_1.mem_nhds ⟨hsub ht, hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [hF.pos]) hu.1, hu.2⟩)).comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht w hw =>
      ((hP₂_diff.differentiableAt (hΩ_open_2.mem_nhds ⟨hsub ht, hw⟩)).comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht x => hP_comm t (hs_sub t ht) x.1 x.2)
    (fun t ht x => hP₂_comm t ht x.1 x.2)
    (fun t ht w hw => hP_deriv t (hs_sub t ht) w hw)
    (fun t ht w hw => by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := himg₂ t ▸ hw
      have hst : star t ∈ ball (0 : Fin d → ℂ) s := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (hs_sub t ht)
      have hwy : F (star t) y ∈ F (star t) '' U := ⟨y, hy, rfl⟩
      have hd_at : DifferentiableAt ℂ (fun z => P (star t, z)) (F (star t) y) :=
        ((hP_diff.differentiableAt (Filter.mem_of_superset
          (hΩ_open_1.mem_nhds ⟨by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (hsub ht), hwy⟩)
          fun u hu => ⟨ball_subset_ball (by linarith [hF.pos]) hu.1, hu.2⟩)).comp _
          ((differentiableAt_const (star t)).prodMk differentiableAt_id))
      have hder : deriv (fun z => P₂ (t, z)) (conj (F (star t) y)) =
          conj (deriv (fun z => P (star t, z)) (F (star t) y)) := by
        have h1 := hd_at.hasDerivAt
        have h2 : HasDerivAt (fun z => conj (P (star t, conj z)))
            (conj (deriv (fun z => P (star t, z)) (F (star t) y))) (conj (F (star t) y)) := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero]
          have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp h1
          rw [Asymptotics.isLittleO_iff] at h0 ⊢
          intro ε hε
          have hconj_t : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
            simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
          filter_upwards [hconj_t.eventually (h0 hε)] with h hh
          have heq : conj (P (star t, conj (conj (F (star t) y) + h))) -
              conj (P (star t, conj (conj (F (star t) y)))) -
              h • conj (deriv (fun z => P (star t, z)) (F (star t) y)) =
              conj (P (star t, F (star t) y + conj h) - P (star t, F (star t) y) -
                conj h • deriv (fun z => P (star t, z)) (F (star t) y)) := by
            simp [map_sub, map_add, map_mul, smul_eq_mul]
          rw [heq, Complex.norm_conj]
          simpa [Complex.norm_conj] using hh
        exact h2.deriv
      rw [hder]
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hP_deriv (star t) hst _ hwy))
    (fun t ht => by
      dsimp only [P₂]
      rw [map_zero, hP_zero (star t) (hΩ_star t ht), hP_zero t ht]
      have hπ0 : conj (π 0) = π 0 := by simpa using hπ_sym 0 (mem_ball_self one_pos)
      rw [← hπ0, hH_sym t ht (π 0), hπ0])
    (fun t ht him => by
      have hst : star t = t := by ext i; simp [Pi.star_apply, Complex.conj_eq_iff_im.mpr (him i)]
      have hGU : F t '' U = U := hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hsub ht)).le hst
      have hGU2 : F₂ t '' U = U := by
        rw [himg₂, hst, hGU]
        ext w; simp [mem_image]; exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; simpa using hx, fun hw => ⟨conj w, by simpa using hw, Complex.conj_conj w⟩⟩
      have hc1 := hreal t ht him
      have hSt_sym : conj '' (H t '' S) = H t '' S := by
        ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨conj x, hS_sym ▸ ⟨x, hx, rfl⟩, ?_⟩
          have := hH_sym t ht (conj x); rw [hst, Complex.conj_conj] at this; exact this.symm
        · rintro ⟨x, hx, rfl⟩
          refine ⟨H t (conj x), ⟨conj x, hS_sym ▸ ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
          have := hH_sym t ht x; rw [hst] at this; exact this
      have hc2 : Centered (H t '' S) (fun w => P₂ (t, w)) := by
        refine ⟨⟨hc1.fin, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro w hw
          have hcw : conj w ∈ U := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hw
          exact (differentiableAt_conj_star (f := fun z => P (t, z)) (t := w)
            (hc1.diff.differentiableAt (isOpen_ball.mem_nhds hcw))).differentiableWithinAt.congr
            (fun z _ => by simp [P₂, hst]) (by simp [P₂, hst])
        · intro w hw hmem
          have hcw : conj w ∈ U := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hw
          have : P (t, conj w) ∈ H t '' S := by
            rw [← hSt_sym]
            exact ⟨P₂ (t, w), hmem, by simp [P₂, hst]⟩
          exact hc1.avoids (conj w) hcw this
        · intro c₀ r₀ f z x hf hm hz hx he
          let fc : ℂ → ℂ := fun u => conj (f (conj u))
          have hfc_diff : DifferentiableOn ℂ fc (ball (conj c₀) r₀) := fun u hu => by
            have hcu : conj u ∈ ball c₀ r₀ := by
              rw [mem_ball, dist_eq_norm, show conj u - c₀ = conj (u - conj c₀) by simp, Complex.norm_conj]
              simpa [dist_eq_norm] using mem_ball.mp hu
            exact (differentiableAt_conj_star (f := f) (t := u)
              (hf.differentiableAt (isOpen_ball.mem_nhds hcu))).differentiableWithinAt
          have hfc_m : ∀ y ∈ ball (conj c₀) r₀, fc y ∉ H t '' S := fun y hy hmem => by
            have hcy : conj y ∈ ball c₀ r₀ := by
              rw [mem_ball, dist_eq_norm, show conj y - c₀ = conj (y - conj c₀) by simp, Complex.norm_conj]
              simpa [dist_eq_norm] using mem_ball.mp hy
            exact hm (conj y) hcy (hSt_sym ▸ ⟨fc y, hmem, by simp [fc]⟩)
          have hcz : conj z ∈ ball (conj c₀) r₀ := by
            rw [mem_ball, dist_eq_norm, show conj z - conj c₀ = conj (z - c₀) by simp, Complex.norm_conj]
            simpa [dist_eq_norm] using mem_ball.mp hz
          have hcx : conj x ∈ U := by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hx
          have hce : P (t, conj x) = fc (conj z) := by
            have := congrArg conj he
            simpa [P₂, hst, fc] using this
          obtain ⟨g, hg_diff, hg_maps, hg_z, hg_eq⟩ := hc1.lift hfc_diff hfc_m hcz hcx hce
          refine ⟨fun u => conj (g (conj u)), ?_, ?_, ?_, ?_⟩
          · intro u hu
            have hcu : conj u ∈ ball (conj c₀) r₀ := by
              rw [mem_ball, dist_eq_norm, show conj u - conj c₀ = conj (u - c₀) by simp, Complex.norm_conj]
              simpa [dist_eq_norm] using mem_ball.mp hu
            exact (differentiableAt_conj_star (f := g) (t := u)
              (hg_diff.differentiableAt (isOpen_ball.mem_nhds hcu))).differentiableWithinAt
          · intro u hu
            have hcu : conj u ∈ ball (conj c₀) r₀ := by
              rw [mem_ball, dist_eq_norm, show conj u - conj c₀ = conj (u - c₀) by simp, Complex.norm_conj]
              simpa [dist_eq_norm] using mem_ball.mp hu
            simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (hg_maps hcu)
          · simp [hg_z]
          · intro u hu
            have hcu : conj u ∈ ball (conj c₀) r₀ := by
              rw [mem_ball, dist_eq_norm, show conj u - conj c₀ = conj (u - c₀) by simp, Complex.norm_conj]
              simpa [dist_eq_norm] using mem_ball.mp hu
            have := congrArg conj (hg_eq (conj u) hcu)
            simpa [P₂, hst, fc] using this
        · simp [P₂, hst, hc1.zero]
        · have hder : deriv (fun w => P₂ (t, w)) 0 = conj (deriv (fun w => P (t, w)) 0) := by
            have h1 := (hc1.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
            have h2 : HasDerivAt (fun w => conj (P (t, conj w)))
                (conj (deriv (fun w => P (t, w)) 0)) 0 := by
              rw [hasDerivAt_iff_isLittleO_nhds_zero]
              have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp h1
              rw [Asymptotics.isLittleO_iff] at h0 ⊢
              intro ε hε
              have hconj_t : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
                simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
              filter_upwards [hconj_t.eventually (h0 hε)] with h hh
              have heq : conj (P (t, conj (0 + h))) - conj (P (t, conj 0)) -
                  h • conj (deriv (fun w => P (t, w)) 0) =
                  conj (P (t, 0 + conj h) - P (t, 0) - conj h • deriv (fun w => P (t, w)) 0) := by
                simp [map_sub, map_mul, smul_eq_mul]
              rw [heq, Complex.norm_conj]
              simpa [Complex.norm_conj] using hh
            exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [P₂, hst])).deriv
          rw [hder, hc1.positive, Complex.conj_ofReal, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
      exact ⟨hGU, hGU2, hc1, hc2⟩)
  intro t ht
  obtain ⟨heq_dom, heq_val⟩ := hres t ht
  exact ⟨by rw [← himg₂ t, heq_dom], fun w hw => (heq_val w hw).symm⟩

/-- Recenter a bounded holomorphic motion `F` around a real parameter `t₀` (`star t₀ = t₀`)
with `‖t₀‖ < r / 8`, obtaining a bounded holomorphic motion `G t x = F (t₀ + t) ((F t₀)⁻¹ x)`
on `ball 0 (r / 8)`. -/
theorem recenter_bounded {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (hF : Bounded r K F)
    {t₀ : X} (ht₀ : t₀ ∈ ball (0 : X) (r / 8)) (hstar : star t₀ = t₀) :
    ∃ G : X → ℂ → ℂ, Bounded (r / 8) K G ∧
      (∀ t ∈ ball (0 : X) (r / 8), ∀ x ∈ U, G t (F t₀ x) = F (t₀ + t) x) ∧
      (∀ t ∈ ball (0 : X) (r / 8), G t '' U = F (t₀ + t) '' U) := by
  have ht₀_4 : ‖t₀‖ ≤ r / 4 := by linarith [mem_ball_zero_iff.mp ht₀, hF.pos]
  have himg : F t₀ '' U = U := hF.image_U_eq_of_star ht₀_4 hstar
  have hcont_t₀ : ContinuousOn (F t₀) E :=
    hF.continuousOn_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨mem_closedBall_zero_iff.mpr (by linarith [hF.pos]), hx⟩
  have hFt₀_E : MapsTo (F t₀) E E := by
    intro x hx
    rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq
    · have : F t₀ x ∈ U := himg ▸ ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
      exact ball_subset_closedBall this
    · have := (hF.norm_eq_one_iff_of_star (ball_subset_ball (by linarith [hF.pos]) ht₀) hstar hx).mpr heq
      exact mem_closedBall_zero_iff.mpr this.le
  have hFt₀_surj : SurjOn (F t₀) E E := by
    intro y hy
    rcases (mem_closedBall_zero_iff.mp hy).lt_or_eq with hlt | heq
    · have : y ∈ F t₀ '' U := himg.symm ▸ mem_ball_zero_iff.mpr hlt
      obtain ⟨x, hx, hfx⟩ := this
      exact ⟨x, ball_subset_closedBall hx, hfx⟩
    · have hdense : ∃ seq : ℕ → ℂ, (∀ n, seq n ∈ U) ∧ Tendsto seq atTop (𝓝 y) := by
        refine ⟨fun n => ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) * y, fun n => ?_, ?_⟩
        · have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
          have hle1 : 1 / (n + 2 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [mem_ball_zero_iff, norm_mul, heq, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          linarith
        · have ht1 : Tendsto (fun n : ℕ => ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n : ℕ => 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (by
                simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
            have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
            simp only [sub_zero, Complex.ofReal_one] at hc
            exact hc.congr fun n => rfl
          simpa using ht1.mul_const y
      obtain ⟨seq, hseq_U, hseq_t⟩ := hdense
      have hpre : ∀ n, ∃ x ∈ U, F t₀ x = seq n := fun n => by
        rw [← himg] at hseq_U; exact hseq_U n
      choose xs hxs_U hxs_eq using hpre
      obtain ⟨x₀, hx₀, φ, hφ, hx₀_t⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        (fun n => ball_subset_closedBall (hxs_U n))
      have hfx₀ : F t₀ x₀ = y :=
        tendsto_nhds_unique
          ((hcont_t₀.continuousWithinAt hx₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx₀_t
              (Eventually.of_forall fun n => ball_subset_closedBall (hxs_U (φ n)))))
          ((hseq_t.comp hφ.tendsto_atTop).congr fun n => (hxs_eq (φ n)).symm)
      exact ⟨x₀, hx₀, hfx₀⟩
  let g₀ : E → E := fun x =>
    ⟨Classical.choose (hFt₀_surj x.2), (Classical.choose_spec (hFt₀_surj x.2)).1⟩
  have hg₀_eq : ∀ x : E, F t₀ (g₀ x).1 = x.1 := fun x => (Classical.choose_spec (hFt₀_surj x.2)).2
  have hadd_r : ∀ {t : X}, t ∈ ball (0 : X) (r / 8) → t₀ + t ∈ ball (0 : X) r := fun ht => by
    rw [mem_ball_zero_iff] at ht₀ ht ⊢
    exact (norm_add_le _ _).trans_lt (by linarith [hF.pos])
  classical
  let G : X → ℂ → ℂ := fun t x =>
    if hx : x ∈ E then F (t₀ + t) (g₀ ⟨x, hx⟩).1 else x
  have hG_eq : ∀ {t : X} {x : ℂ} (hx : x ∈ E), G t x = F (t₀ + t) (g₀ ⟨x, hx⟩).1 :=
    fun {t x} hx => by dsimp only [G]; rw [dite_eq_left hx]
  have hg₀_F : ∀ {x : ℂ} (hx : x ∈ E), (g₀ ⟨F t₀ x, hFt₀_E hx⟩).1 = x := fun {x} hx =>
    hF.inj t₀ (ball_subset_ball (by linarith [hF.pos]) ht₀)
      (g₀ ⟨F t₀ x, hFt₀_E hx⟩).2 hx (hg₀_eq ⟨F t₀ x, hFt₀_E hx⟩)
  refine ⟨G, ⟨⟨by linarith [hF.pos], ?_, ?_, ?_, ?_, ?_⟩, hF.large, ?_⟩, ?_, ?_⟩
  · intro x hx
    have h1 : DifferentiableOn ℂ (fun t => F (t₀ + t) (g₀ ⟨x, hx⟩).1) (ball (0 : X) (r / 8)) :=
      (hF.diff _ (g₀ ⟨x, hx⟩).2).comp (differentiableOn_const t₀ |>.add differentiableOn_id)
        (fun t ht => hadd_r ht)
    exact h1.congr fun t _ => hG_eq hx
  · intro t ht
    rw [hG_eq (mem_closedBall_self zero_le_one)]
    have h0 : (g₀ ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0 :=
      hF.inj t₀ (ball_subset_ball (by linarith [hF.pos]) ht₀)
        (g₀ ⟨0, mem_closedBall_self zero_le_one⟩).2 (mem_closedBall_self zero_le_one)
        (by rw [hg₀_eq, hF.zero t₀ (ball_subset_ball (by linarith [hF.pos]) ht₀)])
    rw [h0, hF.zero _ (hadd_r ht)]
  · intro x hx
    rw [hG_eq hx, add_zero, hg₀_eq]
  · intro t ht x hx y hy heq
    rw [hG_eq hx, hG_eq hy] at heq
    have := hF.inj (t₀ + t) (hadd_r ht) (g₀ ⟨x, hx⟩).2 (g₀ ⟨y, hy⟩).2 heq
    have hx' := hg₀_eq ⟨x, hx⟩; have hy' := hg₀_eq ⟨y, hy⟩
    rw [this] at hx'; exact hx'.symm.trans hy'
  · intro t ht x hx y hy
    have hst : star (t₀ + t) = t₀ + star t := by rw [star_add, hstar]
    have h1 : G t x = F (t₀ + t) (g₀ ⟨x, hx⟩).1 := hG_eq hx
    have h2 : G (star t) y = F (t₀ + star t) (g₀ ⟨y, hy⟩).1 := hG_eq hy
    rw [h1, h2, ← hst]
    have hbase := hF.pair t₀ (ball_subset_ball (by linarith [hF.pos]) ht₀)
      (g₀ ⟨x, hx⟩).1 (g₀ ⟨x, hx⟩).2 (g₀ ⟨y, hy⟩).1 (g₀ ⟨y, hy⟩).2
    rw [hstar, hg₀_eq, hg₀_eq] at hbase
    have hp := hF.pair (t₀ + t) (hadd_r ht) (g₀ ⟨x, hx⟩).1 (g₀ ⟨x, hx⟩).2
      (g₀ ⟨y, hy⟩).1 (g₀ ⟨y, hy⟩).2
    exact hp.trans hbase.symm
  · intro t ht x hx
    rw [hG_eq hx]
    exact hF.bound (t₀ + t) (hadd_r ht) _ (g₀ ⟨x, hx⟩).2
  · intro t _ x hx
    rw [hG_eq (hFt₀_E (ball_subset_closedBall hx)), hg₀_F (ball_subset_closedBall hx)]
  · intro t _
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hG_eq (ball_subset_closedBall hx)]
      refine ⟨(g₀ ⟨x, ball_subset_closedBall hx⟩).1, ?_, rfl⟩
      have hfx : F t₀ (g₀ ⟨x, ball_subset_closedBall hx⟩).1 ∈ U := by rw [hg₀_eq]; exact hx
      obtain ⟨u, hu, hu_eq⟩ := himg.symm ▸ hfx
      have := hF.inj t₀ (ball_subset_ball (by linarith [hF.pos]) ht₀)
        (g₀ ⟨x, ball_subset_closedBall hx⟩).2 (ball_subset_closedBall hu) hu_eq.symm
      exact this ▸ hu
    · rintro ⟨y, hy, rfl⟩
      refine ⟨F t₀ y, himg ▸ ⟨y, hy, rfl⟩, ?_⟩
      rw [hG_eq (hFt₀_E (ball_subset_closedBall hy)), hg₀_F (ball_subset_closedBall hy)]

/-- Antiholomorphic involution corresponding to ordinary conjugation `λ ↦ bar λ`
in chart coordinates `z(ζ, t) = ζ * exp (I * t 0)` (sending `t 0 ↦ -conj (t 0)` and
`t k ↦ conj (t k)` for `k > 0`). -/
def barCoord {d : ℕ} (t : Fin (1 + d) → ℂ) : Fin (1 + d) → ℂ :=
  fun k => if k.val = 0 then -(conj (t k)) else conj (t k)

theorem barCoord_star_eq {d : ℕ} (t : Fin (1 + d) → ℂ) :
    barCoord t = fun k => (if k.val = 0 then (-1 : ℂ) else 1) * (star t) k := by
  ext k; simp only [barCoord, Pi.star_apply, RCLike.star_def]
  split_ifs <;> ring

theorem barCoord_involutive {d : ℕ} (t : Fin (1 + d) → ℂ) : barCoord (barCoord t) = t := by
  ext k; simp only [barCoord]
  split_ifs <;> simp

theorem barCoord_norm {d : ℕ} (t : Fin (1 + d) → ℂ) : ‖barCoord t‖ = ‖t‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg t)]
    intro k; simp only [barCoord]
    split_ifs <;> simpa using norm_le_pi_norm t k
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (barCoord t))]
    intro k
    have hk := norm_le_pi_norm (barCoord t) k
    simp only [barCoord] at hk
    split_ifs at hk <;> simpa using hk

/-- If `f` is `ℂ`-differentiable at `barCoord t`, then `u ↦ conj (f (barCoord u))`
is `ℂ`-differentiable at `t`. -/
theorem differentiableAt_conj_barCoord {d : ℕ}
    {f : (Fin (1 + d) → ℂ) → ℂ} {t : Fin (1 + d) → ℂ}
    (hf : DifferentiableAt ℂ f (barCoord t)) :
    DifferentiableAt ℂ (fun u => conj (f (barCoord u))) t := by
  let sgn : Fin (1 + d) → ℂ := fun k => if k.val = 0 then -1 else 1
  let M : (Fin (1 + d) → ℂ) →L[ℂ] (Fin (1 + d) → ℂ) := LinearMap.mkContinuous
    { toFun := fun v k => sgn k * v k
      map_add' := fun u v => by ext k; dsimp; ring
      map_smul' := fun c v => by ext k; dsimp; ring }
    1 (fun v => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro k; change ‖sgn k * v k‖ ≤ ‖v‖; rw [norm_mul]
      have hs : ‖sgn k‖ = 1 := by dsimp [sgn]; split_ifs <;> simp
      rw [hs, one_mul]; exact norm_le_pi_norm v k)
  have hM_star : ∀ u, barCoord u = M (star u) := fun u => by
    ext k; simp [M, sgn, barCoord, Pi.star_apply, RCLike.star_def]
  have hfM : DifferentiableAt ℂ (fun v => f (M v)) (star t) :=
    (show DifferentiableAt ℂ f (M (star t)) by rw [← hM_star]; exact hf).comp (star t) M.differentiableAt
  exact (differentiableAt_conj_star hfM).congr_of_eventuallyEq
    (Eventually.of_forall fun u => by dsimp; rw [hM_star])

end Fiber