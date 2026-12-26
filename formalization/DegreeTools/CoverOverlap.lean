module

public import DegreeTools.CoverChart
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Topological covering property for `Fiber.Cover`, analytic continuation
from the totally real slice `{(t_i) : (t_i).im = 0}`, chart overlap uniqueness
and conjugation symmetry for normalized moving covers, and the Cauchy bound
on the parameter derivative `∂_t F_t(x)`. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds
open scoped ComplexConjugate Topology

namespace Fiber

/-- `Cover S π` restricts to a topological covering map `U → Sᶜ`. -/
theorem Cover.isCoveringMapOn {S : Set ℂ} {π : ℂ → ℂ} (h : Cover S π) :
    IsCoveringMapOn (fun x : U => π x.1) Sᶜ := by
  intro y hy
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h.fin.isClosed.isOpen_compl y hy
  let f : U → ℂ := fun x => π x.1
  let B : Set ℂ := ball y r
  let F := f ⁻¹' {y}
  have hdisc : DiscreteTopology F := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨⟨x, hx⟩, hπx⟩
    have han := (h.diff.analyticOnNhd isOpen_ball x hx).hasStrictDerivAt
    have hinv := han.eventually_left_inverse (h.deriv_ne hx)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hinv
    let V : Set F := {z | dist z.1.1 x < δ}
    have hVo : IsOpen V := isOpen_lt
      ((continuous_subtype_val.comp continuous_subtype_val).dist continuous_const) continuous_const
    have hVeq : V = {⟨⟨x, hx⟩, hπx⟩} := by
      ext ⟨⟨z, hz⟩, hπz⟩
      simp only [V, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro hlt
        have h1 := hδ' hlt
        have h2 := hδ' (show dist x x < δ by simpa using hδ)
        change _ = z at h1; change _ = x at h2
        rw [show π z = y from hπz, ← show π x = y from hπx] at h1
        exact Subtype.ext (Subtype.ext (h1.symm.trans h2))
      · intro heq
        have hzx : z = x := congrArg (fun u : F => u.1.1) heq
        subst hzx; simpa using hδ
    rw [← hVeq]; exact hVo
  have hbr : ∀ x : F, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g B ∧
      MapsTo g B U ∧ g y = x.1.1 ∧ ∀ w ∈ B, π (g w) = w := fun x => by
    have := h.inverse x.1.2 (by rw [show π x.1.1 = y from x.2]; exact mem_ball_self hr) hsub
    rwa [show π x.1.1 = y from x.2] at this
  choose g hg_diff hg_maps hg_y hg_right using hbr
  have hg_cont : ∀ x : F, ContinuousOn (g x) B := fun x => (hg_diff x).continuousOn
  let e_to : f ⁻¹' B → B × F := fun u =>
    let h_spec := Classical.choose_spec (h.inverse u.1.2 u.2 hsub)
    (⟨f u.1, u.2⟩, ⟨⟨Classical.choose (h.inverse u.1.2 u.2 hsub) y, h_spec.2.1 (mem_ball_self hr)⟩,
      h_spec.2.2.2 y (mem_ball_self hr)⟩)
  let e_inv : B × F → f ⁻¹' B := fun p =>
    ⟨⟨g p.2 p.1.1, hg_maps p.2 p.1.2⟩,
      by change π (g p.2 p.1.1) ∈ B; rw [hg_right p.2 p.1.1 p.1.2]; exact p.1.2⟩
  have hleft : ∀ p : B × F, e_to (e_inv p) = p := by
    rintro ⟨⟨w, hw⟩, x⟩
    dsimp only [e_to, e_inv]
    refine Prod.ext (Subtype.ext (hg_right x w hw)) ?_
    apply Subtype.ext; apply Subtype.ext
    have hgxw : π (g x w) ∈ B := by rw [hg_right x w hw]; exact hw
    have h_spec := Classical.choose_spec (h.inverse (hg_maps x hw) hgxw hsub)
    have heq : EqOn (Classical.choose (h.inverse (hg_maps x hw) hgxw hsub)) (g x) B :=
      h.unique isOpen_ball (convex_ball y r).isPreconnected h_spec.1 (hg_diff x) hgxw
        (h_spec.2.1 hgxw)
        (by rw [h_spec.2.2.1, hg_right x w hw])
        (fun z hz => by rw [h_spec.2.2.2 z hz, hg_right x z hz]; rfl)
    exact (heq (mem_ball_self hr)).trans (hg_y x)
  have hright : ∀ u : f ⁻¹' B, e_inv (e_to u) = u := by
    intro u
    dsimp only [e_to, e_inv]
    apply Subtype.ext; apply Subtype.ext
    have h_spec := Classical.choose_spec (h.inverse u.1.2 u.2 hsub)
    let x' : F := ⟨⟨Classical.choose (h.inverse u.1.2 u.2 hsub) y, h_spec.2.1 (mem_ball_self hr)⟩,
      h_spec.2.2.2 y (mem_ball_self hr)⟩
    have heq : EqOn (g x') (Classical.choose (h.inverse u.1.2 u.2 hsub)) B :=
      h.unique isOpen_ball (convex_ball y r).isPreconnected (hg_diff x') h_spec.1 (mem_ball_self hr)
        (hg_maps x' (mem_ball_self hr)) (hg_y x')
        (fun z hz => by rw [hg_right x' z hz, h_spec.2.2.2 z hz]; rfl)
    exact (heq u.2).trans h_spec.2.2.1
  have hcont_inv : Continuous e_inv := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨w, hw⟩, x⟩
    have hopen : IsOpen ((univ : Set B) ×ˢ ({x} : Set F)) := isOpen_univ.prod (isOpen_discrete _)
    have hcat : ContinuousAt (fun p : B × F => g x p.1.1) (⟨w, hw⟩, x) :=
      ((hg_cont x).continuousAt (isOpen_ball.mem_nhds hw)).comp
        (continuous_subtype_val.comp continuous_fst).continuousAt
    have hev : (fun p : B × F => (e_inv p).1.1) =ᶠ[𝓝 (⟨w, hw⟩, x)] fun p : B × F => g x p.1.1 := by
      filter_upwards [hopen.mem_nhds ⟨mem_univ _, rfl⟩] with p hp
      have : p.2 = x := hp.2
      simp [e_inv, this]
    rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff, nhds_induced, Filter.tendsto_comap_iff]
    exact hcat.congr_of_eventuallyEq hev
  have hcont_to : Continuous e_to := by
    rw [continuous_iff_continuousAt]
    intro u
    have h_spec := Classical.choose_spec (h.inverse u.1.2 u.2 hsub)
    let x' : F := ⟨⟨Classical.choose (h.inverse u.1.2 u.2 hsub) y, h_spec.2.1 (mem_ball_self hr)⟩,
      h_spec.2.2.2 y (mem_ball_self hr)⟩
    have hgx' : g x' (f u.1) = u.1.1 := (hright u |> fun hh => congrArg (fun v : f ⁻¹' B => v.1.1) hh)
    have hf_cont : Continuous f :=
      (continuousOn_iff_continuous_domRestrict.mp h.diff.continuousOn)
    have han := (h.diff.analyticOnNhd isOpen_ball _ u.1.2).hasStrictDerivAt
    have hinv_loc := han.eventually_left_inverse (h.deriv_ne u.1.2)
    have hgx'_cont : ContinuousAt (g x') (π u.1.1) := (hg_cont x').continuousAt (isOpen_ball.mem_nhds u.2)
    have hpre : ∀ᶠ z in 𝓝 u.1.1, π z ∈ B ∧ g x' (π z) = z := by
      have hπc : ContinuousAt π u.1.1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds u.1.2)).continuousAt
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hinv_loc
      have h1 : ∀ᶠ z in 𝓝 u.1.1, π z ∈ B := hπc.preimage_mem_nhds (isOpen_ball.mem_nhds u.2)
      have h2 : ∀ᶠ z in 𝓝 u.1.1, dist (g x' (π z)) u.1.1 < δ := by
        have := (hgx'_cont.comp hπc).preimage_mem_nhds (t := ball u.1.1 δ) (by
          change ball u.1.1 δ ∈ 𝓝 (g x' (π u.1.1))
          rw [show π u.1.1 = f u.1 from rfl, hgx']
          exact ball_mem_nhds _ hδ)
        exact this
      have h3 : ∀ᶠ z in 𝓝 u.1.1, dist z u.1.1 < δ := ball_mem_nhds _ hδ
      filter_upwards [h1, h2, h3] with z hzB hz2 hz3
      refine ⟨hzB, ?_⟩
      have hl1 := hδ' hz2
      have hl2 := hδ' hz3
      change _ = g x' (π z) at hl1; change _ = z at hl2
      rw [hg_right x' (π z) hzB] at hl1
      exact hl1.symm.trans hl2
    have hev : ∀ᶠ v : f ⁻¹' B in 𝓝 u, e_to v = (⟨f v.1, v.2⟩, x') := by
      have htend : Tendsto (fun v : f ⁻¹' B => v.1.1) (𝓝 u) (𝓝 u.1.1) :=
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
      filter_upwards [htend.eventually hpre] with v ⟨hvB, hgv⟩
      have heq_v : e_inv (⟨f v.1, v.2⟩, x') = v := Subtype.ext (Subtype.ext hgv)
      rw [← heq_v, hleft]
      exact Prod.ext (Subtype.ext (by
        change π v.1.1 = π (g x' (π v.1.1))
        exact (hg_right x' _ v.2).symm)) rfl
    have hcat : ContinuousAt (fun v : f ⁻¹' B => ((⟨f v.1, v.2⟩ : B), x')) u := by
      have h1 : ContinuousAt (fun v : f ⁻¹' B => (⟨f v.1, v.2⟩ : B)) u := by
        rw [ContinuousAt, show 𝓝 (⟨f u.1, u.2⟩ : B) = Filter.comap Subtype.val (𝓝 (f u.1)) from
          nhds_induced _ _, Filter.tendsto_comap_iff]
        exact (hf_cont.comp continuous_subtype_val).continuousAt
      exact h1.prodMk continuousAt_const
    exact hcat.congr_of_eventuallyEq hev
  have hf_cont : Continuous f := continuousOn_iff_continuous_domRestrict.mp h.diff.continuousOn
  let heq_homeo : f ⁻¹' B ≃ₜ B × F := ⟨⟨e_to, e_inv, hright, hleft⟩, hcont_to, hcont_inv⟩
  exact ⟨hdisc, B, mem_ball_self hr, isOpen_ball, isOpen_ball.preimage hf_cont, heq_homeo,
    fun x => by rfl⟩

/-- Analytic continuation from the totally real slice `{(t_i) : (t_i).im = 0}`
on a polydisk in `Fin d → ℂ`. -/
theorem eq_zero_of_real_eq_zero : ∀ (d : ℕ) {f : (Fin d → ℂ) → ℂ} {c : Fin d → ℝ} {r : Fin d → ℝ},
    (∀ i, 0 < r i) →
    DifferentiableOn ℂ f (Set.univ.pi fun i => ball (c i : ℂ) (r i)) →
    (∀ t ∈ Set.univ.pi fun i => ball (c i : ℂ) (r i), (∀ i, (t i).im = 0) → f t = 0) →
    ∀ t ∈ Set.univ.pi fun i => ball (c i : ℂ) (r i), f t = 0
  | 0, f, c, r, _, _, hreal, t, ht => hreal t ht (fun i => Fin.elim0 i)
  | d + 1, f, c, r, hr, hf, hreal, t, ht => by
    let P_tail := Set.univ.pi fun i : Fin d => ball (c i.succ : ℂ) (r i.succ)
    have hcons : ∀ z ∈ ball (c 0 : ℂ) (r 0), ∀ t' ∈ P_tail,
        Fin.cons z t' ∈ Set.univ.pi fun i => ball (c i : ℂ) (r i) := by
      intro z hz t' ht' i _
      refine Fin.cases ?_ ?_ i
      · exact hz
      · intro j; exact ht' j (mem_univ j)
    have hkill_real : ∀ z ∈ ball (c 0 : ℂ) (r 0), z.im = 0 → ∀ t' ∈ P_tail, f (Fin.cons z t') = 0 := by
      intro z hz hzim
      apply eq_zero_of_real_eq_zero d (fun i => hr i.succ)
      · intro t' ht'
        have hlin : DifferentiableAt ℂ (fun w : Fin d → ℂ => (Fin.cons z w : Fin (d + 1) → ℂ)) t' := by
          rw [differentiableAt_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · exact differentiableAt_const z
          · intro j; exact differentiableAt_apply j t'
        have hopen : IsOpen (Set.univ.pi fun i => ball (c i : ℂ) (r i)) :=
          isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)
        exact ((hf.differentiableAt (hopen.mem_nhds (hcons z hz t' ht'))).comp t' hlin).differentiableWithinAt
      · intro t' ht' htim
        apply hreal (Fin.cons z t') (hcons z hz t' ht')
        intro i
        refine Fin.cases hzim (fun j => htim j) i
    let t' : Fin d → ℂ := Fin.tail t
    have ht' : t' ∈ P_tail := fun i _ => ht i.succ (mem_univ i.succ)
    have h1d : DifferentiableOn ℂ (fun z : ℂ => f (Fin.cons z t')) (ball (c 0 : ℂ) (r 0)) := by
      intro z hz
      have hlin : DifferentiableAt ℂ (fun w : ℂ => (Fin.cons w t' : Fin (d + 1) → ℂ)) z := by
        rw [differentiableAt_pi]
        intro i
        refine Fin.cases differentiableAt_id (fun j => differentiableAt_const (t' j)) i
      have hopen : IsOpen (Set.univ.pi fun i => ball (c i : ℂ) (r i)) :=
        isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)
      exact ((hf.differentiableAt (hopen.mem_nhds (hcons z hz t' ht'))).comp z hlin).differentiableWithinAt
    have han := h1d.analyticOnNhd isOpen_ball
    have hfreq : ∃ᶠ z in 𝓝[≠] (c 0 : ℂ), f (Fin.cons z t') = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.mp hV
      let η := min δ (r 0) / 2
      have hη : 0 < η := by have := hr 0; positivity
      refine ⟨(c 0 + η : ℝ), hδV ⟨?_, ?_⟩, hkill_real _ ?_ (by simp) t' ht'⟩
      · rw [mem_ball, dist_eq_norm, show ((c 0 + η : ℝ) : ℂ) - (c 0 : ℂ) = (η : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (lt_min hδ (hr 0))).trans_le (min_le_left _ _)
      · change ((c 0 + η : ℝ) : ℂ) ≠ (c 0 : ℂ)
        intro heq; linarith [Complex.ofReal_injective heq]
      · rw [mem_ball, dist_eq_norm, show ((c 0 + η : ℝ) : ℂ) - (c 0 : ℂ) = (η : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (lt_min hδ (hr 0))).trans_le (min_le_right _ _)
    have heq0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (c 0 : ℂ) (r 0)).isPreconnected (mem_ball_self (hr 0)) hfreq
    have h := heq0 (ht 0 (mem_univ 0))
    simpa [t', Fin.cons_self_tail] using h

/-- For a bounded motion `F` and `‖t‖ ≤ r/4`, `F t` gives a homeomorphism `U ≃ₜ F t '' U`. -/
def Bounded.fiberHomeomorph {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {t : X} (ht : ‖t‖ ≤ r / 4) : U ≃ₜ (F t '' U : Set ℂ) where
  toFun x := ⟨F t x.1, x.1, x.2, rfl⟩
  invFun w := ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
  left_inv x := Subtype.ext <| by
    have hsp := Classical.choose_spec (show F t x.1 ∈ F t '' U from ⟨x.1, x.2, rfl⟩)
    exact h.inj t (mem_ball_zero_iff.mpr (by linarith [h.pos]))
      (ball_subset_closedBall hsp.1) (ball_subset_closedBall x.2) hsp.2
  right_inv w := Subtype.ext (Classical.choose_spec w.2).2
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    exact h.continuousOn_joint.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun x => ⟨mem_closedBall_zero_iff.mpr ht, ball_subset_closedBall x.2⟩
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro w
    change ContinuousAt (fun v : (F t '' U : Set ℂ) => (⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩ : U)) w
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x₀ := Classical.choose w.2
    have hx₀ : x₀ ∈ U := (Classical.choose_spec w.2).1
    have hfx₀ : F t x₀ = w.1 := (Classical.choose_spec w.2).2
    have hK : 0 < K := by linarith [h.large]
    refine ⟨ε ^ ((5 : ℝ) / 3) / K, by positivity, fun v hv => ?_⟩
    rw [Subtype.dist_eq] at hv
    let y := Classical.choose v.2
    have hy : y ∈ U := (Classical.choose_spec v.2).1
    have hfy : F t y = v.1 := (Classical.choose_spec v.2).2
    have hlow := h.holder_lower ht (ball_subset_closedBall hy) (ball_subset_closedBall hx₀)
    rw [hfy, hfx₀] at hlow
    have hlt : ‖y - x₀‖ ^ ((5 : ℝ) / 3) < ε ^ ((5 : ℝ) / 3) :=
      (div_lt_div_iff_of_pos_right hK).mp (hlow.trans_lt (by simpa [dist_eq_norm] using hv))
    rw [Subtype.dist_eq, dist_eq_norm]
    by_contra! hge
    exact hlt.not_ge (Real.rpow_le_rpow hε.le hge (by norm_num))

/-- Transport `IsCoveringMapOn` along a fiber homeomorphism and a target homeomorphism. -/
theorem isCoveringMapOn_transport {S S' : Set ℂ} {π : ℂ → ℂ} {G : Set ℂ} {P : ℂ → ℂ}
    (hcov : Cover S π) (eF : U ≃ₜ G) (eH : ℂ ≃ₜ ℂ)
    (hS : eH.symm ⁻¹' Sᶜ = S'ᶜ)
    (hcomm : ∀ x : U, P (eF x).1 = eH (π x.1)) :
    IsCoveringMapOn (fun w : G => P w.1) S'ᶜ := by
  have h1 := hcov.isCoveringMapOn.homeomorph_comp eH
  rw [hS] at h1
  have h2 := h1.comp_homeomorph eF.symm
  convert h2 using 1
  ext w
  change P w.1 = eH (π (eF.symm w).1)
  have := hcomm (eF.symm w)
  rw [eF.apply_symm_apply] at this
  exact this

/-- A locally injective holomorphic function on an open set has nonzero derivative. -/
theorem deriv_ne_zero_of_injOn' {f : ℂ → ℂ} {W : Set ℂ} {w₀ : ℂ}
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
      have := hfac.self_of_nhds; simp at this; exact (hhnz this.symm).elim
    | 1 =>
      have hd : HasDerivAt (fun z => f z - f w₀) (h w₀) w₀ := by
        have h1 : HasDerivAt ((fun x => id x - w₀) • h) (h w₀) w₀ := by
          simpa using ((hasDerivAt_id w₀).sub_const w₀).smul hh_an.differentiableAt.hasDerivAt
        exact h1.congr_of_eventuallyEq (hfac.mono fun z hz => by simpa [smul_eq_mul] using hz)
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
  have hL_an : AnalyticAt ℂ L w₀ := (hL_diff.analyticOnNhd isOpen_ball) w₀ (mem_ball_self hρ)
  have hg_an : AnalyticAt ℂ g w₀ :=
    (analyticAt_id.sub analyticAt_const).mul ((hL_an.div_const (c := (n : ℂ))).cexp)
  have hg_strict : HasStrictDerivAt g (Complex.exp (L w₀ / (n : ℂ))) w₀ := by
    have h1 := ((hasDerivAt_id w₀).sub_const w₀).mul
      ((hL_an.differentiableAt.hasDerivAt.div_const (n : ℂ)).cexp)
    have hderiv : deriv g w₀ = Complex.exp (L w₀ / (n : ℂ)) :=
      (show HasDerivAt g (Complex.exp (L w₀ / (n : ℂ))) w₀ by
        simpa [g, Pi.mul_def] using h1).deriv
    exact hderiv ▸ hg_an.hasStrictDerivAt
  have hne_d : Complex.exp (L w₀ / (n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hmem_inv : ∀ᶠ y in 𝓝 (g w₀),
      g (hg_strict.localInverse g _ w₀ hne_d y) = y ∧
      hg_strict.localInverse g _ w₀ hne_d y ∈ ball w₀ ρ :=
    (hg_strict.eventually_right_inverse hne_d).and
      (((hg_strict.hasStrictFDerivAt_equiv hne_d).localInverse_tendsto).eventually (ball_mem_nhds w₀ hρ))
  rw [hgw₀] at hmem_inv
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hmem_inv
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    unfold ζ
    rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    unfold ζ at heq
    rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hkr : 2 * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp at this; linarith
    have hdiv : 1 / (n : ℝ) = (k : ℝ) :=
      mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by rw [← hkr]; ring)
    have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk0 : (0 : ℝ) < k := by rw [← hdiv]; exact div_pos one_pos hnp
    have hk1 : (k : ℝ) < 1 := by
      rw [← hdiv]; exact (div_lt_one hnp).mpr (by exact_mod_cast (by omega : 1 < n))
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < 1 := by exact_mod_cast hk1
    omega
  let y₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  let y₂ : ℂ := y₁ * ζ
  have hy₁_mem : dist y₁ 0 < δ := by
    rw [dist_zero_right]; unfold y₁
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact half_lt_self hδ
  have hy₂_mem : dist y₂ 0 < δ := by
    rw [dist_zero_right]; unfold y₂; rw [norm_mul, hζ_norm, mul_one]
    exact by simpa [dist_zero_right] using hy₁_mem
  obtain ⟨hgy₁, hz₁⟩ := hδ' hy₁_mem
  obtain ⟨hgy₂, hz₂⟩ := hδ' hy₂_mem
  have hz_ne : hg_strict.localInverse g _ w₀ hne_d y₁ ≠ hg_strict.localInverse g _ w₀ hne_d y₂ := by
    intro heq
    have hy_eq : y₁ = y₂ := by rw [← hgy₁, ← hgy₂, heq]
    have hy₁_ne : y₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hζ_ne (mul_left_cancel₀ hy₁_ne (by rw [mul_one]; exact hy_eq.symm))
  have hζ_pow : ζ ^ n = 1 := by
    unfold ζ; rw [← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
    exact Complex.exp_two_pi_mul_I
  have hfeq : f (hg_strict.localInverse g _ w₀ hne_d y₁) =
      f (hg_strict.localInverse g _ w₀ hne_d y₂) := by
    have h1 := hgn_pow _ hz₁; have h2 := hgn_pow _ hz₂
    rw [hgy₁] at h1
    rw [hgy₂, show y₂ ^ n = y₁ ^ n by unfold y₂; rw [mul_pow, hζ_pow, mul_one]] at h2
    exact sub_left_inj.mp (h1.symm.trans h2)
  exact hz_ne (hinj (hball_W hz₁) (hball_W hz₂) hfeq)

/-- On a simply connected open set `G`, a holomorphic covering map `P : U → S'ᶜ`
with `P 0 = 0` and `P' 0 > 0` equals `Centered`. -/
theorem centered_of_isCoveringMapOn {S' : Set ℂ} {P : ℂ → ℂ}
    (hfin : S'.Finite) (hdiff : DifferentiableOn ℂ P U)
    (havoids : ∀ w ∈ U, P w ∉ S')
    (hcov : IsCoveringMapOn (fun w : U => P w.1) S'ᶜ)
    (hzero : P 0 = 0) (hpos : deriv P 0 = (‖deriv P 0‖ : ℂ)) :
    Centered S' P := by
  have hP_ne_all : ∀ w ∈ U, deriv P w ≠ 0 := by
    intro w hw
    obtain ⟨e, he_src, he_eq⟩ := hcov.isLocalHomeomorphOn ⟨w, hw⟩ (havoids w hw)
    have hopen : IsOpen (Subtype.val '' e.source) :=
      isOpen_ball.isOpenMap_subtype_val e.source e.open_source
    have hmem : w ∈ Subtype.val '' e.source := ⟨⟨w, hw⟩, he_src, rfl⟩
    have hsub : Subtype.val '' e.source ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hinj : InjOn P (Subtype.val '' e.source) := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
      have h1 : e u₁ = e u₂ := by
        have e1 : e u₁ = P u₁.1 := (congrFun he_eq u₁).symm
        have e2 : e u₂ = P u₂.1 := (congrFun he_eq u₂).symm
        rw [e1, e2, heq]
      exact congrArg Subtype.val (e.injOn hu₁ hu₂ h1)
    exact deriv_ne_zero_of_injOn' hopen hmem (hdiff.mono hsub) hinj
  refine ⟨⟨hfin, hdiff, havoids, ?_⟩, hzero, hpos⟩
  intro c r f z x hf hm hz hx he
  have : SimplyConnectedSpace (ball c r) := by
    let := (convex_ball c r).contractibleSpace ⟨z, hz⟩
    infer_instance
  have : LocallyPathConnectedSpace (ball c r) := (convex_ball c r).locallyPathConnectedSpace
  let fC : C(ball c r, ℂ) := ⟨fun w => f w.1, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  have hf_maps : ∀ w : ball c r, fC w ∈ S'ᶜ := fun w => hm w.1 w.2
  obtain ⟨g, ⟨hg0, hgl⟩, _⟩ := hcov.existsUnique_continuousMap_lifts fC (a₀ := ⟨z, hz⟩)
    (e₀ := ⟨x, hx⟩) he hf_maps
  classical
  let G : ℂ → ℂ := fun w => if hw : w ∈ ball c r then (g ⟨w, hw⟩).1 else 0
  have hG_eq : ∀ {w} (hw : w ∈ ball c r), G w = (g ⟨w, hw⟩).1 := fun hw => dite_eq_left hw
  refine ⟨G, ?_, fun w hw => by rw [hG_eq hw]; exact (g ⟨w, hw⟩).2,
    by rw [hG_eq hz, hg0],
    fun w hw => by rw [hG_eq hw]; exact congrFun hgl ⟨w, hw⟩⟩
  intro w hw
  have hgx : (g ⟨w, hw⟩).1 ∈ U := (g ⟨w, hw⟩).2
  have hP_ne : deriv P (g ⟨w, hw⟩).1 ≠ 0 := hP_ne_all _ hgx
  have han := (hdiff.analyticOnNhd isOpen_ball _ hgx).hasStrictDerivAt
  have hlinv := han.eventually_left_inverse hP_ne
  have hg_cont : ContinuousAt G w := by
    have : ContinuousOn G (ball c r) := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp g.continuous).congr fun u => (hG_eq u.2).symm)
    exact this.continuousAt (isOpen_ball.mem_nhds hw)
  have hev : G =ᶠ[𝓝 w] fun u => han.localInverse P _ _ hP_ne (f u) := by
    have htend : Tendsto G (𝓝 w) (𝓝 (g ⟨w, hw⟩).1) := by
      have := hg_cont.tendsto; rwa [hG_eq hw] at this
    filter_upwards [htend.eventually hlinv, isOpen_ball.mem_nhds hw] with u hu huB
    have heq : P (G u) = f u := by rw [hG_eq huB]; exact congrFun hgl ⟨u, huB⟩
    rw [← heq]; exact hu.symm
  have hd_inv : DifferentiableAt ℂ (han.localInverse P _ _ hP_ne) (f w) := by
    have hfw : P (g ⟨w, hw⟩).1 = f w := congrFun hgl ⟨w, hw⟩
    rw [← hfw]
    exact (HasStrictFDerivAt.differentiableAt (han.to_localInverse hP_ne))
  have hd := hd_inv.comp w (hf.differentiableAt (isOpen_ball.mem_nhds hw))
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Cauchy bound on parameter derivative `‖fderiv ℂ (fun t => F t x) t‖ ≤ C`
for any bounded holomorphic motion `F` on `ball 0 s`. -/
theorem Bounded.norm_fderiv_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [StarAddMonoid X] {r K : ℝ} {F : X → ℂ → ℂ} (h : Bounded r K F)
    {t : X} (ht : t ∈ ball (0:X) (r / 2)) {x : ℂ} (hx : x ∈ E) :
    ‖fderiv ℂ (fun t' => F t' x) t‖ ≤ 2 * K / r := by
  have hsub : ball t (r / 2) ⊆ ball (0:X) r :=
    ball_subset_ball' (by linarith [mem_ball.mp ht])
  have ht_r := hsub (mem_ball_self (half_pos h.pos))
  have hm : MapsTo (fun t' => F t' x) (ball t (r / 2)) (closedBall (F t x) K) := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h.bound v (hsub hv) x hx, h.bound t ht_r x hx])
  have := Complex.norm_fderiv_le_div_of_mapsTo_ball ((h.diff x hx).mono hsub) hm (half_pos h.pos)
  convert this using 1; ring

end Fiber
