module

public import Boundary12.FiberCover
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Global family of universal covers `(G_λ, π_λ)` near `T × {0}`, uniform local
charts at every `ζ ∈ T`, conjugation symmetry, local holomorphic inverse
branches `W(z, y)`, and the single-valued real holomorphic lift `w` of Lemma 4.1. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup
open scoped ComplexConjugate Topology

namespace FiberSetup

variable {p : ℕ}

/-! ### 1. Upper-triangular `ContinuousLinearEquiv` and 2D holomorphic inverse -/

/-- Upper-triangular invertible `ℂ`-linear map `(v₁, v₂) ↦ (v₁, a v₁ + b v₂)`. -/
def upperTriangularCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.1, a * v.1 + b * v.2)
      invFun := fun v => (v.1, (v.2 - a * v.1) / b)
      map_add' := fun u v => Prod.ext rfl (by simp; ring)
      map_smul' := fun c v => Prod.ext rfl (by simp; ring)
      left_inv := fun v => Prod.ext rfl (by change (a * v.1 + b * v.2 - a * v.1) / b = v.2; field_simp [hb]; ring)
      right_inv := fun v => Prod.ext rfl (by change a * v.1 + b * ((v.2 - a * v.1) / b) = v.2; field_simp [hb]; ring) }

/-- Continuity of the partial derivative `∂_z f(z, w)` (and similarly `∂_w f`) on a polydisk
for a jointly holomorphic function `f : ℂ × ℂ → ℂ`, via Cauchy's integral formula. -/
private theorem partial_fst_continuousOn_and_eq {f : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {z₀ w₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (hsub : closedBall z₀ (2 * r) ×ˢ closedBall w₀ (2 * r) ⊆ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hΩ : IsOpen Ω) :
    ∃ g : ℂ × ℂ → ℂ,
      ContinuousOn g (ball z₀ r ×ˢ ball w₀ r) ∧
      ∀ q ∈ ball z₀ r ×ˢ ball w₀ r, HasDerivAt (fun z => f (z, q.2)) (g q) q.1 := by
  let g : ℂ × ℂ → ℂ := fun q =>
    (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(z₀, 2 * r), (ζ - q.1) ^ (-2 : ℤ) • f (ζ, q.2)
  have hcomp : IsCompact (closedBall z₀ (2 * r) ×ˢ closedBall w₀ (2 * r)) :=
    (isCompact_closedBall z₀ (2 * r)).prod (isCompact_closedBall w₀ (2 * r))
  have hf_cont : ContinuousOn f (closedBall z₀ (2 * r) ×ˢ closedBall w₀ (2 * r)) :=
    hf.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (z₀, w₀) ⟨mem_closedBall_self (by linarith),
    mem_closedBall_self (by linarith)⟩)
  have hdist_ge : ∀ z ∈ ball z₀ r, ∀ θ : ℝ, r ≤ ‖circleMap z₀ (2 * r) θ - z‖ := fun z hz θ => by
    have h1 : ‖circleMap z₀ (2 * r) θ - z₀‖ = 2 * r := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
    have h2 : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := norm_sub_le (circleMap z₀ (2 * r) θ - z) (z₀ - z)
    rw [show (circleMap z₀ (2 * r) θ - z) - (z₀ - z) = circleMap z₀ (2 * r) θ - z₀ by ring] at htri
    rw [norm_sub_rev z₀ z] at htri
    linarith
  have hcont_g : ContinuousOn g (ball z₀ r ×ˢ ball w₀ r) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hc_int : ContinuousAt (fun q : ℂ × ℂ =>
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap z₀ (2 * r)) θ • ((circleMap z₀ (2 * r) θ - q.1) ^ (-2 : ℤ) • f (circleMap z₀ (2 * r) θ, q.2)))
        (z, w) := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => (2 * r) * (r ^ (-2 : ℤ) * M)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz, hw⟩] with q hq
        refine Continuous.aestronglyMeasurable ?_
        simp only [smul_eq_mul]
        have hsm : Continuous (fun θ => deriv (circleMap z₀ (2 * r)) θ) := by
          simp_rw [deriv_circleMap]; fun_prop
        refine (hsm.mul ?_)
        refine Continuous.mul ?_ ?_
        · exact (continuous_circleMap z₀ (2 * r) |>.sub continuous_const).zpow₀ _
            fun θ => Or.inl (norm_pos_iff.mp (hr.trans_le (hdist_ge q.1 hq.1 θ)))
        · exact hf_cont.comp_continuous ((continuous_circleMap z₀ (2 * r)).prodMk continuous_const)
            fun θ => ⟨sphere_subset_closedBall (by
              rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]),
              ball_subset_closedBall (ball_subset_ball (by linarith) hq.2)⟩
      · filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz, hw⟩] with q hq
        filter_upwards with θ _
        rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos (by linarith), norm_smul, norm_zpow]
        have hlb := hdist_ge q.1 hq.1 θ
        have hzp : ‖circleMap z₀ (2 * r) θ - q.1‖ ^ (-2 : ℤ) ≤ r ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos hr 2) (zpow_le_zpow_left₀ (by norm_num) hr.le hlb)
        have hfb : ‖f (circleMap z₀ (2 * r) θ, q.2)‖ ≤ M := hM _
          ⟨sphere_subset_closedBall (by
              rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]),
            ball_subset_closedBall (ball_subset_ball (by linarith) hq.2)⟩
        exact mul_le_mul_of_nonneg_left (mul_le_mul hzp hfb (norm_nonneg _) (zpow_nonneg hr.le _)) (by linarith)
      · filter_upwards with θ _
        have hmem_c : (circleMap z₀ (2 * r) θ, w) ∈ Ω := hsub
          ⟨sphere_subset_closedBall (by
              rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]),
            ball_subset_closedBall (ball_subset_ball (by linarith) hw)⟩
        have hne : circleMap z₀ (2 * r) θ - z ≠ 0 :=
          norm_pos_iff.mp (hr.trans_le (hdist_ge z hz θ))
        have h1 : ContinuousAt (fun q : ℂ × ℂ => (circleMap z₀ (2 * r) θ - q.1) ^ (-2 : ℤ)) (z, w) :=
          (continuousAt_const.sub continuousAt_fst).zpow₀ (-2) (Or.inl hne)
        have hpair : ContinuousAt (fun q : ℂ × ℂ => (circleMap z₀ (2 * r) θ, q.2)) (z, w) :=
          (continuousAt_const (x := (z, w)) (y := circleMap z₀ (2 * r) θ)).prodMk
            (continuousAt_snd (p := (z, w)))
        have h2 : ContinuousAt (fun q : ℂ × ℂ => f (circleMap z₀ (2 * r) θ, q.2)) (z, w) :=
          ContinuousAt.comp (g := f) (hf.continuousOn.continuousAt (hΩ.mem_nhds hmem_c)) hpair
        exact (continuousAt_const (y := deriv (circleMap z₀ (2 * r)) θ)).smul (h1.smul h2)
    exact continuousAt_const.mul hc_int
  refine ⟨g, hcont_g, ?_⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hcircle_int : CircleIntegrable (fun ζ => f (ζ, w)) z₀ (2 * r) :=
    (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun ζ hζ => ⟨sphere_subset_closedBall (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hζ),
        ball_subset_closedBall (ball_subset_ball (by linarith) hw)⟩)).circleIntegrable (by linarith)
  have hnot_s : z ∉ sphere z₀ |2 * r| := by
    rw [abs_of_pos (by linarith), mem_sphere, dist_eq_norm]
    have : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    linarith
  have hd_cauchy := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hcircle_int hnot_s).const_mul
    ((2 * Real.pi * Complex.I)⁻¹)
  have hev : (fun x => f (x, w)) =ᶠ[𝓝 z]
      fun x => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(z₀, 2 * r), (ζ - x)⁻¹ • f (ζ, w) := by
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : r ≤ 2 * r) hz)] with x hx
    have hw2 : w ∈ closedBall w₀ (2 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 2 * r) hw)
    have hfc : ContinuousOn (fun ζ => f (ζ, w)) (closedBall z₀ (2 * r)) :=
      hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ζ hζ => ⟨hζ, hw2⟩
    have hfd : ∀ ζ ∈ ball z₀ (2 * r), DifferentiableAt ℂ (fun ζ' => f (ζ', w)) ζ := fun ζ hζ => by
      have h1 : DifferentiableAt ℂ f (ζ, w) :=
        hf.differentiableAt (hΩ.mem_nhds (hsub ⟨ball_subset_closedBall hζ, hw2⟩))
      exact h1.comp ζ (differentiableAt_id.prodMk (differentiableAt_const w))
    have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty hx hfc (fun ζ hζ => hfd ζ hζ.1)
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
  exact hd_cauchy.congr_of_eventuallyEq hev

/-- Joint holomorphy on an open subset of `ℂ × ℂ` implies `HasStrictFDerivAt`
at every point, with continuously varying `fderiv`. -/
private theorem hasStrictFDerivAt_of_diffOn_prod {f : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {z₀ w₀ : ℂ}
    (hΩ : IsOpen Ω) (hmem : (z₀, w₀) ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    HasStrictFDerivAt f (fderiv ℂ f (z₀, w₀)) (z₀, w₀) ∧
    ContinuousAt (fun q => deriv (fun w => f (q.1, w)) q.2) (z₀, w₀) ∧
    ∀ᶠ q in 𝓝 (z₀, w₀), HasStrictFDerivAt f (fderiv ℂ f q) q := by
  obtain ⟨R, hR, hR'⟩ := Metric.isOpen_iff.mp hΩ (z₀, w₀) hmem
  let r := R / 4
  have hr_eq : r = R / 4 := rfl
  have hr : 0 < r := by linarith
  have hsub : closedBall z₀ (2 * r) ×ˢ closedBall w₀ (2 * r) ⊆ Ω := fun q hq => hR' (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_closedBall.mp hq.1).trans_lt (by linarith [hr_eq]),
           (mem_closedBall.mp hq.2).trans_lt (by linarith [hr_eq])⟩)
  have hsub_swap : closedBall w₀ (2 * r) ×ˢ closedBall z₀ (2 * r) ⊆ Prod.swap ⁻¹' Ω :=
    fun q hq => hsub ⟨hq.2, hq.1⟩
  have hf_swap : DifferentiableOn ℂ (f ∘ Prod.swap) (Prod.swap ⁻¹' Ω) :=
    hf.comp (differentiableOn_snd.prodMk differentiableOn_fst) (fun _ h => h)
  obtain ⟨g₁, hg1_cont, hg1_eq⟩ := partial_fst_continuousOn_and_eq hr hsub hf hΩ
  obtain ⟨g₂', hg2_cont', hg2_eq'⟩ := partial_fst_continuousOn_and_eq hr hsub_swap hf_swap
    (hΩ.preimage continuous_swap)
  let g₂ : ℂ × ℂ → ℂ := fun q => g₂' q.swap
  have hg2_cont : ContinuousOn g₂ (ball z₀ r ×ˢ ball w₀ r) :=
    hg2_cont'.comp continuous_swap.continuousOn (fun q hq => ⟨hq.2, hq.1⟩)
  have hg2_eq : ∀ q ∈ ball z₀ r ×ˢ ball w₀ r, HasDerivAt (fun w => f (q.1, w)) (g₂ q) q.2 :=
    fun q hq => hg2_eq' q.swap ⟨hq.2, hq.1⟩
  let Lmap : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun q =>
    g₁ q • ContinuousLinearMap.fst ℂ ℂ ℂ + g₂ q • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hfd_eq : ∀ q ∈ ball z₀ r ×ˢ ball w₀ r, fderiv ℂ f q = Lmap q := fun q hq => by
    have hqΩ : q ∈ Ω := hsub ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hq.1),
      ball_subset_closedBall (ball_subset_ball (by linarith) hq.2)⟩
    have hfat := hf.differentiableAt (hΩ.mem_nhds hqΩ)
    have h1 : fderiv ℂ f q (1, 0) = g₁ q := by
      have hc := (hfat.hasFDerivAt.comp q.1 (hasFDerivAt_id q.1 |>.prodMk (hasFDerivAt_const q.2 q.1))).hasDerivAt
      exact (hc.unique (hg1_eq q hq)) |> fun h => by
        change (fderiv ℂ f q) (1, 0) = g₁ q at *; exact h
    have h2 : fderiv ℂ f q (0, 1) = g₂ q := by
      have hc := (hfat.hasFDerivAt.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).hasDerivAt
      exact (hc.unique (hg2_eq q hq)) |> fun h => by
        change (fderiv ℂ f q) (0, 1) = g₂ q at *; exact h
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext1 <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]
    change v.1 * g₁ q + v.2 * g₂ q = g₁ q * v.1 + g₂ q * v.2; ring
  have hL_cont : ContinuousOn Lmap (ball z₀ r ×ˢ ball w₀ r) :=
    (hg1_cont.smul continuousOn_const).add (hg2_cont.smul continuousOn_const)
  have hstrict_all : ∀ q ∈ ball z₀ r ×ˢ ball w₀ r, HasStrictFDerivAt f (fderiv ℂ f q) q := fun q hq => by
    have hder : ∀ᶠ y in 𝓝 q, HasFDerivAt f (Lmap y) y := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hq] with y hy
      have hyΩ : y ∈ Ω := hsub ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hy.1),
        ball_subset_closedBall (ball_subset_ball (by linarith) hy.2)⟩
      rw [← hfd_eq y hy]; exact (hf.differentiableAt (hΩ.mem_nhds hyΩ)).hasFDerivAt
    have hst := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder
      (hL_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq))
    rwa [← hfd_eq q hq] at hst
  have hmem0 : (z₀, w₀) ∈ ball z₀ r ×ˢ ball w₀ r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hder_w_cont : ContinuousAt (fun q => deriv (fun w => f (q.1, w)) q.2) (z₀, w₀) := by
    have hev : (fun q => deriv (fun w => f (q.1, w)) q.2) =ᶠ[𝓝 (z₀, w₀)] g₂ := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hmem0] with q hq
      exact (hg2_eq q hq).deriv
    exact (hg2_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem0)).congr hev.symm
  exact ⟨hstrict_all (z₀, w₀) hmem0, hder_w_cont,
    Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hmem0) hstrict_all⟩

/-- 2D holomorphic inverse branch: if `π(z, w)` is jointly holomorphic on an open
neighborhood `Ω ⊆ ℂ × ℂ` of `(z₀, w₀)` with `∂_w π(z₀, w₀) ≠ 0`, then there is a
holomorphic inverse branch `W(z, y)` near `(z₀, π(z₀, w₀))` with `W(z₀, π(z₀, w₀)) = w₀`
and `π(z, W(z, y)) = y`. -/
theorem exists_holo_inverse_branch {π : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {z₀ w₀ : ℂ}
    (hΩ : IsOpen Ω) (hmem : (z₀, w₀) ∈ Ω)
    (hπ : DifferentiableOn ℂ π Ω)
    (hderiv : deriv (fun w => π (z₀, w)) w₀ ≠ 0) :
    ∃ W : ℂ × ℂ → ℂ, ∃ δ > 0,
      DifferentiableOn ℂ W (ball (z₀, π (z₀, w₀)) δ) ∧
      W (z₀, π (z₀, w₀)) = w₀ ∧
      (∀ q ∈ ball (z₀, π (z₀, w₀)) δ, (q.1, W q) ∈ Ω ∧ π (q.1, W q) = q.2) ∧
      ∀ᶠ u : ℂ × ℂ in 𝓝 (z₀, w₀), W (u.1, π u) = u.2 := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun u => (u.1, π u)
  obtain ⟨hπ_strict, hder_w_cont, hπ_strict_ev⟩ := hasStrictFDerivAt_of_diffOn_prod hΩ hmem hπ
  have hmk_cle : ∀ u : ℂ × ℂ, deriv (fun w => π (u.1, w)) u.2 ≠ 0 →
      u ∈ Ω → ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), fderiv ℂ Φ u = (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
    intro u hne huΩ
    let L := fderiv ℂ π u
    have hb_eq : L (0, 1) = deriv (fun w => π (u.1, w)) u.2 := by
      have hcomp := ((hπ.differentiableAt (hΩ.mem_nhds huΩ)).hasFDerivAt.comp u.2
        ((hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2))).hasDerivAt
      exact hcomp.deriv.symm
    refine ⟨upperTriangularCLE (L (1, 0)) (L (0, 1)) (hb_eq.symm ▸ hne), ?_⟩
    have hprod := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := u)).prodMk
      (hπ.differentiableAt (hΩ.mem_nhds huΩ)).hasFDerivAt
    rw [hprod.fderiv]
    apply ContinuousLinearMap.ext; intro v; apply Prod.ext
    · simp [upperTriangularCLE]
    · have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext1 <;> simp
      change L v = L (1, 0) * v.1 + L (0, 1) * v.2
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨e₀, he₀⟩ := hmk_cle (z₀, w₀) hderiv hmem
  have hstrict : HasStrictFDerivAt Φ (e₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z₀, w₀) := by
    have h0 : HasStrictFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ π (z₀, w₀))) (z₀, w₀) :=
      (hasStrictFDerivAt_fst (𝕜 := ℂ)).prodMk hπ_strict
    have hfeq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ π (z₀, w₀)) =
        (e₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
      rw [← he₀]
      exact ((hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (z₀, w₀))).prodMk
        (hπ.differentiableAt (hΩ.mem_nhds hmem)).hasFDerivAt).fderiv.symm
    exact hfeq ▸ h0
  let Ψ := hstrict.localInverse Φ e₀ (z₀, w₀)
  let W : ℂ × ℂ → ℂ := fun q => (Ψ q).2
  have hright := hstrict.eventually_right_inverse
  have hleft := hstrict.eventually_left_inverse
  have htend := hstrict.localInverse_tendsto
  have hgood_u : ∀ᶠ u in 𝓝 (z₀, w₀),
      u ∈ Ω ∧ deriv (fun w => π (u.1, w)) u.2 ≠ 0 ∧ HasStrictFDerivAt π (fderiv ℂ π u) u := by
    filter_upwards [hΩ.mem_nhds hmem, hder_w_cont.eventually_ne hderiv, hπ_strict_ev] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε_u, hε_u, hε_u'⟩ := Metric.eventually_nhds_iff.mp hgood_u
  obtain ⟨ε_r, hε_r, hε_r'⟩ := Metric.eventually_nhds_iff.mp hright
  let fph := hstrict.toOpenPartialHomeomorph Φ
  have hmem_src : (z₀, w₀) ∈ fph.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hmem_tgt : Φ (z₀, w₀) ∈ fph.target := hstrict.image_mem_toOpenPartialHomeomorph_target
  have hall : ∀ᶠ q in 𝓝 (Φ (z₀, w₀)),
      Ψ q ∈ ball (z₀, w₀) ε_u ∧ q ∈ ball (Φ (z₀, w₀)) ε_r ∧ q ∈ fph.target ∧ Ψ q ∈ fph.source := by
    filter_upwards [htend.eventually (Metric.ball_mem_nhds _ hε_u),
      Metric.ball_mem_nhds _ hε_r, fph.open_target.mem_nhds hmem_tgt,
      htend.eventually (fph.open_source.mem_nhds hmem_src)] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨W, δ, hδ, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hΨu, hqr, hqtgt, hΨsrc⟩ := hδ' (mem_ball.mp hq)
    obtain ⟨hΨΩ, hΨne, hΨst⟩ := hε_u' (mem_ball.mp hΨu)
    obtain ⟨e_q, he_q⟩ := hmk_cle (Ψ q) hΨne hΨΩ
    have hΦ_st : HasStrictFDerivAt Φ (e_q : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (Ψ q) := by
      have h0 : HasStrictFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ π (Ψ q))) (Ψ q) :=
        (hasStrictFDerivAt_fst (𝕜 := ℂ)).prodMk hΨst
      have hfeq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ π (Ψ q)) =
          (e_q : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
        rw [← he_q]
        exact ((hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := Ψ q)).prodMk
          (hπ.differentiableAt (hΩ.mem_nhds hΨΩ)).hasFDerivAt).fderiv.symm
      exact hfeq ▸ h0
    have hΦΨ : Φ (Ψ q) = q := hε_r' (mem_ball.mp hqr)
    have hdiff_q : DifferentiableAt ℂ Ψ q := by
      let hΨ_q := hΦ_st.localInverse Φ e_q (Ψ q)
      have hev_left : ∀ᶠ x in 𝓝 (Ψ q), Ψ (Φ x) = x := by
        filter_upwards [fph.open_source.mem_nhds hΨsrc] with x hx
        exact fph.left_inv hx
      have hev_eq : Ψ =ᶠ[𝓝 q] hΨ_q := by
        have hu := hΦ_st.localInverse_unique hev_left
        rwa [hΦΨ] at hu
      have hd : DifferentiableAt ℂ hΨ_q q := by
        rw [← hΦΨ]; exact hΦ_st.to_localInverse.differentiableAt
      exact hd.congr_of_eventuallyEq hev_eq
    exact (differentiableAt_snd.comp q hdiff_q).differentiableWithinAt
  · exact congrArg Prod.snd hstrict.localInverse_apply_image
  · intro q hq
    obtain ⟨hΨu, hqr, _, _⟩ := hδ' (mem_ball.mp hq)
    obtain ⟨hΨΩ, _, _⟩ := hε_u' (mem_ball.mp hΨu)
    have hqΦ' : ((Ψ q).1, π (Ψ q)) = q := hε_r' (mem_ball.mp hqr)
    have hfst : (Ψ q).1 = q.1 := (Prod.mk.injEq _ _ _ _).mp hqΦ' |>.1
    have hsnd : π (Ψ q) = q.2 := (Prod.mk.injEq _ _ _ _).mp hqΦ' |>.2
    exact ⟨by rw [← hfst]; exact hΨΩ, by dsimp only [W]; rw [← hfst]; exact hsnd⟩
  · filter_upwards [hleft] with u hu
    exact congrArg Prod.snd hu

/-! ### 2. Global family of covers and lift (Lemma 4.1) -/

/-- Output of Lemma 4.1: global family `(G, π)` on `N = {|log ‖z‖| < s₀, ‖E‖ < s₀}`,
uniform local bounded holomorphic motions `F ζ` at every `ζ ∈ T`, conjugation
symmetry, and the single-valued real holomorphic lift `w` on `r₀ < ‖z‖ < 1`. -/
structure CoverFamily (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p) (u : Row) where
  ψ : RealLaurent
  r₀ : ℝ
  hr₀ : 0 < r₀
  hr₀_lt : r₀ < 1
  s₀ : ℝ
  hs₀ : 0 < s₀
  hs₀_quarter : s₀ ≤ 1 / 4
  K₀ : ℝ
  hK₀ : 2 < K₀
  G : ℂ → (Fin p → ℂ × ℂ) → Set ℂ
  π : ℂ → (Fin p → ℂ × ℂ) → ℂ → ℂ
  F : ℂ → Param p → ℂ → ℂ
  hF : ∀ ζ ∈ T, Bounded (4 * s₀) K₀ (F ζ)
  hG_eq : ∀ ζ ∈ T, ∀ t ∈ ball (0 : Param p) (4 * s₀),
    G (paramZ ζ t) (paramE t) = F ζ t '' U
  hG_open : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) → IsOpen (G z E)
  hG_zero : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) → (0 : ℂ) ∈ G z E
  hG_unit : ∀ z E, ‖z‖ = 1 → (∀ i, ‖E i‖ < s₀) →
    (∀ i, conj (E i).1 = (E i).1 ∧ conj (E i).2 = (E i).2) → G z E = U
  hG_conj : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    G (conj z) (fun i => (conj (E i).1, conj (E i).2)) = conj '' G z E
  hπ_diff : ∀ ζ ∈ T, DifferentiableOn ℂ (fun q : Param p × ℂ => π (paramZ ζ q.1) (paramE q.1) q.2)
    (motionDomain s₀ (F ζ))
  hπ_deriv : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    ∀ w ∈ G z E, deriv (π z E) w ≠ 0
  hπ_avoids : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    ∀ w ∈ G z E, π z E w ∉ punctureSet V c₀ i₀ z E
  hπ_cov : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    IsCoveringMapOn (fun w : G z E => π z E w.1) (punctureSet V c₀ i₀ z E)ᶜ
  hπ_conj : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    ∀ w ∈ G z E, π (conj z) (fun i => (conj (E i).1, conj (E i).2)) (conj w) = conj (π z E w)
  hπ_zero : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
    π z E 0 = ψ.eval z
  hπ_pos : ∀ z E, ‖z‖ = 1 → (∀ i, ‖E i‖ < s₀) →
    (∀ i, conj (E i).1 = (E i).1 ∧ conj (E i).2 = (E i).2) →
    deriv (π z E) 0 = (‖deriv (π z E) 0‖ : ℂ)
  hπ_diff_z : DifferentiableOn ℂ (fun q : ℂ × ℂ => π q.1 0 q.2)
    {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < s₀ ∧ q.2 ∈ G q.1 0}
  hdom_z_open : IsOpen {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < s₀ ∧ q.2 ∈ G q.1 0}
  w : ℂ → ℂ
  hw_diff : DifferentiableOn ℂ w {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}
  hw_mem : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → w z ∈ G z 0
  hw_sym : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → w (conj z) = conj (w z)
  hw_proj : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → π z 0 (w z) = det (values c₀ z) (u z)
  hr₀_log : ∀ (z : ℂ), r₀ < ‖z‖ → ‖z‖ < 1 → z ≠ 0 ∧ |Real.log ‖z‖| < s₀

/-- Short-arc openness helper: for `ζ ∈ T` and `0 < α`,
`{z ∈ T | ∃ θ : ℝ, |θ| < α ∧ ζ * exp (I * θ) = z}` is open in the subtype `T`. -/
theorem isOpen_shortArc {ζ : ℂ} (_hζ : ζ ∈ T) {α : ℝ} (_hα : 0 < α) :
    IsOpen {z : T | ∃ θ : ℝ, |θ| < α ∧ ζ * Complex.exp (Complex.I * θ) = z.1} := by
  rw [Metric.isOpen_iff]
  rintro ⟨z₀, hz₀⟩ ⟨θ₀, hθ₀, hz₀_eq⟩
  have hz₀_n : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_n]; exact one_ne_zero)
  have harg_cont : ContinuousAt Complex.arg (1 : ℂ) :=
    Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])
  have hε : 0 < α - |θ₀| := sub_pos.mpr hθ₀
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp harg_cont (α - |θ₀|) hε
  refine ⟨δ, hδ, fun ⟨z, hz⟩ hdist => ?_⟩
  have hd : ‖z - z₀‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hdist
  have hdw : dist (z / z₀) 1 < δ := by
    rw [dist_eq_norm, show z / z₀ - 1 = (z - z₀) / z₀ by field_simp, norm_div, hz₀_n, div_one]
    exact hd
  have harg_lt : |Complex.arg (z / z₀)| < α - |θ₀| := by
    have := hδ' hdw
    simpa [Complex.arg_one, Real.dist_eq] using this
  let θ := θ₀ + Complex.arg (z / z₀)
  refine ⟨θ, ?_, ?_⟩
  · calc |θ| = |θ₀ + Complex.arg (z / z₀)| := rfl
      _ ≤ |θ₀| + |Complex.arg (z / z₀)| := abs_add_le _ _
      _ < α := by linarith
  · have hwn : ‖z / z₀‖ = 1 := by
      rw [norm_div, mem_sphere_zero_iff_norm.mp hz, hz₀_n, div_one]
    have hexp : Complex.exp (Complex.I * (Complex.arg (z / z₀) : ℂ)) = z / z₀ := by
      have := Complex.norm_mul_exp_arg_mul_I (z / z₀)
      rw [hwn, Complex.ofReal_one, one_mul] at this
      rwa [mul_comm]
    dsimp only [θ]
    push_cast
    rw [mul_add, Complex.exp_add, ← mul_assoc, hz₀_eq, hexp, mul_div_cancel₀ _ hz₀_ne]

/-- Parameter vector representing `(z, E)` in the chart centered at `ζ ∈ T` with angle `θ`. -/
def mkParam (θ : ℝ) (z : ℂ) (E : Fin p → ℂ × ℂ) : Param p :=
  fun k =>
    if hk : k.val = 0 then (θ : ℂ) - Complex.I * (Real.log ‖z‖ : ℂ)
    else
      let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
      if (k.val - 1) % 2 = 0 then (E i).1 else (E i).2

theorem mkParam_zero_coord (θ : ℝ) (z : ℂ) (E : Fin p → ℂ × ℂ) :
    mkParam θ z E 0 = (θ : ℂ) - Complex.I * (Real.log ‖z‖ : ℂ) := by
  simp [mkParam]

theorem paramE_mkParam (θ : ℝ) (z : ℂ) (E : Fin p → ℂ × ℂ) :
    paramE (mkParam θ z E) = E := by
  ext i
  · unfold paramE mkParam
    simp
  · unfold paramE mkParam
    have h1 : (2 + 2 * i.val) ≠ 0 := by omega
    have h3 : (2 + 2 * i.val - 1) % 2 ≠ 0 := by omega
    have h2 : (2 + 2 * i.val - 1) / 2 = i.val := by omega
    simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
    exact congrArg (fun j : Fin p => (E j).2) (Fin.ext h2)

theorem paramZ_mkParam {ζ z : ℂ} {θ : ℝ} (hz : z ≠ 0)
    (hθ : ζ * Complex.exp (Complex.I * θ) = ((‖z‖ : ℂ)⁻¹) * z) (E : Fin p → ℂ × ℂ) :
    paramZ ζ (mkParam θ z E) = z := by
  unfold paramZ
  rw [mkParam_zero_coord, mul_sub, show Complex.I * (Complex.I * (Real.log ‖z‖ : ℂ)) =
    -(Real.log ‖z‖ : ℂ) by rw [← mul_assoc, Complex.I_mul_I]; ring,
    sub_neg_eq_add, Complex.exp_add, ← mul_assoc, hθ, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz)]
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hnz]

theorem barCoord_mkParam (θ : ℝ) (z : ℂ) (E : Fin p → ℂ × ℂ) :
    barCoord (mkParam θ z E) = mkParam (-θ) (conj z) (fun i => (conj (E i).1, conj (E i).2)) := by
  ext k
  unfold barCoord mkParam
  by_cases hk : k.val = 0
  · simp [hk, Complex.conj_I, Complex.conj_ofReal]; ring
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    split_ifs <;> simp

theorem mkParam_norm_le {θ : ℝ} {z : ℂ} {E : Fin p → ℂ × ℂ} {a b c : ℝ}
    (hθ : |θ| < a) (hl : |Real.log ‖z‖| < b) (hE : ∀ i, ‖E i‖ < c) :
    ‖mkParam θ z E‖ < max (a + b) c := by
  have hpos : 0 < max (a + b) c := by
    have ha : 0 < a := (abs_nonneg θ).trans_lt hθ
    have hb : 0 < b := (abs_nonneg _).trans_lt hl
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [pi_norm_lt_iff hpos]
  intro k
  unfold mkParam
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    calc ‖(θ : ℂ) - Complex.I * (Real.log ‖z‖ : ℂ)‖
        ≤ ‖(θ : ℂ)‖ + ‖Complex.I * (Real.log ‖z‖ : ℂ)‖ := norm_sub_le _ _
      _ = |θ| + |Real.log ‖z‖| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < a + b := add_lt_add hθ hl
      _ ≤ max (a + b) c := le_max_left _ _
  · simp only [hk, ↓reduceDIte]
    split_ifs
    · exact ((norm_fst_le _).trans_lt (hE _)).trans_le (le_max_right _ _)
    · exact ((norm_snd_le _).trans_lt (hE _)).trans_le (le_max_right _ _)

/-- Helper: `paramZ ζ t` has nonzero `z`, and `|log ‖paramZ ζ t‖| < s` when `‖t‖ < s`. -/
theorem paramZ_log_lt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : Param p} {s : ℝ}
    (ht : t ∈ ball (0 : Param p) s) :
    |Real.log ‖paramZ ζ t‖| < s := by
  rw [paramZ_norm hζ, Real.log_exp, abs_neg]
  exact (Complex.abs_im_le_norm (t 0)).trans_lt
    ((norm_le_pi_norm t 0).trans_lt (mem_ball_zero_iff.mp ht))

/-- Helper: two parameters `mkParam θ₁ z E` and `mkParam θ₂ z E` representing the same
`(z, E)` in charts `ζ₁, ζ₂ ∈ T` are related by `shiftAngle (θ₂ - θ₁)`. -/
theorem mkParam_shiftAngle {ζ₁ ζ₂ z : ℂ} {θ₁ θ₂ : ℝ} (_hz : z ≠ 0)
    (h1 : ζ₁ * Complex.exp (Complex.I * θ₁) = ((‖z‖ : ℂ)⁻¹) * z)
    (h2 : ζ₂ * Complex.exp (Complex.I * θ₂) = ((‖z‖ : ℂ)⁻¹) * z)
    (E : Fin p → ℂ × ℂ) :
    ζ₂ * Complex.exp (Complex.I * (θ₂ - θ₁ : ℝ)) = ζ₁ ∧
    mkParam θ₂ z E = shiftAngle (θ₂ - θ₁) (mkParam θ₁ z E) := by
  have he : ζ₂ * Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) = ζ₁ := by
    have h := h2.trans h1.symm
    have hne : Complex.exp (Complex.I * (θ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne
    rw [mul_assoc, ← Complex.exp_add]
    have : Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ) + Complex.I * (θ₁ : ℂ) = Complex.I * (θ₂ : ℂ) := by
      push_cast; ring
    rw [this]; exact h
  refine ⟨he, ?_⟩
  ext k; unfold mkParam shiftAngle
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, ↓reduceDIte]; push_cast; ring
  · simp only [hk, ↓reduceIte, ↓reduceDIte]

/-- Helper: the normalized unit vector `z / ‖z‖` lies in `T`. -/
theorem unitDir_mem_T {z : ℂ} (hz : z ≠ 0) : ((‖z‖ : ℂ)⁻¹) * z ∈ T := by
  rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Helper: `z ≠ 0` whenever `‖z‖` is positive. -/
theorem paramZ_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : Param p) : paramZ ζ t ≠ 0 := by
  rw [← norm_ne_zero_iff, paramZ_norm hζ]; exact (Real.exp_pos _).ne'

/-- **Lemma 4.1**: Given a separated proper family `V` (`p ≥ 3`), a Bézout column `c₀`
for row `i₀`, and a normalized column `u` on `D`, construct the global family of universal
covers `(G, π)` near `T × {0}`, uniform local bounded holomorphic motions `F ζ` at every
`ζ ∈ T`, conjugation symmetry, and the single-valued real holomorphic lift `w` on `r₀ < ‖z‖ < 1`. -/
theorem exists_cover_family (hp : 3 ≤ p) {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    (hsep : Separated V) (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    {u : Row} (hu : Normalized (rows V) u i₀) :
    Nonempty (CoverFamily V c₀ i₀ u) := by
  -- Step 1: Uniform separation and real Laurent reference section `ψ` + homotopy `Φ`.
  obtain ⟨δ₀, hδ₀, hδ₀_half, η₀, hη₀, hsep_unif⟩ := uniform_separation hsep hc
  obtain ⟨ψ, r₁, δ₁, hr₁, hr₁_lt, hδ₁, hδ₁_le, hψ_av, Φ, hΦ_cont, hΦ_zero, hΦ_one,
    hΦ_avoids, hΦ_sym⟩ := exists_ref_section hδ₀ hη₀ hsep_unif hc hδ₀_half hu
  -- Step 2: Construct a local chart at every `ζ : T` (no `cast` needed!).
  have hchart_ex : ∀ ζ : T, ∃ C : LocalChart V c₀ i₀ ψ ζ.1, C.s ≤ δ₁ / 2 :=
    fun ζ => mkLocalChart hp hδ₀ hδ₀_half hη₀ hδ₁ hδ₁_le hsep_unif hψ_av ζ.2
  choose chart hchart_s using hchart_ex
  -- Step 3: Finite conjugation-symmetric subcover of `T` by open arcs `|θ| < min s_ζ s_{conj ζ} / 16`.
  let conjT : T → T := fun ζ =>
    ⟨conj ζ.1, by simp⟩
  let r_arc : T → ℝ := fun ζ => min (chart ζ).s (chart (conjT ζ)).s / 16
  have hr_arc_pos : ∀ ζ : T, 0 < r_arc ζ := fun ζ =>
    div_pos (lt_min (chart ζ).hs (chart (conjT ζ)).hs) (by norm_num)
  have hr_arc_left : ∀ ζ : T, r_arc ζ ≤ (chart ζ).s / 16 := fun ζ =>
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr_arc_right : ∀ ζ : T, r_arc ζ ≤ (chart (conjT ζ)).s / 16 := fun ζ =>
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let arc : T → Set T := fun ζ =>
    {z : T | ∃ θ : ℝ, |θ| < r_arc ζ ∧ ζ.1 * Complex.exp (Complex.I * θ) = z.1}
  have harc_open : ∀ ζ : T, IsOpen (arc ζ) := fun ζ =>
    isOpen_shortArc ζ.2 (hr_arc_pos ζ)
  have harc_cover : (univ : Set T) ⊆ ⋃ ζ : T, arc ζ := fun z _ =>
    mem_iUnion.mpr ⟨z, 0, by simp [hr_arc_pos z], by simp⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover arc harc_open harc_cover
  let S_sym : Finset T := S_fin ∪ S_fin.image conjT
  have hS_ne : S_sym.Nonempty := by
    have h1 : (⟨1, by simp⟩ : T) ∈ ⋃ ζ ∈ S_fin, arc ζ := hS_cov (mem_univ _)
    obtain ⟨ζ, hζ, _⟩ := mem_iUnion₂.mp h1
    exact ⟨ζ, Finset.mem_union_left _ hζ⟩
  have hS_sym_cov : ∀ z : T, ∃ ζ ∈ S_sym, z ∈ arc ζ := fun z => by
    obtain ⟨ζ, hζ, hz⟩ := mem_iUnion₂.mp (hS_cov (mem_univ z))
    exact ⟨ζ, Finset.mem_union_left _ hζ, hz⟩
  have hS_sym_conj : ∀ ζ ∈ S_sym, conjT ζ ∈ S_sym := fun ζ hζ => by
    simp only [S_sym, Finset.mem_union, Finset.mem_image] at hζ ⊢
    rcases hζ with h | ⟨η, hη, rfl⟩
    · exact Or.inr ⟨ζ, h, rfl⟩
    · left; convert hη using 1; exact Subtype.ext (Complex.conj_conj η.1)
  -- Uniform radius `s_unif` and uniform motion bound `K₀`.
  let s_vals : Finset ℝ := insert (min (δ₁ / 4) (1 / 4)) (S_sym.image fun ζ => (chart ζ).s / 64)
  let s_unif : ℝ := s_vals.min' (Finset.insert_nonempty _ _)
  have hs_unif : 0 < s_unif := by
    change 0 < s_vals.min' _; rw [Finset.lt_min'_iff]; intro x hx
    simp only [s_vals, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨ζ, _, rfl⟩
    · exact lt_min (by positivity) (by norm_num)
    · linarith [(chart ζ).hs]
  have hs_unif_δ : s_unif ≤ δ₁ / 4 :=
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hs_unif_q : s_unif ≤ 1 / 4 :=
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
  have hs_unif_chart : ∀ ζ ∈ S_sym, s_unif ≤ (chart ζ).s / 64 := fun ζ hζ => by
    change s_vals.min' _ ≤ _
    exact Finset.min'_le s_vals ((chart ζ).s / 64)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hζ))
  let K_vals : Finset ℝ := insert 3 (S_sym.image fun ζ => (chart ζ).K)
  let K₀ : ℝ := K_vals.max' (Finset.insert_nonempty _ _)
  have hK₀ : 2 < K₀ :=
    (by norm_num : (2 : ℝ) < 3).trans_le (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  have hK₀_ge : ∀ ζ ∈ S_sym, (chart ζ).K ≤ K₀ := fun ζ hζ => by
    change _ ≤ K_vals.max' _
    exact Finset.le_max' K_vals ((chart ζ).K)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hζ))
  -- Global `(G, π)` defined on `N = {|log ‖z‖| < s_unif, ∀ i, ‖E i‖ < s_unif}`.
  have hpick : ∀ z : ℂ, z ≠ 0 →
      ∃ ζ ∈ S_sym, ∃ θ : ℝ, |θ| < r_arc ζ ∧
        ζ.1 * Complex.exp (Complex.I * θ) = ((‖z‖ : ℂ)⁻¹) * z := fun z hz => by
    obtain ⟨ζ, hζ, θ, hθ, heq⟩ := hS_sym_cov ⟨((‖z‖ : ℂ)⁻¹) * z, unitDir_mem_T hz⟩
    exact ⟨ζ, hζ, θ, hθ, heq⟩
  classical
  let G : ℂ → (Fin p → ℂ × ℂ) → Set ℂ := fun z E =>
    if h : z ≠ 0 then
      let ζ := Classical.choose (hpick z h)
      let θ := Classical.choose (Classical.choose_spec (hpick z h)).2
      (chart ζ).F (mkParam θ z E) '' U
    else U
  let π : ℂ → (Fin p → ℂ × ℂ) → ℂ → ℂ := fun z E w =>
    if h : z ≠ 0 then
      let ζ := Classical.choose (hpick z h)
      let θ := Classical.choose (Classical.choose_spec (hpick z h)).2
      (chart ζ).P (mkParam θ z E, w)
    else 0
  -- Key agreement lemma: `(G, π)` agrees with ANY chart `chart ζ` whenever `mkParam θ z E ∈ ball 0 ((chart ζ).s / 8)`.
  have hagree_any : ∀ {z E} (hz : z ≠ 0) (hl : |Real.log ‖z‖| < s_unif) (hE : ∀ i, ‖E i‖ < s_unif)
      (ζ : T) (θ : ℝ)
      (hθ_eq : ζ.1 * Complex.exp (Complex.I * θ) = ((‖z‖ : ℂ)⁻¹) * z)
      (hθ_mem : mkParam θ z E ∈ ball (0 : Param p) ((chart ζ).s / 8)),
      G z E = (chart ζ).F (mkParam θ z E) '' U ∧
      ∀ w ∈ G z E, π z E w = (chart ζ).P (mkParam θ z E, w) := by
    intro z E hz hl hE ζ θ hθ_eq hθ_mem
    simp only [G, π]
    rw [dite_eq_left hz]
    set ζ' := Classical.choose (hpick z hz)
    have hζ'_mem : ζ' ∈ S_sym := (Classical.choose_spec (hpick z hz)).1
    set θ' := Classical.choose (Classical.choose_spec (hpick z hz)).2
    have hθ'_lt : |θ'| < (chart ζ').s / 16 :=
      (Classical.choose_spec (Classical.choose_spec (hpick z hz)).2).1.trans_le (hr_arc_left ζ')
    have hθ'_eq : ζ'.1 * Complex.exp (Complex.I * θ') = ((‖z‖ : ℂ)⁻¹) * z :=
      (Classical.choose_spec (Classical.choose_spec (hpick z hz)).2).2
    have ht'_mem : mkParam θ' z E ∈ ball (0 : Param p) ((chart ζ').s / 8) := by
      rw [mem_ball_zero_iff]
      have hsu := hs_unif_chart ζ' hζ'_mem
      exact (mkParam_norm_le hθ'_lt hl hE).trans_le (max_le (by linarith) (by linarith))
    obtain ⟨hτ, hsh⟩ := mkParam_shiftAngle hz hθ'_eq hθ_eq E
    obtain ⟨ha1, ha2⟩ := localChart_agree (chart ζ') (chart ζ) hτ hsh ht'_mem hθ_mem
    refine ⟨ha1, fun w hw => ?_⟩
    rw [dite_eq_left hz]
    exact ha2 w hw
  -- Exact agreement with any `ζ ∈ S_sym` and `|θ| < (chart ζ).s / 16`.
  have hagree_sym : ∀ {z E} (hz : z ≠ 0) (hl : |Real.log ‖z‖| < s_unif) (hE : ∀ i, ‖E i‖ < s_unif)
      (ζ : T) (hζ : ζ ∈ S_sym) (θ : ℝ) (hθ : |θ| < (chart ζ).s / 16)
      (hθ_eq : ζ.1 * Complex.exp (Complex.I * θ) = ((‖z‖ : ℂ)⁻¹) * z),
      G z E = (chart ζ).F (mkParam θ z E) '' U ∧
      ∀ w ∈ G z E, π z E w = (chart ζ).P (mkParam θ z E, w) := fun hz hl hE ζ hζ θ hθ hθ_eq =>
    hagree_any hz hl hE ζ θ hθ_eq (by
      rw [mem_ball_zero_iff]
      have hsu := hs_unif_chart ζ hζ
      exact (mkParam_norm_le hθ hl hE).trans_le (max_le (by linarith) (by linarith)))
  -- Helper: from `z, E` in `N`, extract a covering chart `(ζ, θ)` with `‖mkParam θ z E‖ < (chart ζ).s / 8`.
  have hcover_param : ∀ {z E}, z ≠ 0 → |Real.log ‖z‖| < s_unif → (∀ i, ‖E i‖ < s_unif) →
      ∃ ζ ∈ S_sym, ∃ θ : ℝ, |θ| < r_arc ζ ∧
        ζ.1 * Complex.exp (Complex.I * θ) = ((‖z‖ : ℂ)⁻¹) * z ∧
        mkParam θ z E ∈ ball (0 : Param p) ((chart ζ).s / 8) ∧
        G z E = (chart ζ).F (mkParam θ z E) '' U ∧
        ∀ w ∈ G z E, π z E w = (chart ζ).P (mkParam θ z E, w) := fun {z E} hz hl hE => by
    obtain ⟨ζ, hζ, θ, hθ, hθ_eq⟩ := hpick z hz
    have ht : mkParam θ z E ∈ ball (0 : Param p) ((chart ζ).s / 8) := by
      rw [mem_ball_zero_iff]
      have hsu := hs_unif_chart ζ hζ
      exact (mkParam_norm_le (hθ.trans_le (hr_arc_left ζ)) hl hE).trans_le (max_le (by linarith) (by linarith))
    obtain ⟨hG, hπ⟩ := hagree_any hz hl hE ζ θ hθ_eq ht
    exact ⟨ζ, hζ, θ, hθ, hθ_eq, ht, hG, hπ⟩
  -- Uniform local charts `F ζ` at every `ζ ∈ T` by recentering the covering chart `chart ζ_m`.
  have hF_ex : ∀ ζ : ℂ, ∃ Fζ : Param p → ℂ → ℂ, ζ ∈ T →
      Bounded s_unif K₀ Fζ ∧
      (∀ t ∈ ball (0 : Param p) s_unif, G (paramZ ζ t) (paramE t) = Fζ t '' U) ∧
      DifferentiableOn ℂ (fun q : Param p × ℂ => π (paramZ ζ q.1) (paramE q.1) q.2)
        (motionDomain (s_unif / 4) Fζ) := fun ζ => by
    by_cases hζ : ζ ∈ T
    · obtain ⟨ζ_m, hζ_m, θ₀, hθ₀_arc, hθ₀_eq⟩ := hS_sym_cov ⟨ζ, hζ⟩
      have hθ₀ : |θ₀| < (chart ζ_m).s / 16 := hθ₀_arc.trans_le (hr_arc_left ζ_m)
      let t₀ : Param p := mkParam θ₀ ζ 0
      have ht₀_star : star t₀ = t₀ := by
        ext k; unfold t₀ mkParam
        by_cases hk : k.val = 0
        · rw [show k = 0 from Fin.ext hk]; simp [Pi.star_apply, mem_sphere_zero_iff_norm.mp hζ]
        · simp only [Pi.star_apply, hk, ↓reduceDIte]
          split_ifs <;> simp
      have hlog0 : |Real.log ‖ζ‖| < s_unif := by
        rw [mem_sphere_zero_iff_norm.mp hζ, Real.log_one, abs_zero]; exact hs_unif
      have ht₀_8 : t₀ ∈ ball (0 : Param p) ((chart ζ_m).s / 8) := by
        rw [mem_ball_zero_iff]
        have hsu := hs_unif_chart ζ_m hζ_m
        exact (mkParam_norm_le hθ₀ hlog0 (fun _ => by simp; exact hs_unif)).trans_le
          (max_le (by linarith) (by linarith))
      obtain ⟨G_m, hG_m_bdd, _, hG_m_img⟩ := recenter_bounded (chart ζ_m).hF ht₀_8 ht₀_star
      have hs_le_8 : s_unif ≤ (chart ζ_m).s / 8 := by linarith [hs_unif_chart ζ_m hζ_m]
      have hG_m_s : Bounded s_unif K₀ G_m :=
        ⟨hG_m_bdd.toMotion.shrink hs_unif hs_le_8, hK₀, fun t ht x hx =>
          (hG_m_bdd.bound t (ball_subset_ball hs_le_8 ht) x hx).trans
            (div_le_div_of_nonneg_right (hK₀_ge ζ_m hζ_m) (by norm_num))⟩
      have hadd_8 : ∀ t ∈ ball (0 : Param p) s_unif,
          t₀ + t ∈ ball (0 : Param p) ((chart ζ_m).s / 8) := fun t ht => by
        rw [mem_ball_zero_iff] at ht ⊢
        have ht0_norm : ‖t₀‖ < (chart ζ_m).s / 16 + s_unif := by
          have := mkParam_norm_le (E := (0 : Fin p → ℂ × ℂ)) hθ₀ hlog0 (fun _ => by simp; exact hs_unif)
          exact this.trans_le (max_le le_rfl (by linarith [(chart ζ_m).hs]))
        have hsu := hs_unif_chart ζ_m hζ_m
        calc ‖t₀ + t‖ ≤ ‖t₀‖ + ‖t‖ := norm_add_le _ _
          _ < ((chart ζ_m).s / 16 + s_unif) + s_unif := add_lt_add ht0_norm ht
          _ ≤ (chart ζ_m).s / 8 := by linarith
      have ht₀_0 : t₀ 0 = (θ₀ : ℂ) := by
        simp [t₀, mkParam, mem_sphere_zero_iff_norm.mp hζ]
      have hparam_eq : ∀ t : Param p,
          paramZ ζ_m (t₀ + t) = paramZ ζ t ∧ paramE (t₀ + t) = paramE t := fun t => by
        constructor
        · unfold paramZ
          rw [Pi.add_apply, ht₀_0, mul_add, Complex.exp_add, ← mul_assoc, hθ₀_eq]
        · ext i <;> simp [paramE, t₀, mkParam]
      have hagree_t : ∀ t ∈ ball (0 : Param p) s_unif,
          G (paramZ ζ t) (paramE t) = G_m t '' U ∧
          ∀ w ∈ G_m t '' U, π (paramZ ζ t) (paramE t) w = (chart ζ_m).P (t₀ + t, w) := fun t ht => by
        have hl : |Real.log ‖paramZ ζ t‖| < s_unif := paramZ_log_lt (mem_sphere_zero_iff_norm.mp hζ) ht
        have hz_ne : paramZ ζ t ≠ 0 := paramZ_ne_zero (mem_sphere_zero_iff_norm.mp hζ) t
        have hE : ∀ i, ‖paramE t i‖ < s_unif := fun i => by
          rw [paramE, Prod.norm_def, max_lt_iff]
          exact ⟨(norm_le_pi_norm t _).trans_lt (mem_ball_zero_iff.mp ht),
                 (norm_le_pi_norm t _).trans_lt (mem_ball_zero_iff.mp ht)⟩
        have h1 := hparam_eq t
        have hθ_z : ζ_m.1 * Complex.exp (Complex.I * (θ₀ + (t 0).re : ℝ)) =
            ((‖paramZ ζ t‖ : ℂ)⁻¹) * paramZ ζ t := by
          have he := h1.1
          unfold paramZ at he
          have hnorm := paramZ_norm (mem_sphere_zero_iff_norm.mp hζ) t
          have ht0_eq : t₀ 0 + t 0 = ((θ₀ + (t 0).re : ℝ) : ℂ) + Complex.I * ((t 0).im : ℂ) := by
            rw [ht₀_0]; apply Complex.ext <;> simp
          have hpos_e : (Real.exp (-(t 0).im) : ℂ) = (‖paramZ ζ t‖ : ℂ) := by rw [hnorm]
          calc ζ_m.1 * Complex.exp (Complex.I * ((θ₀ + (t 0).re : ℝ) : ℂ))
              = (Real.exp (-(t 0).im) : ℂ)⁻¹ *
                (ζ_m.1 * Complex.exp (Complex.I * (t₀ 0 + t 0))) := by
                  rw [ht0_eq, mul_add, Complex.exp_add,
                    show Complex.I * (Complex.I * ((t 0).im : ℂ)) = -((t 0).im : ℂ) by
                      rw [← mul_assoc, Complex.I_mul_I]; ring, Complex.ofReal_exp]
                  have hex : Complex.exp (-((t 0).im : ℂ)) ≠ 0 := Complex.exp_ne_zero _
                  field_simp [hex]
                  push_cast; rfl
            _ = ((‖paramZ ζ t‖ : ℂ)⁻¹) * paramZ ζ t := by
                  rw [hpos_e]; congr 1
        have hmk_eq : mkParam (θ₀ + (t 0).re) (paramZ ζ t) (paramE t) = t₀ + t := by
          ext k; rw [Pi.add_apply]
          by_cases hk : k.val = 0
          · have hk0 : k = 0 := Fin.ext hk
            subst hk0
            rw [mkParam_zero_coord, ht₀_0, paramZ_norm (mem_sphere_zero_iff_norm.mp hζ) t,
              Real.log_exp]
            apply Complex.ext <;> simp
          · unfold mkParam paramE
            simp only [hk, ↓reduceDIte]
            split_ifs with hmod
            · have hk1 : 1 + 2 * ((k.val - 1) / 2) = k.val := by omega
              have hfin1 : (⟨1 + 2 * ((k.val - 1) / 2), by have := k.isLt; omega⟩ : Fin (1 + 2 * p)) = k := Fin.ext hk1
              rw [hfin1]
              have h0k : t₀ k = 0 := by
                unfold t₀ mkParam; simp only [hk, ↓reduceDIte]
                by_cases hmod' : (k.val - 1) % 2 = 0 <;> simp [hmod']
              rw [h0k, zero_add]
            · have hk2 : 2 + 2 * ((k.val - 1) / 2) = k.val := by omega
              have hfin2 : (⟨2 + 2 * ((k.val - 1) / 2), by have := k.isLt; omega⟩ : Fin (1 + 2 * p)) = k := Fin.ext hk2
              rw [hfin2]
              have h0k : t₀ k = 0 := by
                unfold t₀ mkParam; simp only [hk, ↓reduceDIte]
                by_cases hmod' : (k.val - 1) % 2 = 0 <;> simp [hmod']
              rw [h0k, zero_add]
        have hmk_mem : mkParam (θ₀ + (t 0).re) (paramZ ζ t) (paramE t) ∈
            ball (0 : Param p) ((chart ζ_m).s / 8) := hmk_eq ▸ hadd_8 t ht
        obtain ⟨hG_eq, hπ_eq⟩ := hagree_any hz_ne hl hE ζ_m (θ₀ + (t 0).re) hθ_z hmk_mem
        rw [hmk_eq] at hG_eq hπ_eq
        have himg_eq := hG_m_img t (ball_subset_ball hs_le_8 ht)
        refine ⟨hG_eq.trans himg_eq.symm, fun w hw => ?_⟩
        exact hπ_eq w (by rw [hG_eq, ← himg_eq]; exact hw)
      refine ⟨G_m, fun _ => ⟨hG_m_s, fun t ht => (hagree_t t ht).1, ?_⟩⟩
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      have hshift_diff : DifferentiableAt ℂ (fun q : Param p × ℂ => (t₀ + q.1, q.2)) (t, w) :=
        ((differentiableAt_const t₀).add differentiableAt_fst).prodMk differentiableAt_snd
      have hopen_m : IsOpen (motionDomain ((chart ζ_m).s / 4) (chart ζ_m).F) :=
        (chart ζ_m).hF.isOpen_motionDomain
      have hmem_m : (t₀ + t, w) ∈ motionDomain ((chart ζ_m).s / 4) (chart ζ_m).F :=
        ⟨ball_subset_ball (by linarith [(chart ζ_m).hs]) (hadd_8 t (ball_subset_ball (by linarith) ht)),
         by rw [← hG_m_img t (ball_subset_ball (by linarith) ht)]; exact hw⟩
      have hP_at : DifferentiableAt ℂ (chart ζ_m).P (t₀ + t, w) :=
        (chart ζ_m).hP_diff.differentiableAt (Filter.mem_of_superset
          (hopen_m.mem_nhds hmem_m) fun u hu =>
          ⟨ball_subset_ball (by linarith [(chart ζ_m).hs]) hu.1, hu.2⟩)
      have hopen_q : IsOpen (motionDomain (s_unif / 4) G_m) := hG_m_s.isOpen_motionDomain
      have hev : (fun q : Param p × ℂ => π (paramZ ζ q.1) (paramE q.1) q.2) =ᶠ[𝓝 (t, w)]
          fun q => (chart ζ_m).P (t₀ + q.1, q.2) := by
        filter_upwards [hopen_q.mem_nhds ⟨ht, hw⟩] with q hq
        exact (hagree_t q.1 (ball_subset_ball (by linarith) hq.1)).2 q.2 hq.2
      exact ((hP_at.comp (t, w) hshift_diff).congr_of_eventuallyEq hev).differentiableWithinAt
    · exact ⟨fun _ x => x, fun h => (hζ h).elim⟩
  choose F_loc hF_loc using hF_ex
  let s₀ : ℝ := s_unif / 4
  have hs₀_4 : 4 * s₀ = s_unif := by change 4 * (s_unif / 4) = s_unif; ring
  have hs₀ : 0 < s₀ := by linarith [hs₀_4]
  have hs₀_q : s₀ ≤ 1 / 4 := by linarith [hs₀_4, hs_unif_q]
  -- Global properties of `(G, π)` on `N₀ = {z ≠ 0, |log ‖z‖| < s₀, ∀ i, ‖E i‖ < s₀}`.
  have hG_open : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) → IsOpen (G z E) := by
    intro z E hz hl hE
    obtain ⟨ζ, _, θ, _, _, ht, hGeq, _⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    rw [hGeq]
    exact (chart ζ).hF.isOpen_image_U (mem_ball_zero_iff.mp (ball_subset_ball (by linarith [(chart ζ).hs]) ht)).le
  have hG_zero : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) → (0 : ℂ) ∈ G z E := by
    intro z E hz hl hE
    obtain ⟨ζ, _, θ, _, _, ht, hGeq, _⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    rw [hGeq]
    exact ⟨0, mem_ball_self one_pos, (chart ζ).hF.zero _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht)⟩
  have hG_unit : ∀ z E, ‖z‖ = 1 → (∀ i, ‖E i‖ < s₀) →
      (∀ i, conj (E i).1 = (E i).1 ∧ conj (E i).2 = (E i).2) → G z E = U := by
    intro z E hz hE hEr
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hl : |Real.log ‖z‖| < s_unif := by rw [hz, Real.log_one, abs_zero]; exact hs_unif
    obtain ⟨ζ, _, θ, _, _, ht, hGeq, _⟩ := hcover_param hzne hl (fun i => by linarith [hs₀_4, hE i])
    rw [hGeq]
    have hst : star (mkParam θ z E) = mkParam θ z E := by
      ext k; unfold mkParam
      by_cases hk : k.val = 0
      · rw [show k = 0 from Fin.ext hk]; simp [Pi.star_apply, hz]
      · simp only [Pi.star_apply, hk, ↓reduceDIte]
        split_ifs
        · exact (hEr _).1
        · exact (hEr _).2
    exact (chart ζ).hF.image_U_eq_of_star
      (mem_ball_zero_iff.mp (ball_subset_ball (by linarith [(chart ζ).hs]) ht)).le hst
  have hG_conj_π : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
      G (conj z) (fun i => (conj (E i).1, conj (E i).2)) = conj '' G z E ∧
      ∀ w ∈ G z E, π (conj z) (fun i => (conj (E i).1, conj (E i).2)) (conj w) = conj (π z E w) := by
    intro z E hz hl hE
    obtain ⟨ζ, hζ, θ, hθ, hθ_eq, ht, hG1, hπ1⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    have hzne' : conj z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz
    have hl' : |Real.log ‖conj z‖| < s_unif := by rw [Complex.norm_conj]; linarith [hs₀_4]
    have hE' : ∀ i, ‖(conj (E i).1, conj (E i).2)‖ < s_unif := fun i => by
      rw [Prod.norm_def, Complex.norm_conj, Complex.norm_conj, ← Prod.norm_def]; linarith [hs₀_4, hE i]
    have hθ_eq' : (conjT ζ).1 * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        ((‖conj z‖ : ℂ)⁻¹) * conj z := by
      change conj ζ.1 * _ = _
      have := congrArg conj hθ_eq
      simpa only [map_mul, ← Complex.exp_conj, Complex.conj_I, map_inv₀, Complex.conj_ofReal,
        Complex.norm_conj, show (-Complex.I) * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring] using this
    have ht_bar_eq : barCoord (mkParam θ z E) =
        mkParam (-θ) (conj z) (fun i => (conj (E i).1, conj (E i).2)) := barCoord_mkParam θ z E
    have hζc_mem : conjT ζ ∈ S_sym := hS_sym_conj ζ hζ
    have ht_bar_lt : |-θ| < (chart (conjT ζ)).s / 16 := by
      rw [abs_neg]; exact hθ.trans_le (hr_arc_right ζ)
    obtain ⟨hG2, hπ2⟩ := hagree_sym hzne' hl' hE' (conjT ζ) hζc_mem (-θ) ht_bar_lt hθ_eq'
    rw [← ht_bar_eq] at hG2 hπ2
    obtain ⟨hdom, hval⟩ := localChart_conj_agree (chart ζ) (chart (conjT ζ)) ht (by
      rw [ht_bar_eq, mem_ball_zero_iff]
      have hsu := hs_unif_chart (conjT ζ) hζc_mem
      exact (mkParam_norm_le ht_bar_lt hl' hE').trans_le (max_le (by linarith) (by linarith)))
    have hdom' : (chart (conjT ζ)).F (barCoord (mkParam θ z E)) '' U =
        conj '' ((chart ζ).F (mkParam θ z E) '' U) := by
      rw [← hdom, Set.image_image]; ext x; simp
    refine ⟨by rw [hG2, hdom', ← hG1], fun w hw => ?_⟩
    rw [hπ1 w hw, hπ2 (conj w) (by rw [hG2, hdom', ← hG1]; exact ⟨w, hw, rfl⟩)]
    have := hval w (hG1 ▸ hw)
    rw [← this, Complex.conj_conj]
  have hπ_deriv : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
      ∀ w ∈ G z E, deriv (π z E) w ≠ 0 := by
    intro z E hz hl hE w hw
    obtain ⟨ζ, _, θ, _, _, ht, hGeq, hπeq⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    have hev : π z E =ᶠ[𝓝 w] fun y => (chart ζ).P (mkParam θ z E, y) :=
      Filter.mem_of_superset ((hG_open z E hz hl hE).mem_nhds hw) (fun y hy => hπeq y hy)
    rw [hev.deriv_eq]
    exact (chart ζ).hP_deriv _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht) w (hGeq ▸ hw)
  have hπ_avoids : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
      ∀ w ∈ G z E, π z E w ∉ punctureSet V c₀ i₀ z E := by
    intro z E hz hl hE w hw
    obtain ⟨ζ, _, θ, _, hθ_eq, ht, hGeq, hπeq⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    rw [hπeq w hw]
    have h := (chart ζ).hP_avoids _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht) w (hGeq ▸ hw)
    rwa [paramZ_mkParam hz hθ_eq E, paramE_mkParam] at h
  have hπ_cov : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
      IsCoveringMapOn (fun w : G z E => π z E w.1) (punctureSet V c₀ i₀ z E)ᶜ := by
    intro z E hz hl hE
    obtain ⟨ζ, _, θ, _, hθ_eq, ht, hGeq, hπeq⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    have hcm := (chart ζ).isCoveringMapOn (ball_subset_ball (by linarith [(chart ζ).hs]) ht)
    rw [paramZ_mkParam hz hθ_eq E, paramE_mkParam] at hcm
    let eG : G z E ≃ₜ ((chart ζ).F (mkParam θ z E) '' U : Set ℂ) := Homeomorph.setCongr hGeq
    have hcm' := hcm.comp_homeomorph eG
    convert hcm' using 1; ext w
    exact hπeq w.1 w.2
  have hπ_zero : ∀ z E, z ≠ 0 → |Real.log ‖z‖| < s₀ → (∀ i, ‖E i‖ < s₀) →
      π z E 0 = ψ.eval z := by
    intro z E hz hl hE
    obtain ⟨ζ, _, θ, _, hθ_eq, ht, _, hπeq⟩ := hcover_param hz (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    have h0 := hG_zero z E hz hl hE
    rw [hπeq 0 h0]
    have hcomm := (chart ζ).hP_comm _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht) 0 (mem_ball_self one_pos)
    rw [(chart ζ).hF.zero _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht),
      (chart ζ).hπ₀.zero, (chart ζ).hH_zero _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht),
      zero_add, paramZ_mkParam hz hθ_eq E] at hcomm
    exact hcomm
  have hπ_pos : ∀ z E, ‖z‖ = 1 → (∀ i, ‖E i‖ < s₀) →
      (∀ i, conj (E i).1 = (E i).1 ∧ conj (E i).2 = (E i).2) →
      deriv (π z E) 0 = (‖deriv (π z E) 0‖ : ℂ) := by
    intro z E hz hE hEr
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hl : |Real.log ‖z‖| < s₀ := by rw [hz, Real.log_one, abs_zero]; exact hs₀
    obtain ⟨ζ, _, θ, _, _, ht, _, hπeq⟩ := hcover_param hzne (by linarith [hs₀_4]) (fun i => by linarith [hs₀_4, hE i])
    have hst : star (mkParam θ z E) = mkParam θ z E := by
      ext k; unfold mkParam
      by_cases hk : k.val = 0
      · rw [show k = 0 from Fin.ext hk]; simp [Pi.star_apply, hz]
      · simp only [Pi.star_apply, hk, ↓reduceDIte]
        split_ifs
        · exact (hEr _).1
        · exact (hEr _).2
    have hev : π z E =ᶠ[𝓝 0] fun y => (chart ζ).P (mkParam θ z E, y) :=
      Filter.mem_of_superset ((hG_open z E hzne hl hE).mem_nhds (hG_zero z E hzne hl hE)) (fun y hy => hπeq y hy)
    rw [hev.deriv_eq]
    exact ((chart ζ).hreal_pos _ (ball_subset_ball (by linarith [(chart ζ).hs]) ht) hst).2
  -- Joint holomorphy in `(z, w)` at `E = 0` and openness of the domain.
  let tzOf : ℂ → ℂ → Param p := fun ζ z k =>
    if k.val = 0 then -Complex.I * Complex.log (z / ζ) else 0
  have htz_paramE : ∀ ζ z, paramE (tzOf ζ z) = 0 := fun ζ z => by
    ext i <;> simp [paramE, tzOf]
  have htz_paramZ : ∀ {ζ z : ℂ}, ζ ≠ 0 → z ≠ 0 → paramZ ζ (tzOf ζ z) = z := by
    intro ζ z hζ hz
    unfold paramZ tzOf
    simp only [Fin.val_zero, ↓reduceIte,
      show Complex.I * (-Complex.I * Complex.log (z / ζ)) = Complex.log (z / ζ) by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
    rw [Complex.exp_log (div_ne_zero hz hζ), mul_div_cancel₀ _ hζ]
  have htz_setup : ∀ {z₀ : ℂ}, z₀ ≠ 0 → |Real.log ‖z₀‖| < s₀ →
      let ζ₀ := ((‖z₀‖ : ℂ)⁻¹) * z₀
      ζ₀ ∈ T ∧ tzOf ζ₀ z₀ ∈ ball (0 : Param p) s₀ ∧ DifferentiableAt ℂ (tzOf ζ₀) z₀ := by
    intro z₀ hz₀ hl₀
    have hζ₀ : ((‖z₀‖ : ℂ)⁻¹) * z₀ ∈ T := unitDir_mem_T hz₀
    have hnz : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀)
    have hdiv : z₀ / (((‖z₀‖ : ℂ)⁻¹) * z₀) = (‖z₀‖ : ℂ) := by field_simp [hz₀, hnz]
    have hslit : z₀ / (((‖z₀‖ : ℂ)⁻¹) * z₀) ∈ Complex.slitPlane := by
      rw [hdiv, Complex.mem_slitPlane_iff]; left
      rw [Complex.ofReal_re]; exact norm_pos_iff.mpr hz₀
    refine ⟨hζ₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, pi_norm_lt_iff hs₀]
      intro k; unfold tzOf
      split_ifs with hk
      · rw [hdiv, ← Complex.ofReal_log (norm_nonneg z₀), norm_mul, norm_neg, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hl₀
      · simpa using hs₀
    · rw [differentiableAt_pi]
      intro k; unfold tzOf
      split_ifs with hk
      · exact ((differentiableAt_id.div_const _).clog hslit).const_mul (-Complex.I)
      · exact differentiableAt_const 0
  let domZ : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < s₀ ∧ q.2 ∈ G q.1 0}
  have hdom_z_nhd : ∀ {z₀ w₀ : ℂ}, (z₀, w₀) ∈ domZ →
      let ζ₀ := ((‖z₀‖ : ℂ)⁻¹) * z₀
      ∃ W ∈ 𝓝 (z₀, w₀), W ⊆ domZ ∧
        ∀ q ∈ W, q.1 ≠ 0 ∧ (tzOf ζ₀ q.1, q.2) ∈ motionDomain s₀ (F_loc ζ₀) ∧
          G q.1 0 = F_loc ζ₀ (tzOf ζ₀ q.1) '' U := by
    rintro z₀ w₀ ⟨hz₀, hl₀, hw₀⟩
    obtain ⟨hζ₀, htz₀_mem, htz₀_diff⟩ := htz_setup hz₀ hl₀
    have hζ₀_ne : ((‖z₀‖ : ℂ)⁻¹) * z₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ₀]; exact one_ne_zero)
    obtain ⟨hF₀_bdd, hG₀_eq, _⟩ := hF_loc _ hζ₀
    have hmem_m : (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) z₀, w₀) ∈ motionDomain s₀ (F_loc (((‖z₀‖ : ℂ)⁻¹) * z₀)) := by
      refine ⟨htz₀_mem, ?_⟩
      have hG0 := hG₀_eq _ (ball_subset_ball (by linarith [hs₀_4]) htz₀_mem)
      rw [htz_paramZ hζ₀_ne hz₀, htz_paramE] at hG0
      exact Eq.subset hG0 hw₀
    have hopen_m : IsOpen (motionDomain s₀ (F_loc (((‖z₀‖ : ℂ)⁻¹) * z₀))) :=
      hF₀_bdd.isOpen_motionDomain
    have hopen_log : IsOpen {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < s₀} := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨z, w⟩ ⟨hzn, hz⟩
      have hc : ContinuousAt (fun q : ℂ × ℂ => |Real.log ‖q.1‖|) (z, w) :=
        (ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => ‖q.1‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hzn))
          (continuous_norm.comp continuous_fst).continuousAt).abs
      exact Filter.inter_mem ((isOpen_ne.preimage continuous_fst).mem_nhds hzn)
        (hc.eventually (gt_mem_nhds hz))
    have hcont_q : ContinuousAt (fun q : ℂ × ℂ => (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) q.1, q.2)) (z₀, w₀) :=
      (htz₀_diff.continuousAt.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    let W := {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < s₀} ∩
      (fun q : ℂ × ℂ => (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) q.1, q.2)) ⁻¹' motionDomain s₀ (F_loc (((‖z₀‖ : ℂ)⁻¹) * z₀))
    refine ⟨W, Filter.inter_mem (hopen_log.mem_nhds ⟨hz₀, hl₀⟩) (hcont_q.preimage_mem_nhds (hopen_m.mem_nhds hmem_m)),
      ?_, ?_⟩
    · rintro ⟨z, w⟩ ⟨⟨hz, hl⟩, hm⟩
      have hGz := hG₀_eq _ (ball_subset_ball (by linarith [hs₀_4]) hm.1)
      rw [htz_paramZ hζ₀_ne hz, htz_paramE] at hGz
      exact ⟨hz, hl, Eq.subset hGz.symm hm.2⟩
    · rintro ⟨z, w⟩ ⟨⟨hz, _⟩, hm⟩
      have hGz := hG₀_eq _ (ball_subset_ball (by linarith [hs₀_4]) hm.1)
      rw [htz_paramZ hζ₀_ne hz, htz_paramE] at hGz
      exact ⟨hz, hm, hGz⟩
  have hdom_z_open : IsOpen domZ := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨W, hW, hsub, _⟩ := hdom_z_nhd hq
    exact Filter.mem_of_superset hW hsub
  have hπ_diff_z : DifferentiableOn ℂ (fun q : ℂ × ℂ => π q.1 0 q.2) domZ := by
    rintro ⟨z₀, w₀⟩ hq
    obtain ⟨hζ₀, _, htz₀_diff⟩ := htz_setup hq.1 hq.2.1
    have hζ₀_ne : ((‖z₀‖ : ℂ)⁻¹) * z₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ₀]; exact one_ne_zero)
    obtain ⟨hF₀_bdd, _, hπ₀_diff⟩ := hF_loc _ hζ₀
    obtain ⟨W, hW, _, hW_prop⟩ := hdom_z_nhd hq
    have hmap_diff : DifferentiableAt ℂ (fun q : ℂ × ℂ => (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) q.1, q.2)) (z₀, w₀) :=
      (htz₀_diff.comp (z₀, w₀) differentiableAt_fst).prodMk differentiableAt_snd
    have hopen_m : IsOpen (motionDomain s₀ (F_loc (((‖z₀‖ : ℂ)⁻¹) * z₀))) :=
      hF₀_bdd.isOpen_motionDomain
    have hmem_m : (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) z₀, w₀) ∈ motionDomain s₀ (F_loc (((‖z₀‖ : ℂ)⁻¹) * z₀)) :=
      (hW_prop (z₀, w₀) (mem_of_mem_nhds hW)).2.1
    have hπ_at := hπ₀_diff.differentiableAt (hopen_m.mem_nhds hmem_m)
    have hev : (fun q : ℂ × ℂ => π q.1 0 q.2) =ᶠ[𝓝 (z₀, w₀)]
        fun q => π (paramZ (((‖z₀‖ : ℂ)⁻¹) * z₀) (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) q.1))
          (paramE (tzOf (((‖z₀‖ : ℂ)⁻¹) * z₀) q.1)) q.2 := by
      filter_upwards [hW] with q hqW
      rw [htz_paramZ hζ₀_ne (hW_prop q hqW).1, htz_paramE]
    exact ((hπ_at.comp (z₀, w₀) hmap_diff).congr_of_eventuallyEq hev).differentiableWithinAt
  -- Step 4: Single-valued real holomorphic lift `w` on `r₀ < ‖z‖ < 1`.
  let r₀ : ℝ := max r₁ (Real.exp (-s₀ / 2))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr₁ (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt hr₁_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hr₀_log : ∀ (z : ℂ), r₀ < ‖z‖ → ‖z‖ < 1 → z ≠ 0 ∧ |Real.log ‖z‖| < s₀ := fun z h1 h2 => by
    have hge : Real.exp (-s₀ / 2) < ‖z‖ := (le_max_right _ _).trans_lt h1
    have hpos : 0 < ‖z‖ := (Real.exp_pos (-s₀ / 2)).trans hge
    have hlog_ge : -s₀ / 2 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hpos).mpr hge
    have hlog_lt : Real.log ‖z‖ < 0 := Real.log_neg hpos h2
    exact ⟨norm_pos_iff.mp hpos, by rw [abs_of_neg hlog_lt]; linarith⟩
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have : SimplyConnectedSpace unitInterval := inferInstance
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let rev : unitInterval → unitInterval := fun s =>
    ⟨1 - s.1, by linarith [s.2.2], by linarith [s.2.1]⟩
  have hrev_cont : Continuous rev :=
    continuous_induced_rng.mpr (continuous_const.sub continuous_subtype_val)
  have hrev_0 : rev 0 = 1 := Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)
  have hrev_1 : rev 1 = 0 := Subtype.ext (by change (1 : ℝ) - 1 = 0; ring)
  have hlift_ex : ∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 →
      ∃ L : C(unitInterval, G z 0),
        (L 0).1 = 0 ∧ ∀ s : unitInterval, π z 0 (L s).1 = Φ (rev s, z) := fun z h1 h2 => by
    obtain ⟨hz, hl⟩ := hr₀_log z h1 h2
    have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < s₀ := fun _ => by simp [hs₀]
    let fP : C(unitInterval, ℂ) :=
      ⟨fun s => Φ (rev s, z), hΦ_cont.comp_continuous
        (hrev_cont.prodMk continuous_const)
        fun s => ⟨mem_univ _, (le_max_left _ _).trans h1.le, h2⟩⟩
    have hfP_maps : ∀ s : unitInterval, fP s ∈ (punctureSet V c₀ i₀ z 0)ᶜ := fun s =>
      hΦ_avoids (rev s) z ((le_max_left _ _).trans h1.le) h2
    have hfP_0 : π z 0 0 = fP 0 := by
      rw [hπ_zero z 0 hz hl hE0]
      change ψ.eval z = Φ (rev 0, z)
      rw [hrev_0]
      exact (hΦ_one z ((le_max_left _ _).trans h1.le) h2).symm
    obtain ⟨L, ⟨hL0, hLl⟩, _⟩ := (hπ_cov z 0 hz hl hE0).existsUnique_continuousMap_lifts fP
      (a₀ := 0) (e₀ := ⟨0, hG_zero z 0 hz hl hE0⟩) hfP_0 hfP_maps
    exact ⟨L, congrArg Subtype.val hL0, fun s => congrFun hLl s⟩
  let w : ℂ → ℂ := fun z =>
    if h : r₀ < ‖z‖ ∧ ‖z‖ < 1 then (Classical.choose (hlift_ex z h.1 h.2) 1).1 else 0
  have hw_mem : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → w z ∈ G z 0 := fun z h1 h2 => by
    dsimp only [w]; rw [dite_eq_left ⟨h1, h2⟩]
    exact (Classical.choose (hlift_ex z h1 h2) 1).2
  have hw_proj : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → π z 0 (w z) = det (values c₀ z) (u z) := fun z h1 h2 => by
    dsimp only [w]; rw [dite_eq_left ⟨h1, h2⟩]
    have hsp := (Classical.choose_spec (hlift_ex z h1 h2)).2 1
    rw [hrev_1] at hsp
    exact hsp.trans (hΦ_zero z ((le_max_left _ _).trans h1.le) h2)
  have hw_sym : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → w (conj z) = conj (w z) := fun z h1 h2 => by
    obtain ⟨hz, hl⟩ := hr₀_log z h1 h2
    have h1' : r₀ < ‖conj z‖ := by rwa [Complex.norm_conj]
    have h2' : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
    obtain ⟨hz', hl'⟩ := hr₀_log (conj z) h1' h2'
    have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < s₀ := fun _ => by simp [hs₀]
    dsimp only [w]; rw [dite_eq_left ⟨h1', h2'⟩, dite_eq_left ⟨h1, h2⟩]
    set L₁ := Classical.choose (hlift_ex z h1 h2)
    set L₂ := Classical.choose (hlift_ex (conj z) h1' h2')
    have hL₁ := Classical.choose_spec (hlift_ex z h1 h2)
    have hL₂ := Classical.choose_spec (hlift_ex (conj z) h1' h2')
    have hG_eq := (hG_conj_π z 0 hz hl hE0).1
    have hπ_eq := (hG_conj_π z 0 hz hl hE0).2
    have hzeroE : (fun i : Fin p => (conj ((0 : Fin p → ℂ × ℂ) i).1, conj ((0 : Fin p → ℂ × ℂ) i).2)) = 0 := by
      ext i <;> simp
    rw [hzeroE] at hG_eq hπ_eq
    let L₁c : C(unitInterval, G (conj z) 0) :=
      ⟨fun s => ⟨conj (L₁ s).1, hG_eq.symm ▸ ⟨(L₁ s).1, (L₁ s).2, rfl⟩⟩,
        continuous_induced_rng.mpr (Complex.continuous_conj.comp (continuous_subtype_val.comp L₁.continuous))⟩
    let fP : C(unitInterval, ℂ) :=
      ⟨fun s => Φ (rev s, conj z), hΦ_cont.comp_continuous
        (hrev_cont.prodMk continuous_const)
        fun s => ⟨mem_univ _, (le_max_left _ _).trans h1'.le, h2'⟩⟩
    obtain ⟨_, _, huniq⟩ := (hπ_cov (conj z) 0 hz' hl' hE0).existsUnique_continuousMap_lifts fP
      (a₀ := 0) (e₀ := ⟨0, hG_zero (conj z) 0 hz' hl' hE0⟩)
      (by rw [hπ_zero (conj z) 0 hz' hl' hE0]; change ψ.eval (conj z) = Φ (rev 0, conj z)
          rw [hrev_0]
          exact (hΦ_one (conj z) ((le_max_left _ _).trans h1'.le) h2').symm)
      (fun s => hΦ_avoids (rev s) (conj z) ((le_max_left _ _).trans h1'.le) h2')
    have heq : L₂ = L₁c := (huniq L₂ ⟨Subtype.ext hL₂.1, funext hL₂.2⟩).trans
      (huniq L₁c ⟨Subtype.ext (by change conj (L₁ 0).1 = 0; rw [hL₁.1, map_zero]),
        funext fun s => by
          change π (conj z) 0 (conj (L₁ s).1) = Φ (rev s, conj z)
          rw [hπ_eq (L₁ s).1 (L₁ s).2, hL₁.2 s, hΦ_sym (rev s) z ((le_max_left _ _).trans h1.le) h2]⟩).symm
    exact congrArg (fun L : C(unitInterval, G (conj z) 0) => (L 1).1) heq
  have hw_cont : ∀ z₀, r₀ < ‖z₀‖ → ‖z₀‖ < 1 → ContinuousAt w z₀ := by
    intro z₀ hz₀_1 hz₀_2
    let liftVal : unitInterval → ℂ → ℂ := fun s z =>
      if h : r₀ < ‖z‖ ∧ ‖z‖ < 1 then (Classical.choose (hlift_ex z h.1 h.2) s).1 else 0
    let L₀ := Classical.choose (hlift_ex z₀ hz₀_1 hz₀_2)
    have hL₀_0 : (L₀ 0).1 = 0 := (Classical.choose_spec (hlift_ex z₀ hz₀_1 hz₀_2)).1
    have hL₀_proj : ∀ s : unitInterval, π z₀ 0 (L₀ s).1 = Φ (rev s, z₀) :=
      (Classical.choose_spec (hlift_ex z₀ hz₀_1 hz₀_2)).2
    have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < s₀ := fun _ => by simp [hs₀]
    let A : Set ℂ := {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}
    have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    let S : Set unitInterval := {s | Tendsto (liftVal s) (𝓝 z₀) (𝓝 (L₀ s).1)}
    have h0_S : (0 : unitInterval) ∈ S := by
      change Tendsto (liftVal 0) (𝓝 z₀) (𝓝 (L₀ 0).1)
      rw [hL₀_0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA_open.mem_nhds ⟨hz₀_1, hz₀_2⟩] with z hz
      have hz' : r₀ < ‖z‖ ∧ ‖z‖ < 1 := hz
      dsimp only [liftVal]; rw [dite_eq_left hz']
      exact (Classical.choose_spec (hlift_ex z hz'.1 hz'.2)).1.symm
    have hprop : ∀ t₀ : unitInterval, ∃ α > 0,
        (∃ t₁ : unitInterval, |t₁.1 - t₀.1| < α ∧ t₁ ∈ S) →
        ∀ t : unitInterval, |t.1 - t₀.1| < α → t ∈ S := by
      intro t₀
      obtain ⟨hz₀, hl₀⟩ := hr₀_log z₀ hz₀_1 hz₀_2
      have hmem₀ : (z₀, (L₀ t₀).1) ∈ domZ := ⟨hz₀, hl₀, (L₀ t₀).2⟩
      have hder₀ : deriv (fun y => π z₀ 0 y) (L₀ t₀).1 ≠ 0 := hπ_deriv z₀ 0 hz₀ hl₀ hE0 _ (L₀ t₀).2
      obtain ⟨W, δ, hδ, hW_diff, _, hW_right, hW_left⟩ :=
        exists_holo_inverse_branch hdom_z_open hmem₀ hπ_diff_z hder₀
      rw [hL₀_proj t₀] at hW_diff hW_right
      obtain ⟨ε₀, hε₀, hε₀_left⟩ := Metric.eventually_nhds_iff.mp hW_left
      have hΦ_at : ContinuousAt (fun p : unitInterval × ℂ => Φ (rev p.1, p.2)) (t₀, z₀) := by
        have hcomp_c : Continuous (fun p : unitInterval × ℂ => (rev p.1, p.2)) :=
          (hrev_cont.comp continuous_fst).prodMk continuous_snd
        have hsub_open : IsOpen ((univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1}) :=
          isOpen_univ.prod ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))
        have hmem_sub : (rev t₀, z₀) ∈
            (univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1} :=
          ⟨mem_univ _, (le_max_left _ _).trans_lt hz₀_1, hz₀_2⟩
        have hsub_Φ : ((univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1}) ⊆
            (univ : Set unitInterval) ×ˢ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < 1} :=
          prod_mono Subset.rfl fun _ hz => ⟨hz.1.le, hz.2⟩
        exact ContinuousAt.comp (g := Φ) (f := fun p : unitInterval × ℂ => (rev p.1, p.2))
          ((hΦ_cont.mono hsub_Φ).continuousAt (hsub_open.mem_nhds hmem_sub)) hcomp_c.continuousAt
      obtain ⟨γ₁, hγ₁, hγ₁'⟩ := Metric.continuousAt_iff.mp hΦ_at δ hδ
      obtain ⟨γ₂, hγ₂, hγ₂'⟩ := Metric.continuousAt_iff.mp
        (continuous_subtype_val.comp L₀.continuous).continuousAt (ε₀ / 2) (half_pos hε₀)
      obtain ⟨γ₃, hγ₃, hγ₃'⟩ := Metric.isOpen_iff.mp hA_open z₀ (show z₀ ∈ A from ⟨hz₀_1, hz₀_2⟩)
      let α := min γ₁ γ₂
      let ρ' := min (min γ₁ (min γ₃ ε₀)) δ
      have hα : 0 < α := lt_min hγ₁ hγ₂
      have hρ' : 0 < ρ' := lt_min (lt_min hγ₁ (lt_min hγ₃ hε₀)) hδ
      refine ⟨α, hα, fun ⟨t₁, ht₁_α, ht₁_S⟩ t ht_α => ?_⟩
      let α' := max |t₁.1 - t₀.1| |t.1 - t₀.1|
      have hα'_lt : α' < α := max_lt ht₁_α ht_α
      let J : Set ℝ := Set.Icc (max 0 (t₀.1 - α')) (min 1 (t₀.1 + α'))
      let toU : J → unitInterval := fun x =>
        ⟨x.1, (le_max_left _ _).trans x.2.1, x.2.2.trans (min_le_left _ _)⟩
      have hJ_le : ∀ x : J, |(toU x).1 - t₀.1| ≤ α' := fun x => by
        rw [abs_le]; constructor
        · linarith [(le_max_right 0 (t₀.1 - α')).trans x.2.1]
        · linarith [x.2.2.trans (min_le_right 1 (t₀.1 + α'))]
      have ht₁_J : t₁.1 ∈ J :=
        ⟨max_le t₁.2.1 (by linarith [(abs_le.mp (le_max_left |t₁.1 - t₀.1| |t.1 - t₀.1|)).1]),
         le_min t₁.2.2 (by linarith [(abs_le.mp (le_max_left |t₁.1 - t₀.1| |t.1 - t₀.1|)).2])⟩
      have ht_J : t.1 ∈ J :=
        ⟨max_le t.2.1 (by linarith [(abs_le.mp (le_max_right |t₁.1 - t₀.1| |t.1 - t₀.1|)).1]),
         le_min t.2.2 (by linarith [(abs_le.mp (le_max_right |t₁.1 - t₀.1| |t.1 - t₀.1|)).2])⟩
      have hW_mem_J : ∀ {z : ℂ} (hz : z ∈ ball z₀ ρ') (x : J),
          (z, Φ (rev (toU x), z)) ∈ ball (z₀, Φ (rev t₀, z₀)) δ := by
        intro z hz x
        have hlt_γ₁ : |(toU x).1 - t₀.1| < γ₁ :=
          (hJ_le x).trans_lt (hα'_lt.trans_le (min_le_left _ _))
        have hdz_γ₁ : dist z z₀ < γ₁ :=
          (mem_ball.mp hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hdz_δ : dist z z₀ < δ := (mem_ball.mp hz).trans_le (min_le_right _ _)
        have hdΦ : dist (Φ (rev (toU x), z)) (Φ (rev t₀, z₀)) < δ := by
          have h := hγ₁' (x := (toU x, z)) (by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using hlt_γ₁, hdz_γ₁⟩)
          exact h
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hdz_δ, hdΦ⟩
      have hbranch_eq : ∀ {z : ℂ} (hz : z ∈ ball z₀ ρ'),
          dist (liftVal t₁ z) (L₀ t₀).1 < ε₀ →
          ∀ x : J, liftVal (toU x) z = W (z, Φ (rev (toU x), z)) := by
        intro z hz hclose x
        have hzA : z ∈ A := hγ₃' ((mem_ball.mp hz).trans_le
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        obtain ⟨hz_ne, hl⟩ := hr₀_log z hzA.1 hzA.2
        let Lz := Classical.choose (hlift_ex z hzA.1 hzA.2)
        have hLz_proj := (Classical.choose_spec (hlift_ex z hzA.1 hzA.2)).2
        have hdz_ε : dist z z₀ < ε₀ :=
          (mem_ball.mp hz).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hW_eq_t₁ : W (z, Φ (rev t₁, z)) = liftVal t₁ z := by
          have hzA' : r₀ < ‖z‖ ∧ ‖z‖ < 1 := hzA
          have hv1 : liftVal t₁ z = (Lz t₁).1 := by dsimp only [liftVal]; rw [dite_eq_left hzA']
          have hpair : dist (z, (Lz t₁).1) (z₀, (L₀ t₀).1) < ε₀ := by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdz_ε, hv1 ▸ hclose⟩
          have hinv := hε₀_left hpair
          dsimp only at hinv
          rw [hLz_proj t₁] at hinv
          rw [hv1, hinv]
        have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
        have hcov := (hπ_cov z 0 hz_ne hl hE0).isCoveringMap_restrictPreimage
        let g₁ : J → {w : G z 0 // π z 0 w.1 ∈ (punctureSet V c₀ i₀ z 0)ᶜ} := fun y =>
          ⟨Lz (toU y), by
            rw [hLz_proj (toU y)]
            exact hΦ_avoids (rev (toU y)) z ((le_max_left _ _).trans hzA.1.le) hzA.2⟩
        let g₂ : J → {w : G z 0 // π z 0 w.1 ∈ (punctureSet V c₀ i₀ z 0)ᶜ} := fun y =>
          ⟨⟨W (z, Φ (rev (toU y), z)), ((hW_right _ (hW_mem_J hz y)).1).2.2⟩, by
            change π z 0 (W (z, Φ (rev (toU y), z))) ∈ _
            rw [(hW_right _ (hW_mem_J hz y)).2]
            exact hΦ_avoids (rev (toU y)) z ((le_max_left _ _).trans hzA.1.le) hzA.2⟩
        have htoU_cont : Continuous toU := continuous_induced_rng.mpr continuous_subtype_val
        have hg₁_cont : Continuous g₁ :=
          continuous_induced_rng.mpr (Lz.continuous.comp htoU_cont)
        have hΦ_J_cont : Continuous (fun y : J => (z, Φ (rev (toU y), z))) :=
          continuous_const.prodMk (hΦ_cont.comp_continuous
            ((hrev_cont.comp htoU_cont).prodMk continuous_const)
            fun y => ⟨mem_univ _, (le_max_left _ _).trans hzA.1.le, hzA.2⟩)
        have hg₂_cont : Continuous g₂ :=
          continuous_induced_rng.mpr (continuous_induced_rng.mpr
            (hW_diff.continuousOn.comp_continuous hΦ_J_cont fun y => hW_mem_J hz y))
        have hcomp_eq : (punctureSet V c₀ i₀ z 0)ᶜ.restrictPreimage (fun w : G z 0 => π z 0 w.1) ∘ g₁ =
            (punctureSet V c₀ i₀ z 0)ᶜ.restrictPreimage (fun w : G z 0 => π z 0 w.1) ∘ g₂ := by
          funext y; apply Subtype.ext
          change π z 0 (Lz (toU y)).1 = π z 0 (W (z, Φ (rev (toU y), z)))
          rw [hLz_proj (toU y), (hW_right _ (hW_mem_J hz y)).2]
        have hagree_t₁ : g₁ ⟨t₁.1, ht₁_J⟩ = g₂ ⟨t₁.1, ht₁_J⟩ := by
          have hzA' : r₀ < ‖z‖ ∧ ‖z‖ < 1 := hzA
          apply Subtype.ext; apply Subtype.ext
          change (Lz t₁).1 = W (z, Φ (rev t₁, z))
          rw [hW_eq_t₁]; dsimp only [liftVal]; rw [dite_eq_left hzA']
        have hg_eq := hcov.eq_of_comp_eq hg₁_cont hg₂_cont hcomp_eq ⟨t₁.1, ht₁_J⟩ hagree_t₁
        have hval := congrArg (fun f : J → _ => ((f x).1).1) hg_eq
        change (Lz (toU x)).1 = W (z, Φ (rev (toU x), z)) at hval
        have hzA' : r₀ < ‖z‖ ∧ ‖z‖ < 1 := hzA
        dsimp only [liftVal]; rw [dite_eq_left hzA']; exact hval
      have hclose_0 : dist (liftVal t₁ z₀) (L₀ t₀).1 < ε₀ := by
        have hv0 : liftVal t₁ z₀ = (L₀ t₁).1 := by
          dsimp only [liftVal]; rw [dite_eq_left ⟨hz₀_1, hz₀_2⟩]
        rw [hv0]
        exact (hγ₂' (show dist t₁ t₀ < γ₂ by
          simpa [Subtype.dist_eq, Real.dist_eq] using ht₁_α.trans_le (min_le_right _ _))).trans
          (half_lt_self hε₀)
      have hL₀_t_eq : (L₀ t).1 = W (z₀, Φ (rev t, z₀)) := by
        have h := hbranch_eq (mem_ball_self hρ') hclose_0 ⟨t.1, ht_J⟩
        have hv : liftVal t z₀ = (L₀ t).1 := by
          dsimp only [liftVal]; rw [dite_eq_left ⟨hz₀_1, hz₀_2⟩]
        rwa [show toU ⟨t.1, ht_J⟩ = t from Subtype.ext rfl, hv] at h
      have hdist_t₁_t₀ : dist (L₀ t₁).1 (L₀ t₀).1 < ε₀ / 2 :=
        hγ₂' (by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁_α.trans_le (min_le_right _ _))
      have hev_close : ∀ᶠ z in 𝓝 z₀, dist (liftVal t₁ z) (L₀ t₀).1 < ε₀ := by
        filter_upwards [ht₁_S.eventually (Metric.ball_mem_nhds (L₀ t₁).1 (half_pos hε₀))] with z hz
        calc dist (liftVal t₁ z) (L₀ t₀).1
            ≤ dist (liftVal t₁ z) (L₀ t₁).1 + dist (L₀ t₁).1 (L₀ t₀).1 := dist_triangle _ _ _
          _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (mem_ball.mp hz) hdist_t₁_t₀
          _ = ε₀ := add_halves ε₀
      have hev_eq : liftVal t =ᶠ[𝓝 z₀] fun z => W (z, Φ (rev t, z)) := by
        filter_upwards [Metric.ball_mem_nhds z₀ hρ', hev_close] with z hz hcl
        have h := hbranch_eq hz hcl ⟨t.1, ht_J⟩
        rwa [show toU ⟨t.1, ht_J⟩ = t from Subtype.ext rfl] at h
      change Tendsto (liftVal t) (𝓝 z₀) (𝓝 (L₀ t).1)
      rw [hL₀_t_eq]
      have hΦ_t_cont : ContinuousAt (fun z : ℂ => (z, Φ (rev t, z))) z₀ := by
        have hsub_open : IsOpen ((univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1}) :=
          isOpen_univ.prod ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))
        have hmem_sub : (rev t, z₀) ∈
            (univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1} :=
          ⟨mem_univ _, (le_max_left _ _).trans_lt hz₀_1, hz₀_2⟩
        have hsub_Φ : ((univ : Set unitInterval) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < 1}) ⊆
            (univ : Set unitInterval) ×ˢ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < 1} :=
          prod_mono Subset.rfl fun _ hz => ⟨hz.1.le, hz.2⟩
        have hcΦ := ((hΦ_cont.mono hsub_Φ).continuousAt (hsub_open.mem_nhds hmem_sub)).comp
          (continuousAt_const.prodMk continuousAt_id)
        exact continuousAt_id.prodMk hcΦ
      have hW_at : ContinuousAt W (z₀, Φ (rev t, z₀)) :=
        hW_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hW_mem_J (mem_ball_self hρ') ⟨t.1, ht_J⟩))
      exact (ContinuousAt.comp (g := W) (f := fun z => (z, Φ (rev t, z))) hW_at hΦ_t_cont).tendsto.congr' hev_eq.symm
    have hclopen : IsClopen S := by
      refine ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun t₀ ht₀ => ?_),
              Metric.isOpen_iff.mpr fun t₀ ht₀ => ?_⟩
      · obtain ⟨α, hα, hp'⟩ := hprop t₀
        refine ⟨α, hα, fun t ht htS => ht₀ (hp' ⟨t, by simpa [Subtype.dist_eq, Real.dist_eq] using ht, htS⟩ t₀ (by simp [hα]))⟩
      · obtain ⟨α, hα, hp'⟩ := hprop t₀
        exact ⟨α, hα, fun t ht => hp' ⟨t₀, by simp [hα], ht₀⟩ t (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)⟩
    have hS_univ : S = univ := hclopen.eq_univ ⟨0, h0_S⟩
    have h1_S : (1 : unitInterval) ∈ S := hS_univ ▸ mem_univ 1
    change ContinuousAt w z₀
    have heq_w : w =ᶠ[𝓝 z₀] liftVal 1 := Eventually.of_forall fun _ => rfl
    have hw0_eq : w z₀ = (L₀ 1).1 := by dsimp only [w]; rw [dite_eq_left ⟨hz₀_1, hz₀_2⟩]
    rw [ContinuousAt, hw0_eq]
    exact h1_S.congr' heq_w.symm
  have hw_diff : DifferentiableOn ℂ w {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} := by
    intro z₀ ⟨hz₀_1, hz₀_2⟩
    obtain ⟨hz₀, hl₀⟩ := hr₀_log z₀ hz₀_1 hz₀_2
    have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < s₀ := fun _ => by simp [hs₀]
    have hmem₀ : (z₀, w z₀) ∈ domZ := ⟨hz₀, hl₀, hw_mem z₀ hz₀_1 hz₀_2⟩
    have hder₀ : deriv (fun y => π z₀ 0 y) (w z₀) ≠ 0 :=
      hπ_deriv z₀ 0 hz₀ hl₀ hE0 _ (hw_mem z₀ hz₀_1 hz₀_2)
    obtain ⟨W, δ, hδ, hW_diff, _, _, hW_left⟩ :=
      exists_holo_inverse_branch hdom_z_open hmem₀ hπ_diff_z hder₀
    rw [hw_proj z₀ hz₀_1 hz₀_2] at hW_diff
    let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
    have hf_diff : DifferentiableAt ℂ f z₀ :=
      (det_diff (values_diff c₀).differentiableOn hu.diff).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_2))
    have hA_open : IsOpen {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hev : w =ᶠ[𝓝 z₀] fun z => W (z, f z) := by
      have htend : Tendsto (fun z => (z, w z)) (𝓝 z₀) (𝓝 (z₀, w z₀)) :=
        (continuousAt_id.prodMk (hw_cont z₀ hz₀_1 hz₀_2)).tendsto
      filter_upwards [htend.eventually hW_left, hA_open.mem_nhds ⟨hz₀_1, hz₀_2⟩] with z hz hzA
      change W (z, π z 0 (w z)) = w z at hz
      rw [hw_proj z hzA.1 hzA.2] at hz; exact hz.symm
    have hW_at : DifferentiableAt ℂ W (z₀, f z₀) :=
      hW_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact ((hW_at.comp z₀ (differentiableAt_id.prodMk hf_diff)).congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨{
    ψ := ψ
    r₀ := r₀
    hr₀ := hr₀_pos
    hr₀_lt := hr₀_lt
    s₀ := s₀
    hs₀ := hs₀
    hs₀_quarter := hs₀_q
    K₀ := K₀
    hK₀ := hK₀
    G := G
    π := π
    F := F_loc
    hF := fun ζ hζ => hs₀_4.symm ▸ (hF_loc ζ hζ).1
    hG_eq := fun ζ hζ => hs₀_4.symm ▸ (hF_loc ζ hζ).2.1
    hG_open := hG_open
    hG_zero := hG_zero
    hG_unit := hG_unit
    hG_conj := fun z E hz hl hE => (hG_conj_π z E hz hl hE).1
    hπ_diff := fun ζ hζ => (hF_loc ζ hζ).2.2
    hπ_deriv := hπ_deriv
    hπ_avoids := hπ_avoids
    hπ_cov := hπ_cov
    hπ_conj := fun z E hz hl hE => (hG_conj_π z E hz hl hE).2
    hπ_zero := hπ_zero
    hπ_pos := hπ_pos
    hπ_diff_z := hπ_diff_z
    hdom_z_open := hdom_z_open
    w := w
    hw_diff := hw_diff
    hw_mem := hw_mem
    hw_sym := hw_sym
    hw_proj := hw_proj
    hr₀_log := hr₀_log
  }⟩

/-- Convenience wrapper exporting `exists_holo_inverse_branch` for a `CoverFamily`. -/
theorem CoverFamily.local_inverse_branch {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {z₀ w₀ : ℂ}
    (hz₀ : z₀ ≠ 0) (hl₀ : |Real.log ‖z₀‖| < C.s₀) (hw₀ : w₀ ∈ C.G z₀ 0) :
    ∃ W : ℂ × ℂ → ℂ, ∃ δ > 0,
      DifferentiableOn ℂ W (ball (z₀, C.π z₀ 0 w₀) δ) ∧
      W (z₀, C.π z₀ 0 w₀) = w₀ ∧
      (∀ q ∈ ball (z₀, C.π z₀ 0 w₀) δ,
        (q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ W q ∈ C.G q.1 0) ∧ C.π q.1 0 (W q) = q.2) ∧
      ∀ᶠ q : ℂ × ℂ in 𝓝 (z₀, w₀), W (q.1, C.π q.1 0 q.2) = q.2 :=
  exists_holo_inverse_branch C.hdom_z_open ⟨hz₀, hl₀, hw₀⟩ C.hπ_diff_z
    (C.hπ_deriv z₀ 0 hz₀ hl₀ (fun _ => by simp [C.hs₀]) w₀ hw₀)

end FiberSetup