module

public import DegreeTools.CoverGlue
public import Boundary12.Closure
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Fiber geometry, parameter coordinates, overlap uniqueness for general
covering families, and uniform separation near `T × {0}` for Lemma 4.1. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber
open scoped ComplexConjugate Topology

namespace FiberSetup

/-! ### 1. Overlap uniqueness for general covering families -/

/-- General overlap uniqueness: on a polydisk `Ω = univ.pi (ball (c i) (r i))`
around a real center, two holomorphic covering families `(G₁, P₁)` and `(G₂, P₂)`
over the same punctured planes `(S_t)ᶜ` that share `P₁(t, 0) = P₂(t, 0)` and are
shifted-`Centered` on the real slice (`P_k(t, ·) - base t` centered) have
identical domains `G₁ t = G₂ t` and identical values `P₁(t, w) = P₂(t, w)`. -/
theorem overlap_unique_cover {d : ℕ} {c r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {S : (Fin d → ℂ) → Set ℂ} {G₁ G₂ : (Fin d → ℂ) → Set ℂ}
    {P₁ P₂ : (Fin d → ℂ) × ℂ → ℂ} {base : (Fin d → ℂ) → ℂ}
    (eF₁ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), U ≃ₜ G₁ t)
    (eF₂ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), U ≃ₜ G₂ t)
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
    (hcov₁ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      IsCoveringMapOn (fun w : G₁ t => P₁ (t, w.1)) (S t)ᶜ)
    (hcov₂ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      IsCoveringMapOn (fun w : G₂ t => P₂ (t, w.1)) (S t)ᶜ)
    (hmaps₁ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ∀ w ∈ G₁ t, P₁ (t, w) ∉ S t)
    (hmaps₂ : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), ∀ w ∈ G₂ t, P₂ (t, w) ∉ S t)
    (hP₁_deriv : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      ∀ w ∈ G₁ t, deriv (fun z => P₁ (t, z)) w ≠ 0)
    (hP₂_deriv : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      ∀ w ∈ G₂ t, deriv (fun z => P₂ (t, z)) w ≠ 0)
    (hP₁_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), P₁ (t, 0) = base t)
    (hP₂_zero : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)), P₂ (t, 0) = base t)
    (hreal : ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      (∀ i, (t i).im = 0) →
      G₁ t = U ∧ G₂ t = U ∧
      Centered ((· - base t) '' S t) (fun w => P₁ (t, w) - base t) ∧
      Centered ((· - base t) '' S t) (fun w => P₂ (t, w) - base t)) :
    ∀ t ∈ Set.univ.pi (fun i => ball (c i : ℂ) (r i)),
      G₁ t = G₂ t ∧ ∀ w ∈ G₁ t, P₁ (t, w) = P₂ (t, w) := by
  let Ω := Set.univ.pi fun i => ball (c i : ℂ) (r i)
  have hagree_ball : ∀ t ∈ Ω, ∀ w ∈ ball (0 : ℂ) ρ, P₁ (t, w) = P₂ (t, w) := by
    intro t ht w hw
    have hdiff : DifferentiableOn ℂ (fun t' => P₁ (t', w) - P₂ (t', w)) Ω :=
      (hP₁_diff w hw).sub (hP₂_diff w hw)
    have hkill : ∀ t' ∈ Ω, (∀ i, (t' i).im = 0) → P₁ (t', w) - P₂ (t', w) = 0 := by
      intro t' ht' him
      obtain ⟨hG₁U, _, hc₁, hc₂⟩ := hreal t' ht' him
      have hwU : w ∈ U := hG₁U ▸ hball₁ t' ht' hw
      have := hc₁.unique hc₂ hwU
      dsimp only at this
      exact sub_eq_zero.mpr (sub_left_inj.mp this)
    exact sub_eq_zero.mp (eq_zero_of_real_eq_zero d hr hdiff hkill t ht)
  have hone_side : ∀ {t} (ht : t ∈ Ω)
      {GA GB : Set ℂ} {PA PB : ℂ → ℂ}
      (eA : U ≃ₜ GA)
      (hGA_open : IsOpen GA) (hGB_open : IsOpen GB)
      (hGA_0 : (0 : ℂ) ∈ GA) (hGB_0 : (0 : ℂ) ∈ GB)
      (hbA : ball (0 : ℂ) ρ ⊆ GA) (hbB : ball (0 : ℂ) ρ ⊆ GB)
      (hPA_diff : DifferentiableOn ℂ PA GA) (hPB_diff : DifferentiableOn ℂ PB GB)
      (hcovB : IsCoveringMapOn (fun w : GB => PB w.1) (S t)ᶜ)
      (hPA_maps : ∀ w ∈ GA, PA w ∉ S t)
      (hPB_der : ∀ w ∈ GB, deriv PB w ≠ 0)
      (h0 : PA 0 = PB 0)
      (heq_ball : ∀ w ∈ ball (0 : ℂ) ρ, PA w = PB w),
      GA ⊆ GB ∧ ∀ w ∈ GA, PA w = PB w := by
    intro t ht GA GB PA PB eA hGA_open hGB_open hGA_0 hGB_0 hbA hbB
      hPA_diff hPB_diff hcovB hPA_maps hPB_der h0 heq_ball
    have : ContractibleSpace U := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    have : ContractibleSpace GA := eA.symm.contractibleSpace
    have : SimplyConnectedSpace GA := inferInstance
    have : LocallyPathConnectedSpace U := (convex_ball (0 : ℂ) 1).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace GA := eA.locallyPathConnectedSpace
    let fC : C(GA, ℂ) := ⟨fun w => PA w.1, continuousOn_iff_continuous_domRestrict.mp hPA_diff.continuousOn⟩
    obtain ⟨ψ, ⟨hψ0, hψl⟩, _⟩ := hcovB.existsUnique_continuousMap_lifts fC
      (a₀ := ⟨0, hGA_0⟩) (e₀ := ⟨0, hGB_0⟩) h0.symm (fun w => hPA_maps w.1 w.2)
    have hψ_ball : ∀ w (hw : w ∈ ball (0 : ℂ) ρ), (ψ ⟨w, hbA hw⟩).1 = w := by
      have : ContractibleSpace (ball (0 : ℂ) ρ) :=
        (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0, mem_ball_self hρ⟩
      have : SimplyConnectedSpace (ball (0 : ℂ) ρ) := inferInstance
      have : LocallyPathConnectedSpace (ball (0 : ℂ) ρ) :=
        (convex_ball (0 : ℂ) ρ).locallyPathConnectedSpace
      let fB : C(ball (0 : ℂ) ρ, ℂ) :=
        ⟨fun w => PA w.1, continuousOn_iff_continuous_domRestrict.mp (hPA_diff.mono hbA).continuousOn⟩
      let g₁ : C(ball (0 : ℂ) ρ, GB) :=
        ⟨fun w => ψ ⟨w.1, hbA w.2⟩,
          ψ.continuous.comp (continuous_subtype_val.subtype_mk (fun w => hbA w.2))⟩
      let g₂ : C(ball (0 : ℂ) ρ, GB) :=
        ⟨fun w => ⟨w.1, hbB w.2⟩, continuous_subtype_val.subtype_mk (fun w => hbB w.2)⟩
      obtain ⟨_, _, huniq⟩ := hcovB.existsUnique_continuousMap_lifts fB
        (a₀ := ⟨0, mem_ball_self hρ⟩) (e₀ := ⟨0, hGB_0⟩) h0.symm
        (fun w => hPA_maps w.1 (hbA w.2))
      have he1 : g₁ = g₂ := (huniq g₁ ⟨hψ0, by ext w; exact congrFun hψl ⟨w.1, hbA w.2⟩⟩).trans
        (huniq g₂ ⟨rfl, by ext w; exact (heq_ball w.1 w.2).symm⟩).symm
      intro w hw
      exact congrArg (fun u : GB => u.1) (congrFun (congrArg DFunLike.coe he1) ⟨w, hw⟩)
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
    have hGA_conn : IsPreconnected GA :=
      (isConnected_iff_connectedSpace.mpr (by
        have : ConnectedSpace U := (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩
          |> isConnected_iff_connectedSpace.mp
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
      refine ⟨(η : ℂ), hδV ⟨?_, Complex.ofReal_ne_zero.mpr hη.ne'⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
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
  intro t ht
  have h12 := hone_side ht (eF₁ t ht) (hG₁_open t ht) (hG₂_open t ht)
    (hG₁_zero t ht) (hG₂_zero t ht) (hball₁ t ht) (hball₂ t ht)
    (hP₁_w t ht) (hP₂_w t ht) (hcov₂ t ht) (hmaps₁ t ht) (hP₂_deriv t ht)
    ((hP₁_zero t ht).trans (hP₂_zero t ht).symm) (hagree_ball t ht)
  have h21 := hone_side ht (eF₂ t ht) (hG₂_open t ht) (hG₁_open t ht)
    (hG₂_zero t ht) (hG₁_zero t ht) (hball₂ t ht) (hball₁ t ht)
    (hP₂_w t ht) (hP₁_w t ht) (hcov₁ t ht) (hmaps₂ t ht) (hP₁_deriv t ht)
    ((hP₂_zero t ht).trans (hP₁_zero t ht).symm) (fun w hw => (hagree_ball t ht w hw).symm)
  exact ⟨Subset.antisymm h12.1 h21.1, h12.2⟩

/-- Shift of a `Centered` cover: `w ↦ p w + b` satisfies the `Cover` field with value `b` at `0`. -/
theorem Cover.add_const {S : Set ℂ} {p : ℂ → ℂ} (h : Cover S p) (b : ℂ) :
    Cover ((· + b) '' S) (fun w => p w + b) := by
  refine ⟨h.fin.image _, h.diff.add (differentiableOn_const b), ?_, ?_⟩
  · rintro w hw ⟨x, hx, heq⟩
    exact h.avoids w hw (add_right_cancel heq ▸ hx)
  · intro c r f z x hf hm hz hx he
    have hm' : ∀ y ∈ ball c r, f y - b ∉ S := fun y hy hmem =>
      hm y hy ⟨f y - b, hmem, sub_add_cancel _ _⟩
    obtain ⟨g, hg_diff, hg_maps, hg_z, hg_eq⟩ :=
      h.lift (hf.sub (differentiableOn_const b)) hm' hz hx
        (by dsimp only [Pi.sub_apply]; linear_combination he)
    exact ⟨g, hg_diff, hg_maps, hg_z, fun w hw => by
      have := hg_eq w hw; dsimp only [Pi.sub_apply] at this; linear_combination this⟩

/-! ### 2. Chart coordinates for `λ = (z, E)` near `T × {0}` -/

/-- Local complex parameter space `t = (τ, E_0, ..., E_{p-1}) ∈ Fin (1 + 2 * p) → ℂ`,
where `z(ζ, t) = ζ * exp (I * τ)` and `E(t)_i = (t_{1+2i}, t_{2+2i})`. -/
abbrev Param (p : ℕ) := Fin (1 + 2 * p) → ℂ

/-- The `z`-coordinate in the chart centered at `ζ ∈ T`. -/
def paramZ {p : ℕ} (ζ : ℂ) (t : Param p) : ℂ :=
  ζ * Complex.exp (Complex.I * t 0)

/-- The `E`-perturbation coordinate. -/
def paramE {p : ℕ} (t : Param p) (i : Fin p) : ℂ × ℂ :=
  (t ⟨1 + 2 * i.val, by omega⟩, t ⟨2 + 2 * i.val, by omega⟩)

theorem paramZ_zero {p : ℕ} (ζ : ℂ) : paramZ ζ (0 : Param p) = ζ := by
  simp [paramZ]

theorem paramE_zero {p : ℕ} (i : Fin p) : paramE (0 : Param p) i = (0, 0) := by
  simp [paramE]

theorem paramZ_diff {p : ℕ} (ζ : ℂ) : Differentiable ℂ (paramZ (p := p) ζ) := by
  unfold paramZ
  exact (differentiable_const ζ).mul (((differentiable_apply 0).const_mul Complex.I).cexp)

theorem paramE_fst_diff {p : ℕ} (i : Fin p) : Differentiable ℂ (fun t : Param p => (paramE t i).1) :=
  differentiable_apply _

theorem paramE_snd_diff {p : ℕ} (i : Fin p) : Differentiable ℂ (fun t : Param p => (paramE t i).2) :=
  differentiable_apply _

theorem paramZ_norm {p : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : Param p) :
    ‖paramZ ζ t‖ = Real.exp (-(t 0).im) := by
  unfold paramZ
  rw [norm_mul, hζ, one_mul, Complex.norm_exp]
  simp [Complex.mul_re]

theorem paramZ_star {p : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : Param p) :
    paramZ ζ (star t) = (conj (paramZ ζ t))⁻¹ := by
  unfold paramZ
  have hζ_inv : (conj ζ)⁻¹ = ζ := by
    have h1 : ζ * conj ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
    exact inv_eq_of_mul_eq_one_left h1
  rw [map_mul, mul_inv, hζ_inv, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Pi.star_apply, Complex.conj_I]

theorem paramZ_barCoord {p : ℕ} (ζ : ℂ) (t : Param p) :
    paramZ (conj ζ) (barCoord t) = conj (paramZ ζ t) := by
  unfold paramZ barCoord
  simp only [Fin.val_zero, ↓reduceIte, map_mul, ← Complex.exp_conj, Complex.conj_I]
  congr 1; ring_nf

theorem paramE_star {p : ℕ} (t : Param p) (i : Fin p) :
    paramE (star t) i = (conj (paramE t i).1, conj (paramE t i).2) := by
  simp [paramE, Pi.star_apply]

theorem paramE_barCoord {p : ℕ} (t : Param p) (i : Fin p) :
    paramE (barCoord t) i = (conj (paramE t i).1, conj (paramE t i).2) := by
  unfold paramE barCoord
  ext1 <;> simp

theorem paramZ_real_unit {p : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : Param p}
    (ht : (t 0).im = 0) : ‖paramZ ζ t‖ = 1 := by
  rw [paramZ_norm hζ, ht, neg_zero, Real.exp_zero]

/-- Shifted row `v_{i, (z, E)} = rows V i z + E i`. -/
def vRow {p : ℕ} (V : Fin p → PairR) (z : ℂ) (E : Fin p → ℂ × ℂ) (i : Fin p) : ℂ × ℂ :=
  ((rows V i z).1 + (E i).1, (rows V i z).2 + (E i).2)

/-- Base column `c_{(z, E)} = (v_{i₀, λ} · c₀(z))⁻¹ • c₀(z)`. -/
def cCol {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) : ℂ × ℂ :=
  (product (vRow V z E i₀) (values c₀ z))⁻¹ • values c₀ z

/-- Kernel direction `b_{(z, E)} = (-n_{i₀, λ}, d_{i₀, λ})`. -/
def bDir {p : ℕ} (V : Fin p → PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) : ℂ × ℂ :=
  (-(vRow V z E i₀).2, (vRow V z E i₀).1)

/-- Affine coordinate of a normalized column `u` with `v_{i₀, λ} · u = 1`:
`y = det c_λ u`, so `u = c_λ + y • b_λ`. -/
theorem coord_recon {v c u : ℂ × ℂ} (hc : product v c = 1) (hu : product v u = 1) :
    u = c + det c u • (-v.2, v.1) := by
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det, product] at hc hu ⊢
    linear_combination -u.1 * hc + c.1 * hu
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det, product] at hc hu ⊢
    linear_combination -u.2 * hc + c.2 * hu

theorem product_cCol_self {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {z : ℂ} {E : Fin p → ℂ × ℂ} (hne : product (vRow V z E i₀) (values c₀ z) ≠ 0) :
    product (vRow V z E i₀) (cCol V c₀ i₀ z E) = 1 := by
  unfold cCol product at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [hne]

theorem product_bDir_self {p : ℕ} (V : Fin p → PairR) (i₀ : Fin p) (z : ℂ)
    (E : Fin p → ℂ × ℂ) : product (vRow V z E i₀) (bDir V i₀ z E) = 0 := by
  unfold product bDir; ring

/-- The finite puncture `s_j(z, E) = -(v_{j, λ} · c_λ) / det(v_{i₀, λ}, v_{j, λ})`
in the affine coordinate `y` of `c_λ + y • b_λ`. -/
def puncture {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) (j : Fin p) : ℂ :=
  -(product (vRow V z E j) (cCol V c₀ i₀ z E)) / det (vRow V z E i₀) (vRow V z E j)

theorem product_affine_eq_zero_iff {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ j : Fin p}
    {z : ℂ} {E : Fin p → ℂ × ℂ} {y : ℂ}
    (hdet : det (vRow V z E i₀) (vRow V z E j) ≠ 0) :
    product (vRow V z E j) (cCol V c₀ i₀ z E + y • bDir V i₀ z E) = 0 ↔
      y = puncture V c₀ i₀ z E j := by
  have hlin : product (vRow V z E j) (cCol V c₀ i₀ z E + y • bDir V i₀ z E) =
      product (vRow V z E j) (cCol V c₀ i₀ z E) + y * det (vRow V z E i₀) (vRow V z E j) := by
    unfold product bDir det; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  rw [hlin]
  unfold puncture
  constructor
  · intro heq
    rw [eq_div_iff hdet]; linear_combination heq
  · intro heq
    rw [heq, div_mul_cancel₀ _ hdet]; ring

theorem puncture_distinct {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ j k : Fin p}
    {z : ℂ} {E : Fin p → ℂ × ℂ}
    (hc_ne : product (vRow V z E i₀) (values c₀ z) ≠ 0)
    (hdet_j : det (vRow V z E i₀) (vRow V z E j) ≠ 0)
    (hdet_k : det (vRow V z E i₀) (vRow V z E k) ≠ 0)
    (hdet_jk : det (vRow V z E j) (vRow V z E k) ≠ 0) :
    puncture V c₀ i₀ z E j ≠ puncture V c₀ i₀ z E k := by
  intro heq
  let y := puncture V c₀ i₀ z E j
  let u := cCol V c₀ i₀ z E + y • bDir V i₀ z E
  have hj : product (vRow V z E j) u = 0 := (product_affine_eq_zero_iff hdet_j).mpr rfl
  have hk : product (vRow V z E k) u = 0 := (product_affine_eq_zero_iff hdet_k).mpr heq
  have hi : product (vRow V z E i₀) u = 1 := by
    unfold u product
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 := product_cCol_self hc_ne
    have h2 := product_bDir_self V i₀ z E
    unfold product at h1 h2; linear_combination h1 + y * h2
  have hcol := det_product (vRow V z E j) (vRow V z E k) (vRow V z E i₀) u
  rw [hj, hk, hi, mul_one, mul_zero, mul_zero, sub_zero] at hcol
  exact hdet_jk hcol

theorem puncture_conj {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ j : Fin p}
    {z : ℂ} {E : Fin p → ℂ × ℂ} :
    puncture V c₀ i₀ (conj z) (fun i => (conj (E i).1, conj (E i).2)) j =
      conj (puncture V c₀ i₀ z E j) := by
  have hv : ∀ i, vRow V (conj z) (fun k => (conj (E k).1, conj (E k).2)) i =
      (conj (vRow V z E i).1, conj (vRow V z E i).2) := fun i => by
    simp [vRow, rows, values]
  unfold puncture cCol det product
  simp only [hv, values, atC_conj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    map_div₀, map_neg, map_add, map_mul, map_inv₀, map_sub]

/-- At `E = 0` and `c₀` Bézout for `V i₀`, the denominator `v_{i₀, (z, 0)} · c₀(z) = 1`. -/
theorem vRow_zero_cCol {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1) (z : ℂ) :
    cCol V c₀ i₀ z 0 = values c₀ z := by
  have hv : vRow V z 0 i₀ = values (V i₀) z := by simp [vRow, rows]
  unfold cCol; rw [hv, hc z, inv_one, one_smul]

/-- The finite set of punctures `S(z, E) = {s_j(z, E) | j ≠ i₀}`. -/
def punctureSet {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) : Set ℂ :=
  (fun j : {j : Fin p // j ≠ i₀} => puncture V c₀ i₀ z E j.1) '' univ

theorem punctureSet_finite {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) : (punctureSet V c₀ i₀ z E).Finite :=
  finite_univ.image _

theorem punctureSet_conj {p : ℕ} (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (z : ℂ) (E : Fin p → ℂ × ℂ) :
    conj '' punctureSet V c₀ i₀ z E =
      punctureSet V c₀ i₀ (conj z) (fun i => (conj (E i).1, conj (E i).2)) := by
  ext y; simp only [punctureSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, puncture_conj⟩
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, puncture_conj.symm⟩

/-- On a compact neighborhood of `T × {0}`, all denominators `v_{i₀, λ} · c₀(z)`,
all pairwise determinants `det(v_{i, λ}, v_{j, λ})` (`i ≠ j`), and all pairwise
puncture separations `|s_j(λ) - s_k(λ)|` (`j ≠ k`, `j, k ≠ i₀`) are uniformly
bounded away from `0`. -/
theorem uniform_separation {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    (hsep : Separated V) (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η₀ > 0,
      ∀ z : ℂ, |‖z‖ - 1| ≤ δ₀ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₀) →
        η₀ ≤ ‖product (vRow V z E i₀) (values c₀ z)‖ ∧
        (∀ i j, i ≠ j → η₀ ≤ ‖det (vRow V z E i) (vRow V z E j)‖) ∧
        (∀ j k, j ≠ k → j ≠ i₀ → k ≠ i₀ →
          η₀ ≤ ‖puncture V c₀ i₀ z E j - puncture V c₀ i₀ z E k‖) := by
  have hcont_c : Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
      product (vRow V q.1 q.2 i₀) (values c₀ q.1)) := by
    unfold product vRow rows values; fun_prop
  have hcont_d : ∀ i j, Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
      det (vRow V q.1 q.2 i) (vRow V q.1 q.2 j)) := fun i j => by
    unfold det vRow rows values; fun_prop
  let U_good : Set (ℂ × (Fin p → ℂ × ℂ)) :=
    {q | product (vRow V q.1 q.2 i₀) (values c₀ q.1) ≠ 0} ∩
    ⋂ (i : Fin p) (j : Fin p), ⋂ (_ : i ≠ j), {q | det (vRow V q.1 q.2 i) (vRow V q.1 q.2 j) ≠ 0}
  have hU_open : IsOpen U_good := by
    refine (isOpen_ne_fun hcont_c continuous_const).inter ?_
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (hcont_d i j) continuous_const
  have hK_sub : (T ×ˢ ({0} : Set (Fin p → ℂ × ℂ))) ⊆ U_good := by
    rintro ⟨z, E⟩ ⟨hz, rfl⟩
    refine ⟨?_, mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hij => ?_⟩
    · simp only [mem_ofPred_eq, vRow, rows, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero, hc z]
      exact one_ne_zero
    · change det (vRow V z 0 i) (vRow V z 0 j) ≠ 0
      have hi : vRow V z 0 i = rows V i z := by simp [vRow]
      have hj : vRow V z 0 j = rows V j z := by simp [vRow]
      rw [hi, hj]
      exact hsep i j hij z (mem_sphere_zero_iff_norm.mp hz)
  have hK_comp : IsCompact (T ×ˢ ({0} : Set (Fin p → ℂ × ℂ))) :=
    (isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton
  obtain ⟨δ, hδ, hth⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ₀ := min (δ / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
  let K₀ : Set (ℂ × (Fin p → ℂ × ℂ)) :=
    {z : ℂ | |‖z‖ - 1| ≤ δ₀} ×ˢ closedBall (0 : Fin p → ℂ × ℂ) δ₀
  have hK₀_sub : K₀ ⊆ U_good := by
    rintro ⟨z, E⟩ ⟨hz, hE⟩
    apply hth
    rw [mem_thickening_iff]
    let ζ : ℂ := if z = 0 then 1 else ((‖z‖ : ℂ)⁻¹) * z
    have hζT : ζ ∈ T := by
      rw [mem_sphere_zero_iff_norm]; unfold ζ
      split_ifs with h0
      · simp
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hdz : dist z ζ ≤ δ₀ := by
      rw [dist_eq_norm]; unfold ζ
      split_ifs with h0
      · subst h0; simpa [abs_of_nonneg] using hz
      · have heq : z - ((‖z‖ : ℂ)⁻¹) * z = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
          have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          push_cast; field_simp
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (norm_pos_iff.mpr h0), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
        exact hz
    refine ⟨(ζ, 0), ⟨hζT, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdz.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)),
      (mem_closedBall.mp hE).trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))⟩
  have hK₀_comp : IsCompact K₀ := by
    have hann : IsCompact {z : ℂ | |‖z‖ - 1| ≤ δ₀} := by
      refine (isCompact_closedBall (0 : ℂ) (1 + δ₀)).of_isClosed_subset
        (isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const) ?_
      intro z hz; rw [mem_closedBall_zero_iff]
      change |‖z‖ - 1| ≤ δ₀ at hz
      linarith [(abs_le.mp hz).2]
    exact hann.prod (isCompact_closedBall _ _)
  have hK₀_ne : K₀.Nonempty := ⟨(1, 0), by simp [K₀, hδ₀.le]⟩
  obtain ⟨q_c, hq_c, hmin_c⟩ := hK₀_comp.exists_isMinOn hK₀_ne hcont_c.norm.continuousOn
  have hη_c : 0 < ‖product (vRow V q_c.1 q_c.2 i₀) (values c₀ q_c.1)‖ :=
    norm_pos_iff.mpr (hK₀_sub hq_c).1
  have hdet_min : ∀ i j : Fin p, ∃ η > 0,
      i ≠ j → ∀ q ∈ K₀, η ≤ ‖det (vRow V q.1 q.2 i) (vRow V q.1 q.2 j)‖ := fun i j => by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => (h hij).elim⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hK₀_comp.exists_isMinOn hK₀_ne (hcont_d i j).norm.continuousOn
      have hne : det (vRow V q₀.1 q₀.2 i) (vRow V q₀.1 q₀.2 j) ≠ 0 := by
        have := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hK₀_sub hq₀).2 i) j) hij
        exact this
      exact ⟨‖det (vRow V q₀.1 q₀.2 i) (vRow V q₀.1 q₀.2 j)‖, norm_pos_iff.mpr hne,
        fun _ q hq => hmin hq⟩
  choose ηd hηd_pos hηd using hdet_min
  have hsep_min : ∀ j k : Fin p, ∃ η > 0,
      j ≠ k → j ≠ i₀ → k ≠ i₀ →
      ∀ q ∈ K₀, η ≤ ‖puncture V c₀ i₀ q.1 q.2 j - puncture V c₀ i₀ q.1 q.2 k‖ := fun j k => by
    by_cases hcond : j ≠ k ∧ j ≠ i₀ ∧ k ≠ i₀
    · obtain ⟨hjk, hji, hki⟩ := hcond
      have hcont_p : ∀ m, m ≠ i₀ → ContinuousOn (fun q : ℂ × (Fin p → ℂ × ℂ) =>
          puncture V c₀ i₀ q.1 q.2 m) K₀ := fun m hmi => by
        have hc_num : ContinuousOn (fun q : ℂ × (Fin p → ℂ × ℂ) =>
            -(product (vRow V q.1 q.2 m) (cCol V c₀ i₀ q.1 q.2))) K₀ := by
          refine (ContinuousOn.neg ?_)
          have h1 : Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
              product (vRow V q.1 q.2 m) (values c₀ q.1)) := by
            unfold product vRow rows values; fun_prop
          exact (h1.continuousOn.div hcont_c.continuousOn (fun q hq => (hK₀_sub hq).1)).congr
            fun q _ => by
              change product (vRow V q.1 q.2 m) (cCol V c₀ i₀ q.1 q.2) =
                product (vRow V q.1 q.2 m) (values c₀ q.1) /
                product (vRow V q.1 q.2 i₀) (values c₀ q.1)
              unfold cCol product; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        exact hc_num.div (hcont_d i₀ m).continuousOn fun q hq =>
          mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hK₀_sub hq).2 i₀) m) hmi.symm
      obtain ⟨q₀, hq₀, hmin⟩ := hK₀_comp.exists_isMinOn hK₀_ne
        ((hcont_p j hji).sub (hcont_p k hki)).norm
      have hne : puncture V c₀ i₀ q₀.1 q₀.2 j - puncture V c₀ i₀ q₀.1 q₀.2 k ≠ 0 :=
        sub_ne_zero.mpr (puncture_distinct (hK₀_sub hq₀).1
          (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hK₀_sub hq₀).2 i₀) j) hji.symm)
          (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hK₀_sub hq₀).2 i₀) k) hki.symm)
          (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hK₀_sub hq₀).2 j) k) hjk))
      exact ⟨‖puncture V c₀ i₀ q₀.1 q₀.2 j - puncture V c₀ i₀ q₀.1 q₀.2 k‖,
        norm_pos_iff.mpr hne, fun _ _ _ q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun h1 h2 h3 => (hcond ⟨h1, h2, h3⟩).elim⟩
  choose ηs hηs_pos hηs using hsep_min
  let all_vals : Finset ℝ :=
    insert ‖product (vRow V q_c.1 q_c.2 i₀) (values c₀ q_c.1)‖
      ((Finset.univ.biUnion fun i : Fin p => Finset.univ.image fun j : Fin p => ηd i j) ∪
       (Finset.univ.biUnion fun j : Fin p => Finset.univ.image fun k : Fin p => ηs j k))
  have hne_all : all_vals.Nonempty := Finset.insert_nonempty _ _
  let η₀ := all_vals.min' hne_all
  have hη₀_pos : 0 < η₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [all_vals, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image] at hx
    rcases hx with rfl | ⟨i, j, rfl⟩ | ⟨j, k, rfl⟩
    · exact hη_c
    · exact hηd_pos i j
    · exact hηs_pos j k
  refine ⟨δ₀, hδ₀, min_le_right _ _, η₀, hη₀_pos, fun z hz E hE => ?_⟩
  have hqK : (z, E) ∈ K₀ := ⟨hz, mem_closedBall_zero_iff.mpr (by
    rw [pi_norm_le_iff_of_nonneg hδ₀.le]; exact hE)⟩
  refine ⟨?_, fun i j hij => ?_, fun j k hjk hji hki => ?_⟩
  · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (hmin_c hqK)
  · refine (Finset.min'_le _ (ηd i j) ?_).trans (hηd i j hij (z, E) hqK)
    simp [all_vals]
  · refine (Finset.min'_le _ (ηs j k) ?_).trans (hηs j k hjk hji hki (z, E) hqK)
    simp [all_vals]

/-! ### 3. Real Laurent reference section and homotopy (Lemma 4.1, Step 1) -/

/-- A real Laurent polynomial `ψ(z) = ∑ k ∈ s, (c k : ℂ) * z ^ k`. -/
structure RealLaurent where
  support : Finset ℤ
  coeff : ℤ → ℝ

def RealLaurent.eval (ψ : RealLaurent) (z : ℂ) : ℂ :=
  ∑ k ∈ ψ.support, (ψ.coeff k : ℂ) * z ^ k

theorem RealLaurent.diff (ψ : RealLaurent) :
    DifferentiableOn ℂ ψ.eval {z : ℂ | z ≠ 0} := by
  unfold RealLaurent.eval
  intro z hz
  have hsum : ∀ (s : Finset ℤ), DifferentiableAt ℂ (fun w : ℂ => ∑ k ∈ s, (ψ.coeff k : ℂ) * w ^ k) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have : (fun w : ℂ => ∑ k ∈ insert a s, (ψ.coeff k : ℂ) * w ^ k) =
          fun w => (ψ.coeff a : ℂ) * w ^ a + ∑ k ∈ s, (ψ.coeff k : ℂ) * w ^ k := by
        ext w; exact Finset.sum_insert ha
      rw [this]
      exact ((differentiableAt_id.zpow (Or.inl hz)).const_mul _).add ih
  exact (hsum ψ.support).differentiableWithinAt

theorem RealLaurent.conj (ψ : RealLaurent) (z : ℂ) :
    ψ.eval (conj z) = conj (ψ.eval z) := by
  unfold RealLaurent.eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, map_zpow₀]

/-- Approximate a continuous conjugation-symmetric function `g` on the unit circle `T`
uniformly by a real Laurent polynomial `ψ`. -/
theorem approx_real_laurent {g : ℂ → ℂ} (hg_cont : ContinuousOn g T)
    (hg_sym : ∀ ζ ∈ T, conj (g (conj ζ)) = g ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : RealLaurent, ∀ ζ ∈ T, ‖ψ.eval ζ - g ζ‖ < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let gA : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => g (AddCircle.toCircle x),
      hg_cont.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        (fun x => (AddCircle.toCircle x).2)⟩
  have hmem : gA ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp_span, hp_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [dist_comm] at hp_dist
  have hp_sum : ∀ q ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))),
      ∃ (s : Finset ℤ) (c : ℤ → ℂ), ∀ x : AddCircle (2 * Real.pi),
      q x = ∑ k ∈ s, c k * fourier k x := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact ⟨{k}, fun _ => 1, fun x => by simp⟩
    | zero =>
      exact ⟨∅, fun _ => 0, fun x => by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, c₁, h₁⟩ := ih₁
      obtain ⟨s₂, c₂, h₂⟩ := ih₂
      classical
      let c : ℤ → ℂ := fun k => (if k ∈ s₁ then c₁ k else 0) + (if k ∈ s₂ then c₂ k else 0)
      refine ⟨s₁ ∪ s₂, c, fun x => ?_⟩
      change y₁ x + y₂ x = _
      rw [h₁ x, h₂ x]
      calc (∑ k ∈ s₁, c₁ k * fourier k x) + (∑ k ∈ s₂, c₂ k * fourier k x)
          = (∑ k ∈ s₁ ∪ s₂, (if k ∈ s₁ then c₁ k * fourier k x else 0)) +
            (∑ k ∈ s₁ ∪ s₂, (if k ∈ s₂ then c₂ k * fourier k x else 0)) := by
            congr 1
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr Finset.subset_union_left]
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr Finset.subset_union_right]
        _ = ∑ k ∈ s₁ ∪ s₂, c k * fourier k x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [c]; split_ifs <;> ring
    | smul a y _ ih =>
      obtain ⟨s, c, h⟩ := ih
      exact ⟨s, fun k => a * c k, fun x => by
        change a * y x = _; rw [h x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring⟩
  obtain ⟨s, c, hpc⟩ := hp_sum p hp_span
  have hP_val : ∀ z ∈ T, ‖(∑ k ∈ s, c k * z ^ k) - g z‖ < ε := by
    intro z hz
    let θz : ℝ := Complex.arg z
    let xz : AddCircle (2 * Real.pi) := (θz : AddCircle (2 * Real.pi))
    have hdist : dist (p xz) (gA xz) < ε :=
      (ContinuousMap.dist_apply_le_dist xz).trans_lt hp_dist
    have hexp_z : Complex.exp ((θz : ℂ) * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.mp hz, Complex.ofReal_one, one_mul] at this
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hfz : ∀ k : ℤ, fourier k xz = z ^ k := fun k => by
      change fourier k (θz : AddCircle (2 * Real.pi)) = z ^ k
      rw [fourier_coe_apply]
      rw [show 2 * ↑Real.pi * Complex.I * ↑k * ↑θz / ↑(2 * Real.pi) = (k : ℂ) * ((θz : ℂ) * Complex.I) by
        push_cast; field_simp]
      rw [Complex.exp_int_mul, hexp_z]
    have hgx : gA xz = g z := by
      change g (AddCircle.toCircle (θz : AddCircle (2 * Real.pi))) = g z
      have he : (AddCircle.toCircle (θz : AddCircle (2 * Real.pi)) : ℂ) = z := by
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
          div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
        exact hexp_z
      rw [he]
    rw [hpc xz, hgx] at hdist
    simpa [hfz, dist_eq_norm] using hdist
  let ψ : RealLaurent := ⟨s, fun k => (c k).re⟩
  refine ⟨ψ, fun ζ hζ => ?_⟩
  have hψ_avg : ψ.eval ζ = ((∑ k ∈ s, c k * ζ ^ k) + conj (∑ k ∈ s, c k * (conj ζ) ^ k)) / 2 := by
    unfold RealLaurent.eval
    rw [map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_zpow₀, Complex.conj_conj]
    have hre : (c k + conj (c k)) / 2 = ((c k).re : ℂ) := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
    rw [← add_mul, show (c k + conj (c k)) * ζ ^ k / 2 = ((c k + conj (c k)) / 2) * ζ ^ k by ring,
      hre]
  rw [hψ_avg]
  have h1 := hP_val ζ hζ
  have h2 := hP_val (conj ζ) (by simpa [mem_sphere_zero_iff_norm] using mem_sphere_zero_iff_norm.mp hζ)
  have h2' : ‖conj (∑ k ∈ s, c k * (conj ζ) ^ k) - g ζ‖ < ε := by
    rw [← hg_sym ζ hζ, ← map_sub, Complex.norm_conj]; exact h2
  have heq : ((∑ k ∈ s, c k * ζ ^ k) + conj (∑ k ∈ s, c k * (conj ζ) ^ k)) / 2 - g ζ =
      (((∑ k ∈ s, c k * ζ ^ k) - g ζ) + (conj (∑ k ∈ s, c k * (conj ζ) ^ k) - g ζ)) / 2 := by ring
  rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith [norm_add_le ((∑ k ∈ s, c k * ζ ^ k) - g ζ) (conj (∑ k ∈ s, c k * (conj ζ) ^ k) - g ζ)]

/-- Conjugation-symmetric tent shift transporting punctures `a j` to `b j`. -/
def radialTentShift {m : ℕ} (a b : Fin m → ℂ) (δ : ℝ) (y : ℂ) : ℂ :=
  y + ∑ j : Fin m, (tent (a j) δ y : ℂ) * (b j - a j)

theorem radialTentShift_inj {m : ℕ} {a b : Fin m → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hmove : ∀ j, ‖b j - a j‖ ≤ δ / (2 * ((m : ℝ) + 1))) :
    Function.Injective (radialTentShift a b δ) := by
  intro y₁ y₂ heq
  have hlip : ‖(∑ j : Fin m, (tent (a j) δ y₁ : ℂ) * (b j - a j)) -
      (∑ j : Fin m, (tent (a j) δ y₂ : ℂ) * (b j - a j))‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin m, ((tent (a j) δ y₁ : ℂ) * (b j - a j) - (tent (a j) δ y₂ : ℂ) * (b j - a j))‖
        ≤ ∑ j : Fin m, ‖((tent (a j) δ y₁ : ℂ) - (tent (a j) δ y₂ : ℂ)) * (b j - a j)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by ring_nf))
      _ ≤ ∑ _j : Fin m, (‖y₁ - y₂‖ / δ) * (δ / (2 * ((m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (tent_lipschitz (a j) hδ y₁ y₂) (hmove j) (norm_nonneg _) (by positivity)
      _ = ((m : ℝ) / (2 * ((m : ℝ) + 1))) * ‖y₁ - y₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : δ ≠ 0 := hδ.ne'; field_simp
      _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdiff : y₁ - y₂ = -((∑ j : Fin m, (tent (a j) δ y₁ : ℂ) * (b j - a j)) -
      (∑ j : Fin m, (tent (a j) δ y₂ : ℂ) * (b j - a j))) := by
    unfold radialTentShift at heq; linear_combination heq
  have hle : ‖y₁ - y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ :=
    calc ‖y₁ - y₂‖
        = ‖(∑ j : Fin m, (tent (a j) δ y₁ : ℂ) * (b j - a j)) -
           (∑ j : Fin m, (tent (a j) δ y₂ : ℂ) * (b j - a j))‖ := by rw [hdiff, norm_neg]
      _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := hlip
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y₁ - y₂)]))

/-- Lemma 4.1 Step 1: Existence of a real Laurent reference section `ψ` avoiding
all punctures near `T × {0}`, together with a real continuous homotopy on an inner
annulus from `f(z) = det (c₀ z) (u z)` to `ψ(z)` avoiding `S(z, 0)`. -/
theorem exists_ref_section {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {δ₀ η₀ : ℝ} (hδ₀ : 0 < δ₀) (hη₀ : 0 < η₀)
    (hsep_unif : ∀ z : ℂ, |‖z‖ - 1| ≤ δ₀ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₀) →
      η₀ ≤ ‖product (vRow V z E i₀) (values c₀ z)‖ ∧
      (∀ i j, i ≠ j → η₀ ≤ ‖det (vRow V z E i) (vRow V z E j)‖) ∧
      (∀ j k, j ≠ k → j ≠ i₀ → k ≠ i₀ →
        η₀ ≤ ‖puncture V c₀ i₀ z E j - puncture V c₀ i₀ z E k‖))
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (hδ₀_half : δ₀ ≤ 1 / 2) {u : Row} (hu : Normalized (rows V) u i₀) :
    ∃ (ψ : RealLaurent) (r₁ δ₁ : ℝ),
      0 < r₁ ∧ r₁ < 1 ∧ 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      (∀ z : ℂ, |‖z‖ - 1| ≤ δ₁ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₁) →
        ψ.eval z ∉ punctureSet V c₀ i₀ z E) ∧
      ∃ Φ : unitInterval × ℂ → ℂ,
        ContinuousOn Φ (univ ×ˢ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < 1}) ∧
        (∀ z, r₁ ≤ ‖z‖ → ‖z‖ < 1 → Φ (0, z) = det (values c₀ z) (u z)) ∧
        (∀ z, r₁ ≤ ‖z‖ → ‖z‖ < 1 → Φ (1, z) = ψ.eval z) ∧
        (∀ s : unitInterval, ∀ z, r₁ ≤ ‖z‖ → ‖z‖ < 1 →
          Φ (s, z) ∉ punctureSet V c₀ i₀ z 0) ∧
        (∀ s : unitInterval, ∀ z, r₁ ≤ ‖z‖ → ‖z‖ < 1 →
          Φ (s, conj z) = conj (Φ (s, z))) := by
  let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
  have hf_diff : DifferentiableOn ℂ f D :=
    det_diff (values_diff c₀).differentiableOn hu.diff
  have hf_sym : ∀ z ∈ D, f (conj z) = conj (f z) := fun z hz => by
    simp [f, det, values, hu.symm z hz]
  have hf_avoids : ∀ z ∈ D, |‖z‖ - 1| ≤ δ₀ → f z ∉ punctureSet V c₀ i₀ z 0 := by
    rintro z hz hza ⟨j, _, heq⟩
    have hv_z : ∀ k, vRow V z 0 k = rows V k z := fun k => by simp [vRow]
    have hdet_j : det (vRow V z 0 i₀) (vRow V z 0 j.1) ≠ 0 := by
      have := (hsep_unif z hza 0 (fun _ => by simp [hδ₀.le])).2.1 i₀ j.1 j.2.symm
      exact norm_pos_iff.mp (hη₀.trans_le this)
    have hrec : u z = cCol V c₀ i₀ z 0 + f z • bDir V i₀ z 0 := by
      rw [vRow_zero_cCol hc z]; unfold bDir; rw [hv_z i₀]
      exact coord_recon (hc z) (hu.one z hz)
    have hprod0 : product (vRow V z 0 j.1) (u z) = 0 := by
      rw [hrec]; exact (product_affine_eq_zero_iff hdet_j).mpr heq.symm
    rw [hv_z j.1] at hprod0
    exact hu.ne j.1 z hz hprod0
  let K₁ : Set ℂ := {z : ℂ | |‖z‖ - 1| ≤ δ₀}
  have hK₁_comp : IsCompact K₁ := by
    refine (isCompact_closedBall (0 : ℂ) (1 + δ₀)).of_isClosed_subset
      (isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const) ?_
    intro z hz; rw [mem_closedBall_zero_iff]; change |‖z‖ - 1| ≤ δ₀ at hz
    linarith [(abs_le.mp hz).2]
  have hp_cont : ∀ j : Fin p, j ≠ i₀ → ContinuousOn (fun z => puncture V c₀ i₀ z 0 j) K₁ :=
    fun j hj => by
      have h1 : ContinuousOn (fun z => -(product (vRow V z 0 j) (values c₀ z))) K₁ := by
        unfold product vRow rows values; fun_prop
      have h2 : ContinuousOn (fun z => det (vRow V z 0 i₀) (vRow V z 0 j)) K₁ := by
        unfold det vRow rows values; fun_prop
      exact (h1.div h2 fun z hz => norm_pos_iff.mp (hη₀.trans_le
        ((hsep_unif z hz 0 (fun _ => by simp [hδ₀.le])).2.1 i₀ j hj.symm))).congr
        fun z _ => by
          change puncture V c₀ i₀ z 0 j =
            -(product (vRow V z 0 j) (values c₀ z)) / det (vRow V z 0 i₀) (vRow V z 0 j)
          unfold puncture; rw [vRow_zero_cCol hc z]
  let ε_move : ℝ := η₀ / (2 * ((p : ℝ) + 1))
  have hε_move : 0 < ε_move := by positivity
  have huc : ∀ j : Fin p, ∃ ρ > 0, j ≠ i₀ → ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₁,
      ‖z₁ - z₂‖ ≤ ρ → ‖puncture V c₀ i₀ z₁ 0 j - puncture V c₀ i₀ z₂ 0 j‖ ≤ ε_move := by
    intro j
    by_cases hj : j ≠ i₀
    · obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.mp
        (hK₁_comp.uniformContinuousOn_of_continuous (hp_cont j hj)) ε_move hε_move
      refine ⟨ρ / 2, half_pos hρ, fun _ z₁ hz₁ z₂ hz₂ hd => ?_⟩
      exact (by
        have := hρ' z₁ hz₁ z₂ hz₂ (by rw [dist_eq_norm]; exact hd.trans_lt (half_lt_self hρ))
        rw [dist_eq_norm] at this
        exact this.le)
    · exact ⟨1, one_pos, fun h => (hj h).elim⟩
  choose ρj hρj_pos hρj using huc
  let ρ_set : Finset ℝ := insert (min (δ₀ / 2) (1 / 4)) (Finset.univ.image ρj)
  let ρ₀ : ℝ := ρ_set.min' (Finset.insert_nonempty _ _)
  have hρ₀_pos : 0 < ρ₀ := by
    rw [Finset.lt_min'_iff]; intro x hx
    simp only [ρ_set, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨j, rfl⟩
    · exact lt_min (half_pos hδ₀) (by norm_num)
    · exact hρj_pos j
  have hρ₀_δ : ρ₀ ≤ δ₀ / 2 := (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hρ₀_q : ρ₀ ≤ 1 / 4 := (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
  have hρ₀_move : ∀ j : Fin p, j ≠ i₀ → ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₁,
      ‖z₁ - z₂‖ ≤ ρ₀ → ‖puncture V c₀ i₀ z₁ 0 j - puncture V c₀ i₀ z₂ 0 j‖ ≤ ε_move :=
    fun j hj z₁ hz₁ z₂ hz₂ hd => hρj j hj z₁ hz₁ z₂ hz₂ (hd.trans
      (Finset.min'_le _ (ρj j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
  let r_star : ℝ := 1 - ρ₀
  have hr_star_pos : 0 < r_star := by linarith
  have hr_star_lt : r_star < 1 := by linarith
  let punc : ℂ → Fin p → ℂ := fun z j => if j = i₀ then 0 else puncture V c₀ i₀ z 0 j
  let shiftAt : ℂ → ℂ → ℂ → ℂ := fun z₁ z₂ y =>
    y + ∑ j : Fin p, (if j = i₀ then 0 else (tent (puncture V c₀ i₀ z₁ 0 j) η₀ y : ℂ) *
      (puncture V c₀ i₀ z₂ 0 j - puncture V c₀ i₀ z₁ 0 j))
  have hshift_eq : ∀ z₁ z₂ y, shiftAt z₁ z₂ y = radialTentShift (punc z₁) (punc z₂) η₀ y := by
    intro z₁ z₂ y; unfold shiftAt radialTentShift punc
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hshift_inj : ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₁, ‖z₁ - z₂‖ ≤ ρ₀ →
      Function.Injective (shiftAt z₁ z₂) := by
    intro z₁ hz₁ z₂ hz₂ hd
    have heq : shiftAt z₁ z₂ = radialTentShift (punc z₁) (punc z₂) η₀ := funext (hshift_eq z₁ z₂)
    rw [heq]; apply radialTentShift_inj hη₀
    intro j; unfold punc; split_ifs with hji
    · simp; positivity
    · rw [norm_sub_rev]; exact hρ₀_move j hji z₁ hz₁ z₂ hz₂ hd
  have hshift_at : ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₁, ∀ j : Fin p, j ≠ i₀ →
      shiftAt z₁ z₂ (puncture V c₀ i₀ z₁ 0 j) = puncture V c₀ i₀ z₂ 0 j := by
    intro z₁ hz₁ z₂ hz₂ j hj
    unfold shiftAt; rw [Finset.sum_eq_single j]
    · simp [hj, tent_self]
    · intro k _ hkj; split_ifs with hki
      · rfl
      · rw [tent_eq_zero _ hη₀ ((hsep_unif z₁ hz₁ 0 (fun _ => by simp [hδ₀.le])).2.2 j k hkj.symm hj hki)]
        simp
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hshift_conj : ∀ z₁ z₂ y, conj (shiftAt z₁ z₂ y) = shiftAt (conj z₁) (conj z₂) (conj y) := by
    intro z₁ z₂ y; unfold shiftAt; rw [map_add, map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hji
    · simp
    · rw [map_mul, Complex.conj_ofReal, map_sub]
      have hp1 : conj (puncture V c₀ i₀ z₁ 0 j) = puncture V c₀ i₀ (conj z₁) 0 j := by
        have := (puncture_conj (V := V) (c₀ := c₀) (i₀ := i₀) (j := j) (z := z₁) (E := 0)).symm
        simpa only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero,
          show (fun _ : Fin p => ((0 : ℂ), (0 : ℂ))) = (0 : Fin p → ℂ × ℂ) from rfl] using this
      have hp2 : conj (puncture V c₀ i₀ z₂ 0 j) = puncture V c₀ i₀ (conj z₂) 0 j := by
        have := (puncture_conj (V := V) (c₀ := c₀) (i₀ := i₀) (j := j) (z := z₂) (E := 0)).symm
        simpa only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero,
          show (fun _ : Fin p => ((0 : ℂ), (0 : ℂ))) = (0 : Fin p → ℂ × ℂ) from rfl] using this
      rw [hp1, hp2]; congr 2; unfold tent; congr 2
      rw [show conj y - puncture V c₀ i₀ (conj z₁) 0 j = conj (y - puncture V c₀ i₀ z₁ 0 j) by
        rw [map_sub, hp1], Complex.norm_conj]
  have hshift_cont : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => shiftAt q.1.1 q.1.2 q.2)
      ((K₁ ×ˢ K₁) ×ˢ univ) := by
    unfold shiftAt
    have hsum : ∀ (s : Finset (Fin p)),
        ContinuousOn (fun q : (ℂ × ℂ) × ℂ => ∑ j ∈ s,
          (if j = i₀ then 0 else (tent (puncture V c₀ i₀ q.1.1 0 j) η₀ q.2 : ℂ) *
            (puncture V c₀ i₀ q.1.2 0 j - puncture V c₀ i₀ q.1.1 0 j))) ((K₁ ×ˢ K₁) ×ˢ univ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have hterm : ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
            if a = i₀ then 0 else (tent (puncture V c₀ i₀ q.1.1 0 a) η₀ q.2 : ℂ) *
              (puncture V c₀ i₀ q.1.2 0 a - puncture V c₀ i₀ q.1.1 0 a)) ((K₁ ×ˢ K₁) ×ˢ univ) := by
          split_ifs with ha0
          · exact continuousOn_const
          · have h1 := (hp_cont a ha0).comp (continuous_fst.comp continuous_fst).continuousOn
              (fun (q : (ℂ × ℂ) × ℂ) (hq : q ∈ (K₁ ×ˢ K₁) ×ˢ univ) => hq.1.1)
            have h2 := (hp_cont a ha0).comp (continuous_snd.comp continuous_fst).continuousOn
              (fun (q : (ℂ × ℂ) × ℂ) (hq : q ∈ (K₁ ×ˢ K₁) ×ˢ univ) => hq.1.2)
            have htent : ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
                (tent (puncture V c₀ i₀ q.1.1 0 a) η₀ q.2 : ℂ)) ((K₁ ×ˢ K₁) ×ˢ univ) := by
              unfold tent
              exact Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_const.sup (continuousOn_const.sub
                  ((continuous_snd.continuousOn.sub h1).norm.div_const η₀))) (fun _ _ => mem_univ _)
            exact htent.mul (h2.sub h1)
        exact (hterm.add ih).congr fun q _ => Finset.sum_insert ha
    exact continuous_snd.continuousOn.add (hsum Finset.univ)
  let projR : ℂ → ℂ := fun z => ((r_star / ‖z‖ : ℝ) : ℂ) * z
  let A_star : Set ℂ := {z : ℂ | r_star ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hA_K₁ : A_star ⊆ K₁ := fun (z : ℂ) (hz : z ∈ A_star) => by
    change |‖z‖ - 1| ≤ δ₀; rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have hproj_norm : ∀ z ∈ A_star, ‖projR z‖ = r_star := fun z hz => by
    have hzn : 0 < ‖z‖ := hr_star_pos.trans_le hz.1
    unfold projR; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hzn.ne']
  have hproj_K₁ : ∀ z ∈ A_star, projR z ∈ K₁ := fun z hz => by
    change |‖projR z‖ - 1| ≤ δ₀; rw [hproj_norm z hz, abs_le]; constructor <;> linarith
  have hproj_dist : ∀ z ∈ A_star, ‖z - projR z‖ ≤ ρ₀ := fun z hz => by
    have hzn : 0 < ‖z‖ := hr_star_pos.trans_le hz.1
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
    have heq : z - projR z = (((‖z‖ - r_star) / ‖z‖ : ℝ) : ℂ) * z := by
      unfold projR; push_cast; field_simp
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith [hz.1]) hzn.le),
      div_mul_cancel₀ _ hzn.ne']
    linarith [hz.2]
  have hproj_cont : ContinuousOn projR A_star :=
    (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.div continuous_norm.continuousOn fun (z : ℂ) (hz : z ∈ A_star) =>
        (hr_star_pos.trans_le hz.1).ne') (fun _ _ => mem_univ _)).mul continuous_id.continuousOn
  have hproj_conj : ∀ z, projR (conj z) = conj (projR z) := fun z => by simp [projR]
  let g : ℂ → ℂ := fun z => shiftAt (projR z) z (f (projR z))
  have hg_cont : ContinuousOn g A_star :=
    hshift_cont.comp ((hproj_cont.prodMk continuous_id.continuousOn).prodMk
      (hf_diff.continuousOn.comp hproj_cont fun z hz => by
        rw [zero_disk, hproj_norm z hz]; exact hr_star_lt))
      (fun (z : ℂ) (hz : z ∈ A_star) => ⟨⟨hproj_K₁ z hz, hA_K₁ hz⟩, mem_univ _⟩)
  have hg_sym : ∀ z ∈ A_star, conj (g (conj z)) = g z := fun z hz => by
    dsimp only [g]
    rw [hshift_conj, hproj_conj, Complex.conj_conj, Complex.conj_conj]
    have hD : projR z ∈ D := by rw [zero_disk, hproj_norm z hz]; exact hr_star_lt
    rw [hf_sym _ hD, Complex.conj_conj]
  have hg_avoids : ∀ z ∈ A_star, g z ∉ punctureSet V c₀ i₀ z 0 := by
    rintro z hz ⟨j, _, heq⟩
    have h1 := hshift_at (projR z) (hproj_K₁ z hz) z (hA_K₁ hz) j.1 j.2
    have h2 := hshift_inj (projR z) (hproj_K₁ z hz) z (hA_K₁ hz)
      (by rw [norm_sub_rev]; exact hproj_dist z hz) (h1.trans heq)
    exact hf_avoids (projR z) (by rw [zero_disk, hproj_norm z hz]; exact hr_star_lt) (hproj_K₁ z hz)
      ⟨j, mem_univ j, h2⟩
  have hd_min : ∃ d_min > 0, ∀ ζ ∈ T, ∀ j : Fin p, j ≠ i₀ →
      d_min ≤ ‖g ζ - puncture V c₀ i₀ ζ 0 j‖ := by
    have hT_sub : T ⊆ A_star := fun ζ hζ => by
      have := mem_sphere_zero_iff_norm.mp hζ; exact ⟨by linarith, this.le⟩
    have hper : ∀ j : Fin p, ∃ d > 0, j ≠ i₀ → ∀ ζ ∈ T,
        d ≤ ‖g ζ - puncture V c₀ i₀ ζ 0 j‖ := fun j => by
      by_cases hj : j ≠ i₀
      · obtain ⟨ζ₀, hζ₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
          (((hg_cont.mono hT_sub).sub ((hp_cont j hj).mono (hT_sub.trans hA_K₁))).norm)
        have hne : g ζ₀ - puncture V c₀ i₀ ζ₀ 0 j ≠ 0 :=
          sub_ne_zero.mpr fun heq => hg_avoids ζ₀ (hT_sub hζ₀) ⟨⟨j, hj⟩, mem_univ _, heq.symm⟩
        exact ⟨‖g ζ₀ - puncture V c₀ i₀ ζ₀ 0 j‖, norm_pos_iff.mpr hne, fun _ ζ hζ => hmin hζ⟩
      · exact ⟨1, one_pos, fun h => (hj h).elim⟩
    choose dj hdj_pos hdj using hper
    let dset : Finset ℝ := insert 1 (Finset.univ.image dj)
    refine ⟨dset.min' (Finset.insert_nonempty _ _), ?_, fun ζ hζ j hj => ?_⟩
    · change 0 < dset.min' (Finset.insert_nonempty _ _)
      rw [Finset.lt_min'_iff]; intro x hx
      simp only [dset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact one_pos
      · exact hdj_pos j
    · exact (Finset.min'_le _ (dj j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).trans
        (hdj j hj ζ hζ)
  obtain ⟨d_min, hd_min_pos, hd_min_le⟩ := hd_min
  obtain ⟨ψ, hψ_approx⟩ := approx_real_laurent
    (hg_cont.mono fun ζ hζ => ⟨by linarith [mem_sphere_zero_iff_norm.mp hζ],
      (mem_sphere_zero_iff_norm.mp hζ).le⟩)
    (fun ζ hζ => hg_sym ζ ⟨by linarith [mem_sphere_zero_iff_norm.mp hζ],
      (mem_sphere_zero_iff_norm.mp hζ).le⟩) (by positivity : 0 < d_min / 4)
  -- Use compactness of `T × {0}` to get `δ₁ > 0` for `ψ` avoiding `S(z, E)` and segment avoiding `S(z, 0)`.
  let K₀ : Set (ℂ × (Fin p → ℂ × ℂ)) := K₁ ×ˢ closedBall (0 : Fin p → ℂ × ℂ) δ₀
  have hK₀_comp : IsCompact K₀ := hK₁_comp.prod (isCompact_closedBall _ _)
  have hp_cont_q : ∀ j : Fin p, j ≠ i₀ →
      ContinuousOn (fun q : ℂ × (Fin p → ℂ × ℂ) => puncture V c₀ i₀ q.1 q.2 j) K₀ := fun j hj => by
    have h1 : Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
        product (vRow V q.1 q.2 j) (values c₀ q.1)) := by unfold product vRow rows values; fun_prop
    have hc_c : Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
        product (vRow V q.1 q.2 i₀) (values c₀ q.1)) := by unfold product vRow rows values; fun_prop
    have h2 : Continuous (fun q : ℂ × (Fin p → ℂ × ℂ) =>
        det (vRow V q.1 q.2 i₀) (vRow V q.1 q.2 j)) := by unfold det vRow rows values; fun_prop
    have hc_num : ContinuousOn (fun q : ℂ × (Fin p → ℂ × ℂ) =>
        -(product (vRow V q.1 q.2 j) (cCol V c₀ i₀ q.1 q.2))) K₀ :=
      ((h1.continuousOn.div hc_c.continuousOn fun (q : ℂ × (Fin p → ℂ × ℂ)) (hq : q ∈ K₀) =>
        norm_pos_iff.mp (hη₀.trans_le
          (hsep_unif q.1 hq.1 q.2 (fun i => by
            have := mem_closedBall_zero_iff.mp hq.2; exact (norm_le_pi_norm q.2 i).trans this)).1)).neg).congr
        fun q _ => by
          change -(product (vRow V q.1 q.2 j) (cCol V c₀ i₀ q.1 q.2)) =
            -(product (vRow V q.1 q.2 j) (values c₀ q.1) /
              product (vRow V q.1 q.2 i₀) (values c₀ q.1))
          congr 1; unfold cCol product; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    exact hc_num.div h2.continuousOn fun (q : ℂ × (Fin p → ℂ × ℂ)) (hq : q ∈ K₀) =>
      norm_pos_iff.mp (hη₀.trans_le
        ((hsep_unif q.1 hq.1 q.2 (fun i => by
          have := mem_closedBall_zero_iff.mp hq.2; exact (norm_le_pi_norm q.2 i).trans this)).2.1 i₀ j hj.symm))
  have hψ_cont_K₁ : ContinuousOn ψ.eval K₁ := ψ.diff.continuousOn.mono fun (z : ℂ) (hz : z ∈ K₁) => by
    intro h0; subst h0; simp [K₁] at hz; linarith
  have hδ₁_ex : ∃ δ₁ > 0, δ₁ ≤ ρ₀ ∧
      (∀ z : ℂ, |‖z‖ - 1| ≤ δ₁ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₁) →
        ψ.eval z ∉ punctureSet V c₀ i₀ z E) ∧
      (∀ z ∈ A_star, 1 - δ₁ ≤ ‖z‖ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ((1 - t : ℝ) : ℂ) * g z + (t : ℂ) * ψ.eval z ∉ punctureSet V c₀ i₀ z 0) := by
    have hψ_gap : ∀ ζ ∈ T, ∀ j : Fin p, j ≠ i₀ →
        3 * d_min / 4 ≤ ‖ψ.eval ζ - puncture V c₀ i₀ ζ 0 j‖ := fun ζ hζ j hj => by
      have h1 := hd_min_le ζ hζ j hj
      have h2 := hψ_approx ζ hζ
      have htr := norm_sub_norm_le (g ζ - puncture V c₀ i₀ ζ 0 j) (g ζ - ψ.eval ζ)
      rw [show (g ζ - puncture V c₀ i₀ ζ 0 j) - (g ζ - ψ.eval ζ) =
        ψ.eval ζ - puncture V c₀ i₀ ζ 0 j by ring, norm_sub_rev (g ζ) (ψ.eval ζ)] at htr
      linarith
    have huc_q : ∀ j : Fin p, ∃ r > 0, j ≠ i₀ → ∀ q₁ ∈ K₀, ∀ q₂ ∈ K₀,
        dist q₁ q₂ ≤ r →
        ‖(ψ.eval q₁.1 - puncture V c₀ i₀ q₁.1 q₁.2 j) -
         (ψ.eval q₂.1 - puncture V c₀ i₀ q₂.1 q₂.2 j)‖ < d_min / 4 := fun j => by
      by_cases hj : j ≠ i₀
      · have hcont : ContinuousOn (fun q : ℂ × (Fin p → ℂ × ℂ) =>
            ψ.eval q.1 - puncture V c₀ i₀ q.1 q.2 j) K₀ :=
          (hψ_cont_K₁.comp continuous_fst.continuousOn (fun (_ : ℂ × (Fin p → ℂ × ℂ)) (hq : _ ∈ K₀) => hq.1)).sub (hp_cont_q j hj)
        obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.mp
          (hK₀_comp.uniformContinuousOn_of_continuous hcont) (d_min / 4) (by positivity)
        exact ⟨r / 2, half_pos hr, fun _ q₁ hq₁ q₂ hq₂ hd => by
          simpa [dist_eq_norm] using hr' q₁ hq₁ q₂ hq₂ (by linarith)⟩
      · exact ⟨1, one_pos, fun h => (hj h).elim⟩
    choose rq hrq_pos hrq using huc_q
    have huc_diff : ∃ r > 0, ∀ z₁ ∈ A_star, ∀ z₂ ∈ A_star,
        ‖z₁ - z₂‖ ≤ r → ‖(ψ.eval z₁ - g z₁) - (ψ.eval z₂ - g z₂)‖ < d_min / 4 := by
      have hA_comp : IsCompact A_star := hK₁_comp.of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) hA_K₁
      obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.mp
        (hA_comp.uniformContinuousOn_of_continuous ((hψ_cont_K₁.mono hA_K₁).sub hg_cont))
        (d_min / 4) (by positivity)
      exact ⟨r / 2, half_pos hr, fun z₁ hz₁ z₂ hz₂ hd => by
        simpa [dist_eq_norm] using hr' z₁ hz₁ z₂ hz₂ (by rw [dist_eq_norm]; linarith)⟩
    obtain ⟨r_dg, hr_dg_pos, hr_dg⟩ := huc_diff
    let r_set : Finset ℝ := insert (min ρ₀ r_dg) (Finset.univ.image rq)
    let δ₁ : ℝ := r_set.min' (Finset.insert_nonempty _ _)
    have hδ₁_pos : 0 < δ₁ := by
      rw [Finset.lt_min'_iff]; intro x hx
      simp only [r_set, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact lt_min hρ₀_pos hr_dg_pos
      · exact hrq_pos j
    have hδ₁_ρ : δ₁ ≤ ρ₀ := (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
    have hδ₁_dg : δ₁ ≤ r_dg := (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
    have hδ₁_rq : ∀ j, δ₁ ≤ rq j := fun j =>
      Finset.min'_le _ (rq j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hradial : ∀ z : ℂ, |‖z‖ - 1| ≤ δ₁ →
        ∃ ζ ∈ T, ‖z - ζ‖ ≤ δ₁ := fun z hz => by
      have hzn : 0 < ‖z‖ := by linarith [(abs_le.mp hz).1]
      refine ⟨((‖z‖ : ℂ)⁻¹) * z, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hzn.le, inv_mul_cancel₀ hzn.ne']
      · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
        have heq : z - ((‖z‖ : ℂ)⁻¹) * z = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
          push_cast; field_simp
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hzn, div_mul_cancel₀ _ hzn.ne']
        exact hz
    refine ⟨δ₁, hδ₁_pos, hδ₁_ρ, ?_, ?_⟩
    · rintro z hz E hE ⟨j, _, heq⟩
      obtain ⟨ζ, hζT, hdz⟩ := hradial z hz
      have hq₁ : (z, E) ∈ K₀ := ⟨by
        change |‖z‖ - 1| ≤ δ₀; linarith [hz, hδ₁_ρ, hρ₀_δ], mem_closedBall_zero_iff.mpr (by
        rw [pi_norm_le_iff_of_nonneg hδ₀.le]; exact fun i => (hE i).trans (by linarith))⟩
      have hq₂ : (ζ, 0) ∈ K₀ := ⟨by simp [mem_sphere_zero_iff_norm.mp hζT, K₁, hδ₀.le],
        mem_closedBall_self hδ₀.le⟩
      have hd : dist (z, E) (ζ, (0 : Fin p → ℂ × ℂ)) ≤ rq j.1 := by
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨by rw [dist_eq_norm]; exact hdz.trans (hδ₁_rq j.1), ?_⟩
        rw [dist_zero_right, pi_norm_le_iff_of_nonneg (hrq_pos j.1).le]
        exact fun i => (hE i).trans (hδ₁_rq j.1)
      have hdiff := hrq j.1 j.2 (z, E) hq₁ (ζ, 0) hq₂ hd
      have hgap := hψ_gap ζ hζT j.1 j.2
      have : ψ.eval z - puncture V c₀ i₀ z E j.1 = 0 := sub_eq_zero.mpr heq.symm
      rw [this, zero_sub, norm_neg] at hdiff
      linarith
    · rintro z hzA hz1 t ht0 ht1 ⟨j, _, heq⟩
      obtain ⟨ζ, hζT, hdz⟩ := hradial z (by rw [abs_le]; constructor <;> linarith [hzA.2])
      have hζA : ζ ∈ A_star := ⟨by rw [mem_sphere_zero_iff_norm.mp hζT]; linarith,
        (mem_sphere_zero_iff_norm.mp hζT).le⟩
      have hq₁ : (z, (0 : Fin p → ℂ × ℂ)) ∈ K₀ := ⟨hA_K₁ hzA, mem_closedBall_self hδ₀.le⟩
      have hq₂ : (ζ, (0 : Fin p → ℂ × ℂ)) ∈ K₀ := ⟨hA_K₁ hζA, mem_closedBall_self hδ₀.le⟩
      have hψ_z : d_min / 2 ≤ ‖ψ.eval z - puncture V c₀ i₀ z 0 j.1‖ := by
        have hdiff := hrq j.1 j.2 (z, 0) hq₁ (ζ, 0) hq₂ (by
          rw [Prod.dist_eq, max_le_iff]; exact ⟨by rw [dist_eq_norm]; exact hdz.trans (hδ₁_rq j.1),
            by simp [(hrq_pos j.1).le]⟩)
        have hgap := hψ_gap ζ hζT j.1 j.2
        have htr := norm_sub_norm_le (ψ.eval ζ - puncture V c₀ i₀ ζ 0 j.1)
          (ψ.eval z - puncture V c₀ i₀ z 0 j.1)
        rw [norm_sub_rev (ψ.eval ζ - _)] at htr
        have hdiff' : ‖ψ.eval z - puncture V c₀ i₀ z 0 j.1 -
            (ψ.eval ζ - puncture V c₀ i₀ ζ 0 j.1)‖ < d_min / 4 := hdiff
        linarith [show ‖puncture V c₀ i₀ ζ 0 j.1 - ψ.eval ζ‖ =
          ‖ψ.eval ζ - puncture V c₀ i₀ ζ 0 j.1‖ from norm_sub_rev _ _]
      have hdg_z : ‖ψ.eval z - g z‖ < d_min / 2 := by
        have hd1 := hr_dg z hzA ζ hζA (hdz.trans hδ₁_dg)
        have hd2 := hψ_approx ζ hζT
        have htr := norm_sub_norm_le (ψ.eval z - g z) (ψ.eval ζ - g ζ)
        linarith
      have hseg : ‖(((1 - t : ℝ) : ℂ) * g z + (t : ℂ) * ψ.eval z) - ψ.eval z‖ < d_min / 2 := by
        have heqs : (((1 - t : ℝ) : ℂ) * g z + (t : ℂ) * ψ.eval z) - ψ.eval z =
            ((1 - t : ℝ) : ℂ) * (g z - ψ.eval z) := by push_cast; ring
        rw [heqs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt hdg_z
      change puncture V c₀ i₀ z 0 j.1 = ((1 - t : ℝ) : ℂ) * g z + (t : ℂ) * ψ.eval z at heq
      rw [← heq, norm_sub_rev] at hseg
      linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ρ, hψ_av, hseg_av⟩ := hδ₁_ex
  let r₁ : ℝ := 1 - δ₁
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_lt : r₁ < 1 := by linarith
  -- Build the continuous conjugation-symmetric homotopy `Φ`.
  let Φ₁ : unitInterval × ℂ → ℂ := fun p =>
    let t : ℝ := 2 * p.1.1
    let zt : ℂ := (((1 - t) + t * (r_star / ‖p.2‖) : ℝ) : ℂ) * p.2
    shiftAt zt p.2 (f zt)
  let Φ₂ : unitInterval × ℂ → ℂ := fun p =>
    let t : ℝ := 2 * p.1.1 - 1
    ((1 - t : ℝ) : ℂ) * g p.2 + (t : ℂ) * ψ.eval p.2
  let Φ : unitInterval × ℂ → ℂ := fun p => if p.1.1 ≤ 1 / 2 then Φ₁ p else Φ₂ p
  have hS_ann : ∀ z, r₁ ≤ ‖z‖ → ‖z‖ < 1 → z ∈ A_star := fun z h1 h2 => ⟨by linarith, h2.le⟩
  have hzt_mem : ∀ p : unitInterval × ℂ, p.1.1 ≤ 1 / 2 → r₁ ≤ ‖p.2‖ → ‖p.2‖ < 1 →
      let zt := (((1 - 2 * p.1.1) + 2 * p.1.1 * (r_star / ‖p.2‖) : ℝ) : ℂ) * p.2
      r_star ≤ ‖zt‖ ∧ ‖zt‖ < 1 ∧ ‖p.2 - zt‖ ≤ ρ₀ ∧ zt ∈ K₁ := by
    intro p hp h1 h2 zt
    have hzn : 0 < ‖p.2‖ := hr₁_pos.trans_le h1
    have ht0 : 0 ≤ 2 * p.1.1 := by linarith [p.1.2.1]
    have ht1 : 2 * p.1.1 ≤ 1 := by linarith
    have hnorm : ‖zt‖ = (1 - 2 * p.1.1) * ‖p.2‖ + 2 * p.1.1 * r_star := by
      dsimp only [zt]
      have hpos : 0 ≤ (1 - 2 * p.1.1) + 2 * p.1.1 * (r_star / ‖p.2‖) := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, add_mul, mul_assoc,
        div_mul_cancel₀ _ hzn.ne']
    have hge : r_star ≤ ‖zt‖ := by rw [hnorm]; nlinarith
    have hlt : ‖zt‖ < 1 := by rw [hnorm]; nlinarith
    have hdist : ‖p.2 - zt‖ ≤ ρ₀ := by
      have heq : p.2 - zt = ((2 * p.1.1 * (‖p.2‖ - r_star) / ‖p.2‖ : ℝ) : ℂ) * p.2 := by
        have hnz : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
        dsimp only [zt]; push_cast; field_simp; ring
      have hnn : 0 ≤ 2 * p.1.1 * (‖p.2‖ - r_star) / ‖p.2‖ := by
        apply div_nonneg (mul_nonneg ht0 (by linarith)) hzn.le
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ hzn.ne']
      nlinarith
    exact ⟨hge, hlt, hdist, by change |‖zt‖ - 1| ≤ δ₀; rw [abs_le]; constructor <;> linarith⟩
  have hΦ_eq_mid : ∀ p : unitInterval × ℂ, p.1.1 = 1 / 2 → Φ₁ p = Φ₂ p := fun p hp => by
    simp [Φ₁, Φ₂, hp, g, projR]
  have hΦ_cont : ContinuousOn Φ (univ ×ˢ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < 1}) := by
    let dom : Set (unitInterval × ℂ) := univ ×ˢ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < 1}
    let D₁ := dom ∩ {p : unitInterval × ℂ | p.1.1 ≤ 1 / 2}
    let D₂ := dom ∩ {p : unitInterval × ℂ | 1 / 2 ≤ p.1.1}
    have hc1 : ContinuousOn Φ₁ D₁ := by
      have hzt_c : ContinuousOn (fun p : unitInterval × ℂ =>
          (((1 - 2 * p.1.1) + 2 * p.1.1 * (r_star / ‖p.2‖) : ℝ) : ℂ) * p.2) D₁ := by
        have ht : ContinuousOn (fun p : unitInterval × ℂ => 2 * p.1.1) D₁ :=
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).continuousOn
        have hr : ContinuousOn (fun p : unitInterval × ℂ => r_star / ‖p.2‖) D₁ :=
          continuousOn_const.div (continuous_norm.comp continuous_snd).continuousOn
            fun p hp => (hr₁_pos.trans_le hp.1.2.1).ne'
        exact (Complex.continuous_ofReal.continuousOn.comp
          ((continuousOn_const.sub ht).add (ht.mul hr)) (fun _ _ => mem_univ _)).mul
          continuous_snd.continuousOn
      exact hshift_cont.comp ((hzt_c.prodMk continuous_snd.continuousOn).prodMk
        (hf_diff.continuousOn.comp hzt_c fun p hp =>
          mem_ball_zero_iff.mpr (hzt_mem p hp.2 hp.1.2.1 hp.1.2.2).2.1))
        fun p hp => ⟨⟨(hzt_mem p hp.2 hp.1.2.1 hp.1.2.2).2.2.2,
          hA_K₁ (hS_ann p.2 hp.1.2.1 hp.1.2.2)⟩, mem_univ _⟩
    have hc2 : ContinuousOn Φ₂ D₂ := by
      have ht : ContinuousOn (fun p : unitInterval × ℂ => 2 * p.1.1 - 1) D₂ :=
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const).continuousOn
      exact ((Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.sub ht)
          (fun _ _ => mem_univ _)).mul
          (hg_cont.comp continuous_snd.continuousOn fun p hp => hS_ann p.2 hp.1.2.1 hp.1.2.2)).add
        ((Complex.continuous_ofReal.continuousOn.comp ht (fun _ _ => mem_univ _)).mul
          (hψ_cont_K₁.comp continuous_snd.continuousOn fun p hp =>
            hA_K₁ (hS_ann p.2 hp.1.2.1 hp.1.2.2)))
    have hcov : dom = D₁ ∪ D₂ := by
      ext p; simp only [dom, D₁, D₂, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hp; rcases le_total p.1.1 (1 / 2) with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    intro p hp
    have hc1' : ContinuousOn Φ D₁ := hc1.congr fun q hq => by
      dsimp only [Φ]; exact ite_eq_left hq.2
    have hc2' : ContinuousOn Φ D₂ := hc2.congr fun q hq => by
      dsimp only [Φ]; split_ifs with hle
      · exact hΦ_eq_mid q (le_antisymm hle hq.2)
      · rfl
    have hmem_nhds : ContinuousWithinAt Φ dom p := by
      by_cases hlt : p.1.1 < 1 / 2
      · have hnb : {q : unitInterval × ℂ | q.1.1 < 1 / 2} ∈ 𝓝 p :=
          (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds hlt
        exact (hc1' p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hnb)
            self_mem_nhdsWithin) fun q hq => ⟨hq.2, le_of_lt (show q.1.1 < 1 / 2 from hq.1)⟩)
      · by_cases hgt : 1 / 2 < p.1.1
        · have hnb : {q : unitInterval × ℂ | 1 / 2 < q.1.1} ∈ 𝓝 p :=
            (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds hgt
          exact (hc2' p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hnb)
              self_mem_nhdsWithin) fun q hq => ⟨hq.2, le_of_lt (show 1 / 2 < q.1.1 from hq.1)⟩)
        · have heq : p.1.1 = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          rw [hcov]
          exact (hc1' p ⟨hp, heq.le⟩).union (hc2' p ⟨hp, heq.ge⟩)
    exact hmem_nhds
  refine ⟨ψ, r₁, δ₁, hr₁_pos, hr₁_lt, hδ₁_pos, by linarith, hψ_av, Φ, hΦ_cont, ?_, ?_, ?_, ?_⟩
  · intro z _ _
    simp [Φ, Φ₁, shiftAt, f]
  · intro z _ _
    simp [Φ, Φ₂]; norm_num
  · intro s z h1 h2
    dsimp only [Φ]
    split_ifs with hle
    · rintro ⟨j, _, heq⟩
      have ⟨_, hlt, hdist, hK⟩ := hzt_mem (s, z) hle h1 h2
      have hA := hS_ann z h1 h2
      have hsh := hshift_at _ hK z (hA_K₁ hA) j.1 j.2
      have hinj := hshift_inj _ hK z (hA_K₁ hA) (by rw [norm_sub_rev]; exact hdist) (hsh.trans heq)
      exact hf_avoids _ (mem_ball_zero_iff.mpr hlt) hK ⟨j, mem_univ j, hinj⟩
    · exact hseg_av z (hS_ann z h1 h2) h1 (2 * s.1 - 1) (by linarith) (by linarith [s.2.2])
  · intro s z h1 h2
    dsimp only [Φ]
    split_ifs with hle
    · dsimp only [Φ₁]
      rw [hshift_conj, Complex.norm_conj]
      have ⟨_, hlt, _, _⟩ := hzt_mem (s, z) hle h1 h2
      have hc_zt : conj ((((1 - 2 * s.1) + 2 * s.1 * (r_star / ‖z‖) : ℝ) : ℂ) * z) =
          (((1 - 2 * s.1) + 2 * s.1 * (r_star / ‖z‖) : ℝ) : ℂ) * conj z := by
        rw [map_mul, Complex.conj_ofReal]
      rw [← hc_zt, hf_sym _ (mem_ball_zero_iff.mpr hlt)]
    · dsimp only [Φ₂]
      rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        show conj (g z) = g (conj z) by rw [← hg_sym (conj z) (by
          have := hS_ann z h1 h2; simpa [A_star] using this), Complex.conj_conj], ψ.conj z]

end FiberSetup