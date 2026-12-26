module

public import Boundary12.InwardLift
public import Boundary12.Strict
public import Boundary12.Radius
public import DegreeTools.WienerAlgebra
public import DegreeTools.WienerMatching
public import DegreeTools.Nehari
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Critical lift reflection and index inequality (Proposition 5.2)

Proves `Boundary12.critical_lift_reflection` (**Proposition 5.2**, eq. `5.2`):
for a critical separated family `V` (`p ≥ 3`) with a `CoverFamily` from Lemma 4.1,
the lift `C.w` extends holomorphically and nonvanishingly across the unit circle `T`,
is real-symmetric, satisfies `‖w_ext ζ‖ = 1` on `T`, and obeys the strict index
inequality `n_w := wind_T w_ext < k := wind (∂_y W(z, f z))`.
-/

@[expose] public section
noncomputable section

open Metric Set Filter Complex DiskIndex DiskBounds Boundary12 Fiber FiberSetup WienerAlgebra
open scoped ComplexConjugate Topology ENNReal

namespace Boundary12

variable {p : ℕ}

/-! ### 1. Boundary norm bound for the lift `C.w` -/

/-- Near `T`, the lift satisfies `‖C.w z‖ ≤ 1 + (C.K₀ / C.s₀) * (1 - ‖z‖)`. -/
theorem CoverFamily.norm_w_limsup {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) :
    ∃ (L_w r_w : ℝ), 0 < L_w ∧ C.r₀ < r_w ∧ r_w < 1 ∧
      ∀ z : ℂ, r_w < ‖z‖ → ‖z‖ < 1 → ‖C.w z‖ ≤ 1 + L_w * (1 - ‖z‖) := by
  let δ : ℝ := min (1 / 2) (C.s₀ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos C.hs₀)
  let r_w : ℝ := max ((C.r₀ + 1) / 2) (1 - δ)
  have hr_w_gt : C.r₀ < r_w := by
    have : C.r₀ < (C.r₀ + 1) / 2 := by linarith [C.hr₀_lt]
    exact this.trans_le (le_max_left _ _)
  have hr_w_lt : r_w < 1 := max_lt (by linarith [C.hr₀_lt]) (by linarith)
  refine ⟨C.K₀ / C.s₀, r_w, div_pos (by linarith [C.hK₀]) C.hs₀, hr_w_gt, hr_w_lt, fun z hlo hhi => ?_⟩
  have hz_pos : 0 < ‖z‖ := (C.hr₀.trans hr_w_gt).trans hlo
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
      inv_mul_cancel₀ hz_pos.ne']
  have hζ_mem : ζ ∈ T := mem_sphere_zero_iff_norm.mpr hζ_norm
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; norm_num)
  have hz_sub : ‖z - ζ‖ = 1 - ‖z‖ := by
    have heq : z - ζ = (((‖z‖ - 1 : ℝ) : ℂ)) * ζ := by
      dsimp only [ζ]; push_cast
      have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      field_simp [hzc]
    rw [heq, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have h1z_le_δ : 1 - ‖z‖ < δ := by linarith [le_max_right ((C.r₀ + 1) / 2) (1 - δ)]
  have h1z_half : ‖z - ζ‖ ≤ 1 / 2 := by rw [hz_sub]; linarith [min_le_left (1 / 2) (C.s₀ / 2)]
  let t : Param p := tzOf (p := p) ζ z
  have ht_le : ‖t‖ ≤ 2 * (1 - ‖z‖) := by
    have := tzOf_norm_le (p := p) hζ_norm h1z_half
    rwa [hz_sub] at this
  have ht_lt_s₀ : ‖t‖ < C.s₀ := by
    linarith [min_le_right (1 / 2) (C.s₀ / 2)]
  have ht_ball2 : t ∈ ball (0 : Param p) (4 * C.s₀ / 2) :=
    mem_ball_zero_iff.mpr (by linarith [C.hs₀])
  have ht_ball4 : t ∈ ball (0 : Param p) (4 * C.s₀) :=
    mem_ball_zero_iff.mpr (by linarith [C.hs₀])
  have hGeq : C.G z 0 = C.F ζ t '' U := by
    have h := C.hG_eq ζ hζ_mem t ht_ball4
    rwa [paramZ_tzOf hζ_ne hz_ne, paramE_tzOf] at h
  have hmem : C.w z ∈ C.F ζ t '' U := by
    rw [← hGeq]; exact C.hw_mem z (hr_w_gt.trans hlo) hhi
  obtain ⟨x, hxU, hfx⟩ := hmem
  have hFζ := C.hF ζ hζ_mem
  have hlip := hFζ.lipschitz (ball_subset_closedBall hxU) (mem_ball_self (by linarith [C.hs₀]))
    ht_ball2 (by simpa [dist_zero_right] using mem_ball_zero_iff.mp ht_ball2)
  rw [hFζ.base x (ball_subset_closedBall hxU), hfx, dist_zero_right, dist_eq_norm] at hlip
  have htri : ‖C.w z‖ ≤ ‖x‖ + ‖C.w z - x‖ := by
    simpa using norm_add_le x (C.w z - x)
  have hrate : C.K₀ / (4 * C.s₀ / 2) * ‖t‖ ≤ C.K₀ / C.s₀ * (1 - ‖z‖) := by
    rw [show 4 * C.s₀ / 2 = 2 * C.s₀ by ring]
    calc C.K₀ / (2 * C.s₀) * ‖t‖
        ≤ C.K₀ / (2 * C.s₀) * (2 * (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left ht_le (div_nonneg (by linarith [C.hK₀]) (by linarith [C.hs₀]))
      _ = C.K₀ / C.s₀ * (1 - ‖z‖) := by field_simp [C.hs₀.ne']
  linarith [mem_ball_zero_iff.mp hxU]

/-! ### 2. Uniqueness of normalized Wiener–Hopf factorization -/

/-- Winding number of a function holomorphic and nonvanishing on `ball 0 R` is `0` on `C(0, r)`. -/
theorem winding_zero_of_ball_ne {R r : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hne : ∀ z ∈ ball 0 R, f z ≠ 0) :
    (∮ w in C(0, r), deriv f w / f w) = 0 := by
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hld : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball 0 R) :=
    ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn).div hf hne
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    countable_empty (hld.continuousOn.mono hcl)
    (fun w hw => hld.differentiableAt (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hw.1))))

/-- Winding number inversion: `wind_{C(0, r)}(f) = -wind_{C(0, r⁻¹)}(f ∘ inv)`. -/
theorem winding_inv_eq_neg {a b r : ℝ} {f : ℂ → ℂ} (ha : 0 < a) (h1 : a < r) (h2 : r < b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hne : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → f z ≠ 0) :
    (∮ z in C(0, r), deriv f z / f z) =
      -(∮ w in C(0, r⁻¹), deriv (fun u => f u⁻¹) w / f w⁻¹) := by
  have hr : 0 < r := ha.trans h1
  let g : ℂ → ℂ := fun u => f u⁻¹
  have hopen_f : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  unfold circleIntegral
  have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ • (deriv f (circleMap 0 r θ) / f (circleMap 0 r θ)) =
      -(deriv (circleMap 0 r⁻¹) (-θ) • (deriv g (circleMap 0 r⁻¹ (-θ)) / f ((circleMap 0 r⁻¹ (-θ))⁻¹))) := fun θ => by
    have hcm_inv : (circleMap 0 r θ)⁻¹ = circleMap 0 r⁻¹ (-θ) := by
      simp [circleMap, Complex.ofReal_inv, ← Complex.exp_neg, mul_comm]
    have hnorm_z : ‖circleMap 0 r θ‖ = r := by
      rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hne_z : circleMap 0 r θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_z]; exact hr.ne')
    have hdf : HasDerivAt f (deriv f (circleMap 0 r θ)) (circleMap 0 r θ) :=
      (hf.differentiableAt (hopen_f.mem_nhds ⟨by rw [hnorm_z]; exact h1, by rw [hnorm_z]; exact h2⟩)).hasDerivAt
    have hdg : HasDerivAt g (deriv f (circleMap 0 r θ) * -(((circleMap 0 r θ)⁻¹ ^ 2)⁻¹)) (circleMap 0 r θ)⁻¹ := by
      have hdf' : HasDerivAt f (deriv f (circleMap 0 r θ)) (circleMap 0 r θ)⁻¹⁻¹ := by rwa [inv_inv]
      exact hdf'.comp (circleMap 0 r θ)⁻¹ (hasDerivAt_inv (inv_ne_zero hne_z))
    rw [← hcm_inv, inv_inv, hdg.deriv, deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul]
    have hfz : f (circleMap 0 r θ) ≠ 0 := hne _ (by rw [hnorm_z]; exact h1) (by rw [hnorm_z]; exact h2)
    have hpow : -((circleMap 0 r θ)⁻¹ ^ 2)⁻¹ = -((circleMap 0 r θ) ^ 2) := by field_simp [hne_z]
    rw [hpow]; field_simp [hne_z, hfz]
    rw [one_div, ← hcm_inv]; field_simp [hne_z]
  simp_rw [hpt, intervalIntegral.integral_neg]; congr 1
  rw [intervalIntegral.integral_comp_neg (f := fun θ =>
    deriv (circleMap 0 r⁻¹) θ • (deriv g (circleMap 0 r⁻¹ θ) / f ((circleMap 0 r⁻¹ θ)⁻¹)))]
  have hper : Function.Periodic
      (fun θ => deriv (circleMap 0 r⁻¹) θ • (deriv g (circleMap 0 r⁻¹ θ) / f ((circleMap 0 r⁻¹ θ)⁻¹)))
      (2 * Real.pi) := fun θ => by
    dsimp only; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap]
  simpa [sub_eq_add_neg] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0

/-- Removable singularity at `0` for `w ↦ f w⁻¹` when `f` tends to `L` at `∞`. -/
theorem differentiableOn_inv_at_zero {r₁ : ℝ} {f : ℂ → ℂ} {L : ℂ} (hr₁ : 0 < r₁)
    (hf : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖})
    (hlim : Tendsto f (Bornology.cobounded ℂ) (𝓝 L)) :
    DifferentiableOn ℂ (fun w : ℂ => if w = 0 then L else f w⁻¹) (ball 0 r₁⁻¹) := by
  let g : ℂ → ℂ := fun w => if w = 0 then L else f w⁻¹
  have hg_punct : DifferentiableOn ℂ g (ball 0 r₁⁻¹ \ {0}) := fun w ⟨hw, hw0⟩ => by
    have hwi : r₁ < ‖w⁻¹‖ := by
      rw [norm_inv]; exact (lt_inv_comm₀ hr₁ (norm_pos_iff.mpr hw0)).mpr (mem_ball_zero_iff.mp hw)
    have hev : g =ᶠ[𝓝 w] fun u => f u⁻¹ := by
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hw0] with u hu; simp [g, hu]
    exact (((hf.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwi)).comp w
      (differentiableAt_inv hw0)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_tend : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    have hinv_cob : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
      rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
      intro R _
      have hpos : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right R 1)
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hpos)),
        self_mem_nhdsWithin] with w hw hw0
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
      have hwn : ‖w‖ < (max R 1)⁻¹ := mem_ball_zero_iff.mp hw
      have h1 : max R 1 < ‖w‖⁻¹ := (lt_inv_comm₀ hpos (norm_pos_iff.mpr hw0)).mpr hwn
      exact lt_of_le_of_lt (le_max_left R 1) h1
    refine (hlim.comp hinv_cob).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    dsimp only [g, Function.comp_apply]; rw [if_neg (Set.mem_compl_singleton_iff.mp hw)]
  have hg_cont : ContinuousAt g 0 := by
    rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
    exact ⟨by simpa [g] using hg_tend, by simpa [g] using tendsto_pure_nhds g 0⟩
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hr₁)))).mp ⟨hg_punct, hg_cont⟩

/-- Winding number of `f` holomorphic, nonvanishing on `{z | r₁ < ‖z‖}` with `f(∞) = 1` is `0`. -/
theorem winding_zero_of_ext_ne {r₁ r : ℝ} {f : ℂ → ℂ} (hr₁ : 0 < r₁) (h1 : r₁ < r)
    (hf : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖})
    (hne : ∀ z : ℂ, r₁ < ‖z‖ → f z ≠ 0)
    (hlim : Tendsto f (Bornology.cobounded ℂ) (𝓝 1)) :
    (∮ w in C(0, r), deriv f w / f w) = 0 := by
  have hr : 0 < r := hr₁.trans h1
  let g : ℂ → ℂ := fun w => if w = 0 then 1 else f w⁻¹
  have hg_d : DifferentiableOn ℂ g (ball 0 r₁⁻¹) := differentiableOn_inv_at_zero hr₁ hf hlim
  have hg_ne : ∀ w ∈ ball 0 r₁⁻¹, g w ≠ 0 := fun w hw => by
    dsimp only [g]; split_ifs with hw0
    · exact one_ne_zero
    · exact hne w⁻¹ (by rw [norm_inv]; exact (lt_inv_comm₀ hr₁ (norm_pos_iff.mpr hw0)).mpr (mem_ball_zero_iff.mp hw))
  have hinv_eq := winding_inv_eq_neg hr₁ h1 (show r < r + 1 by linarith)
    (hf.mono fun z hz => hz.1)
    (fun z hz _ => hne z hz)
  have hcongr : (∮ w in C(0, r⁻¹), deriv (fun u => f u⁻¹) w / f w⁻¹) =
      ∮ w in C(0, r⁻¹), deriv g w / g w :=
    circleIntegral.integral_congr (inv_pos.mpr hr).le fun w hw => by
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; exact (inv_pos.mpr hr).ne')
      have hev : g =ᶠ[𝓝 w] fun u => f u⁻¹ := by
        filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hw0] with u hu; simp [g, hu]
      rw [hev.deriv_eq]; simp [g, hw0]
  rw [hinv_eq, hcongr, winding_zero_of_ball_ne (inv_pos.mpr hr) (inv_strictAnti₀ hr₁ h1) hg_d hg_ne, neg_zero]

/-- Winding number of a product equals the sum of winding numbers. -/
theorem winding_mul {r : ℝ} {f g : ℂ → ℂ} (hr : 0 < r)
    (hf_d : DifferentiableOn ℂ f {z | r / 2 < ‖z‖ ∧ ‖z‖ < 2 * r})
    (hg_d : DifferentiableOn ℂ g {z | r / 2 < ‖z‖ ∧ ‖z‖ < 2 * r})
    (hf_ne : ∀ z : ℂ, r / 2 < ‖z‖ → ‖z‖ < 2 * r → f z ≠ 0)
    (hg_ne : ∀ z : ℂ, r / 2 < ‖z‖ → ‖z‖ < 2 * r → g z ≠ 0) :
    (∮ w in C(0, r), deriv (fun z => f z * g z) w / (f w * g w)) =
      (∮ w in C(0, r), deriv f w / f w) + (∮ w in C(0, r), deriv g w / g w) := by
  have hopen : IsOpen {z : ℂ | r / 2 < ‖z‖ ∧ ‖z‖ < 2 * r} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : sphere (0 : ℂ) r ⊆ {z : ℂ | r / 2 < ‖z‖ ∧ ‖z‖ < 2 * r} := fun w hw => by
    have hwn := mem_sphere_zero_iff_norm.mp hw; exact ⟨by linarith, by linarith⟩
  have hci_f : CircleIntegrable (fun w => deriv f w / f w) 0 r :=
    (((hf_d.analyticOnNhd hopen).deriv.continuousOn.mono hsub).div (hf_d.continuousOn.mono hsub)
      fun w hw => hf_ne w (hsub hw).1 (hsub hw).2).circleIntegrable hr.le
  have hci_g : CircleIntegrable (fun w => deriv g w / g w) 0 r :=
    (((hg_d.analyticOnNhd hopen).deriv.continuousOn.mono hsub).div (hg_d.continuousOn.mono hsub)
      fun w hw => hg_ne w (hsub hw).1 (hsub hw).2).circleIntegrable hr.le
  have hpt : ∀ w ∈ sphere (0 : ℂ) r,
      deriv (fun z => f z * g z) w / (f w * g w) = deriv f w / f w + deriv g w / g w := fun w hw => by
    have hm := hsub hw
    have hdf := (hf_d.differentiableAt (hopen.mem_nhds hm)).hasDerivAt
    have hdg := (hg_d.differentiableAt (hopen.mem_nhds hm)).hasDerivAt
    have hd_fg : deriv (fun z => f z * g z) w = deriv f w * g w + f w * deriv g w := (hdf.mul hdg).deriv
    rw [hd_fg]; field_simp [hf_ne w hm.1 hm.2, hg_ne w hm.1 hm.2]
  rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_add hci_f hci_g]

/-- Winding number of `z ↦ z ^ k` on `C(0, r)` equals `2πi * k`. -/
theorem winding_zpow {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), deriv (fun z : ℂ => z ^ k) w / w ^ k) = (k : ℂ) := by
  have hpt : ∀ w ∈ sphere (0 : ℂ) r, deriv (fun z : ℂ => z ^ k) w / w ^ k = (k : ℂ) * w⁻¹ := fun w hw => by
    have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact hr.ne')
    rw [(hasDerivAt_zpow k w (Or.inl hne)).deriv,
      show w ^ (k - 1) = w ^ k * w⁻¹ by rw [zpow_sub₀ hne, zpow_one, div_eq_mul_inv]]
    field_simp [zpow_ne_zero k hne, hne]
  rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_const_mul]
  have hinv : (∮ w in C(0, r), w⁻¹) = 2 * Real.pi * I := by
    have h := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := (0 : ℂ)) (mem_ball_self hr)
    simpa [sub_zero] using h
  rw [hinv]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hpi]

/-- Uniqueness of `M = z^k * M_neg * M_pos` with `M_neg(∞) = 1`. -/
theorem wiener_hopf_unique {r₁ r₂ : ℝ} {M M₁_neg M₁_pos M₂_neg M₂_pos : ℂ → ℂ} {k₁ k₂ : ℤ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hp1_d : DifferentiableOn ℂ M₁_pos (ball 0 r₂)) (hp1_ne : ∀ z ∈ ball 0 r₂, M₁_pos z ≠ 0)
    (hn1_d : DifferentiableOn ℂ M₁_neg {z | r₁ < ‖z‖}) (hn1_ne : ∀ z, r₁ < ‖z‖ → M₁_neg z ≠ 0)
    (hn1_lim : Tendsto M₁_neg (Bornology.cobounded ℂ) (𝓝 1))
    (hfac1 : ∀ z, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k₁ * M₁_neg z * M₁_pos z)
    (hp2_d : DifferentiableOn ℂ M₂_pos (ball 0 r₂)) (hp2_ne : ∀ z ∈ ball 0 r₂, M₂_pos z ≠ 0)
    (hn2_d : DifferentiableOn ℂ M₂_neg {z | r₁ < ‖z‖}) (hn2_ne : ∀ z, r₁ < ‖z‖ → M₂_neg z ≠ 0)
    (hn2_lim : Tendsto M₂_neg (Bornology.cobounded ℂ) (𝓝 1))
    (hfac2 : ∀ z, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k₂ * M₂_neg z * M₂_pos z) :
    k₁ = k₂ ∧ (∀ z ∈ ball 0 r₂, M₁_pos z = M₂_pos z) ∧ (∀ z, r₁ < ‖z‖ → M₁_neg z = M₂_neg z) := by
  let r := (r₁ + r₂) / 2
  have hr1 : r₁ < r := by dsimp only [r]; linarith
  have hr2 : r < r₂ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := hr₁.trans hr1
  have hM_wind : ∀ (k : ℤ) (Mn Mp : ℂ → ℂ),
      DifferentiableOn ℂ Mp (ball 0 r₂) → (∀ z ∈ ball 0 r₂, Mp z ≠ 0) →
      DifferentiableOn ℂ Mn {z | r₁ < ‖z‖} → (∀ z, r₁ < ‖z‖ → Mn z ≠ 0) →
      Tendsto Mn (Bornology.cobounded ℂ) (𝓝 1) →
      (∀ z, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k * Mn z * Mp z) →
      (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), deriv M w / M w) = (k : ℂ) := by
    intro k Mn Mp hpd hpne hnd hnne hlim hfac
    let ρ := min (r - r₁) (r₂ - r) / 2
    have hρ : 0 < ρ := by positivity
    have hsub_ann : {w : ℂ | r - ρ < ‖w‖ ∧ ‖w‖ < r + ρ} ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw => by
      have h1' : ρ ≤ (r - r₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2' : ρ ≤ (r₂ - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    -- Shrink to `r - ρ < ‖w‖ < r + ρ`, or directly evaluate at `w ∈ sphere 0 r`.
    have hpt : ∀ w ∈ sphere (0 : ℂ) r,
        deriv M w / M w = deriv (fun z : ℂ => z ^ k) w / w ^ k + deriv Mn w / Mn w + deriv Mp w / Mp w := fun w hw => by
      have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact hr_pos.ne')
      have hw_ann : w ∈ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := ⟨hwn.symm ▸ hr1, hwn ▸ hr2⟩
      have hev : M =ᶠ[𝓝 w] fun z => z ^ k * Mn z * Mp z := by
        filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hw_ann] with z hz
        exact hfac z hz.1 hz.2
      have hd1 : HasDerivAt (fun z : ℂ => z ^ k) (deriv (fun z : ℂ => z ^ k) w) w :=
        (hasDerivAt_zpow k w (Or.inl hw_ne)).differentiableAt.hasDerivAt
      have hd2 := (hnd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hw_ann.1)).hasDerivAt
      have hd3 := (hpd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_ann.2))).hasDerivAt
      have hd_prod : deriv (fun z : ℂ => z ^ k * Mn z * Mp z) w =
          (deriv (fun z : ℂ => z ^ k) w * Mn w + w ^ k * deriv Mn w) * Mp w + w ^ k * Mn w * deriv Mp w :=
        ((hd1.mul hd2).mul hd3).deriv
      rw [hev.deriv_eq, hd_prod, hfac w hw_ann.1 hw_ann.2]
      have hzp : w ^ k ≠ 0 := zpow_ne_zero k hw_ne
      have hmn := hnne w hw_ann.1
      have hmp := hpne w (mem_ball_zero_iff.mpr hw_ann.2)
      field_simp [hzp, hmn, hmp]
    have hnorm_sph' : ∀ w ∈ sphere (0 : ℂ) r, ‖w‖ = r := fun w hw => mem_sphere_zero_iff_norm.mp hw
    have hne_sph : ∀ w ∈ sphere (0 : ℂ) r, w ≠ 0 := fun w hw =>
      norm_ne_zero_iff.mp (by rw [hnorm_sph' w hw]; exact hr_pos.ne')
    have hci1 : CircleIntegrable (fun w : ℂ => deriv (fun z : ℂ => z ^ k) w / w ^ k) 0 r := by
      refine (ContinuousOn.div ?_ (continuousOn_id.zpow₀ k fun w hw => Or.inl (hne_sph w hw))
        fun w hw => zpow_ne_zero k (hne_sph w hw)).circleIntegrable hr_pos.le
      refine ContinuousOn.congr (f := fun w : ℂ => (k : ℂ) * w ^ (k - 1)) (continuousOn_const.mul
        (continuousOn_id.zpow₀ (k - 1) fun w hw => Or.inl (hne_sph w hw))) fun w hw => ?_
      exact (hasDerivAt_zpow k w (Or.inl (hne_sph w hw))).deriv
    have hci2 : CircleIntegrable (fun w : ℂ => deriv Mn w / Mn w) 0 r :=
      (((hnd.analyticOnNhd (isOpen_lt continuous_const continuous_norm)).deriv.continuousOn.mono
          fun w hw => show r₁ < ‖w‖ by rw [hnorm_sph' w hw]; exact hr1).div
        (hnd.continuousOn.mono fun w hw => show r₁ < ‖w‖ by rw [hnorm_sph' w hw]; exact hr1)
        fun w hw => hnne w (by rw [hnorm_sph' w hw]; exact hr1)).circleIntegrable hr_pos.le
    have hci3 : CircleIntegrable (fun w : ℂ => deriv Mp w / Mp w) 0 r :=
      (((hpd.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
          fun w hw => mem_ball_zero_iff.mpr (by rw [hnorm_sph' w hw]; exact hr2)).div
        (hpd.continuousOn.mono fun w hw => mem_ball_zero_iff.mpr (by rw [hnorm_sph' w hw]; exact hr2))
        fun w hw => hpne w (mem_ball_zero_iff.mpr (by rw [hnorm_sph' w hw]; exact hr2))).circleIntegrable hr_pos.le
    have hint : (∮ w in C(0, r), deriv M w / M w) =
        (∮ w in C(0, r), deriv (fun z : ℂ => z ^ k) w / w ^ k) +
        (∮ w in C(0, r), deriv Mn w / Mn w) +
        (∮ w in C(0, r), deriv Mp w / Mp w) := by
      have hc12 : CircleIntegrable (fun w : ℂ => deriv (fun z : ℂ => z ^ k) w / w ^ k + deriv Mn w / Mn w) 0 r :=
        hci1.add hci2
      rw [circleIntegral.integral_congr hr_pos.le hpt,
        circleIntegral.integral_add hc12 hci3, circleIntegral.integral_add hci1 hci2]
    rw [hint, winding_zero_of_ext_ne hr₁ hr1 hnd hnne hlim,
      winding_zero_of_ball_ne hr_pos hr2 hpd hpne, add_zero, add_zero, winding_zpow hr_pos k]
  have hk_eq : k₁ = k₂ := by
    have h1 := hM_wind k₁ M₁_neg M₁_pos hp1_d hp1_ne hn1_d hn1_ne hn1_lim hfac1
    have h2 := hM_wind k₂ M₂_neg M₂_pos hp2_d hp2_ne hn2_d hn2_ne hn2_lim hfac2
    exact_mod_cast h1.symm.trans h2
  subst hk_eq
  -- Glue `M₁_pos / M₂_pos` on `ball 0 r₂` and `M₂_neg / M₁_neg` on `{z | r₁ < ‖z‖}` into a bounded entire function.
  let E : ℂ → ℂ := fun z => if ‖z‖ < r₂ then M₁_pos z / M₂_pos z else M₂_neg z / M₁_neg z
  have hagree : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M₁_pos z / M₂_pos z = M₂_neg z / M₁_neg z := fun z hlo hhi => by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans hlo)
    have h := (hfac1 z hlo hhi).symm.trans (hfac2 z hlo hhi)
    have h' : M₁_neg z * M₁_pos z = M₂_neg z * M₂_pos z :=
      mul_left_cancel₀ (zpow_ne_zero k₁ hz_ne) (by linear_combination h)
    field_simp [hp2_ne z (mem_ball_zero_iff.mpr hhi), hn1_ne z hlo]; linear_combination h'
  have hE_diff : Differentiable ℂ E := fun z => by
    by_cases hz : ‖z‖ < r₂
    · have hev : E =ᶠ[𝓝 z] fun w => M₁_pos w / M₂_pos w := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
        simp [E, mem_ball_zero_iff.mp hw]
      exact ((hp1_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).div
        (hp2_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)))
        (hp2_ne z (mem_ball_zero_iff.mpr hz))).congr_of_eventuallyEq hev
    · push Not at hz
      have hz_gt : r₁ < ‖z‖ := h12.trans_le hz
      have hev : E =ᶠ[𝓝 z] fun w => M₂_neg w / M₁_neg w := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt] with w hw
        dsimp only [E]; split_ifs with hw2
        · exact hagree w hw hw2
        · rfl
      exact ((hn2_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt)).div
        (hn1_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt))
        (hn1_ne z hz_gt)).congr_of_eventuallyEq hev
  have hE_lim : Tendsto E (Bornology.cobounded ℂ) (𝓝 1) := by
    have hdiv : Tendsto (fun z => M₂_neg z / M₁_neg z) (Bornology.cobounded ℂ) (𝓝 (1 / 1)) :=
      hn2_lim.div hn1_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    change ∀ᶠ z in Bornology.cobounded ℂ, M₂_neg z / M₁_neg z = E z
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff]
    exact ⟨r₂, trivial, fun z hz => by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      simp [E, not_lt.mpr hz.le]⟩
  have hE_const : ∀ z : ℂ, E z = 1 := fun z => by
    have hE_bd : Bornology.IsBounded (Set.range E) := by
      obtain ⟨R, _, hR⟩ := ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff).mp
        (Metric.tendsto_nhds.mp hE_lim 1 one_pos)
      obtain ⟨M_c, hMc⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_bound_of_continuousOn
        hE_diff.continuous.continuousOn
      refine isBounded_iff_forall_norm_le.mpr ⟨max M_c 2, ?_⟩
      rintro _ ⟨w, rfl⟩
      by_cases hw : ‖w‖ ≤ max R 0
      · exact (hMc w (mem_closedBall_zero_iff.mpr hw)).trans (le_max_left _ _)
      · have hw' : w ∈ (closedBall (0 : ℂ) R)ᶜ := by
          simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw ⊢
          linarith [le_max_left R 0]
        have hd : ‖E w - 1‖ < 1 := by simpa [dist_eq_norm] using hR hw'
        have := norm_add_le (E w - 1) 1; simp at this
        linarith [le_max_right M_c 2]
    have hconst : ∀ w : ℂ, E w = E z := fun w => hE_diff.apply_eq_apply_of_bounded hE_bd w z
    have hlim_c : Tendsto (fun _ : ℂ => E z) (Bornology.cobounded ℂ) (𝓝 1) :=
      hE_lim.congr fun w => hconst w
    exact tendsto_const_nhds_iff.mp hlim_c
  refine ⟨rfl, fun z hz => ?_, fun z hz => ?_⟩
  · have h := hE_const z; simp only [E, mem_ball_zero_iff.mp hz, ↓reduceIte] at h
    exact (div_eq_one_iff_eq (hp2_ne z hz)).mp h
  · have h := hE_const z
    have h' : M₂_neg z / M₁_neg z = 1 := by
      dsimp only [E] at h; split_ifs at h with hz2
      · rwa [hagree z hz hz2] at h
      · exact h
    exact ((div_eq_one_iff_eq (hn1_ne z hz)).mp h').symm

/-! ### 3. Radial dilation estimate in `WienerSeq` -/

/-- For `F` holomorphic on `r₁ < ‖z‖ < r₂` and `r ∈ (r₁, r₂)`, the dilation difference
`F(ρ z) - F(z)` has `WienerSeq` norm `O(|1 - ρ|)` on `‖z‖ = r` for `ρ` close to `1`. -/
theorem laurentSeq_dilate_sub_le {r₁ r₂ r : ℝ} {F : ℂ → ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hF : DifferentiableOn ℂ F {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    ∃ δ > 0, ∃ C_d ≥ 0, ∀ ρ : ℝ, |ρ - 1| ≤ δ →
      ∃ hdiff : ∃ a b, 0 < a ∧ a < r ∧ r < b ∧
          DifferentiableOn ℂ (fun z => F ((ρ : ℂ) * z) - F z) {z | a < ‖z‖ ∧ ‖z‖ < b},
        ‖laurentSeq r (fun z => F ((ρ : ℂ) * z) - F z) (hr₁.trans h1) hdiff‖ ≤ C_d * |ρ - 1| := by
  have hr_pos : 0 < r := hr₁.trans h1
  let s₁ := (r₁ + r) / 2; let s₂ := (r + r₂) / 2
  let t₁ := (r₁ + s₁) / 2; let t₂ := (s₂ + r₂) / 2
  have hs₁_gt : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < r := by dsimp only [s₁]; linarith
  have hs₂_gt : r < s₂ := by dsimp only [s₂]; linarith
  have hs₂_lt : s₂ < r₂ := by dsimp only [s₂]; linarith
  have ht₁_gt : r₁ < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt : t₁ < s₁ := by dsimp only [t₁]; linarith
  have ht₂_gt : s₂ < t₂ := by dsimp only [t₂]; linarith
  have ht₂_lt : t₂ < r₂ := by dsimp only [t₂]; linarith
  let δ := min ((s₁ - t₁) / (2 * s₁)) ((t₂ - s₂) / (2 * s₂))
  have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr ht₁_lt) (by linarith [hr₁]))
    (div_pos (sub_pos.mpr ht₂_gt) (by linarith [hr_pos]))
  have hδ_lt_half : δ ≤ 1 / 2 := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by linarith [hr₁]) (by norm_num)]; linarith [hr₁, hs₁_gt, ht₁_gt]
  let A_t : Set ℂ := {z : ℂ | t₁ ≤ ‖z‖ ∧ ‖z‖ ≤ t₂}
  have hA_comp : IsCompact A_t :=
    (isCompact_closedBall (0 : ℂ) t₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hopen_F : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A_t ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} :=
    fun z hz => ⟨ht₁_gt.trans_le hz.1, hz.2.trans_lt ht₂_lt⟩
  obtain ⟨M', hM'⟩ := hA_comp.exists_bound_of_continuousOn
    ((hF.analyticOnNhd hopen_F).deriv.continuousOn.mono hA_sub)
  let M_d := max M' 0
  let s₁' := (s₁ + r) / 2; let s₂' := (r + s₂) / 2
  have hs₁'_gt : s₁ < s₁' := by dsimp only [s₁']; linarith
  have hs₁'_lt : s₁' < r := by dsimp only [s₁']; linarith
  have hs₂'_gt : r < s₂' := by dsimp only [s₂']; linarith
  have hs₂'_lt : s₂' < s₂ := by dsimp only [s₂']; linarith
  let C_w := s₂' / (s₂' - r) + s₁' / (r - s₁')
  have hCw_nn : 0 ≤ C_w := add_nonneg (div_nonneg (hr_pos.trans hs₂'_gt).le (sub_pos.mpr hs₂'_gt).le)
    (div_nonneg ((hr₁.trans hs₁_gt).trans hs₁'_gt).le (sub_pos.mpr hs₁'_lt).le)
  have hMd_nn : 0 ≤ M_d := le_max_right _ _
  have hs₂_nn : 0 ≤ s₂ := (hr_pos.trans hs₂_gt).le
  refine ⟨δ, hδ_pos, M_d * s₂ * C_w, mul_nonneg (mul_nonneg hMd_nn hs₂_nn) hCw_nn, fun ρ hρ => ?_⟩
  have hρ_pos : 0 < ρ := by linarith [(abs_le.mp hρ).1]
  have hseg_mem : ∀ z : ℂ, s₁ ≤ ‖z‖ → ‖z‖ ≤ s₂ → ∀ u ∈ Icc (0 : ℝ) 1,
      ((1 + u * (ρ - 1) : ℝ) : ℂ) * z ∈ A_t := fun z hz1 hz2 u ⟨hu0, hu1⟩ => by
    have hfac_pos : 0 < 1 + u * (ρ - 1) := by
      have : |u * (ρ - 1)| ≤ δ := by
        rw [abs_mul, abs_of_nonneg hu0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hρ
      linarith [(abs_le.mp this).1]
    have hn : ‖((1 + u * (ρ - 1) : ℝ) : ℂ) * z‖ = (1 + u * (ρ - 1)) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_pos.le]
    have hlo_d : |ρ - 1| ≤ (s₁ - t₁) / (2 * s₁) := hρ.trans (min_le_left _ _)
    have hhi_d : |ρ - 1| ≤ (t₂ - s₂) / (2 * s₂) := hρ.trans (min_le_right _ _)
    have h1 : t₁ ≤ (1 - |ρ - 1|) * s₁ := by
      have : |ρ - 1| * s₁ ≤ (s₁ - t₁) / 2 := by
        have := (le_div_iff₀ (by linarith [hr₁] : (0 : ℝ) < 2 * s₁)).mp hlo_d; linarith
      linarith
    have h2' : (1 + |ρ - 1|) * s₂ ≤ t₂ := by
      have : |ρ - 1| * s₂ ≤ (t₂ - s₂) / 2 := by
        have := (le_div_iff₀ (by linarith [hr_pos] : (0 : ℝ) < 2 * s₂)).mp hhi_d; linarith
      linarith
    have hfac_lo : 1 - |ρ - 1| ≤ 1 + u * (ρ - 1) := by
      nlinarith [neg_abs_le (ρ - 1), hu0, hu1, abs_nonneg (ρ - 1)]
    have hfac_hi : 1 + u * (ρ - 1) ≤ 1 + |ρ - 1| := by
      nlinarith [le_abs_self (ρ - 1), hu0, hu1, abs_nonneg (ρ - 1)]
    exact ⟨by rw [hn]; nlinarith [hz1, h1, hfac_lo], by rw [hn]; nlinarith [hz2, h2', hfac_hi]⟩
  have hdiff_on : DifferentiableOn ℂ (fun z => F ((ρ : ℂ) * z) - F z) {z | s₁ < ‖z‖ ∧ ‖z‖ < s₂} := by
    refine (hF.comp (differentiableOn_const (ρ : ℂ) |>.mul differentiableOn_id) fun z hz => ?_).sub
      (hF.mono fun z hz => ⟨hs₁_gt.trans hz.1, hz.2.trans hs₂_lt⟩)
    have hmem := hseg_mem z hz.1.le hz.2.le 1 ⟨zero_le_one, le_rfl⟩
    have : ((1 + 1 * (ρ - 1) : ℝ) : ℂ) = (ρ : ℂ) := by push_cast; ring
    rw [this] at hmem; exact hA_sub hmem
  have hbd : ∀ z : ℂ, s₁' ≤ ‖z‖ → ‖z‖ ≤ s₂' → ‖F ((ρ : ℂ) * z) - F z‖ ≤ M_d * s₂ * |ρ - 1| := by
    intro z hz1 hz2
    have hseg : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => F (((1 + s * (ρ - 1) : ℝ) : ℂ) * z))
          (((ρ - 1 : ℝ) : ℂ) * z * deriv F (((1 + u * (ρ - 1) : ℝ) : ℂ) * z)) u := fun u hu => by
      have hm := hA_sub (hseg_mem z (hs₁'_gt.le.trans hz1) (hz2.trans hs₂'_lt.le) u hu)
      have hlin : HasDerivAt (fun s : ℝ => ((1 + s * (ρ - 1) : ℝ) : ℂ) * z) (((ρ - 1 : ℝ) : ℂ) * z) u := by
        have h1' : HasDerivAt (fun s : ℝ => (1 : ℝ) + s * (ρ - 1)) (ρ - 1) u := by
          simpa using (hasDerivAt_id u |>.mul_const (ρ - 1)).const_add 1
        have h2' : HasDerivAt (fun s : ℝ => ((1 + s * (ρ - 1) : ℝ) : ℂ)) ((ρ - 1 : ℝ) : ℂ) u := by
          have hc := (Complex.ofRealCLM.hasFDerivAt (x := 1 + u * (ρ - 1))).comp_hasDerivAt u h1'
          exact hc
        have h3' : HasDerivAt (fun s : ℝ => ((1 + s * (ρ - 1) : ℝ) : ℂ) * z) (((ρ - 1 : ℝ) : ℂ) * z) u :=
          h2'.mul_const z
        exact h3'
      have hcomp : HasDerivAt (fun s : ℝ => F (((1 + s * (ρ - 1) : ℝ) : ℂ) * z))
          (deriv F (((1 + u * (ρ - 1) : ℝ) : ℂ) * z) * (((ρ - 1 : ℝ) : ℂ) * z)) u :=
        ((hF.differentiableAt (hopen_F.mem_nhds hm)).hasDerivAt.scomp u hlin).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      simpa only [mul_comm] using hcomp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1)
      (f := fun s : ℝ => F (((1 + s * (ρ - 1) : ℝ) : ℂ) * z))
      (f' := fun s : ℝ => ((ρ - 1 : ℝ) : ℂ) * z * deriv F (((1 + s * (ρ - 1) : ℝ) : ℂ) * z))
      (C := M_d * s₂ * |ρ - 1|)
      (fun u hu => (hseg u hu).hasDerivWithinAt)
      (fun u hu => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm := hseg_mem z (hs₁'_gt.le.trans hz1) (hz2.trans hs₂'_lt.le) u hu
        have hdb : ‖deriv F (((1 + u * (ρ - 1) : ℝ) : ℂ) * z)‖ ≤ M_d :=
          (hM' _ hm).trans (le_max_left _ _)
        calc |ρ - 1| * ‖z‖ * ‖deriv F (((1 + u * (ρ - 1) : ℝ) : ℂ) * z)‖
            ≤ |ρ - 1| * s₂ * M_d :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hz2.trans hs₂'_lt.le) (abs_nonneg _)) hdb
                (norm_nonneg _) (mul_nonneg (abs_nonneg _) hs₂_nn)
          _ = M_d * s₂ * |ρ - 1| := by ring)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have h1' : ((1 + 1 * (ρ - 1) : ℝ) : ℂ) * z = (ρ : ℂ) * z := by push_cast; ring
    have h0' : ((1 + 0 * (ρ - 1) : ℝ) : ℂ) * z = z := by push_cast; ring
    simpa [h1', h0', Real.norm_eq_abs] using hmv
  refine ⟨⟨s₁, s₂, hr₁.trans hs₁_gt, hs₁_lt, hs₂_gt, hdiff_on⟩, ?_⟩
  have hle := norm_laurentSeq_le (hr₁.trans hs₁_gt) hs₁'_gt hs₁'_lt hs₂'_gt hs₂'_lt
    (mul_nonneg (mul_nonneg hMd_nn hs₂_nn) (abs_nonneg _)) hdiff_on hbd
  calc ‖laurentSeq r (fun z => F ((ρ : ℂ) * z) - F z) (hr₁.trans h1)
        ⟨s₁, s₂, hr₁.trans hs₁_gt, hs₁_lt, hs₂_gt, hdiff_on⟩‖
      ≤ M_d * s₂ * |ρ - 1| * C_w := hle
    _ = M_d * s₂ * C_w * |ρ - 1| := by ring

/-! ### 4. Derivative of the lift projection and global inverse branch -/

/-- Holomorphicity, nonvanishing, and real-symmetry of `M z = (deriv (C.π z 0) (C.w z))⁻¹`. -/
theorem CoverFamily.deriv_pi_w_props {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) :
    let M : ℂ → ℂ := fun z => (deriv (C.π z 0) (C.w z))⁻¹
    DifferentiableOn ℂ M {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} ∧
    (∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 → M z ≠ 0) ∧
    (∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 → M (conj z) = conj (M z)) := by
  intro M
  have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hopen_ann : IsOpen {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmaps : MapsTo (fun z : ℂ => (z, C.w z)) {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1}
      {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ q.2 ∈ C.G q.1 0} := fun z hz =>
    ⟨(C.hr₀_log z hz.1 hz.2).1, (C.hr₀_log z hz.1 hz.2).2, C.hw_mem z hz.1 hz.2⟩
  have hder_eq : ∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 →
      deriv (C.π z 0) (C.w z) =
        fderiv ℂ (fun q : ℂ × ℂ => C.π q.1 0 q.2) (z, C.w z) (0, 1) := fun z hlo hhi => by
    have hf := (C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds (hmaps ⟨hlo, hhi⟩))).hasFDerivAt
    have hin : HasDerivAt (fun y : ℂ => (z, y)) ((0 : ℂ), (1 : ℂ)) (C.w z) :=
      (hasDerivAt_const (C.w z) z).prodMk (hasDerivAt_id (C.w z))
    exact (hf.comp_hasDerivAt (C.w z) hin).deriv
  have hder_ne : ∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 → deriv (C.π z 0) (C.w z) ≠ 0 := fun z hlo hhi =>
    C.hπ_deriv z 0 (C.hr₀_log z hlo hhi).1 (C.hr₀_log z hlo hhi).2 hE0 (C.w z) (C.hw_mem z hlo hhi)
  have hder_diff : DifferentiableOn ℂ (fun z => deriv (C.π z 0) (C.w z))
      {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} := fun z₀ hz₀ => by
    let r₁ := (C.r₀ + ‖z₀‖) / 2
    let r₂ := (‖z₀‖ + 1) / 2
    have hr₁_gt : C.r₀ < r₁ := by dsimp only [r₁]; linarith [hz₀.1]
    have hr₁_lt : r₁ < ‖z₀‖ := by dsimp only [r₁]; linarith [hz₀.1]
    have hr₂_gt : ‖z₀‖ < r₂ := by dsimp only [r₂]; linarith [hz₀.2]
    have hr₂_lt : r₂ < 1 := by dsimp only [r₂]; linarith [hz₀.2]
    let K : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hK_sub : K ⊆ {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
      fun z hz => ⟨hr₁_gt.trans_le hz.1, hz.2.trans_lt hr₂_lt⟩
    obtain ⟨ρ, hρ, hρ_sub⟩ := C.compact_dist_boundary hK_comp hK_sub
    let Q : Set (ℂ × ℂ) := (fun p : ℂ × ℂ => (p.1, C.w p.1 + p.2)) '' (K ×ˢ closedBall (0 : ℂ) (ρ / 2))
    have hQ_comp : IsCompact Q :=
      (hK_comp.prod (isCompact_closedBall (0 : ℂ) (ρ / 2))).image_of_continuousOn
        (continuousOn_fst.prodMk ((C.hw_diff.continuousOn.comp continuousOn_fst
          (show K ×ˢ closedBall (0 : ℂ) (ρ / 2) ⊆ Prod.fst ⁻¹' {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} from
            fun p hp => hK_sub hp.1)).add continuousOn_snd))
    have hQ_sub : Q ⊆ {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ q.2 ∈ C.G q.1 0} := by
      rintro _ ⟨⟨z, d⟩, ⟨hz, hd⟩, rfl⟩
      have hlog := C.hr₀_log z (hK_sub hz).1 (hK_sub hz).2
      refine ⟨hlog.1, hlog.2, hρ_sub z hz ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hd).trans_lt (half_lt_self hρ)
    obtain ⟨B0, hB0⟩ := hQ_comp.exists_bound_of_continuousOn (C.hπ_diff_z.continuousOn.mono hQ_sub)
    have htaylor := wiener_taylor_expand (hr₁ := C.hr₀.trans hr₁_gt) (h1 := hr₁_lt) (h2 := hr₂_gt)
      (hρ := hρ) (hB := le_max_right B0 0) (W := fun q : ℂ × ℂ => C.π q.1 0 q.2)
      (f := C.w) (w := fun z => C.π z 0 (C.w z))
      (C.hw_diff.mono fun z hz => ⟨hr₁_gt.trans hz.1, hz.2.trans hr₂_lt⟩)
      (C.hπ_diff_z.mono fun q hq => by
        have hlog := C.hr₀_log q.1 (hr₁_gt.trans hq.1.1) (hq.1.2.trans hr₂_lt)
        exact ⟨hlog.1, hlog.2, hρ_sub q.1 ⟨hq.1.1.le, hq.1.2.le⟩ (by simpa [mem_ball, dist_eq_norm] using hq.2)⟩)
      (fun q hq1 hq2 => (hB0 q ⟨(q.1, q.2 - C.w q.1), ⟨⟨hq1.1.le, hq1.2.le⟩, mem_closedBall_zero_iff.mpr hq2⟩,
        by ext <;> simp⟩).trans (le_max_left _ _))
      (fun _ _ _ => rfl)
    obtain ⟨_, _, _, _, hMd, _⟩ := htaylor
    exact (hMd.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hr₁_lt, hr₂_gt⟩)).differentiableWithinAt
  have hM_diff : DifferentiableOn ℂ M {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    hder_diff.inv fun z hz => hder_ne z hz.1 hz.2
  have hM_ne : ∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 → M z ≠ 0 := fun z hlo hhi =>
    inv_ne_zero (hder_ne z hlo hhi)
  have hM_sym : ∀ z : ℂ, C.r₀ < ‖z‖ → ‖z‖ < 1 → M (conj z) = conj (M z) := fun z hlo hhi => by
    have hz_log := C.hr₀_log z hlo hhi
    have hlo' : C.r₀ < ‖conj z‖ := by rwa [Complex.norm_conj]
    have hhi' : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
    have hc_log := C.hr₀_log (conj z) hlo' hhi'
    have hzeroE : (fun i : Fin p => (conj ((0 : Fin p → ℂ × ℂ) i).1, conj ((0 : Fin p → ℂ × ℂ) i).2)) = 0 := by
      ext i <;> simp
    have hG_open_c : IsOpen (C.G (conj z) 0) := C.hG_open (conj z) 0 hc_log.1 hc_log.2 hE0
    have hπ_diff_c : DifferentiableOn ℂ (C.π (conj z) 0) (C.G (conj z) 0) := fun y hy =>
      ((C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds ⟨hc_log.1, hc_log.2, hy⟩)).comp y
        ((differentiableAt_const (conj z)).prodMk differentiableAt_id)).differentiableWithinAt
    have hd_c : HasDerivAt (C.π (conj z) 0) (deriv (C.π (conj z) 0) (C.w (conj z))) (C.w (conj z)) :=
      (hπ_diff_c.differentiableAt (hG_open_c.mem_nhds (C.hw_mem (conj z) hlo' hhi'))).hasDerivAt
    have hG_open_z : IsOpen (C.G z 0) := C.hG_open z 0 hz_log.1 hz_log.2 hE0
    have hconj_0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
    have hder_conj : HasDerivAt (fun y => conj (C.π (conj z) 0 (conj y)))
        (conj (deriv (C.π (conj z) 0) (C.w (conj z)))) (C.w z) := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd_c ⊢
      refine ((Complex.continuous_conj.continuousAt.tendsto.comp hd_c).comp hconj_0).congr' ?_
      filter_upwards with t
      simp [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, C.hw_sym z hlo hhi]
    have hev : C.π z 0 =ᶠ[𝓝 (C.w z)] fun y => conj (C.π (conj z) 0 (conj y)) := by
      filter_upwards [hG_open_z.mem_nhds (C.hw_mem z hlo hhi)] with y hy
      have hc := C.hπ_conj z 0 hz_log.1 hz_log.2 hE0 y hy
      rw [hzeroE] at hc
      have := congrArg conj hc
      simpa [Complex.conj_conj] using this.symm
    have hd_eq : deriv (C.π z 0) (C.w z) = conj (deriv (C.π (conj z) 0) (C.w (conj z))) :=
      (hder_conj.congr_of_eventuallyEq hev).deriv
    dsimp only [M]; rw [hd_eq, map_inv₀, Complex.conj_conj]
  exact ⟨hM_diff, hM_ne, hM_sym⟩

/-- Local injectivity of a complex function with nonzero derivative. -/
private theorem locally_inj_of_deriv_ne {g : ℂ → ℂ} {u₀ : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U) (hg : DifferentiableOn ℂ g U) (hder : deriv g u₀ ≠ 0) :
    ∃ δ > 0, ∀ a ∈ ball u₀ δ, ∀ b ∈ ball u₀ δ, g a = g b → a = b := by
  have ha : AnalyticAt ℂ g u₀ := hg.analyticAt (hU.mem_nhds hu₀)
  have hst : HasStrictFDerivAt g
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv g u₀) hder) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) u₀ := by
    have h := ha.hasStrictDerivAt.hasStrictFDerivAt
    convert h using 1; ext v; simp [smul_eq_mul, mul_comm]
  let e := hst.toOpenPartialHomeomorph g
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp e.open_source u₀ hst.mem_toOpenPartialHomeomorph_source
  exact ⟨δ, hδ, fun a ha b hb hab => e.injOn (hsub ha) (hsub hb) hab⟩

/-- Patch `C.local_inverse_branch` over a compact subannulus `r₁ ≤ ‖z‖ ≤ r₂` into a single-valued
real holomorphic inverse branch `W(z, y)` satisfying all hypotheses of `wiener_matching`. -/
theorem CoverFamily.global_inverse_branch {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (hu : Normalized (rows V) u i₀)
    {r₁ r₂ : ℝ} (hlo : C.r₀ < r₁) (h12 : r₁ < r₂) (hhi : r₂ < 1) :
    let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
    ∃ (r₁' r₂' ρ B_W : ℝ) (W : ℂ × ℂ → ℂ),
      C.r₀ < r₁' ∧ r₁' < r₁ ∧ r₂ < r₂' ∧ r₂' < 1 ∧ 0 < ρ ∧ 0 ≤ B_W ∧
      DifferentiableOn ℂ f {z : ℂ | r₁' < ‖z‖ ∧ ‖z‖ < r₂'} ∧
      DifferentiableOn ℂ W {q : ℂ × ℂ | (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') ∧ ‖q.2 - f q.1‖ < ρ} ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ ≤ ρ / 2 → ‖W q‖ ≤ B_W) ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ →
        W q ∈ C.G q.1 0 ∧ C.π q.1 0 (W q) = q.2) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' → W (z, f z) = C.w z) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' →
        deriv (fun y => W (z, y)) (f z) = (deriv (C.π z 0) (C.w z))⁻¹) ∧
      (∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ →
        W (conj q.1, conj q.2) = conj (W q)) ∧
      (∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' → f (conj z) = conj (f z)) := by
  classical
  intro f
  have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hf_d : DifferentiableOn ℂ f (ball 0 1) :=
    (values_diff c₀).differentiableOn.fst.mul hu.diff.snd |>.sub
      ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
  have hf_real : ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z) := fun z hz => by
    dsimp only [f, det]
    have h1 : (values c₀ (conj z)).1 = conj (values c₀ z).1 := by simp [values]
    have h2 : (values c₀ (conj z)).2 = conj (values c₀ z).2 := by simp [values]
    have h3 := congrArg Prod.fst (hu.symm z hz)
    have h4 := congrArg Prod.snd (hu.symm z hz)
    rw [h1, h2, h3, h4]; simp [map_sub, map_mul]
  let K : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hopen_ann : IsOpen {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hloc : ∀ z₀ ∈ K, ∃ (Wz : ℂ × ℂ → ℂ) (δz : ℝ), 0 < δz ∧
      DifferentiableOn ℂ Wz (ball (z₀, f z₀) δz) ∧
      (∀ q ∈ ball (z₀, f z₀) δz,
        (q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ Wz q ∈ C.G q.1 0) ∧ C.π q.1 0 (Wz q) = q.2) ∧
      (∀ z ∈ ball z₀ δz, C.r₀ < ‖z‖ ∧ ‖z‖ < 1 ∧ Wz (z, f z) = C.w z) := by
    intro z₀ hz₀
    have h1 : C.r₀ < ‖z₀‖ := hlo.trans_le hz₀.1
    have h2 : ‖z₀‖ < 1 := hz₀.2.trans_lt hhi
    obtain ⟨hz₀_ne, hl₀⟩ := C.hr₀_log z₀ h1 h2
    obtain ⟨Wz, δ₀, hδ₀, hWz_d, _, hWz_r, hWz_l⟩ :=
      C.local_inverse_branch hz₀_ne hl₀ (C.hw_mem z₀ h1 h2)
    rw [C.hw_proj z₀ h1 h2] at hWz_d hWz_r
    have hcont_pair : ContinuousAt (fun z : ℂ => (z, C.w z)) z₀ :=
      continuousAt_id.prodMk (C.hw_diff.continuousOn.continuousAt (hopen_ann.mem_nhds ⟨h1, h2⟩))
    have hev_left : ∀ᶠ z in 𝓝 z₀, Wz (z, f z) = C.w z := by
      filter_upwards [hcont_pair.tendsto.eventually hWz_l,
        hopen_ann.mem_nhds ⟨h1, h2⟩] with z hz hza
      simpa only [C.hw_proj z hza.1 hza.2] using hz
    have hall : ∀ᶠ z in 𝓝 z₀, C.r₀ < ‖z‖ ∧ ‖z‖ < 1 ∧ Wz (z, f z) = C.w z := by
      filter_upwards [hopen_ann.mem_nhds ⟨h1, h2⟩, hev_left] with z hza hzl
      exact ⟨hza.1, hza.2, hzl⟩
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp hall
    let δz := min δ₀ δ₁
    refine ⟨Wz, δz, lt_min hδ₀ hδ₁, hWz_d.mono (ball_subset_ball (min_le_left _ _)),
      fun q hq => hWz_r q (ball_subset_ball (min_le_left _ _) hq), fun z hz => ?_⟩
    exact hδ₁' (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
  choose Wloc δloc hδloc_pos hWloc_d hWloc_r hWloc_z using fun (z₀ : K) => hloc z₀.1 z₀.2
  -- Shrink each `δloc` so `‖f z - f z₀‖ < δloc / 2` for `z ∈ ball z₀ (δloc / 2)`.
  have hcover_open : ∀ z₀ : K, ∃ η > 0, η ≤ δloc z₀ / 2 ∧
      ∀ z ∈ ball z₀.1 η, C.r₀ < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖f z - f z₀.1‖ < δloc z₀ / 2 ∧ Wloc z₀ (z, f z) = C.w z := by
    intro z₀
    have h2 : ‖z₀.1‖ < 1 := z₀.2.2.trans_lt hhi
    have hcf := hf_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h2))
    obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.continuousAt_iff.mp hcf (δloc z₀ / 2) (half_pos (hδloc_pos z₀))
    let η := min (δloc z₀ / 2) η₁
    refine ⟨η, lt_min (half_pos (hδloc_pos z₀)) hη₁, min_le_left _ _, fun z hz => ?_⟩
    have hz_d : z ∈ ball z₀.1 (δloc z₀) :=
      ball_subset_ball (by linarith [min_le_left (δloc z₀ / 2) η₁, hδloc_pos z₀]) hz
    obtain ⟨ha, hb, hd⟩ := hWloc_z z₀ z hz_d
    have hfd : ‖f z - f z₀.1‖ < δloc z₀ / 2 := by
      simpa [dist_eq_norm] using hη₁' (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
    exact ⟨ha, hb, hfd, hd⟩
  choose ηloc hηloc_pos hηloc_le hηloc_spec using hcover_open
  obtain ⟨F_fin, hF_cov⟩ := hK_comp.elim_finite_subcover (fun z₀ : K => ball z₀.1 (ηloc z₀))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hηloc_pos _)⟩)
  have hF_ne : F_fin.Nonempty := by
    have hz1 : ((r₁ : ℂ)) ∈ K := ⟨by simp [abs_of_pos (C.hr₀.trans hlo)], by simp [abs_of_pos (C.hr₀.trans hlo), h12.le]⟩
    obtain ⟨z₀, hz₀, _⟩ := mem_iUnion₂.mp (hF_cov hz1)
    exact ⟨z₀, hz₀⟩
  let ρ_raw : ℝ := (F_fin.inf' hF_ne fun z₀ => δloc z₀) / 2
  have hρ_raw : 0 < ρ_raw := half_pos ((Finset.lt_inf'_iff hF_ne).mpr fun z₀ _ => hδloc_pos z₀)
  -- Find `r₁' ∈ (C.r₀, r₁)` and `r₂' ∈ (r₂, 1)` such that `{z | r₁' ≤ ‖z‖ ≤ r₂'} ⊆ ⋃ z₀ ∈ F_fin, ball z₀.1 (ηloc z₀)`.
  let U_cov : Set ℂ := ⋃ z₀ ∈ F_fin, ball z₀.1 (ηloc z₀)
  have hU_open : IsOpen U_cov := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨ε_r, hε_r, hε_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hF_cov
  let r₁' := max ((C.r₀ + r₁) / 2) (r₁ - ε_r / 2)
  let r₂' := min ((r₂ + 1) / 2) (r₂ + ε_r / 2)
  have hr₁'_gt : C.r₀ < r₁' := lt_of_lt_of_le (by linarith [hlo]) (le_max_left _ _)
  have hr₁'_lt : r₁' < r₁ := max_lt (by linarith [hlo]) (by linarith)
  have hr₂'_gt : r₂ < r₂' := lt_min (by linarith [hhi]) (by linarith)
  have hr₂'_lt : r₂' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hhi])
  have hAnn_sub : ∀ z : ℂ, r₁' ≤ ‖z‖ → ‖z‖ ≤ r₂' → z ∈ U_cov := fun z hz1 hz2 => by
    apply hε_sub
    rw [mem_thickening_iff]
    have hz_pos : 0 < ‖z‖ := (C.hr₀.trans hr₁'_gt).trans_le hz1
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    let s : ℝ := min (max ‖z‖ r₁) r₂
    have hs_ge : r₁ ≤ s := le_min (le_max_right _ _) h12.le
    have hs_le : s ≤ r₂ := min_le_right _ _
    let w : ℂ := ((s / ‖z‖ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = s := by
      dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ((C.hr₀.trans hlo).le.trans hs_ge) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < ε_r := by
      rw [dist_eq_norm, show z - w = ((1 - s / ‖z‖ : ℝ) : ℂ) * z by dsimp only [w]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show |1 - s / ‖z‖| * ‖z‖ = |‖z‖ - s| by
          rw [show 1 - s / ‖z‖ = (‖z‖ - s) / ‖z‖ by field_simp [hz_pos.ne'], abs_div,
            abs_of_pos hz_pos, div_mul_cancel₀ _ hz_pos.ne']]
      by_cases h1 : ‖z‖ < r₁
      · have : s = r₁ := by dsimp only [s]; rw [max_eq_right h1.le, min_eq_left h12.le]
        rw [this, abs_of_neg (by linarith)]; linarith [le_max_right ((C.r₀ + r₁) / 2) (r₁ - ε_r / 2)]
      · by_cases h2 : r₂ < ‖z‖
        · have : s = r₂ := by dsimp only [s]; rw [max_eq_left (h12.le.trans h2.le), min_eq_right h2.le]
          rw [this, abs_of_pos (by linarith)]; linarith [min_le_right ((r₂ + 1) / 2) (r₂ + ε_r / 2)]
        · push Not at h1 h2
          have : s = ‖z‖ := by dsimp only [s]; rw [max_eq_left h1, min_eq_left h2]
          rw [this, sub_self, abs_zero]; exact hε_r
    exact ⟨w, ⟨hw_norm.symm ▸ hs_ge, hw_norm ▸ hs_le⟩, hdist⟩
  -- For any `z₀ ∈ F_fin` and `z ∈ ball z₀.1 (ηloc z₀)` and `‖y - f z‖ < ρ_raw`, `(z, y) ∈ ball (z₀, f z₀) (δloc z₀)`.
  have hpair_mem : ∀ z₀ ∈ F_fin, ∀ z ∈ ball z₀.1 (ηloc z₀), ∀ y : ℂ, ‖y - f z‖ < ρ_raw →
      (z, y) ∈ ball (z₀.1, f z₀.1) (δloc z₀) := fun z₀ hz₀ z hz y hy => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · exact lt_of_lt_of_le (mem_ball.mp hz) (by linarith [hηloc_le z₀, hδloc_pos z₀])
    · rw [dist_eq_norm]
      have htri := norm_add_le (y - f z) (f z - f z₀.1)
      rw [sub_add_sub_cancel] at htri
      have h1 : ‖y - f z‖ < δloc z₀ / 2 :=
        lt_of_lt_of_le hy (div_le_div_of_nonneg_right (Finset.inf'_le _ hz₀) (by norm_num))
      have h2 := (hηloc_spec z₀ z hz).2.2.1
      linarith
  -- Clopen uniqueness: any two continuous lifts of `y ↦ y` on `ball (f z) ρ_raw` agreeing at `f z` agree everywhere.
  have hlift_uniq : ∀ (z : ℂ) (hz_lo : C.r₀ < ‖z‖) (hz_hi : ‖z‖ < 1) (g₁ g₂ : ℂ → ℂ),
      ContinuousOn g₁ (ball (f z) ρ_raw) → ContinuousOn g₂ (ball (f z) ρ_raw) →
      (∀ y ∈ ball (f z) ρ_raw, g₁ y ∈ C.G z 0 ∧ C.π z 0 (g₁ y) = y) →
      (∀ y ∈ ball (f z) ρ_raw, g₂ y ∈ C.G z 0 ∧ C.π z 0 (g₂ y) = y) →
      g₁ (f z) = g₂ (f z) → ∀ y ∈ ball (f z) ρ_raw, g₁ y = g₂ y := by
    intro z hz_lo hz_hi g₁ g₂ hg₁c hg₂c hg₁ hg₂ heq0
    obtain ⟨hz_ne, hl_z⟩ := C.hr₀_log z hz_lo hz_hi
    have hG_open_z := C.hG_open z 0 hz_ne hl_z hE0
    have hπ_d : DifferentiableOn ℂ (C.π z 0) (C.G z 0) := fun u hu =>
      ((C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds ⟨hz_ne, hl_z, hu⟩)).comp u
        ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
    let S : Set ℂ := {y ∈ ball (f z) ρ_raw | g₁ y = g₂ y}
    have hS_sub : S ⊆ ball (f z) ρ_raw := fun _ h => h.1
    have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun y ⟨hy, heqy⟩ => by
      have hder := C.hπ_deriv z 0 hz_ne hl_z hE0 (g₁ y) (hg₁ y hy).1
      obtain ⟨δu, hδu, hinj⟩ := locally_inj_of_deriv_ne hG_open_z (hg₁ y hy).1 hπ_d hder
      have hc1 := hg₁c.continuousAt (isOpen_ball.mem_nhds hy)
      have hc2 := hg₂c.continuousAt (isOpen_ball.mem_nhds hy)
      filter_upwards [isOpen_ball.mem_nhds hy,
        hc1.tendsto.eventually (ball_mem_nhds (g₁ y) hδu),
        hc2.tendsto.eventually (by rw [← heqy]; exact ball_mem_nhds (g₁ y) hδu)] with y' hy' h1 h2
      exact ⟨hy', hinj _ h1 _ h2 ((hg₁ y' hy').2.trans (hg₂ y' hy').2.symm)⟩
    have hS_closed : IsOpen (ball (f z) ρ_raw \ S) := isOpen_iff_mem_nhds.mpr fun y ⟨hy, hne⟩ => by
      have hne' : g₁ y ≠ g₂ y := fun h => hne ⟨hy, h⟩
      have hc1 := hg₁c.continuousAt (isOpen_ball.mem_nhds hy)
      have hc2 := hg₂c.continuousAt (isOpen_ball.mem_nhds hy)
      filter_upwards [isOpen_ball.mem_nhds hy, (hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hne')] with y' hy' hsub
      exact ⟨hy', fun h => hsub (by change g₁ y' - g₂ y' = 0; rw [h.2, sub_self])⟩
    have hne_S : (ball (f z) ρ_raw ∩ S).Nonempty := ⟨f z, mem_ball_self hρ_raw, mem_ball_self hρ_raw, heq0⟩
    have hsub_all : ball (f z) ρ_raw ⊆ S :=
      (convex_ball (f z) ρ_raw).isPreconnected.subset_left_of_subset_union hS_open hS_closed
        disjoint_sdiff_self_right (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩) hne_S
    exact fun y hy => (hsub_all hy).2
  -- Define `W` by choosing any covering patch `z₀ ∈ F_fin`.
  let Ω : Set (ℂ × ℂ) := {q : ℂ × ℂ | (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') ∧ ‖q.2 - f q.1‖ < ρ_raw}
  let W : ℂ × ℂ → ℂ := fun q =>
    if h : ∃ z₀ ∈ F_fin, q.1 ∈ ball z₀.1 (ηloc z₀) then
      Wloc (Classical.choose h) q
    else 0
  have hW_eq_patch : ∀ z₀ ∈ F_fin, ∀ q : ℂ × ℂ,
      C.r₀ < ‖q.1‖ → ‖q.1‖ < 1 → q.1 ∈ ball z₀.1 (ηloc z₀) → ‖q.2 - f q.1‖ < ρ_raw →
      W q = Wloc z₀ q := fun z₀ hz₀ q hq1 hq2 hqb hqy => by
    have hex : ∃ w ∈ F_fin, q.1 ∈ ball w.1 (ηloc w) := ⟨z₀, hz₀, hqb⟩
    dsimp only [W]; rw [dif_pos hex]
    set z₁ := Classical.choose hex
    obtain ⟨hz₁, hq1b⟩ := Classical.choose_spec hex
    have h1 : ∀ y ∈ ball (f q.1) ρ_raw, Wloc z₁ (q.1, y) ∈ C.G q.1 0 ∧ C.π q.1 0 (Wloc z₁ (q.1, y)) = y := fun y hy => by
      have hp := hpair_mem z₁ hz₁ q.1 hq1b y (by simpa [mem_ball, dist_eq_norm] using hy)
      exact ⟨(hWloc_r z₁ _ hp).1.2.2, (hWloc_r z₁ _ hp).2⟩
    have h2 : ∀ y ∈ ball (f q.1) ρ_raw, Wloc z₀ (q.1, y) ∈ C.G q.1 0 ∧ C.π q.1 0 (Wloc z₀ (q.1, y)) = y := fun y hy => by
      have hp := hpair_mem z₀ hz₀ q.1 hqb y (by simpa [mem_ball, dist_eq_norm] using hy)
      exact ⟨(hWloc_r z₀ _ hp).1.2.2, (hWloc_r z₀ _ hp).2⟩
    have hc1 : ContinuousOn (fun y => Wloc z₁ (q.1, y)) (ball (f q.1) ρ_raw) :=
      ((hWloc_d z₁).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => hpair_mem z₁ hz₁ q.1 hq1b y (by simpa [mem_ball, dist_eq_norm] using hy))
    have hc2 : ContinuousOn (fun y => Wloc z₀ (q.1, y)) (ball (f q.1) ρ_raw) :=
      ((hWloc_d z₀).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => hpair_mem z₀ hz₀ q.1 hqb y (by simpa [mem_ball, dist_eq_norm] using hy))
    have hagree0 : Wloc z₁ (q.1, f q.1) = Wloc z₀ (q.1, f q.1) :=
      (hηloc_spec z₁ q.1 hq1b).2.2.2.trans (hηloc_spec z₀ q.1 hqb).2.2.2.symm
    exact hlift_uniq q.1 hq1 hq2 _ _ hc1 hc2 h1 h2 hagree0 q.2 (by simpa [mem_ball, dist_eq_norm] using hqy)
  have hW_diff : DifferentiableOn ℂ W Ω := fun q hq => by
    obtain ⟨z₀, hz₀, hqb⟩ := mem_iUnion₂.mp (hAnn_sub q.1 hq.1.1.le hq.1.2.le)
    have hq_mem := hpair_mem z₀ hz₀ q.1 hqb q.2 hq.2
    have hopen_Ω : IsOpen Ω := by
      refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
      have h1' := ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hp.1
      have hcf := hf_d.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hp.1.2.trans hr₂'_lt)))
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h1',
        (continuousAt_snd.sub (hcf.comp continuousAt_fst)).norm.eventually (gt_mem_nhds hp.2)] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    have hev : W =ᶠ[𝓝 q] Wloc z₀ := by
      filter_upwards [hopen_Ω.mem_nhds hq, continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hqb)]
        with p hp hpb
      exact hW_eq_patch z₀ hz₀ p (hr₁'_gt.trans hp.1.1) (hp.1.2.trans hr₂'_lt) hpb hp.2
    exact (((hWloc_d z₀).differentiableAt (isOpen_ball.mem_nhds hq_mem)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hW_mem : ∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ_raw →
      W q ∈ C.G q.1 0 ∧ C.π q.1 0 (W q) = q.2 := fun q hq1 hq2 => by
    obtain ⟨z₀, hz₀, hqb⟩ := mem_iUnion₂.mp (hAnn_sub q.1 hq1.1.le hq1.2.le)
    rw [hW_eq_patch z₀ hz₀ q (hr₁'_gt.trans hq1.1) (hq1.2.trans hr₂'_lt) hqb hq2]
    have hp := hpair_mem z₀ hz₀ q.1 hqb q.2 hq2
    exact ⟨(hWloc_r z₀ q hp).1.2.2, (hWloc_r z₀ q hp).2⟩
  have hW_base : ∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' → W (z, f z) = C.w z := fun z h1 h2 => by
    obtain ⟨z₀, hz₀, hqb⟩ := mem_iUnion₂.mp (hAnn_sub z h1.le h2.le)
    rw [hW_eq_patch z₀ hz₀ (z, f z) (hr₁'_gt.trans h1) (h2.trans hr₂'_lt) hqb (by simp [hρ_raw])]
    exact (hηloc_spec z₀ z hqb).2.2.2
  have hW_der : ∀ z : ℂ, r₁' < ‖z‖ → ‖z‖ < r₂' →
      deriv (fun y => W (z, y)) (f z) = (deriv (C.π z 0) (C.w z))⁻¹ := fun z h1 h2 => by
    have hz_lo := hr₁'_gt.trans h1; have hz_hi := h2.trans hr₂'_lt
    obtain ⟨hz_ne, hl_z⟩ := C.hr₀_log z hz_lo hz_hi
    have hG_open_z := C.hG_open z 0 hz_ne hl_z hE0
    have hπ_d : DifferentiableOn ℂ (C.π z 0) (C.G z 0) := fun u hu =>
      ((C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds ⟨hz_ne, hl_z, hu⟩)).comp u
        ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
    have hd_π := (hπ_d.differentiableAt (hG_open_z.mem_nhds (C.hw_mem z hz_lo hz_hi))).hasDerivAt
    have hd_W : HasDerivAt (fun y => W (z, y)) (deriv (fun y => W (z, y)) (f z)) (f z) := by
      have hopen_Ω : IsOpen Ω := by
        refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
        have h1' := ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hp.1
        have hcf := hf_d.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hp.1.2.trans hr₂'_lt)))
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h1',
          (continuousAt_snd.sub (hcf.comp continuousAt_fst)).norm.eventually (gt_mem_nhds hp.2)] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      exact ((hW_diff.differentiableAt (hopen_Ω.mem_nhds ⟨⟨h1, h2⟩, by simp [hρ_raw]⟩)).comp (f z)
        ((differentiableAt_const z).prodMk differentiableAt_id)).hasDerivAt
    have hcomp : HasDerivAt (fun y => C.π z 0 (W (z, y)))
        (deriv (C.π z 0) (C.w z) * deriv (fun y => W (z, y)) (f z)) (f z) := by
      have hd_π' : HasDerivAt (C.π z 0) (deriv (C.π z 0) (C.w z)) (W (z, f z)) := by
        rwa [hW_base z h1 h2]
      exact hd_π'.comp (f z) hd_W
    have hev : (fun y => C.π z 0 (W (z, y))) =ᶠ[𝓝 (f z)] id := by
      filter_upwards [ball_mem_nhds (f z) hρ_raw] with y hy
      exact (hW_mem (z, y) ⟨h1, h2⟩ (by simpa [mem_ball, dist_eq_norm] using hy)).2
    have hmul : deriv (C.π z 0) (C.w z) * deriv (fun y => W (z, y)) (f z) = 1 :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (f z))
    exact eq_inv_of_mul_eq_one_right hmul
  have hW_real : ∀ q : ℂ × ℂ, (r₁' < ‖q.1‖ ∧ ‖q.1‖ < r₂') → ‖q.2 - f q.1‖ < ρ_raw →
      W (conj q.1, conj q.2) = conj (W q) := fun q hq1 hq2 => by
    have hz_lo := hr₁'_gt.trans hq1.1; have hz_hi := hq1.2.trans hr₂'_lt
    have hc_lo : C.r₀ < ‖conj q.1‖ := by rwa [Complex.norm_conj]
    have hc_hi : ‖conj q.1‖ < 1 := by rwa [Complex.norm_conj]
    obtain ⟨hz_ne, hl_z⟩ := C.hr₀_log q.1 hz_lo hz_hi
    have hzeroE : (fun i : Fin p => (conj ((0 : Fin p → ℂ × ℂ) i).1, conj ((0 : Fin p → ℂ × ℂ) i).2)) = 0 := by
      ext i <;> simp
    have hG_c := C.hG_conj q.1 0 hz_ne hl_z hE0
    have hπ_c := C.hπ_conj q.1 0 hz_ne hl_z hE0
    rw [hzeroE] at hG_c hπ_c
    have h1 : ∀ y ∈ ball (f (conj q.1)) ρ_raw,
        W (conj q.1, y) ∈ C.G (conj q.1) 0 ∧ C.π (conj q.1) 0 (W (conj q.1, y)) = y := fun y hy =>
      hW_mem (conj q.1, y) (by simpa [Complex.norm_conj] using hq1) (by simpa [mem_ball, dist_eq_norm] using hy)
    have h2 : ∀ y ∈ ball (f (conj q.1)) ρ_raw,
        conj (W (q.1, conj y)) ∈ C.G (conj q.1) 0 ∧ C.π (conj q.1) 0 (conj (W (q.1, conj y))) = y := fun y hy => by
      have hy' : ‖conj y - f q.1‖ < ρ_raw := by
        rw [mem_ball, dist_eq_norm, hf_real q.1 (mem_ball_zero_iff.mpr hz_hi)] at hy
        rw [show conj y - f q.1 = conj (y - conj (f q.1)) by rw [map_sub, Complex.conj_conj],
          Complex.norm_conj]
        exact hy
      obtain ⟨hgm, hpm⟩ := hW_mem (q.1, conj y) hq1 hy'
      exact ⟨hG_c ▸ ⟨_, hgm, rfl⟩, by rw [hπ_c _ hgm, hpm, Complex.conj_conj]⟩
    have hc1 : ContinuousOn (fun y => W (conj q.1, y)) (ball (f (conj q.1)) ρ_raw) :=
      hW_diff.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨by simpa [Complex.norm_conj] using hq1, by simpa [mem_ball, dist_eq_norm] using hy⟩
    have hc2 : ContinuousOn (fun y => conj (W (q.1, conj y))) (ball (f (conj q.1)) ρ_raw) :=
      Complex.continuous_conj.comp_continuousOn
        (hW_diff.continuousOn.comp (continuousOn_const.prodMk Complex.continuous_conj.continuousOn) fun y hy => by
          have hfc := hf_real q.1 (mem_ball_zero_iff.mpr hz_hi)
          refine ⟨hq1, ?_⟩
          show ‖conj y - f q.1‖ < ρ_raw
          rw [mem_ball, dist_eq_norm, hfc] at hy
          rw [show conj y - f q.1 = conj (y - conj (f q.1)) by rw [map_sub, Complex.conj_conj], Complex.norm_conj]
          exact hy)
    have h0 : W (conj q.1, f (conj q.1)) = conj (W (q.1, conj (f (conj q.1)))) := by
      rw [hf_real q.1 (mem_ball_zero_iff.mpr hz_hi), Complex.conj_conj,
        hW_base q.1 hq1.1 hq1.2,
        show W (conj q.1, conj (f q.1)) = C.w (conj q.1) by
          rw [← hf_real q.1 (mem_ball_zero_iff.mpr hz_hi)]
          exact hW_base (conj q.1) (by simpa [Complex.norm_conj] using hq1.1) (by simpa [Complex.norm_conj] using hq1.2),
        C.hw_sym q.1 hz_lo hz_hi]
    have hy_mem : conj q.2 ∈ ball (f (conj q.1)) ρ_raw := by
      rw [mem_ball, dist_eq_norm, hf_real q.1 (mem_ball_zero_iff.mpr hz_hi), ← map_sub, Complex.norm_conj]
      exact hq2
    simpa [Complex.conj_conj] using hlift_uniq (conj q.1) hc_lo hc_hi _ _ hc1 hc2 h1 h2 h0 (conj q.2) hy_mem
  -- Shrink `(r₁', r₂')` slightly to `(r₁'', r₂'')` so `‖W q‖ ≤ B_W` follows from compactness inside `Ω`.
  let r₁'' := (r₁' + r₁) / 2; let r₂'' := (r₂ + r₂') / 2
  have hr₁''_gt : r₁' < r₁'' := by dsimp only [r₁'']; linarith
  have hr₁''_lt : r₁'' < r₁ := by dsimp only [r₁'']; linarith
  have hr₂''_gt : r₂ < r₂'' := by dsimp only [r₂'']; linarith
  have hr₂''_lt : r₂'' < r₂' := by dsimp only [r₂'']; linarith
  have hK_a : IsCompact {z : ℂ | r₁'' ≤ ‖z‖ ∧ ‖z‖ ≤ r₂''} :=
    (isCompact_closedBall (0 : ℂ) r₂'').of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  let Q : Set (ℂ × ℂ) := (fun p : ℂ × ℂ => (p.1, f p.1 + p.2)) ''
    ({z : ℂ | r₁'' ≤ ‖z‖ ∧ ‖z‖ ≤ r₂''} ×ˢ closedBall (0 : ℂ) (ρ_raw / 2))
  have hQ_comp : IsCompact Q :=
    (hK_a.prod (isCompact_closedBall (0 : ℂ) (ρ_raw / 2))).image_of_continuousOn
      (continuousOn_fst.prodMk
        ((hf_d.continuousOn.comp continuousOn_fst (fun p hp =>
            mem_ball_zero_iff.mpr ((hp.1.2.trans_lt hr₂''_lt).trans hr₂'_lt))).add continuousOn_snd))
  have hQ_sub : Q ⊆ Ω := by
    rintro _ ⟨⟨z, d⟩, ⟨hz, hd⟩, rfl⟩
    refine ⟨⟨hr₁''_gt.trans_le hz.1, hz.2.trans_lt hr₂''_lt⟩, ?_⟩
    have hdn : ‖d‖ ≤ ρ_raw / 2 := mem_closedBall_zero_iff.mp hd
    simpa [add_sub_cancel_left] using hdn.trans_lt (half_lt_self hρ_raw)
  obtain ⟨BW, hBW⟩ := hQ_comp.exists_bound_of_continuousOn (hW_diff.continuousOn.mono hQ_sub)
  have hΩ_sub' : {q : ℂ × ℂ | (r₁'' < ‖q.1‖ ∧ ‖q.1‖ < r₂'') ∧ ‖q.2 - f q.1‖ < ρ_raw} ⊆ Ω :=
    fun q hq => ⟨⟨hr₁''_gt.trans hq.1.1, hq.1.2.trans hr₂''_lt⟩, hq.2⟩
  exact ⟨r₁'', r₂'', ρ_raw, max BW 0, W, hr₁'_gt.trans hr₁''_gt, hr₁''_lt, hr₂''_gt, hr₂''_lt.trans hr₂'_lt,
    hρ_raw, le_max_right _ _,
    hf_d.mono fun z hz => mem_ball_zero_iff.mpr ((hz.2.trans hr₂''_lt).trans hr₂'_lt),
    hW_diff.mono hΩ_sub',
    fun q hq1 hq2 => (hBW q ⟨(q.1, q.2 - f q.1), ⟨⟨hq1.1.le, hq1.2.le⟩, mem_closedBall_zero_iff.mpr hq2⟩,
      by ext <;> simp⟩).trans (le_max_left _ _),
    fun q hq1 hq2 => hW_mem q ⟨hr₁''_gt.trans hq1.1, hq1.2.trans hr₂''_lt⟩ hq2,
    fun z h1 h2 => hW_base z (hr₁''_gt.trans h1) (h2.trans hr₂''_lt),
    fun z h1 h2 => hW_der z (hr₁''_gt.trans h1) (h2.trans hr₂''_lt),
    fun q hq1 hq2 => hW_real q ⟨hr₁''_gt.trans hq1.1, hq1.2.trans hr₂''_lt⟩ hq2,
    fun z _ hhi' => hf_real z (mem_ball_zero_iff.mpr ((hhi'.trans hr₂''_lt).trans hr₂'_lt))⟩

/-! ### 5. One-sided Hardy series helpers for `WienerSeq` -/

private theorem holo_pos_of_projNeg_zero {r : ℝ} (hr : 0 < r) {c : WienerSeq}
    (hc : projNeg c = 0) :
    let g : ℂ → ℂ := fun z => ∑' n : ℕ, c n * (z / (r : ℂ)) ^ n
    ContinuousOn g (closedBall 0 r) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧
    (∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ ‖c‖) ∧
    (∀ z : ℂ, ‖z‖ = r → g z = evalA r c z) ∧
    (IsReal c → ∀ z ∈ closedBall (0 : ℂ) r, g (conj z) = conj (g z)) := by
  intro g
  have hsum_c : Summable (fun n : ℕ => ‖c n‖) :=
    (summable_norm c).comp_injective Int.ofNat_injective
  have hbd_term : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) r, ‖c n * (z / (r : ℂ)) ^ n‖ ≤ ‖c n‖ := fun n z hz => by
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hle : ‖z‖ / r ≤ 1 := (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hz)
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (div_nonneg (norm_nonneg _) hr.le) hle)
  have hg_cont : ContinuousOn g (closedBall 0 r) :=
    continuousOn_tsum (fun n => by fun_prop) hsum_c hbd_term
  have hg_diff : DifferentiableOn ℂ g (ball 0 r) :=
    differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul ((differentiableOn_id.div_const (r : ℂ)).pow n))
      isOpen_ball (fun n z hz => hbd_term n z (ball_subset_closedBall hz))
  have hg_bd : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ ‖c‖ := fun z hz => by
    have hs : Summable (fun n : ℕ => ‖c n * (z / (r : ℂ)) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd_term n z hz) hsum_c
    calc ‖g z‖ ≤ ∑' n : ℕ, ‖c n * (z / (r : ℂ)) ^ n‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖c n‖ := hs.tsum_le_tsum (fun n => hbd_term n z hz) hsum_c
      _ ≤ ∑' k : ℤ, ‖c k‖ := hsum_c.tsum_le_tsum_of_inj Int.ofNat Int.ofNat_injective
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (summable_norm c)
      _ = ‖c‖ := (norm_eq_tsum c).symm
  have hg_eval : ∀ z : ℂ, ‖z‖ = r → g z = evalA r c z := fun z hz => by
    have hsum_z : Summable (fun k : ℤ => c k * (z / (r : ℂ)) ^ k) :=
      Summable.of_norm ((summable_norm c).congr fun k => by
        rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne', one_zpow, mul_one])
    have hneg0 : ∀ n : ℕ, c (-((n : ℤ) + 1)) = 0 := fun n => by
      have h : (projNeg c) (-((n : ℤ) + 1)) = 0 := by rw [hc]; rfl
      rw [projNeg, projSet_apply] at h
      simp only [Set.mem_setOf_eq, show -((n : ℤ) + 1) < 0 by omega, ↓reduceIte] at h
      exact h
    dsimp only [evalA, g]
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => c k * (z / (r : ℂ)) ^ k)
      (hsum_z.comp_injective Int.ofNat_injective)
      (by simp_rw [hneg0, zero_mul]; exact summable_zero)]
    simp_rw [hneg0, zero_mul, tsum_zero, add_zero, zpow_natCast]
  have hg_real : IsReal c → ∀ z ∈ closedBall (0 : ℂ) r, g (conj z) = conj (g z) := fun hcr z _ => by
    dsimp only [g]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hcr n)]
  exact ⟨hg_cont, hg_diff, hg_bd, hg_eval, hg_real⟩

private theorem holo_neg_of_projNonneg_zero {r : ℝ} (hr : 0 < r) {c : WienerSeq}
    (hc : projNonneg c = 0) :
    let g : ℂ → ℂ := fun z => ∑' n : ℕ, c (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1)
    ContinuousOn g {z : ℂ | r ≤ ‖z‖} ∧
    DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} ∧
    (∀ z : ℂ, r ≤ ‖z‖ → ‖g z‖ ≤ ‖c‖) ∧
    (∀ z : ℂ, ‖z‖ = r → g z = evalA r c z) ∧
    (IsReal c → ∀ z : ℂ, r ≤ ‖z‖ → g (conj z) = conj (g z)) := by
  intro g
  let idx : ℕ → ℤ := fun n => -(n : ℤ) - 1
  have hidx_inj : Function.Injective idx := fun a b hab => by dsimp only [idx] at hab; omega
  have hsum_c : Summable (fun n : ℕ => ‖c (idx n)‖) :=
    (summable_norm c).comp_injective hidx_inj
  have hbd_term : ∀ n : ℕ, ∀ z : ℂ, r ≤ ‖z‖ → ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖ ≤ ‖c (idx n)‖ := fun n z hz => by
    have hz_pos : 0 < ‖z‖ := hr.trans_le hz
    rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show idx n = -((n + 1 : ℕ) : ℤ) by dsimp only [idx]; push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (div_nonneg hr.le hz_pos.le) ((div_le_one hz_pos).mpr hz))
  have hg_cont : ContinuousOn g {z : ℂ | r ≤ ‖z‖} :=
    continuousOn_tsum (fun n => continuousOn_const.mul
      ((continuousOn_id.div_const (r : ℂ)).zpow₀ (idx n) fun z hz =>
        Or.inl (div_ne_zero (norm_pos_iff.mp (hr.trans_le hz)) (Complex.ofReal_ne_zero.mpr hr.ne'))))
      hsum_c hbd_term
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} :=
    differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul (fun z hz => by
        have hne : z / (r : ℂ) ≠ 0 := div_ne_zero (norm_pos_iff.mp (hr.trans hz)) (Complex.ofReal_ne_zero.mpr hr.ne')
        have h1 : DifferentiableAt ℂ (fun x : ℂ => x ^ idx n) (z / (r : ℂ)) :=
          (hasDerivAt_zpow (idx n) (z / (r : ℂ)) (Or.inl hne)).differentiableAt
        exact (h1.comp z (differentiableAt_id.div_const (r : ℂ))).differentiableWithinAt))
      (isOpen_lt continuous_const continuous_norm) (fun n z hz => hbd_term n z hz.le)
  have hg_bd : ∀ z : ℂ, r ≤ ‖z‖ → ‖g z‖ ≤ ‖c‖ := fun z hz => by
    have hs : Summable (fun n : ℕ => ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd_term n z hz) hsum_c
    calc ‖g z‖ ≤ ∑' n : ℕ, ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖c (idx n)‖ := hs.tsum_le_tsum (fun n => hbd_term n z hz) hsum_c
      _ ≤ ∑' k : ℤ, ‖c k‖ := hsum_c.tsum_le_tsum_of_inj idx hidx_inj
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (summable_norm c)
      _ = ‖c‖ := (norm_eq_tsum c).symm
  have hg_eval : ∀ z : ℂ, ‖z‖ = r → g z = evalA r c z := fun z hz => by
    have hsum_z : Summable (fun k : ℤ => c k * (z / (r : ℂ)) ^ k) :=
      Summable.of_norm ((summable_norm c).congr fun k => by
        rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne', one_zpow, mul_one])
    have hpos0 : ∀ n : ℕ, c n = 0 := fun n => by
      have h : (projNonneg c) n = 0 := by rw [hc]; rfl
      rw [projNonneg, projSet_apply] at h
      simp only [Set.mem_setOf_eq, Int.natCast_nonneg n, ↓reduceIte] at h
      exact h
    dsimp only [evalA, g]
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => c k * (z / (r : ℂ)) ^ k)
      (by simp_rw [hpos0, zero_mul]; exact summable_zero)
      (hsum_z.comp_injective fun a b hab => by omega)]
    simp_rw [hpos0, zero_mul, tsum_zero, zero_add]
    refine tsum_congr fun n => by
      have : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by ring
      rw [this]
  have hg_real : IsReal c → ∀ z : ℂ, r ≤ ‖z‖ → g (conj z) = conj (g z) := fun hcr z _ => by
    dsimp only [g]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_zpow₀, map_div₀, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hcr _)]
  exact ⟨hg_cont, hg_diff, hg_bd, hg_eval, hg_real⟩

private theorem projNeg_laurentSeq_of_ball {r : ℝ} {h : ℂ → ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hh : DifferentiableOn ℂ h (ball 0 1)) :
    projNeg (laurentSeq r h hr ⟨r / 2, 1, half_pos hr, half_lt_self hr, hr1,
      hh.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩) = 0 := by
  ext k; simp only [projNeg, projSet_apply, lp.coeFn_zero, Pi.zero_apply, Set.mem_setOf_eq]
  split_ifs with hk
  · change laurentCoeff r h k = 0
    dsimp only [laurentCoeff]
    have hnn : 0 ≤ -k - 1 := by omega
    have heq : (∮ w in C(0, r), w ^ (-k - 1) * h w) =
        ∮ w in C(0, r), w ^ (-k - 1).toNat * h w :=
      circleIntegral.integral_congr hr.le fun w _ => by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [heq]
    have hdiff : DifferentiableOn ℂ (fun w => w ^ (-k - 1).toNat * h w) (ball 0 1) :=
      (differentiableOn_id.pow _).mul hh
    rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      countable_empty (hdiff.continuousOn.mono (closedBall_subset_ball hr1))
      (fun w hw => hdiff.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 (ball_subset_closedBall hw.1))))]
    simp
  · rfl

/-! ### 6. Proposition 5.2 (`eq:reflection`): Critical lift reflection -/

private theorem critical_lift_case1_false {e : ℝ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (hcrit : Critical e V) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (hu : Normalized (rows V) u i₀)
    (C : CoverFamily V c₀ i₀ u) {r_w : ℝ} (hr_w_gt : C.r₀ < r_w) (hr_w_lt : r_w < 1)
    {k : ℤ} {M_neg M_pos ap h : ℂ → ℂ} {r₁ Λ : ℝ}
    (hM_ne0 : ∀ z, C.r₀ < ‖z‖ → ‖z‖ < 1 → (deriv (C.π z 0) (C.w z))⁻¹ ≠ 0)
    (hMp_d : DifferentiableOn ℂ M_pos (ball 0 1))
    (hMp_ne : ∀ z ∈ ball 0 1, M_pos z ≠ 0)
    (hM_fac : ∀ z, r_w < ‖z‖ → ‖z‖ < 1 → (deriv (C.π z 0) (C.w z))⁻¹ = z ^ k * M_neg z * M_pos z)
    (hMn_d : DifferentiableOn ℂ M_neg {z | r_w < ‖z‖})
    (hMn_ne : ∀ z, r_w < ‖z‖ → M_neg z ≠ 0)
    (hMn_sym : ∀ z, r_w < ‖z‖ → M_neg (conj z) = conj (M_neg z))
    (hMn_lim : Tendsto M_neg (Bornology.cobounded ℂ) (𝓝 1))
    (hap_d' : DifferentiableOn ℂ ap (ball 0 r_w⁻¹))
    (hap_ne : ∀ z ∈ ball (0 : ℂ) r_w⁻¹, ap z ≠ 0)
    (hap_sym : ∀ z ∈ ball (0 : ℂ) r_w⁻¹, ap (conj z) = conj (ap z))
    (hrat_lim : ∀ η > 0, ∃ s ∈ Ioo r_w 1, ∀ z : ℂ, s < ‖z‖ → ‖z‖ ≤ 1 →
      |‖ap z / (z ^ k * M_neg z)‖ - 1| < η)
    (hr₁_gt : r_w < r₁) (hr₁_lt : r₁ < 1) (hΛ_pos : 0 < Λ) (hΛ_lt : Λ < 1)
    (hh_d : DifferentiableOn ℂ h (ball 0 1))
    (hh_sym : ∀ z ∈ ball (0 : ℂ) 1, h (conj z) = conj (h z))
    (hgh_bd : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → ‖C.w z * (ap z / (z ^ k * M_neg z)) + h z‖ ≤ Λ) :
    False := by
  have hr_w_pos : 0 < r_w := C.hr₀.trans hr_w_gt
  have hr_w_inv_gt : 1 < r_w⁻¹ := (one_lt_inv₀ hr_w_pos).mpr hr_w_lt
  have hrmid_1 : r_w < (r_w + 1) / 2 := by linarith
  have hrmid_2 : (r_w + 1) / 2 < 1 := by linarith
  let a : ℂ → ℂ := fun z => z ^ k * M_neg z
  let g' : ℂ → ℂ := fun z => C.w z * (ap z / a z)
  have ha_d : DifferentiableOn ℂ a {z | r_w < ‖z‖} :=
    DifferentiableOn.mul
      (fun z hz => (hasDerivAt_zpow k z (Or.inl (norm_pos_iff.mp (hr_w_pos.trans hz)))).differentiableAt.differentiableWithinAt)
      hMn_d
  have ha_ne : ∀ z : ℂ, r_w < ‖z‖ → a z ≠ 0 := fun z hz =>
    mul_ne_zero (zpow_ne_zero k (norm_pos_iff.mp (hr_w_pos.trans hz))) (hMn_ne z hz)
  have ha_sym : ∀ z : ℂ, r_w < ‖z‖ → a (conj z) = conj (a z) := fun z hz => by
    dsimp only [a]; rw [map_mul, map_zpow₀, hMn_sym z hz]
  let h_w : ℂ → ℂ := fun z => h z / ap z
  let v : ℂ → ℂ := fun z => C.w z + a z * h_w z
  have hhw_d : DifferentiableOn ℂ h_w (ball 0 1) :=
    hh_d.div (hap_d'.mono (ball_subset_ball hr_w_inv_gt.le))
      (fun z hz => hap_ne z (ball_subset_ball hr_w_inv_gt.le hz))
  have hhw_sym : ∀ z ∈ ball (0 : ℂ) 1, h_w (conj z) = conj (h_w z) := fun z hz => by
    dsimp only [h_w]; rw [map_div₀, hh_sym z hz, hap_sym z (ball_subset_ball hr_w_inv_gt.le hz)]
  have hv_eq : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < 1 → v z = (a z / ap z) * (g' z + h z) := fun z h1 h2 => by
    have h1' : r_w < ‖z‖ := hr₁_gt.trans h1
    have hap0 := hap_ne z (mem_ball_zero_iff.mpr (h2.trans hr_w_inv_gt))
    have ha0 := ha_ne z h1'
    dsimp only [v, g', h_w]; field_simp [hap0, ha0]
  let κ : ℝ := (1 - Λ) / 2
  have hκ_pos : 0 < κ := half_pos (sub_pos.mpr hΛ_lt)
  have hκ_le : κ ≤ 1 := by dsimp only [κ]; linarith
  -- Find `r_v ∈ (r₁, 1)` such that `‖v z‖ ≤ 1 - κ` on `r_v < ‖z‖ < 1`.
  have hrv_ex : ∃ r_v ∈ Ioo r₁ 1, ∀ z : ℂ, r_v < ‖z‖ → ‖z‖ < 1 → ‖v z‖ ≤ 1 - κ := by
    let η := min (κ / (2 * Λ)) (1 / 2)
    have hη_pos : 0 < η := lt_min (div_pos hκ_pos (by linarith)) (by norm_num)
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hrat_lim η hη_pos
    let r_v := (max r₁ s + 1) / 2
    have hrv1 : r₁ < r_v := by dsimp only [r_v]; linarith [le_max_left r₁ s, max_lt hr₁_lt hs2]
    have hrv2 : r_v < 1 := by dsimp only [r_v]; linarith [max_lt hr₁_lt hs2]
    refine ⟨r_v, ⟨hrv1, hrv2⟩, fun z hz1 hz2 => ?_⟩
    have hzs : s < ‖z‖ := by
      have hm : max r₁ s < r_v := by dsimp only [r_v]; linarith [max_lt hr₁_lt hs2]
      exact (le_max_right r₁ s).trans_lt (hm.trans hz1)
    have hzr1 : r₁ < ‖z‖ := hrv1.trans hz1
    have hrat := hs z hzs hz2.le
    have hlo_r : 1 - η < ‖ap z / a z‖ := by linarith [(abs_lt.mp hrat).1]
    have hη_le1 : η ≤ 1 / 2 := min_le_right _ _
    have hη_le2 : η ≤ κ / (2 * Λ) := min_le_left _ _
    have hpos_r : 0 < ‖ap z / a z‖ := by linarith
    have hinv_le : ‖a z / ap z‖ ≤ 1 + κ / Λ := by
      rw [show a z / ap z = (ap z / a z)⁻¹ by rw [inv_div], norm_inv]
      have h1 : (‖ap z / a z‖)⁻¹ ≤ (1 - η)⁻¹ := inv_anti₀ (by linarith) hlo_r.le
      have h2 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      have h3 : 2 * η ≤ κ / Λ := by
        have := mul_le_mul_of_nonneg_left hη_le2 (by norm_num : (0 : ℝ) ≤ 2)
        rwa [show 2 * (κ / (2 * Λ)) = κ / Λ by field_simp [hΛ_pos.ne']] at this
      linarith
    rw [hv_eq z hzr1 hz2, norm_mul]
    calc ‖a z / ap z‖ * ‖g' z + h z‖
        ≤ (1 + κ / Λ) * Λ := mul_le_mul hinv_le (hgh_bd z hzr1 hz2) (norm_nonneg _) (by positivity)
      _ = Λ + κ := by field_simp [hΛ_pos.ne']
      _ = 1 - κ := by dsimp only [κ]; ring
  obtain ⟨r_v, ⟨hrv_gt, hrv_lt⟩, hv_bd⟩ := hrv_ex
  -- Separation annulus around `T` where `det (rows V i₀ z) (rows V j z) ≠ 0` for all `j ≠ i₀`.
  have hsep_ann : ∃ r_sep R_sep : ℝ, 0 < r_sep ∧ r_sep < 1 ∧ 1 < R_sep ∧
      ∀ z : ℂ, r_sep < ‖z‖ → ‖z‖ < R_sep → ∀ j : Fin p, j ≠ i₀ → det (rows V i₀ z) (rows V j z) ≠ 0 := by
    let S_sep : Set ℂ := ⋂ (j : Fin p), if j = i₀ then univ else {z : ℂ | det (rows V i₀ z) (rows V j z) ≠ 0}
    have hS_open : IsOpen S_sep := isOpen_iInter_of_finite fun j => by
      split_ifs with h
      · exact isOpen_univ
      · exact isOpen_ne_fun
          (((values_cont (V i₀)).fst.mul (values_cont (V j)).snd).sub
            ((values_cont (V i₀)).snd.mul (values_cont (V j)).fst)) continuous_const
    have hT_sub : T ⊆ S_sep := fun ζ hζ => mem_iInter.mpr fun j => by
      split_ifs with h
      · exact mem_univ _
      · exact hsep i₀ j (Ne.symm h) ζ (mem_sphere_zero_iff_norm.mp hζ)
    obtain ⟨δ, hδ, hδ_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hS_open hT_sub
    refine ⟨max (1 / 2) (1 - δ / 2), 1 + δ / 2, by positivity, max_lt (by norm_num) (by linarith), by linarith,
      fun z hlo hhi j hj => ?_⟩
    have hz_pos : 0 < ‖z‖ := (by positivity : (0 : ℝ) < max (1 / 2) (1 - δ / 2)).trans hlo
    let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
    have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
      dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        inv_mul_cancel₀ hz_pos.ne'])
    have hd : dist z ζ < δ := by
      rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
        dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne'],
        norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hlo' : 1 - δ / 2 < ‖z‖ := (le_max_right _ _).trans_lt hlo
      rw [abs_lt]; constructor <;> linarith
    have hm := mem_iInter.mp (hδ_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hd⟩)) j
    simpa [hj] using hm
  obtain ⟨r_sep, R_sep, hr_sep_pos, hr_sep_lt, hR_sep_gt, hsep_on⟩ := hsep_ann
  -- Fix `r_in'` strictly between `max (max r_v r_sep) ((r_w + 1) / 2)` and `1`.
  let r_base := max (max r_v r_sep) ((r_w + 1) / 2)
  have hr_base_lt : r_base < 1 := max_lt (max_lt hrv_lt hr_sep_lt) hrmid_2
  let r_in' : ℝ := (r_base + 1) / 2
  have hr_in_gt_rv : r_v < r_in' := lt_of_le_of_lt ((le_max_left r_v r_sep).trans (le_max_left _ _)) (by change r_base < (r_base + 1) / 2; linarith)
  have hr_in_gt_sep : r_sep < r_in' := lt_of_le_of_lt ((le_max_right r_v r_sep).trans (le_max_left _ _)) (by change r_base < (r_base + 1) / 2; linarith)
  have hr_in_gt_rw : r_w < r_in' := lt_of_lt_of_le hrmid_1 ((le_max_right _ _).trans (by change r_base ≤ (r_base + 1) / 2; linarith))
  have hr_in_lt_1 : r_in' < 1 := by dsimp only [r_in']; linarith
  have hr_in_pos : 0 < r_in' := hr_w_pos.trans hr_in_gt_rw
  -- Global inverse branch `W` around `r_in'`.
  let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
  let r_a0 := (r_w + r_in') / 2
  let r_b0 := (r_in' + 1) / 2
  obtain ⟨r₁W, r₂W, ρ_W, B_W, W, hr₁W_gt, hr₁W_lt, hr₂W_gt, hr₂W_lt, hρ_W, hBW_nn,
    hfW_d, hW_d, hW_bd, hW_mem, hW_base, hW_der, hW_real, hfW_real⟩ :=
    CoverFamily.global_inverse_branch C hu
      (hr_w_gt.trans (show r_w < r_a0 by change r_w < (r_w + r_in') / 2; linarith))
      (show r_a0 < r_b0 by change (r_w + r_in') / 2 < (r_in' + 1) / 2; linarith)
      (show r_b0 < 1 by change (r_in' + 1) / 2 < 1; linarith)
  have hr₁W_lt_in : r₁W < r_in' := hr₁W_lt.trans (show r_a0 < r_in' by change (r_w + r_in') / 2 < r_in'; linarith)
  have hr_in_lt_r₂W : r_in' < r₂W := (show r_in' < r_b0 by change r_in' < (r_in' + 1) / 2; linarith).trans hr₂W_gt
  -- Apply `wiener_matching` at `r_in'`.
  have hmatch := wiener_matching (hr₁ := C.hr₀.trans hr₁W_gt) (h1 := hr₁W_lt_in) (h2 := hr_in_lt_r₂W)
    hρ_W hBW_nn hfW_d hW_d hW_bd hW_base
    (fun z h1 h2 => by
      rw [hW_der z h1 h2]; exact hM_ne0 z (hr₁W_gt.trans h1) (h2.trans hr₂W_lt))
    hW_real hfW_real
  obtain ⟨kW, MW_neg, MW_pos, aSeq, aInv, MPosSeq, MPosInv, δ₀_m, C_m, C₂_m,
    hδ₀_m, hC_m, hC₂_m, hMWp_d, hMWp_ne, hMWp_sym, hMWn_d, hMWn_ne, hMWn_sym, hMWn_lim,
    hMW_fac, haSeq_ev, _, _, _, _, _, _, _, hMW_a_r, _, _, _, hmatch_fn⟩ := hmatch
  -- Identify `(kW, MW_neg, MW_pos)` with `(k, M_neg, M_pos)` via `wiener_hopf_unique`.
  have hMW_ann : max r₁W r_w < r₂W := max_lt (hr₁W_lt_in.trans hr_in_lt_r₂W) (hr_in_gt_rw.trans hr_in_lt_r₂W)
  have hMW_eq : kW = k ∧ (∀ z ∈ ball 0 r₂W, MW_pos z = M_pos z) ∧
      (∀ z, max r₁W r_w < ‖z‖ → MW_neg z = M_neg z) :=
    wiener_hopf_unique (lt_of_lt_of_le (C.hr₀.trans hr₁W_gt) (le_max_left _ _)) hMW_ann
      hMWp_d hMWp_ne
      (hMWn_d.mono (show {z : ℂ | max r₁W r_w < ‖z‖} ⊆ {z : ℂ | r₁W < ‖z‖} from
        fun z hz => show r₁W < ‖z‖ from lt_of_le_of_lt (le_max_left _ _) hz))
      (fun z hz => hMWn_ne z (lt_of_le_of_lt (le_max_left _ _) hz)) hMWn_lim
      (fun z h1 h2 => by
        have := hMW_fac z (lt_of_le_of_lt (le_max_left _ _) h1) h2
        dsimp only at this
        rwa [hW_der z (lt_of_le_of_lt (le_max_left _ _) h1) h2] at this)
      (hMp_d.mono (ball_subset_ball hr₂W_lt.le))
      (fun z hz => hMp_ne z (ball_subset_ball hr₂W_lt.le hz))
      (hMn_d.mono (show {z : ℂ | max r₁W r_w < ‖z‖} ⊆ {z : ℂ | r_w < ‖z‖} from
        fun z hz => show r_w < ‖z‖ from lt_of_le_of_lt (le_max_right _ _) hz))
      (fun z hz => hMn_ne z (lt_of_le_of_lt (le_max_right _ _) hz)) hMn_lim
      (fun z h1 h2 => hM_fac z (lt_of_le_of_lt (le_max_right _ _) h1) (h2.trans hr₂W_lt))
  have haSeq_eq : ∀ z : ℂ, ‖z‖ = r_in' → evalA r_in' aSeq z = a z := fun z hz => by
    rw [haSeq_ev z hz, hMW_eq.1, hMW_eq.2.2 z (by
      rw [hz]; exact max_lt hr₁W_lt_in hr_in_gt_rw)]
  -- Prepare `hSeq` (`projNeg hSeq = 0`, `IsReal hSeq`) and radial dilation estimates for `C.w` and `a * h_w`.
  let hSeq : WienerSeq := laurentSeq r_in' h_w hr_in_pos
    ⟨r_in' / 2, 1, half_pos hr_in_pos, half_lt_self hr_in_pos, hr_in_lt_1,
      hhw_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩
  have hhSeq_pneg : projNeg hSeq = 0 := projNeg_laurentSeq_of_ball hr_in_pos hr_in_lt_1 hhw_d
  have hhSeq_real : IsReal hSeq := fun m =>
    isReal_laurentCoeff hr_in_pos (fun z hz => hhw_sym z (mem_ball_zero_iff.mpr (hz.symm ▸ hr_in_lt_1))) m
  have hhSeq_ev : ∀ z : ℂ, ‖z‖ = r_in' → evalA r_in' hSeq z = h_w z := fun z hz => by
    have hs₁ : (r_in' / 2 + r_in') / 2 < r_in' := by linarith
    have hs₂ : r_in' < (r_in' + 1) / 2 := by linarith
    have hKc : IsCompact {w : ℂ | (r_in' / 2 + r_in') / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ (r_in' + 1) / 2} :=
      (isCompact_closedBall (0 : ℂ) ((r_in' + 1) / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    obtain ⟨Bh, hBh⟩ := hKc.exists_bound_of_continuousOn
      (hhw_d.continuousOn.mono fun w hw => mem_ball_zero_iff.mpr (by linarith [hw.2]))
    exact evalA_laurentSeq (half_pos hr_in_pos) (by linarith) hs₁ hs₂ (by linarith)
      (le_max_right Bh 0) (hhw_d.mono fun w hw => mem_ball_zero_iff.mpr hw.2)
      (fun w a1 a2 => (hBh w ⟨a1, a2⟩).trans (le_max_left _ _))
      (by rw [hz]; exact hs₁) (by rw [hz]; exact hs₂)
  let ah : ℂ → ℂ := fun z => a z * h_w z
  have hah_d : DifferentiableOn ℂ ah {z | r_w < ‖z‖ ∧ ‖z‖ < 1} :=
    (ha_d.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ {z : ℂ | r_w < ‖z‖} from fun _ hz => hz.1)).mul
      (hhw_d.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ ball 0 1 from fun _ hz => mem_ball_zero_iff.mpr hz.2))
  have hcw_d : DifferentiableOn ℂ C.w {z | r_w < ‖z‖ ∧ ‖z‖ < 1} :=
    C.hw_diff.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} from
      fun z hz => ⟨hr_w_gt.trans hz.1, hz.2⟩)
  have hv_d : DifferentiableOn ℂ v {z | r_w < ‖z‖ ∧ ‖z‖ < 1} := hcw_d.add hah_d
  obtain ⟨δ_dw, hδ_dw, C_dw, hC_dw_nn, hdw_bd⟩ :=
    laurentSeq_dilate_sub_le hr_w_pos hr_in_gt_rw hr_in_lt_1 hcw_d
  obtain ⟨δ_dah, hδ_dah, C_dah, hC_dah_nn, hdah_bd⟩ :=
    laurentSeq_dilate_sub_le hr_w_pos hr_in_gt_rw hr_in_lt_1 hah_d
  let C_lin : ℝ := ‖conv aSeq hSeq‖ + C_dw + C_dah
  let M_q : ℝ := C₂_m * (C_lin ^ 2 + C_dw + C_dah)
  have hMq_nn : 0 ≤ M_q := by positivity
  -- Bound `‖a z‖ ≤ M_a` on `r_in' ≤ ‖z‖ ≤ 1`.
  have hK_a1 : IsCompact {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  obtain ⟨Ma0, hMa0⟩ := hK_a1.exists_bound_of_continuousOn
    (ha_d.continuousOn.mono fun z hz => hr_in_gt_rw.trans_le hz.1)
  let M_a : ℝ := max Ma0 0
  have hMa_nn : 0 ≤ M_a := le_max_right _ _
  have hMa_bd : ∀ z : ℂ, r_in' ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖a z‖ ≤ M_a := fun z h1 h2 =>
    (hMa0 z ⟨h1, h2⟩).trans (le_max_left _ _)
  -- Apply `inward_displacement` with `r_v := r_in'` and `M := M_a * M_q`!
  obtain ⟨r_out, ⟨hr_out_gt, hr_out_lt⟩, t₀_in, ⟨ht₀_in_pos, ht₀_in_lt⟩, hinward⟩ :=
    inward_displacement C hr_in_pos hr_in_lt_1 hκ_pos hκ_le (mul_nonneg hMa_nn hMq_nn)
      (fun z h1 h2 => hv_bd z (hr_in_gt_rv.trans h1) h2)
  have hr_out_gt_in : r_in' < r_out := (le_max_right C.r₀ r_in').trans_lt hr_out_gt
  -- Compact interior ball margin for `C.w` on `r_in' ≤ ‖z‖ ≤ r_out`.
  let K_in : Set ℂ := {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ ≤ r_out}
  have hKin_comp : IsCompact K_in :=
    (isCompact_closedBall (0 : ℂ) r_out).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  obtain ⟨δ_K, hδ_K, hδ_K_sub⟩ := C.compact_dist_boundary hKin_comp
    (fun z hz => ⟨(hr_w_gt.trans hr_in_gt_rw).trans_le hz.1, hz.2.trans_lt hr_out_lt⟩)
  -- Compact avoidance margin on `closedBall 0 r_in'` for `y ↦ values c₀ z + y • bDir V i₀ z 0`.
  have hf_ball_d : DifferentiableOn ℂ f (ball 0 1) :=
    (values_diff c₀).differentiableOn.fst.mul hu.diff.snd |>.sub
      ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
  have hf_ball_real : ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z) := fun z hz => by
    dsimp only [f, det]
    have h1 : (values c₀ (conj z)).1 = conj (values c₀ z).1 := by simp [values]
    have h2 : (values c₀ (conj z)).2 = conj (values c₀ z).2 := by simp [values]
    rw [h1, h2, congrArg Prod.fst (hu.symm z hz), congrArg Prod.snd (hu.symm z hz)]
    simp [map_sub, map_mul]
  have htube_in : ∃ δ_f > 0, ∀ z ∈ closedBall (0 : ℂ) r_in', ∀ y : ℂ, ‖y - f z‖ < δ_f →
      ∀ i : Fin p, product (rows V i z) (values c₀ z + y • bDir V i₀ z 0) ≠ 0 := by
    have hu_eq : ∀ z ∈ closedBall (0 : ℂ) r_in', values c₀ z + f z • bDir V i₀ z 0 = u z := fun z hz => by
      have hzD : z ∈ D := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr_in_lt_1)
      have h1 : product (vRow V z 0 i₀) (values c₀ z) = 1 := by
        unfold vRow rows; simp [hc z]
      have h2 : product (vRow V z 0 i₀) (u z) = 1 := by
        unfold vRow; simpa using hu.one z hzD
      simpa [bDir, vRow, rows, f] using (coord_recon h1 h2).symm
    let S_av : Set (ℂ × ℂ) := ⋂ i : Fin p, {q : ℂ × ℂ |
      product (rows V i q.1) (values c₀ q.1 + q.2 • bDir V i₀ q.1 0) ≠ 0}
    have hSav_open : IsOpen S_av := isOpen_iInter_of_finite fun i => by
      refine isOpen_ne_fun ?_ continuous_const
      have hvi : Continuous (fun q : ℂ × ℂ => rows V i q.1) := (values_cont (V i)).comp continuous_fst
      have hci : Continuous (fun q : ℂ × ℂ => values c₀ q.1) := (values_cont c₀).comp continuous_fst
      have hvi₀ : Continuous (fun q : ℂ × ℂ => values (V i₀) q.1) := (values_cont (V i₀)).comp continuous_fst
      have hbi : Continuous (fun q : ℂ × ℂ => bDir V i₀ q.1 0) := by
        have : (fun q : ℂ × ℂ => bDir V i₀ q.1 0) = fun q => (-(values (V i₀) q.1).2, (values (V i₀) q.1).1) := by
          funext q; unfold bDir vRow rows; simp
        rw [this]; exact hvi₀.snd.neg.prodMk hvi₀.fst
      exact product_cont.comp (hvi.prodMk (hci.add (continuous_snd.smul hbi)))
    have hGr_comp : IsCompact ((fun z : ℂ => (z, f z)) '' closedBall (0 : ℂ) r_in') :=
      (isCompact_closedBall (0 : ℂ) r_in').image_of_continuousOn
        (continuousOn_id.prodMk (hf_ball_d.continuousOn.mono (closedBall_subset_ball hr_in_lt_1)))
    have hGr_sub : (fun z : ℂ => (z, f z)) '' closedBall (0 : ℂ) r_in' ⊆ S_av := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iInter.mpr fun i => by
        change product (rows V i z) (values c₀ z + f z • bDir V i₀ z 0) ≠ 0
        rw [hu_eq z hz]
        exact hu.ne i z (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr_in_lt_1))
    obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := hGr_comp.exists_thickening_subset_open hSav_open hGr_sub
    refine ⟨δ_f, hδ_f, fun z hz y hy i => ?_⟩
    have hm : (z, y) ∈ S_av := hδ_f_sub (mem_thickening_iff.mpr
      ⟨(z, f z), ⟨z, hz, rfl⟩, by rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt hδ_f hy⟩)
    exact mem_iInter.mp hm i
  obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := htube_in
  -- Uniform bound on `‖v z - C.w z‖` and uniform continuity of `C.w` on a slightly larger compact annulus.
  let r_lo_u := (r_w + r_in') / 2
  let r_hi_u := (r_out + 1) / 2
  let K_u : Set ℂ := {z : ℂ | r_lo_u ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi_u}
  have hKu_comp : IsCompact K_u :=
    (isCompact_closedBall (0 : ℂ) r_hi_u).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hKu_sub : K_u ⊆ {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} := fun z hz => by
    change r_lo_u ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi_u at hz
    have hlo_u : r_w < r_lo_u := by change r_w < (r_w + r_in') / 2; linarith
    have hhi_u : r_hi_u < 1 := by change (r_out + 1) / 2 < 1; linarith
    exact ⟨hlo_u.trans_le hz.1, hz.2.trans_lt hhi_u⟩
  have huc_w := hKu_comp.uniformContinuousOn_of_continuous (hcw_d.continuousOn.mono hKu_sub)
  obtain ⟨δ_u, hδ_u, hδ_u'⟩ := Metric.uniformContinuousOn_iff.mp huc_w (δ_K / 3) (by positivity)
  obtain ⟨Mv0, hMv0⟩ := hKu_comp.exists_bound_of_continuousOn ((hv_d.sub hcw_d).continuousOn.mono hKu_sub)
  let M_v := max Mv0 0
  -- Choose a single small `t > 0` satisfying all constraints simultaneously.
  let t_bnd := min (min (min (Real.sqrt (min δ_dw δ_dah) / 2) (1 / 2)) t₀_in)
    (min (min (δ₀_m / (2 * (C_lin + 1))) (min (ρ_W / 2) δ_f / (2 * (C_m * C_lin + 1))))
      (min (min (δ_K / (3 * (M_v + 1))) (Real.sqrt (δ_K / (3 * (M_a * M_q + 1)))))
        (Real.sqrt (min (r_in' - r_lo_u) δ_u / 2))))
  have ht_bnd_pos : 0 < t_bnd := by
    have h1 : 0 < Real.sqrt (min δ_dw δ_dah) / 2 := half_pos (Real.sqrt_pos.mpr (lt_min hδ_dw hδ_dah))
    have h2 : 0 < δ₀_m / (2 * (C_lin + 1)) := div_pos hδ₀_m (by linarith [show 0 ≤ C_lin by positivity])
    have h3 : 0 < min (ρ_W / 2) δ_f / (2 * (C_m * C_lin + 1)) :=
      div_pos (lt_min (half_pos hρ_W) hδ_f) (by linarith [show 0 ≤ C_m * C_lin by positivity])
    have h4 : 0 < δ_K / (3 * (M_v + 1)) := div_pos hδ_K (by linarith [le_max_right Mv0 0])
    have h5 : 0 < Real.sqrt (δ_K / (3 * (M_a * M_q + 1))) :=
      Real.sqrt_pos.mpr (div_pos hδ_K (by linarith [mul_nonneg hMa_nn hMq_nn]))
    have h6 : 0 < Real.sqrt (min (r_in' - r_lo_u) δ_u / 2) :=
      Real.sqrt_pos.mpr (half_pos (lt_min (by dsimp only [r_lo_u]; linarith) hδ_u))
    exact lt_min (lt_min (lt_min h1 (by norm_num)) ht₀_in_pos)
      (lt_min (lt_min h2 h3) (lt_min (lt_min h4 h5) h6))
  obtain ⟨t, ht_pos, ht_le_half, ht_le_t₀, ht_sq_le_δ, ht_d, ht_f, ht_v, ht_q, ht_u⟩ :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ t₀_in ∧ t ^ 2 ≤ min δ_dw δ_dah ∧
        t ≤ δ₀_m / (2 * (C_lin + 1)) ∧
        t ≤ min (ρ_W / 2) δ_f / (2 * (C_m * C_lin + 1)) ∧
        t ≤ δ_K / (3 * (M_v + 1)) ∧
        t ≤ Real.sqrt (δ_K / (3 * (M_a * M_q + 1))) ∧
        t ≤ Real.sqrt (min (r_in' - r_lo_u) δ_u / 2) := by
    refine ⟨t_bnd, ht_bnd_pos,
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_,
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have ht_le : t_bnd ≤ Real.sqrt (min δ_dw δ_dah) / 2 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hsq : t_bnd ^ 2 ≤ (Real.sqrt (min δ_dw δ_dah) / 2) ^ 2 := by nlinarith [ht_bnd_pos]
    rw [div_pow, Real.sq_sqrt (lt_min hδ_dw hδ_dah).le] at hsq
    linarith [lt_min hδ_dw hδ_dah]
  clear t_bnd ht_bnd_pos
  have ht_sq_r : t ^ 2 < min (r_in' - r_lo_u) δ_u := by
    have hlo_sub : 0 < r_in' - r_lo_u := by change 0 < r_in' - (r_w + r_in') / 2; linarith
    have hsq : t ^ 2 ≤ min (r_in' - r_lo_u) δ_u / 2 := by
      have := sq_le_sq' (by linarith [ht_pos, Real.sqrt_nonneg (min (r_in' - r_lo_u) δ_u / 2)]) ht_u
      rwa [Real.sq_sqrt (half_pos (lt_min hlo_sub hδ_u)).le] at this
    linarith [lt_min hlo_sub hδ_u]
  have ht_sq_l : t ^ 2 < r_in' - r_lo_u := ht_sq_r.trans_le (min_le_left _ _)
  let ρ : ℝ := 1 - t ^ 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; nlinarith [ht_pos, ht_le_half]
  have hρ_lt_1 : ρ < 1 := by dsimp only [ρ]; nlinarith [ht_pos]
  have hρ_inv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ_lt_1
  have hρ_sub : |ρ - 1| = t ^ 2 := by
    dsimp only [ρ]; rw [show 1 - t ^ 2 - 1 = -(t ^ 2) by ring, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)]
  obtain ⟨hdw_ex, hdw_norm⟩ := hdw_bd ρ (by rw [hρ_sub]; exact ht_sq_le_δ.trans (min_le_left _ _))
  obtain ⟨hdah_ex, hdah_norm⟩ := hdah_bd ρ (by rw [hρ_sub]; exact ht_sq_le_δ.trans (min_le_right _ _))
  let dwSeq := laurentSeq r_in' (fun z => C.w ((ρ : ℂ) * z) - C.w z) hr_in_pos hdw_ex
  let dahSeq := laurentSeq r_in' (fun z => ah ((ρ : ℂ) * z) - ah z) hr_in_pos hdah_ex
  let eSeq : WienerSeq := dwSeq + (t : ℂ) • dahSeq
  have hC_lin_def : C_lin = ‖conv aSeq hSeq‖ + C_dw + C_dah := rfl
  have heSeq_norm : ‖eSeq‖ ≤ (C_dw + C_dah) * t ^ 2 := by
    calc ‖dwSeq + (t : ℂ) • dahSeq‖
        ≤ ‖dwSeq‖ + ‖(t : ℂ) • dahSeq‖ := norm_add_le _ _
      _ = ‖dwSeq‖ + t * ‖dahSeq‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      _ ≤ C_dw * t ^ 2 + t * (C_dah * t ^ 2) := by
          rw [hρ_sub] at hdw_norm hdah_norm
          exact add_le_add hdw_norm (mul_le_mul_of_nonneg_left hdah_norm ht_pos.le)
      _ ≤ C_dw * t ^ 2 + 1 * (C_dah * t ^ 2) := by
          have := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) (mul_nonneg hC_dah_nn (sq_nonneg t))
          linarith
      _ = (C_dw + C_dah) * t ^ 2 := by ring
  let wSeq_r := laurentSeq r_in' C.w hr_in_pos ⟨r₁W, r₂W, C.hr₀.trans hr₁W_gt, hr₁W_lt_in, hr_in_lt_r₂W,
    (hW_d.comp (differentiableOn_id.prodMk hfW_d) fun z hz => ⟨hz, by simp [hρ_W]⟩).congr
      fun z hz => (hW_base z hz.1 hz.2).symm⟩
  let fSeq_r := laurentSeq r_in' f hr_in_pos ⟨r₁W, r₂W, C.hr₀.trans hr₁W_gt, hr₁W_lt_in, hr_in_lt_r₂W, hfW_d⟩
  let w₀Seq : WienerSeq := wSeq_r + (t : ℂ) • conv aSeq hSeq + eSeq
  have hw₀_diff_norm : ‖w₀Seq - wSeq_r‖ ≤ C_lin * t := by
    have h1 : w₀Seq - wSeq_r = (t : ℂ) • conv aSeq hSeq + eSeq := by
      dsimp only [w₀Seq]; rw [add_assoc, add_sub_cancel_left]
    rw [h1]
    have ht_sq_le_t : t ^ 2 ≤ t := by
      rw [sq]; exact mul_le_of_le_one_right ht_pos.le (by linarith)
    have hle_e : (C_dw + C_dah) * t ^ 2 ≤ (C_dw + C_dah) * t :=
      mul_le_mul_of_nonneg_left ht_sq_le_t (add_nonneg hC_dw_nn hC_dah_nn)
    have hsm : ‖(t : ℂ) • conv aSeq hSeq‖ = t * ‖conv aSeq hSeq‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc ‖(t : ℂ) • conv aSeq hSeq + eSeq‖
        ≤ ‖(t : ℂ) • conv aSeq hSeq‖ + ‖eSeq‖ := norm_add_le _ _
      _ = t * ‖conv aSeq hSeq‖ + ‖eSeq‖ := by rw [hsm]
      _ ≤ t * ‖conv aSeq hSeq‖ + (C_dw + C_dah) * t ^ 2 := add_le_add le_rfl heSeq_norm
      _ ≤ t * ‖conv aSeq hSeq‖ + (C_dw + C_dah) * t := add_le_add le_rfl hle_e
      _ = C_lin * t := by rw [hC_lin_def]; ring
  have hC_lin_nn : 0 ≤ C_lin := by rw [hC_lin_def]; positivity
  have hw₀_lt_δ₀ : ‖w₀Seq - wSeq_r‖ < δ₀_m := by
    have h1 : C_lin * t ≤ C_lin * (δ₀_m / (2 * (C_lin + 1))) :=
      mul_le_mul_of_nonneg_left ht_d hC_lin_nn
    have h2 : C_lin * (δ₀_m / (2 * (C_lin + 1))) < δ₀_m := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 2 * (C_lin + 1)), mul_comm δ₀_m]
      exact mul_lt_mul_of_pos_right (by linarith) hδ₀_m
    exact lt_of_le_of_lt (hw₀_diff_norm.trans h1) h2
  -- Match on `‖z‖ = r_in'` using `wiener_matching`!
  obtain ⟨f₀Seq, q_neg, hfp_neg, hqn_nn, hsum_bd, hmatch_eq, hreal_fn, hq_quad⟩ := hmatch_fn w₀Seq hw₀_lt_δ₀
  have hq_norm : ‖q_neg‖ ≤ M_q * t ^ 2 := by
    have h := hq_quad hSeq t eSeq hhSeq_pneg rfl
    have hsq : ‖w₀Seq - wSeq_r‖ ^ 2 ≤ C_lin ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg (w₀Seq - wSeq_r)) hw₀_diff_norm 2
      rwa [mul_pow] at this
    calc ‖q_neg‖ ≤ C₂_m * (‖w₀Seq - wSeq_r‖ ^ 2 + ‖eSeq‖) := h
      _ ≤ C₂_m * (C_lin ^ 2 * t ^ 2 + (C_dw + C_dah) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsq heSeq_norm) hC₂_m.le
      _ = M_q * t ^ 2 := by dsimp only [M_q]; ring
  have hf_diff_norm : ‖f₀Seq - fSeq_r‖ < min (ρ_W / 2) δ_f := by
    have h1 : ‖f₀Seq - fSeq_r‖ ≤ C_m * C_lin * t := by
      have ha : ‖f₀Seq - fSeq_r‖ ≤ C_m * ‖w₀Seq - wSeq_r‖ :=
        (le_add_of_nonneg_right (norm_nonneg q_neg)).trans hsum_bd
      have hb : C_m * ‖w₀Seq - wSeq_r‖ ≤ C_m * (C_lin * t) :=
        mul_le_mul_of_nonneg_left hw₀_diff_norm hC_m.le
      exact (ha.trans hb).trans_eq (mul_assoc _ _ _).symm
    have h2 : C_m * C_lin * t < min (ρ_W / 2) δ_f := by
      have hcl_nn : 0 ≤ C_m * C_lin := mul_nonneg hC_m.le hC_lin_nn
      have hden_pos : 0 < 2 * (C_m * C_lin + 1) := by linarith
      have ha : C_m * C_lin * t ≤ C_m * C_lin * (min (ρ_W / 2) δ_f / (2 * (C_m * C_lin + 1))) :=
        mul_le_mul_of_nonneg_left ht_f hcl_nn
      have hb : C_m * C_lin * (min (ρ_W / 2) δ_f / (2 * (C_m * C_lin + 1))) < min (ρ_W / 2) δ_f := by
        rw [← mul_div_assoc, div_lt_iff₀ hden_pos, mul_comm (min (ρ_W / 2) δ_f)]
        exact mul_lt_mul_of_pos_right (by linarith) (lt_min (half_pos hρ_W) hδ_f)
      exact lt_of_le_of_lt ha hb
    exact lt_of_le_of_lt h1 h2
  have hρr_gt_rw : r_w < ρ * r_in' := by
    have hlo_u : r_w < r_lo_u := by dsimp only [r_lo_u]; linarith [hr_in_gt_rw]
    have hsub : r_lo_u < ρ * r_in' := by
      have h1 : t ^ 2 * r_in' ≤ t ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg t) hr_in_lt_1.le
      have h2 : r_lo_u < r_in' - t ^ 2 := lt_sub_comm.mp ht_sq_l
      calc r_lo_u < r_in' - t ^ 2 := h2
        _ ≤ r_in' - t ^ 2 * r_in' := sub_le_sub_left h1 r_in'
        _ = ρ * r_in' := by dsimp only [ρ]; ring
    exact hlo_u.trans hsub
  have hw₀_real : IsReal w₀Seq := by
    have hwSeq_real : IsReal wSeq_r := fun m =>
      isReal_laurentCoeff hr_in_pos (fun z hz =>
        C.hw_sym z ((hr_w_gt.trans hr_in_gt_rw).trans_le hz.symm.le) (hz.symm ▸ hr_in_lt_1)) m
    have haSeq_real : IsReal aSeq := by
      have : ∀ z : ℂ, ‖z‖ = r_in' → evalA r_in' aSeq (conj z) = conj (evalA r_in' aSeq z) := fun z hz => by
        rw [haSeq_eq (conj z) (by rwa [Complex.norm_conj]), haSeq_eq z hz, ha_sym z (hz.symm ▸ hr_in_gt_rw)]
      intro m
      have h1 : laurentCoeff r_in' (evalA r_in' aSeq) m = aSeq m := laurentCoeff_evalA hr_in_pos aSeq m
      rw [← h1]; exact isReal_laurentCoeff hr_in_pos this m
    have hdw_real : IsReal dwSeq := fun m =>
      isReal_laurentCoeff hr_in_pos (fun z hz => by
        rw [map_sub, show (ρ : ℂ) * conj z = conj ((ρ : ℂ) * z) by rw [map_mul, Complex.conj_ofReal]]
        have hρz_lo : C.r₀ < ‖(ρ : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hz]
          exact hr_w_gt.trans hρr_gt_rw
        have hρz_hi : ‖(ρ : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hz]
          exact (mul_lt_mul_of_pos_right hρ_lt_1 hr_in_pos).trans (by rw [one_mul]; exact hr_in_lt_1)
        rw [C.hw_sym _ hρz_lo hρz_hi, C.hw_sym z ((hr_w_gt.trans hr_in_gt_rw).trans_le hz.symm.le) (hz.symm ▸ hr_in_lt_1)]) m
    have hdah_real : IsReal dahSeq := fun m =>
      isReal_laurentCoeff hr_in_pos (fun z hz => by
        rw [map_sub, show (ρ : ℂ) * conj z = conj ((ρ : ℂ) * z) by rw [map_mul, Complex.conj_ofReal]]
        have hρz_lo : r_w < ‖(ρ : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hz]; exact hρr_gt_rw
        have hρz_hi : ‖(ρ : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hz]
          exact (mul_lt_mul_of_pos_right hρ_lt_1 hr_in_pos).trans (by rw [one_mul]; exact hr_in_lt_1)
        dsimp only [ah]
        rw [map_mul, map_mul, ← map_mul (starRingEnd ℂ) (ρ : ℂ) z,
          ha_sym _ hρz_lo, hhw_sym _ (mem_ball_zero_iff.mpr hρz_hi),
          ha_sym z (hz.symm ▸ hr_in_gt_rw), hhw_sym z (mem_ball_zero_iff.mpr (hz.symm ▸ hr_in_lt_1))]
        simp only [map_mul]) m
    have hsmul_real : ∀ (s : ℝ) (c : WienerSeq), IsReal c → IsReal ((s : ℂ) • c) := fun s c hc m => by
      change ((s : ℂ) * c m).im = 0
      rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hc m)]
    exact (hwSeq_real.add (hsmul_real t _ (haSeq_real.conv hhSeq_real))).add
      (hdw_real.add (hsmul_real t _ hdah_real))
  obtain ⟨hf_diff_real, hq_real⟩ := hreal_fn hw₀_real
  -- Construct the inner holomorphic function `f_in` and outer corrected lift `w_corr`.
  obtain ⟨hf_in_cont0, hf_in_diff0, hf_in_bd0, hf_in_ev0, hf_in_real0⟩ := holo_pos_of_projNeg_zero hr_in_pos hfp_neg
  obtain ⟨hq_cont, hq_diff, hq_bd, hq_ev, hq_real_fn⟩ := holo_neg_of_projNonneg_zero hr_in_pos hqn_nn
  let f_in : ℂ → ℂ := fun z => f z + ∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in' : ℂ)) ^ n
  let q_fn : ℂ → ℂ := fun z => ∑' n : ℕ, q_neg (-(n : ℤ) - 1) * (z / (r_in' : ℂ)) ^ (-(n : ℤ) - 1)
  let w₀_fn : ℂ → ℂ := fun z => (1 - (t : ℂ)) * C.w ((ρ : ℂ) * z) + (t : ℂ) * v ((ρ : ℂ) * z)
  let w_corr : ℂ → ℂ := fun z => w₀_fn z + a z * q_fn z
  have hf_ball_d : DifferentiableOn ℂ f (ball 0 1) :=
    (values_diff c₀).differentiableOn.fst.mul hu.diff.snd |>.sub
      ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
  have hf_in_cont : ContinuousOn f_in (closedBall 0 r_in') :=
    (hf_ball_d.continuousOn.mono (closedBall_subset_ball hr_in_lt_1)).add hf_in_cont0
  have hf_in_diff : DifferentiableOn ℂ f_in (ball 0 r_in') :=
    (hf_ball_d.mono (ball_subset_ball hr_in_lt_1.le)).add hf_in_diff0
  have hw_corr_eq_T : ∀ z : ℂ, ‖z‖ = r_in' → evalA r_in' w₀Seq z = w₀_fn z := fun z hz => by
    dsimp only [w₀Seq, eSeq, w₀_fn]
    rw [evalA_add r_in' _ _ hz hr_in_pos, evalA_add r_in' _ _ hz hr_in_pos, evalA_smul,
      evalA_add r_in' _ _ hz hr_in_pos, evalA_smul,
      evalA_conv hr_in_pos aSeq hSeq hz, haSeq_eq z hz, hhSeq_ev z hz]
    have hw_ev : evalA r_in' wSeq_r z = C.w z := by
      have h1 : ∃ s₁ s₂, r₁W < s₁ ∧ s₁ < r_in' ∧ r_in' < s₂ ∧ s₂ < r₂W :=
        ⟨(r₁W + r_in') / 2, (r_in' + r₂W) / 2, by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨s₁, s₂, a1, a2, a3, a4⟩ := h1
      have hKc : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
        (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨Bw, hBw⟩ := hKc.exists_bound_of_continuousOn
        (C.hw_diff.continuousOn.mono fun w hw => ⟨(hr₁W_gt.trans a1).trans_le hw.1, (hw.2.trans_lt a4).trans hr₂W_lt⟩)
      exact evalA_laurentSeq (C.hr₀.trans hr₁W_gt) a1 a2 a3 a4 (le_max_right Bw 0)
        ((hW_d.comp (differentiableOn_id.prodMk hfW_d) fun w hw => ⟨hw, by simp [hρ_W]⟩).congr
          fun w hw => (hW_base w hw.1 hw.2).symm)
        (fun w w1 w2 => (hBw w ⟨w1, w2⟩).trans (le_max_left _ _))
        (by rw [hz]; exact a2) (by rw [hz]; exact a3)
    have hdw_ev : evalA r_in' dwSeq z = C.w ((ρ : ℂ) * z) - C.w z := by
      obtain ⟨a, b, ha, h1a, h2b, hda⟩ := hdw_ex
      let s₁ := (a + r_in') / 2; let s₂ := (r_in' + b) / 2
      have hKc : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
        (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
        (hda.continuousOn.mono fun w hw => ⟨by dsimp only [s₁] at hw; linarith [hw.1], by dsimp only [s₂] at hw; linarith [hw.2]⟩)
      exact evalA_laurentSeq ha (by dsimp only [s₁]; linarith) (by dsimp only [s₁]; linarith)
        (by dsimp only [s₂]; linarith) (by dsimp only [s₂]; linarith) (le_max_right B 0) hda
        (fun w w1 w2 => (hB w ⟨w1, w2⟩).trans (le_max_left _ _))
        (by rw [hz]; dsimp only [s₁]; linarith) (by rw [hz]; dsimp only [s₂]; linarith)
    have hdah_ev : evalA r_in' dahSeq z = ah ((ρ : ℂ) * z) - ah z := by
      obtain ⟨a, b, ha, h1a, h2b, hda⟩ := hdah_ex
      let s₁ := (a + r_in') / 2; let s₂ := (r_in' + b) / 2
      have hKc : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
        (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
        (hda.continuousOn.mono fun w hw => ⟨by dsimp only [s₁] at hw; linarith [hw.1], by dsimp only [s₂] at hw; linarith [hw.2]⟩)
      exact evalA_laurentSeq ha (by dsimp only [s₁]; linarith) (by dsimp only [s₁]; linarith)
        (by dsimp only [s₂]; linarith) (by dsimp only [s₂]; linarith) (le_max_right B 0) hda
        (fun w w1 w2 => (hB w ⟨w1, w2⟩).trans (le_max_left _ _))
        (by rw [hz]; dsimp only [s₁]; linarith) (by rw [hz]; dsimp only [s₂]; linarith)
    rw [hw_ev, hdw_ev, hdah_ev]; dsimp only [v, ah]; ring
  have hw_corr_mem_1 : ∀ z : ℂ, r_in' ≤ ‖z‖ → ‖z‖ ≤ 1 → w_corr z ∈ C.G z 0 := fun z h1 h2 => by
    by_cases hro : r_out ≤ ‖z‖
    · have hqn_le : ‖a z * q_fn z‖ ≤ M_a * M_q * t ^ 2 := by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hMa_bd z h1 h2) ((hq_bd z h1).trans hq_norm) (norm_nonneg _) hMa_nn
      exact hinward t ⟨ht_pos, ht_le_t₀⟩ z hro h2 (a z * q_fn z) hqn_le
    · push Not at hro
      apply hδ_K_sub z ⟨h1, hro.le⟩
      rw [mem_ball, dist_eq_norm]
      have hz_Ku : z ∈ K_u :=
        ⟨le_trans (by dsimp only [r_lo_u]; linarith [hr_in_gt_rw]) h1,
         le_trans hro.le (by dsimp only [r_hi_u]; linarith [hr_out_lt])⟩
      have hρz_Ku : (ρ : ℂ) * z ∈ K_u := by
        have hn : ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        have hlo_ρ : r_lo_u ≤ ρ * ‖z‖ := by
          have hlt1 : t ^ 2 < r_in' - r_lo_u := lt_of_lt_of_le ht_sq_r (min_le_left _ _)
          have hsq_le : t ^ 2 * r_in' ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) hr_in_lt_1.le
          have hρr : r_lo_u ≤ ρ * r_in' := by
            calc r_lo_u ≤ r_in' - t ^ 2 := (lt_sub_comm.mp hlt1).le
              _ ≤ r_in' - t ^ 2 * r_in' := sub_le_sub_left hsq_le r_in'
              _ = ρ * r_in' := by dsimp only [ρ]; ring
          exact hρr.trans (mul_le_mul_of_nonneg_left h1 hρ_pos.le)
        have hhi_ρ : ρ * ‖z‖ ≤ r_hi_u := by
          have h1' : ρ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hρ_lt_1.le
          exact h1'.trans (hro.le.trans (by dsimp only [r_hi_u]; linarith [hr_out_lt]))
        exact ⟨by rw [hn]; exact hlo_ρ, by rw [hn]; exact hhi_ρ⟩
      have hd_ρz : dist ((ρ : ℂ) * z) z < δ_u := by
        rw [dist_eq_norm, show (ρ : ℂ) * z - z = ((-t ^ 2 : ℝ) : ℂ) * z by dsimp only [ρ]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos ht_pos)]
        have hle1 : t ^ 2 * ‖z‖ ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) h2
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le ht_sq_r (min_le_right _ _))
      have h1_term : ‖C.w ((ρ : ℂ) * z) - C.w z‖ < δ_K / 3 := by
        simpa [dist_eq_norm] using hδ_u' ((ρ : ℂ) * z) hρz_Ku z hz_Ku hd_ρz
      have h2_term : ‖(t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z))‖ < δ_K / 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have hvb : ‖v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z)‖ ≤ M_v := (hMv0 _ hρz_Ku).trans (le_max_left _ _)
        have hMv_nn : 0 ≤ M_v := le_max_right _ _
        have hden : 0 < 3 * (M_v + 1) := by positivity
        calc t * ‖v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z)‖ ≤ t * M_v :=
              mul_le_mul_of_nonneg_left hvb ht_pos.le
          _ ≤ (δ_K / (3 * (M_v + 1))) * M_v := mul_le_mul_of_nonneg_right ht_v hMv_nn
          _ < δ_K / 3 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
              have hlt : M_v * 3 < 3 * (M_v + 1) := by linarith
              calc δ_K * M_v * 3 = δ_K * (M_v * 3) := by ring
                _ < δ_K * (3 * (M_v + 1)) := mul_lt_mul_of_pos_left hlt hδ_K
      have h3_term : ‖a z * q_fn z‖ < δ_K / 3 := by
        rw [norm_mul]
        have hMq_nn' : 0 ≤ M_a * M_q := mul_nonneg hMa_nn hMq_nn
        have hden : 0 < 3 * (M_a * M_q + 1) := by positivity
        have hsq : t ^ 2 ≤ δ_K / (3 * (M_a * M_q + 1)) := by
          have := sq_le_sq' (by linarith [ht_pos, Real.sqrt_nonneg (δ_K / (3 * (M_a * M_q + 1)))]) ht_q
          rwa [Real.sq_sqrt (div_nonneg hδ_K.le hden.le)] at this
        calc ‖a z‖ * ‖q_fn z‖ ≤ M_a * (M_q * t ^ 2) :=
              mul_le_mul (hMa_bd z h1 h2) ((hq_bd z h1).trans hq_norm) (norm_nonneg _) hMa_nn
          _ = (M_a * M_q) * t ^ 2 := by ring
          _ ≤ (M_a * M_q) * (δ_K / (3 * (M_a * M_q + 1))) :=
              mul_le_mul_of_nonneg_left hsq hMq_nn'
          _ < δ_K / 3 := by
              rw [← mul_div_assoc, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
              have hlt : M_a * M_q * 3 < 3 * (M_a * M_q + 1) := by linarith
              calc M_a * M_q * δ_K * 3 = δ_K * (M_a * M_q * 3) := by ring
                _ < δ_K * (3 * (M_a * M_q + 1)) := mul_lt_mul_of_pos_left hlt hδ_K
      have hdecomp : w_corr z - C.w z =
          (C.w ((ρ : ℂ) * z) - C.w z) + (t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z)) + a z * q_fn z := by
        dsimp only [w_corr, w₀_fn]; ring
      rw [hdecomp]
      have htri1 := norm_add_le
        ((C.w ((ρ : ℂ) * z) - C.w z) + (t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z))) (a z * q_fn z)
      have htri2 := norm_add_le (C.w ((ρ : ℂ) * z) - C.w z) ((t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z)))
      calc ‖(C.w ((ρ : ℂ) * z) - C.w z) + (t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z)) + a z * q_fn z‖
          ≤ ‖(C.w ((ρ : ℂ) * z) - C.w z) + (t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z))‖ + ‖a z * q_fn z‖ := htri1
        _ ≤ (‖C.w ((ρ : ℂ) * z) - C.w z‖ + ‖(t : ℂ) * (v ((ρ : ℂ) * z) - C.w ((ρ : ℂ) * z))‖) + ‖a z * q_fn z‖ :=
            add_le_add htri2 le_rfl
        _ < (δ_K / 3 + δ_K / 3) + δ_K / 3 := add_lt_add (add_lt_add h1_term h2_term) h3_term
        _ = δ_K := by ring
  -- Holomorphicity of `w_corr` on `{z | r_in' < ‖z‖ ∧ ‖z‖ < min ρ⁻¹ r_w⁻¹}` and extension past `T`.
  let R_max := min (min ρ⁻¹ r_w⁻¹) R_sep
  have hR_max_gt : 1 < R_max := lt_min (lt_min hρ_inv_gt hr_w_inv_gt) hR_sep_gt
  have hρz_ann : ∀ z : ℂ, r_in' ≤ ‖z‖ → ‖z‖ < R_max → r_w < ‖(ρ : ℂ) * z‖ ∧ ‖(ρ : ℂ) * z‖ < 1 := fun z h1 h2 => by
    have hn : ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    refine ⟨by rw [hn]; exact hρr_gt_rw.trans_le (mul_le_mul_of_nonneg_left h1 hρ_pos.le), ?_⟩
    rw [hn]
    have : ‖z‖ < ρ⁻¹ := h2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    calc ρ * ‖z‖ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left this hρ_pos
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hw_corr_cont : ContinuousOn w_corr {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} := by
    have hcw_ρ : ContinuousOn (fun z => C.w ((ρ : ℂ) * z)) {z | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} :=
      hcw_d.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun z hz => hρz_ann z hz.1 hz.2
    have hv_ρ : ContinuousOn (fun z => v ((ρ : ℂ) * z)) {z | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} :=
      hv_d.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun z hz => hρz_ann z hz.1 hz.2
    exact ((continuousOn_const.mul hcw_ρ).add (continuousOn_const.mul hv_ρ)).add
      ((ha_d.continuousOn.mono (show {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} ⊆ {z : ℂ | r_w < ‖z‖} from
          fun z hz => hr_in_gt_rw.trans_le hz.1)).mul
        (hq_cont.mono (show {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} ⊆ {z : ℂ | r_in' ≤ ‖z‖} from
          fun _ hz => hz.1)))
  have hw_corr_diff : DifferentiableOn ℂ w_corr {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R_max} := by
    have hcw_ρ : DifferentiableOn ℂ (fun z => C.w ((ρ : ℂ) * z)) {z | r_in' < ‖z‖ ∧ ‖z‖ < R_max} :=
      hcw_d.comp ((differentiableOn_const (ρ : ℂ)).mul differentiableOn_id) fun z hz => hρz_ann z hz.1.le hz.2
    have hv_ρ : DifferentiableOn ℂ (fun z => v ((ρ : ℂ) * z)) {z | r_in' < ‖z‖ ∧ ‖z‖ < R_max} :=
      hv_d.comp ((differentiableOn_const (ρ : ℂ)).mul differentiableOn_id) fun z hz => hρz_ann z hz.1.le hz.2
    exact (((differentiableOn_const _).mul hcw_ρ).add ((differentiableOn_const _).mul hv_ρ)).add
      ((ha_d.mono (show {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R_max} ⊆ {z : ℂ | r_w < ‖z‖} from
          fun z hz => hr_in_gt_rw.trans hz.1)).mul
        (hq_diff.mono (show {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R_max} ⊆ {z : ℂ | r_in' < ‖z‖} from
          fun _ hz => hz.1)))
  -- By compactness of `T` and openness of `C.hdom_z_open`, `w_corr z ∈ C.G z 0` on `r_in' ≤ ‖z‖ ≤ R'`.
  let S_dom : Set ℂ := {z : ℂ | (r_in' < ‖z‖ ∧ ‖z‖ < R_max) ∧
    z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w_corr z ∈ C.G z 0}
  have hSdom_open : IsOpen S_dom := isOpen_iff_mem_nhds.mpr fun z ⟨hz1, hz2⟩ => by
    have ho := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds hz1
    have hc : ContinuousAt (fun x : ℂ => (x, w_corr x)) z :=
      continuousAt_id.prodMk (hw_corr_diff.continuousOn.continuousAt ho)
    exact Filter.inter_mem ho (hc.tendsto.eventually (C.hdom_z_open.mem_nhds hz2))
  obtain ⟨δ_R, hδ_R, hδ_R_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hSdom_open
    (fun ζ hζ => by
      have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨⟨by linarith, by linarith⟩, norm_ne_zero_iff.mp (by rw [hζn]; norm_num),
        by rw [hζn, Real.log_one, abs_zero]; exact C.hs₀,
        hw_corr_mem_1 ζ (by rw [hζn]; exact hr_in_lt_1.le) hζn.le⟩)
  let R' : ℝ := min ((1 + R_max) / 2) (1 + δ_R / 2)
  have hR'_gt : 1 < R' := lt_min (by linarith) (by linarith)
  have hR'_lt : R' < R_max := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hwc_dom_all : ∀ z : ℂ, r_in' ≤ ‖z‖ → ‖z‖ ≤ R' →
      z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w_corr z ∈ C.G z 0 := fun z h1 h2 => by
    by_cases hz1 : ‖z‖ ≤ 1
    · have hlog' : z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ := by
        by_cases heq : ‖z‖ = 1
        · exact ⟨norm_ne_zero_iff.mp (by rw [heq]; norm_num), by rw [heq, Real.log_one, abs_zero]; exact C.hs₀⟩
        · exact C.hr₀_log z ((hr_w_gt.trans hr_in_gt_rw).trans_le h1) (lt_of_le_of_ne hz1 heq)
      exact ⟨hlog'.1, hlog'.2, hw_corr_mem_1 z h1 hz1⟩
    · push Not at hz1
      have hz_pos : 0 < ‖z‖ := by linarith
      let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
      have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
        dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
          inv_mul_cancel₀ hz_pos.ne'])
      have hd : dist z ζ < δ_R := by
        rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
          dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne'],
          norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith [h2.trans (min_le_right ((1 + R_max) / 2) (1 + δ_R / 2))]
      exact (hδ_R_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hd⟩)).2
  -- Glue `f_in` and `y_out z = C.π z 0 (w_corr z)` across `‖z‖ = r_in'`.
  let y_out : ℂ → ℂ := fun z => C.π z 0 (w_corr z)
  have hyout_cont : ContinuousOn y_out {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ ≤ R'} :=
    C.hπ_diff_z.continuousOn.comp (continuousOn_id.prodMk
      (hw_corr_cont.mono (show {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ ≤ R'} ⊆ {z : ℂ | r_in' ≤ ‖z‖ ∧ ‖z‖ < R_max} from
        fun _ hz => ⟨hz.1, hz.2.trans_lt hR'_lt⟩)))
      (fun z hz => hwc_dom_all z hz.1 hz.2)
  have hyout_diff : DifferentiableOn ℂ y_out {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R'} :=
    C.hπ_diff_z.comp (differentiableOn_id.prodMk
      (hw_corr_diff.mono (show {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R'} ⊆ {z : ℂ | r_in' < ‖z‖ ∧ ‖z‖ < R_max} from
        fun _ hz => ⟨hz.1, hz.2.trans hR'_lt⟩)))
      (fun z hz => hwc_dom_all z hz.1.le hz.2.le)
  have hagree : ∀ z : ℂ, ‖z‖ = r_in' → f_in z = y_out z := fun z hz => by
    have hf_in_eq : f_in z = evalA r_in' f₀Seq z := by
      have hfe0 := hf_in_ev0 z hz
      change (∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in' : ℂ)) ^ n) = evalA r_in' (f₀Seq - fSeq_r) z at hfe0
      dsimp only [f_in]; rw [hfe0]
      have hf_ev : evalA r_in' fSeq_r z = f z := by
        have hs₁ : (r₁W + r_in') / 2 < r_in' := by linarith
        have hs₂ : r_in' < (r_in' + r₂W) / 2 := by linarith
        have hKc : IsCompact {w : ℂ | (r₁W + r_in') / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ (r_in' + r₂W) / 2} :=
          (isCompact_closedBall (0 : ℂ) ((r_in' + r₂W) / 2)).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
            (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
        obtain ⟨Bf, hBf⟩ := hKc.exists_bound_of_continuousOn
          (hfW_d.continuousOn.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        exact evalA_laurentSeq (C.hr₀.trans hr₁W_gt) (by linarith) hs₁ hs₂ (by linarith)
          (le_max_right Bf 0) hfW_d (fun w w1 w2 => (hBf w ⟨w1, w2⟩).trans (le_max_left _ _))
          (by rw [hz]; exact hs₁) (by rw [hz]; exact hs₂)
      rw [← hf_ev, ← evalA_add r_in' _ _ hz hr_in_pos, add_sub_cancel]
    have hfd_lt : ‖f_in z - f z‖ < ρ_W := by
      dsimp only [f_in]; rw [add_sub_cancel_left]
      exact ((hf_in_bd0 z (mem_closedBall_zero_iff.mpr hz.le)).trans_lt hf_diff_norm).trans_le
        ((min_le_left _ _).trans (by linarith [hρ_W]))
    have hm := hmatch_eq z hz
    have hqez := hq_ev z hz
    change q_fn z = evalA r_in' q_neg z at hqez
    rw [← hf_in_eq, hw_corr_eq_T z hz, hMW_eq.1,
      hMW_eq.2.2 z (by rw [hz]; exact max_lt hr₁W_lt_in hr_in_gt_rw), ← hqez] at hm
    dsimp only [y_out, w_corr]; rw [← hm]
    exact (hW_mem (z, f_in z) ⟨hz.symm ▸ hr₁W_lt_in, hz.symm ▸ hr_in_lt_r₂W⟩ hfd_lt).2.symm
  let y_g : ℂ → ℂ := fun z => if ‖z‖ ≤ r_in' then f_in z else y_out z
  have hyg_diff : DifferentiableOn ℂ y_g (ball 0 R') :=
    glue_across_circle hr_in_pos (hr_in_lt_1.trans hR'_gt) hf_in_cont hf_in_diff hyout_cont hyout_diff hagree
  have hwc_sym : ∀ z : ℂ, r_in' ≤ ‖z‖ → ‖z‖ ≤ R' → w_corr (conj z) = conj (w_corr z) := fun z h1 h2 => by
    have hρa := hρz_ann z h1 (h2.trans_lt hR'_lt)
    have hqr := hq_real_fn hq_real z h1
    change q_fn (conj z) = conj (q_fn z) at hqr
    have hv_sym : v (conj ((ρ : ℂ) * z)) = conj (v ((ρ : ℂ) * z)) := by
      dsimp only [v]; rw [map_add, map_mul, ← map_mul (starRingEnd ℂ) (ρ : ℂ) z,
        C.hw_sym _ (hr_w_gt.trans hρa.1) hρa.2,
        ha_sym _ hρa.1, hhw_sym _ (mem_ball_zero_iff.mpr hρa.2)]
      simp only [map_mul]
    dsimp only [w_corr, w₀_fn]
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_one, Complex.conj_ofReal,
      show (ρ : ℂ) * conj z = conj ((ρ : ℂ) * z) by rw [map_mul, Complex.conj_ofReal],
      C.hw_sym _ (hr_w_gt.trans hρa.1) hρa.2, hv_sym,
      ha_sym z (hr_in_gt_rw.trans_le h1), hqr]
  have hyg_sym : ∀ z ∈ ball (0 : ℂ) R', y_g (conj z) = conj (y_g z) := fun z hz => by
    dsimp only [y_g]; rw [Complex.norm_conj]
    split_ifs with hz_le
    · have hfr := hf_in_real0 hf_diff_real z (mem_closedBall_zero_iff.mpr hz_le)
      change (∑' n : ℕ, (f₀Seq - fSeq_r) n * (conj z / (r_in' : ℂ)) ^ n) =
        conj (∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in' : ℂ)) ^ n) at hfr
      dsimp only [f_in]
      rw [map_add, hf_ball_real z (mem_ball_zero_iff.mpr (hz_le.trans_lt hr_in_lt_1)), hfr]
    · push Not at hz_le
      have hdom := hwc_dom_all z hz_le.le (mem_ball_zero_iff.mp hz).le
      have hzeroE : (fun i : Fin p => (conj ((0 : Fin p → ℂ × ℂ) i).1, conj ((0 : Fin p → ℂ × ℂ) i).2)) = 0 := by
        ext i <;> simp
      have hπc := C.hπ_conj z 0 hdom.1 hdom.2.1 (fun _ => by simp [C.hs₀]) (w_corr z) hdom.2.2
      rw [hzeroE] at hπc
      dsimp only [y_out]; rw [hwc_sym z hz_le.le (mem_ball_zero_iff.mp hz).le, hπc]
  -- Construct `Feasible V R'` contradicting `hcrit.radius_eq`!
  let u_g : ℂ → ℂ × ℂ := fun z => values c₀ z + y_g z • bDir V i₀ z 0
  have hfeas : Feasible V R' := by
    refine ⟨u_g, ?_, fun z hz => ⟨?_, fun i => ?_⟩⟩
    · have hb_d : DifferentiableOn ℂ (fun z => bDir V i₀ z 0) {z : ℂ | ‖z‖ < R'} := by
        have hbeq : (fun z => bDir V i₀ z 0) = fun z => (-(values (V i₀) z).2, (values (V i₀) z).1) := by
          ext z <;> simp [bDir, vRow, rows]
        rw [hbeq]
        exact ((values_diff (V i₀)).differentiableOn.snd.neg).prodMk (values_diff (V i₀)).differentiableOn.fst
      have hyg_d' : DifferentiableOn ℂ y_g {z : ℂ | ‖z‖ < R'} :=
        hyg_diff.mono fun z hz => mem_ball_zero_iff.mpr hz
      exact (values_diff c₀).differentiableOn.add (hyg_d'.smul hb_d)
    · have hzb : z ∈ ball (0 : ℂ) R' := mem_ball_zero_iff.mpr hz
      dsimp only [u_g, bDir, vRow, rows]
      ext <;> simp [values, hyg_sym z hzb, map_add, map_mul, map_neg]
    · by_cases hle : ‖z‖ ≤ r_in'
      · dsimp only [u_g, y_g]; simp only [hle, ↓reduceIte]
        have hdist : ‖f_in z - f z‖ < δ_f := by
          dsimp only [f_in]; rw [add_sub_cancel_left]
          exact ((hf_in_bd0 z (mem_closedBall_zero_iff.mpr hle)).trans_lt hf_diff_norm).trans_le (min_le_right _ _)
        exact hδ_f_sub z (mem_closedBall_zero_iff.mpr hle) (f_in z) hdist i
      · push Not at hle
        have hdom := hwc_dom_all z hle.le (le_of_lt hz)
        have hc0_eq : cCol V c₀ i₀ z 0 = values c₀ z := by
          unfold cCol vRow rows; simp [hc z]
        dsimp only [u_g, y_g]; simp only [not_le.mpr hle, ↓reduceIte]
        rw [← hc0_eq]
        by_cases hi : i = i₀
        · rw [hi]
          have h1 : product (vRow V z 0 i₀) (values c₀ z) = 1 := by unfold vRow rows; simp [hc z]
          have h2 := product_cCol_self (V := V) (c₀ := c₀) (i₀ := i₀) (z := z) (E := 0) (by rw [h1]; exact one_ne_zero)
          have h3 := product_bDir_self V i₀ z 0
          have hlin : product (vRow V z 0 i₀) (cCol V c₀ i₀ z 0 + y_out z • bDir V i₀ z 0) =
              product (vRow V z 0 i₀) (cCol V c₀ i₀ z 0) + y_out z * product (vRow V z 0 i₀) (bDir V i₀ z 0) := by
            unfold product; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          have hvr : vRow V z 0 i₀ = rows V i₀ z := by unfold vRow; simp
          change product (rows V i₀ z) (cCol V c₀ i₀ z 0 + y_out z • bDir V i₀ z 0) ≠ 0
          rw [← hvr, hlin, h2, h3]; norm_num
        · have hdet : det (vRow V z 0 i₀) (vRow V z 0 i) ≠ 0 := by
            have hvr1 : vRow V z 0 i₀ = rows V i₀ z := by unfold vRow; simp
            have hvr2 : vRow V z 0 i = rows V i z := by unfold vRow; simp
            rw [hvr1, hvr2]
            exact hsep_on z (hr_in_gt_sep.trans hle) (hz.trans (hR'_lt.trans_le (min_le_right _ _))) i hi
          have hvr2 : rows V i z = vRow V z 0 i := by unfold vRow; simp
          change product (rows V i z) (cCol V c₀ i₀ z 0 + y_out z • bDir V i₀ z 0) ≠ 0
          rw [hvr2]
          intro h0
          have hy_eq := (product_affine_eq_zero_iff hdet).mp h0
          have hav := C.hπ_avoids z 0 hdom.1 hdom.2.1 (fun _ => by simp [C.hs₀]) (w_corr z) hdom.2.2
          exact hav (by rw [show C.π z 0 (w_corr z) = y_out z from rfl, hy_eq]; exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩)
  have hrad : (1 : ℝ≥0∞) < radius V :=
    (ENNReal.one_lt_ofReal.mpr hR'_gt).trans_le (hfeas.radius_ge (zero_lt_one.trans hR'_gt))
  rw [hcrit.radius_eq] at hrad
  exact lt_irrefl _ hrad

/-- **Proposition 5.2 (`eq:reflection`)**: For a critical separated family `V` (`p ≥ 3`)
with a `CoverFamily` from Lemma 4.1, the lift `C.w` extends holomorphically and
nonvanishingly across `T`, is real-symmetric, unimodular on `T`, and satisfies
`n_w := wind_T w_ext < k := wind (∂_y W(z, f z))`. -/
theorem critical_lift_reflection {e : ℝ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (hp : 3 ≤ p) (hcrit : Critical e V) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (hu : Normalized (rows V) u i₀)
    (C : CoverFamily V c₀ i₀ u) {r_w : ℝ} (hr_w_gt : C.r₀ < r_w) (hr_w_lt : r_w < 1) :
    let M : ℂ → ℂ := fun z => (deriv (C.π z 0) (C.w z))⁻¹
    ∃ (w_ext : ℂ → ℂ) (r₁ R : ℝ) (k n_w : ℤ) (M_neg M_pos : ℂ → ℂ),
      r_w < r₁ ∧ r₁ < 1 ∧ 1 < R ∧ n_w < k ∧
      DifferentiableOn ℂ M_pos (ball 0 1) ∧
      (∀ z ∈ ball 0 1, M_pos z ≠ 0) ∧
      (∀ z ∈ ball 0 1, M_pos (conj z) = conj (M_pos z)) ∧
      DifferentiableOn ℂ M_neg {z | r_w < ‖z‖} ∧
      (∀ z, r_w < ‖z‖ → M_neg z ≠ 0) ∧
      (∀ z, r_w < ‖z‖ → M_neg (conj z) = conj (M_neg z)) ∧
      Tendsto M_neg (Bornology.cobounded ℂ) (𝓝 1) ∧
      (∀ z, r_w < ‖z‖ → ‖z‖ < 1 → M z = z ^ k * M_neg z * M_pos z) ∧
      DifferentiableOn ℂ w_ext {z | r₁ < ‖z‖ ∧ ‖z‖ < R} ∧
      (∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z) ∧
      (∀ z, r₁ < ‖z‖ → ‖z‖ < R → w_ext (conj z) = conj (w_ext z)) ∧
      (∀ z, r₁ < ‖z‖ → ‖z‖ < R → w_ext z ≠ 0) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_ext ζ‖ = 1) ∧
      (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, 1), deriv w_ext ζ / w_ext ζ) = (n_w : ℂ) ∧
      (∀ r' ∈ Ioo C.r₀ 1, (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, r'), deriv M ζ / M ζ) = (k : ℂ)) := by
  intro M
  have hr_w_pos : 0 < r_w := C.hr₀.trans hr_w_gt
  have hrmid_1 : r_w < (r_w + 1) / 2 := by linarith
  have hrmid_2 : (r_w + 1) / 2 < 1 := by linarith
  obtain ⟨hM_d0, hM_ne0, hM_sym0⟩ := CoverFamily.deriv_pi_w_props C
  have hM_d : DifferentiableOn ℂ M {z | r_w < ‖z‖ ∧ ‖z‖ < 1} :=
    hM_d0.mono fun z hz => ⟨hr_w_gt.trans hz.1, hz.2⟩
  have hM_ne : ∀ z, r_w < ‖z‖ → ‖z‖ < 1 → M z ≠ 0 := fun z h1 h2 => hM_ne0 z (hr_w_gt.trans h1) h2
  have hM_sym : ∀ z, r_w < ‖z‖ → ‖z‖ < 1 → M (conj z) = conj (M z) := fun z h1 h2 => hM_sym0 z (hr_w_gt.trans h1) h2
  obtain ⟨k, M_neg, M_pos, hk_wind, hMp_d, hMp_ne, hMn_d, hMn_ne, hMn_lim, hM_fac, hM_real⟩ :=
    wiener_hopf_factor hr_w_pos hrmid_1 hrmid_2 hM_d hM_ne
  obtain ⟨hMp_sym, hMn_sym⟩ := hM_real hM_sym
  have hwind_M_all : ∀ r' ∈ Ioo C.r₀ 1, (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, r'), deriv M ζ / M ζ) = (k : ℂ) := by
    intro r' ⟨hr1, hr2⟩
    have hld : DifferentiableOn ℂ (fun ζ => deriv M ζ / M ζ) {z | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} :=
      ((hM_d0.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))).deriv.differentiableOn).div
        hM_d0 (fun z hz => hM_ne0 z hz.1 hz.2)
    rw [← hk_wind]; congr 1
    rcases le_total r' ((r_w + 1) / 2) with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exact WienerAlgebra.circleIntegral_eq_of_annulus C.hr₀.le hr1 hlt.le hrmid_2 hld
    · rcases eq_or_lt_of_le hge with rfl | hlt
      · rfl
      · exact (WienerAlgebra.circleIntegral_eq_of_annulus C.hr₀.le (hr_w_gt.trans hrmid_1) hlt.le hr2 hld).symm
  -- Define `a(z) = z^k M_neg(z)`, `a_plus(z) = M_neg(z⁻¹)`, and `g(z) = w(z) a_plus(z) / a(z)`.
  let a : ℂ → ℂ := fun z => z ^ k * M_neg z
  let a_plus : ℂ → ℂ := fun z => M_neg z⁻¹
  let g : ℂ → ℂ := fun z => C.w z * a_plus z / a z
  have hr_w_inv_gt : 1 < r_w⁻¹ := (one_lt_inv₀ hr_w_pos).mpr hr_w_lt
  -- Clean version of `a_plus` with removable value `1` at `0`:
  let ap : ℂ → ℂ := fun z => if z = 0 then 1 else M_neg z⁻¹
  have hap_d' : DifferentiableOn ℂ ap (ball 0 r_w⁻¹) :=
    differentiableOn_inv_at_zero hr_w_pos hMn_d hMn_lim
  have hap_ne : ∀ z ∈ ball (0 : ℂ) r_w⁻¹, ap z ≠ 0 := fun z hz => by
    dsimp only [ap]; split_ifs with hz0
    · exact one_ne_zero
    · exact hMn_ne z⁻¹ (by rw [norm_inv]; exact (lt_inv_comm₀ hr_w_pos (norm_pos_iff.mpr hz0)).mpr (mem_ball_zero_iff.mp hz))
  have hap_sym : ∀ z ∈ ball (0 : ℂ) r_w⁻¹, ap (conj z) = conj (ap z) := fun z hz => by
    dsimp only [ap]; by_cases hz0 : z = 0
    · subst hz0; simp
    · have hcz0 : conj z ≠ 0 := by simpa using hz0
      rw [if_neg hcz0, if_neg hz0, ← map_inv₀]
      exact hMn_sym z⁻¹ (by rw [norm_inv]; exact (lt_inv_comm₀ hr_w_pos (norm_pos_iff.mpr hz0)).mpr (mem_ball_zero_iff.mp hz))
  have ha_d : DifferentiableOn ℂ a {z | r_w < ‖z‖} :=
    DifferentiableOn.mul
      (fun z hz => (hasDerivAt_zpow k z (Or.inl (norm_pos_iff.mp (hr_w_pos.trans hz)))).differentiableAt.differentiableWithinAt)
      hMn_d
  have ha_ne : ∀ z : ℂ, r_w < ‖z‖ → a z ≠ 0 := fun z hz =>
    mul_ne_zero (zpow_ne_zero k (norm_pos_iff.mp (hr_w_pos.trans hz))) (hMn_ne z hz)
  have ha_sym : ∀ z : ℂ, r_w < ‖z‖ → a (conj z) = conj (a z) := fun z hz => by
    dsimp only [a]; rw [map_mul, map_zpow₀, hMn_sym z hz]
  let g' : ℂ → ℂ := fun z => C.w z * ap z / a z
  have hg_d : DifferentiableOn ℂ g' {z | r_w < ‖z‖ ∧ ‖z‖ < 1} :=
    ((C.hw_diff.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ {z : ℂ | C.r₀ < ‖z‖ ∧ ‖z‖ < 1} from
        fun z hz => ⟨hr_w_gt.trans hz.1, hz.2⟩)).mul
      (hap_d'.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ ball 0 r_w⁻¹ from
        fun z hz => mem_ball_zero_iff.mpr (hz.2.trans hr_w_inv_gt)))).div
      (ha_d.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < 1} ⊆ {z : ℂ | r_w < ‖z‖} from fun _ hz => hz.1))
      (fun z hz => ha_ne z hz.1)
  have hg_sym : ∀ z, r_w < ‖z‖ → ‖z‖ < 1 → g' (conj z) = conj (g' z) := fun z h1 h2 => by
    dsimp only [g']; rw [map_div₀, map_mul, C.hw_sym z (hr_w_gt.trans h1) h2,
      hap_sym z (mem_ball_zero_iff.mpr (h2.trans hr_w_inv_gt)), ha_sym z h1]
  have hrat_norm_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ap ζ / a ζ‖ = 1 := fun ζ hζ => by
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; norm_num)
    have hinv : ζ⁻¹ = conj ζ := by
      have : conj ζ * ζ = (‖ζ‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj']
      rw [hζ, Complex.ofReal_one, one_pow] at this
      exact eq_inv_of_mul_eq_one_left this |>.symm
    have hap_eq : ap ζ = conj (M_neg ζ) := by
      dsimp only [ap]; rw [if_neg hζ0, hinv, hMn_sym ζ (by linarith [hζ])]
    rw [norm_div, hap_eq, Complex.norm_conj, show ‖a ζ‖ = ‖M_neg ζ‖ by
      dsimp only [a]; rw [norm_mul, norm_zpow, hζ, one_zpow, one_mul]]
    exact div_self (norm_ne_zero_iff.mpr (hMn_ne ζ (by linarith [hζ])))
  have hrat_cont : ContinuousOn (fun z => ‖ap z / a z‖) {z | r_w < ‖z‖ ∧ ‖z‖ < r_w⁻¹} :=
    ((hap_d'.continuousOn.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < r_w⁻¹} ⊆ ball 0 r_w⁻¹ from
        fun z hz => mem_ball_zero_iff.mpr hz.2)).div
      (ha_d.continuousOn.mono (show {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < r_w⁻¹} ⊆ {z : ℂ | r_w < ‖z‖} from
        fun _ hz => hz.1)) fun z hz => ha_ne z hz.1).norm
  have hrat_lim : ∀ η > 0, ∃ s ∈ Ioo r_w 1, ∀ z : ℂ, s < ‖z‖ → ‖z‖ ≤ 1 →
      |‖ap z / a z‖ - 1| < η := fun η hη => by
    have hsub_T : T ⊆ {z : ℂ | r_w < ‖z‖ ∧ ‖z‖ < r_w⁻¹} := fun ζ hζ => by
      have := mem_sphere_zero_iff_norm.mp hζ; exact ⟨by linarith, by linarith⟩
    have hopen_set : IsOpen {z : ℂ | (r_w < ‖z‖ ∧ ‖z‖ < r_w⁻¹) ∧ |‖ap z / a z‖ - 1| < η} :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz, hdz⟩ => by
        have ho := ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hz
        have hc : ContinuousAt (fun x : ℂ => ‖‖ap x / a x‖ - 1‖) z :=
          ((hrat_cont.continuousAt ho).sub (continuousAt_const (y := (1 : ℝ)))).norm
        have h2 : ∀ᶠ x in 𝓝 z, |‖ap x / a x‖ - 1| < η := by
          simpa only [Real.norm_eq_abs] using hc.eventually (gt_mem_nhds (by simpa [Real.norm_eq_abs] using hdz))
        exact Filter.inter_mem ho h2
    obtain ⟨δ, hδ, hδ_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen_set
      (fun ζ hζ => ⟨hsub_T hζ, by rw [hrat_norm_T ζ (mem_sphere_zero_iff_norm.mp hζ), sub_self, abs_zero]; exact hη⟩)
    let s := max ((r_w + 1) / 2) (1 - δ / 2)
    refine ⟨s, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩,
      fun z hz1 hz2 => ?_⟩
    have hz_pos : 0 < ‖z‖ := (hr_w_pos.trans (lt_of_lt_of_le (by linarith) (le_max_left _ _))).trans hz1
    let ζ : ℂ := ((‖z‖ : ℂ)⁻¹) * z
    have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
      dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        inv_mul_cancel₀ hz_pos.ne'])
    have hd : dist z ζ < δ := by
      rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
        dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne'],
        norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith [le_max_right ((r_w + 1) / 2) (1 - δ / 2)]
    exact (hδ_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hd⟩)).2
  have hg_bd : ∀ ε > 0, ∃ s ∈ Ioo r_w 1, ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖g' z‖ ≤ 1 + ε := by
    intro ε hε
    obtain ⟨L_w, r_lim, hLw, hrl1, hrl2, hlim_w⟩ := CoverFamily.norm_w_limsup C
    obtain ⟨s₁, ⟨hs₁1, hs₁2⟩, hs₁⟩ := hrat_lim (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
    let s := max (max s₁ r_lim) (1 - ε / (4 * L_w))
    refine ⟨s, ⟨lt_of_lt_of_le hs₁1 ((le_max_left _ _).trans (le_max_left _ _)),
      max_lt (max_lt hs₁2 hrl2) (by linarith [div_pos hε (by linarith : 0 < 4 * L_w)])⟩,
      fun z hz1 hz2 => ?_⟩
    have hw_le : ‖C.w z‖ ≤ 1 + ε / 4 := by
      have h1 := hlim_w z (((le_max_right s₁ r_lim).trans (le_max_left _ _)).trans_lt hz1) hz2
      have h2 : 1 - ‖z‖ < ε / (4 * L_w) := by linarith [le_max_right (max s₁ r_lim) (1 - ε / (4 * L_w))]
      have h3 : L_w * (1 - ‖z‖) < ε / 4 := by
        have := mul_lt_mul_of_pos_left h2 hLw
        rwa [show L_w * (ε / (4 * L_w)) = ε / 4 by field_simp [hLw.ne']] at this
      linarith
    have hr_le : ‖ap z / a z‖ ≤ 1 + min (ε / 2) 1 := by
      have h := (abs_lt.mp (hs₁ z (((le_max_left s₁ r_lim).trans (le_max_left _ _)).trans_lt hz1) hz2.le)).2
      linarith
    calc ‖g' z‖ = ‖C.w z‖ * ‖ap z / a z‖ := by
          dsimp only [g']; rw [mul_div_assoc, norm_mul]
      _ ≤ (1 + ε / 4) * (1 + min (ε / 2) 1) :=
          mul_le_mul hw_le hr_le (norm_nonneg _) (by positivity)
      _ ≤ 1 + ε := by
          have hm1 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
          have hm2 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
          nlinarith
  -- Apply Nehari dichotomy to `g'`.
  rcases Nehari.dichotomy hr_w_pos hr_w_lt hg_d hg_sym hg_bd with hcase1 | hcase2
  · obtain ⟨h, r₁, Λ, hr₁_gt, hr₁_lt, hΛ_pos, hΛ_lt, hh_d, hh_sym, hgh_bd⟩ := hcase1
    exact (critical_lift_case1_false hcrit hsep hc hu C hr_w_gt hr_w_lt
      hM_ne0 hMp_d hMp_ne hM_fac
      hMn_d hMn_ne hMn_sym hMn_lim hap_d' hap_ne hap_sym hrat_lim
      hr₁_gt hr₁_lt hΛ_pos hΛ_lt hh_d hh_sym
      (fun z h1 h2 => by simpa only [g', a, mul_div_assoc] using hgh_bd z h1 h2)).elim
  · -- Case 2: export `w_ext = (a / ap) * G`.
    obtain ⟨G, r₁, R, m, hr₁_gt, hr₁_lt, hR_gt, hm_neg, hG_d, hG_eq, hG_sym, hG_T, hG_ne, hG_wind⟩ := hcase2
    let R' := min R r_w⁻¹
    have hR'_gt : 1 < R' := lt_min hR_gt hr_w_inv_gt
    let w_ext : ℂ → ℂ := fun z => (a z / ap z) * G z
    have hwe_d : DifferentiableOn ℂ w_ext {z | r₁ < ‖z‖ ∧ ‖z‖ < R'} :=
      ((ha_d.mono (show {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R'} ⊆ {z : ℂ | r_w < ‖z‖} from
          fun z hz => hr₁_gt.trans hz.1)).div
        (hap_d'.mono (show {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R'} ⊆ ball 0 r_w⁻¹ from
          fun z hz => mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_right _ _))))
        (fun z hz => hap_ne z (mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_right _ _))))).mul
        (hG_d.mono (show {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R'} ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} from
          fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩))
    have hwe_eq : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z := fun z h1 h2 => by
      have h1' : r_w < ‖z‖ := hr₁_gt.trans h1
      dsimp only [w_ext]; rw [hG_eq z h1 h2]
      dsimp only [g']
      field_simp [ha_ne z h1', hap_ne z (mem_ball_zero_iff.mpr (h2.trans hr_w_inv_gt))]
    have hwe_sym : ∀ z, r₁ < ‖z‖ → ‖z‖ < R' → w_ext (conj z) = conj (w_ext z) := fun z h1 h2 => by
      dsimp only [w_ext]
      rw [map_mul, map_div₀, ha_sym z (hr₁_gt.trans h1),
        hap_sym z (mem_ball_zero_iff.mpr (h2.trans_le (min_le_right _ _))),
        hG_sym z h1 (h2.trans_le (min_le_left _ _))]
    have hwe_ne : ∀ z, r₁ < ‖z‖ → ‖z‖ < R' → w_ext z ≠ 0 := fun z h1 h2 =>
      mul_ne_zero (div_ne_zero (ha_ne z (hr₁_gt.trans h1))
        (hap_ne z (mem_ball_zero_iff.mpr (h2.trans_le (min_le_right _ _)))))
        (hG_ne z h1 (h2.trans_le (min_le_left _ _)))
    have hwe_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_ext ζ‖ = 1 := fun ζ hζ => by
      dsimp only [w_ext]; rw [norm_mul, hG_T ζ hζ, mul_one, ← inv_div, norm_inv, hrat_norm_T ζ hζ, inv_one]
    have hwe_wind : (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, 1), deriv w_ext ζ / w_ext ζ) = ((k + m : ℤ) : ℂ) := by
      have hsub_T : sphere (0 : ℂ) 1 ⊆ {z | r₁ < ‖z‖ ∧ ‖z‖ < R'} := fun ζ hζ => by
        have := mem_sphere_zero_iff_norm.mp hζ; exact ⟨by linarith, by linarith⟩
      have hopen_e : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R'} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hpt : ∀ ζ ∈ sphere (0 : ℂ) 1,
          deriv w_ext ζ / w_ext ζ =
            deriv (fun z : ℂ => z ^ k) ζ / ζ ^ k + deriv M_neg ζ / M_neg ζ -
            deriv ap ζ / ap ζ + deriv G ζ / G ζ := fun ζ hζ => by
        have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
        have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζn]; norm_num)
        have hζ_rw : r_w < ‖ζ‖ := by linarith
        have hζ_rwi : ζ ∈ ball (0 : ℂ) r_w⁻¹ := mem_ball_zero_iff.mpr (by linarith)
        have hζ_G : ζ ∈ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := ⟨by linarith, by linarith⟩
        have hd1 : HasDerivAt (fun z : ℂ => z ^ k) (deriv (fun z : ℂ => z ^ k) ζ) ζ :=
          (hasDerivAt_zpow k ζ (Or.inl hζ0)).differentiableAt.hasDerivAt
        have hd2 := (hMn_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hζ_rw)).hasDerivAt
        have hd3 := (hap_d'.differentiableAt (isOpen_ball.mem_nhds hζ_rwi)).hasDerivAt
        have hd4 := (hG_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hζ_G)).hasDerivAt
        have hd_a : HasDerivAt a (deriv (fun z : ℂ => z ^ k) ζ * M_neg ζ + ζ ^ k * deriv M_neg ζ) ζ := hd1.mul hd2
        have hd_adiv : HasDerivAt (fun z => a z / ap z)
            (((deriv (fun z : ℂ => z ^ k) ζ * M_neg ζ + ζ ^ k * deriv M_neg ζ) * ap ζ - a ζ * deriv ap ζ) / ap ζ ^ 2) ζ :=
          hd_a.div hd3 (hap_ne ζ hζ_rwi)
        have hd_we : deriv w_ext ζ =
            (((deriv (fun z : ℂ => z ^ k) ζ * M_neg ζ + ζ ^ k * deriv M_neg ζ) * ap ζ - a ζ * deriv ap ζ) / ap ζ ^ 2) * G ζ +
            (a ζ / ap ζ) * deriv G ζ := (hd_adiv.mul hd4).deriv
        rw [hd_we]
        dsimp only [w_ext, a]
        have hzp := zpow_ne_zero k hζ0
        have hmn := hMn_ne ζ hζ_rw
        have hap0 := hap_ne ζ hζ_rwi
        have hG0 := hG_ne ζ hζ_G.1 hζ_G.2
        field_simp [hzp, hmn, hap0, hG0]
      have hci1 : CircleIntegrable (fun ζ : ℂ => deriv (fun z : ℂ => z ^ k) ζ / ζ ^ k) 0 1 := by
        have hnz : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 0 := fun w hw =>
          norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; norm_num)
        refine (ContinuousOn.div ?_ (continuousOn_id.zpow₀ k fun w hw => Or.inl (hnz w hw))
          fun w hw => zpow_ne_zero k (hnz w hw)).circleIntegrable zero_le_one
        refine ContinuousOn.congr (f := fun w : ℂ => (k : ℂ) * w ^ (k - 1)) (continuousOn_const.mul
          (continuousOn_id.zpow₀ (k - 1) fun w hw => Or.inl (hnz w hw))) fun w hw => ?_
        exact (hasDerivAt_zpow k w (Or.inl (hnz w hw))).deriv
      have hci2 : CircleIntegrable (fun ζ : ℂ => deriv M_neg ζ / M_neg ζ) 0 1 :=
        (((hMn_d.analyticOnNhd (isOpen_lt continuous_const continuous_norm)).deriv.continuousOn.mono
          (show sphere (0 : ℂ) 1 ⊆ {z : ℂ | r_w < ‖z‖} from fun w hw => by
            show r_w < ‖w‖; rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_lt)).div
          (hMn_d.continuousOn.mono (show sphere (0 : ℂ) 1 ⊆ {z : ℂ | r_w < ‖z‖} from fun w hw => by
            show r_w < ‖w‖; rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_lt))
          fun w hw => hMn_ne w (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_lt)).circleIntegrable zero_le_one
      have hci3 : CircleIntegrable (fun ζ : ℂ => deriv ap ζ / ap ζ) 0 1 :=
        (((hap_d'.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
          (show sphere (0 : ℂ) 1 ⊆ ball 0 r_w⁻¹ from fun w hw =>
            mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_inv_gt))).div
          (hap_d'.continuousOn.mono (show sphere (0 : ℂ) 1 ⊆ ball 0 r_w⁻¹ from fun w hw =>
            mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_inv_gt)))
          fun w hw => hap_ne w (mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_w_inv_gt))).circleIntegrable zero_le_one
      have hci4 : CircleIntegrable (fun ζ : ℂ => deriv G ζ / G ζ) 0 1 :=
        (((hG_d.analyticOnNhd ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))).deriv.continuousOn.mono
          (show sphere (0 : ℂ) 1 ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} from fun w hw =>
            ⟨by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr₁_lt, by rw [mem_sphere_zero_iff_norm.mp hw]; exact hR_gt⟩)).div
          (hG_d.continuousOn.mono (show sphere (0 : ℂ) 1 ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} from fun w hw =>
            ⟨by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr₁_lt, by rw [mem_sphere_zero_iff_norm.mp hw]; exact hR_gt⟩))
          fun w hw => hG_ne w (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr₁_lt)
            (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hR_gt)).circleIntegrable zero_le_one
      have hint_e : (∮ ζ in C(0, 1), deriv w_ext ζ / w_ext ζ) =
          (∮ ζ in C(0, 1), deriv (fun z : ℂ => z ^ k) ζ / ζ ^ k) +
          (∮ ζ in C(0, 1), deriv M_neg ζ / M_neg ζ) -
          (∮ ζ in C(0, 1), deriv ap ζ / ap ζ) +
          (∮ ζ in C(0, 1), deriv G ζ / G ζ) := by
        have hc12 : CircleIntegrable (fun ζ : ℂ => deriv (fun z : ℂ => z ^ k) ζ / ζ ^ k + deriv M_neg ζ / M_neg ζ) 0 1 :=
          hci1.add hci2
        have hc123 : CircleIntegrable (fun ζ : ℂ => deriv (fun z : ℂ => z ^ k) ζ / ζ ^ k + deriv M_neg ζ / M_neg ζ - deriv ap ζ / ap ζ) 0 1 :=
          hc12.sub hci3
        rw [circleIntegral.integral_congr zero_le_one hpt,
          circleIntegral.integral_add hc123 hci4,
          circleIntegral.integral_sub hc12 hci3,
          circleIntegral.integral_add hci1 hci2]
      rw [hint_e,
        winding_zero_of_ext_ne hr_w_pos hr_w_lt hMn_d hMn_ne hMn_lim,
        winding_zero_of_ball_ne one_pos hr_w_inv_gt hap_d' hap_ne,
        add_zero, sub_zero, mul_add, winding_zpow one_pos k, hG_wind]
      push_cast; ring
    exact ⟨w_ext, r₁, R', k, k + m, M_neg, M_pos, hr₁_gt, hr₁_lt, hR'_gt, by omega,
      hMp_d, hMp_ne, hMp_sym, hMn_d, hMn_ne, hMn_sym, hMn_lim, hM_fac,
      hwe_d, hwe_eq, hwe_sym, hwe_ne, hwe_T, hwe_wind, hwind_M_all⟩

end Boundary12
