module

public import DegreeTools.Horoballs
public import Boundary12.CriticalLift
public import Boundary12.CoverTransport
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform horoball bounds, cusp transport along `T` (eq. 6.4),
transversality of the critical lift `w_ext` (eq. 6.5), depth estimate (eq. 6.6),
and a finite recentered atlas with continuous angular derivatives (§6.2). -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

variable {p : ℕ}

/-! ### 1. Pure-angle parameter embedding and chord estimates (eq. 4.2) -/

/-- Embed a single complex angle coordinate `τ` into `Param p` with `E = 0`. -/
def angleParam {p : ℕ} (τ : ℂ) : Param p :=
  fun k => if k.val = 0 then τ else 0

theorem angleParam_zero {p : ℕ} : angleParam (p := p) 0 = 0 := by
  ext k; simp [angleParam]

theorem angleParam_add {p : ℕ} (τ₁ τ₂ : ℂ) :
    angleParam (p := p) (τ₁ + τ₂) = angleParam τ₁ + angleParam τ₂ := by
  ext k; simp only [angleParam, Pi.add_apply]; split_ifs <;> simp

theorem angleParam_neg {p : ℕ} (τ : ℂ) :
    angleParam (p := p) (-τ) = -angleParam τ := by
  ext k; simp only [angleParam, Pi.neg_apply]; split_ifs <;> simp

theorem norm_angleParam {p : ℕ} (τ : ℂ) : ‖angleParam (p := p) τ‖ = ‖τ‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg τ)]; intro k; simp only [angleParam]
    split_ifs <;> simp
  · simpa [angleParam] using norm_le_pi_norm (angleParam (p := p) τ) 0

theorem star_angleParam {p : ℕ} (τ : ℂ) :
    star (angleParam (p := p) τ) = angleParam (conj τ) := by
  ext k; simp only [Pi.star_apply, angleParam]; split_ifs <;> simp

theorem star_angleParam_real {p : ℕ} (θ : ℝ) :
    star (angleParam (p := p) (θ : ℂ)) = angleParam (θ : ℂ) := by
  rw [star_angleParam, Complex.conj_ofReal]

theorem paramZ_angleParam {p : ℕ} (ζ τ : ℂ) :
    paramZ ζ (angleParam (p := p) τ) = ζ * Complex.exp (Complex.I * τ) := by
  simp [paramZ, angleParam]

theorem paramE_angleParam {p : ℕ} (τ : ℂ) :
    paramE (angleParam (p := p) τ) = 0 := by
  ext i <;> simp [paramE, angleParam]

theorem angleParam_diff {p : ℕ} : Differentiable ℂ (angleParam (p := p)) :=
  differentiable_pi.mpr fun k => by
    simp only [angleParam]; split_ifs
    · exact differentiable_id
    · exact differentiable_const 0

/-- Local logarithmic angle parameter satisfying `paramZ ζ (angleParam (angleOf ζ z)) = z`. -/
def angleOf (ζ z : ℂ) : ℂ := -Complex.I * Complex.log (z / ζ)

theorem paramZ_angleOf {p : ℕ} {ζ z : ℂ} (hζ : ζ ≠ 0) (hz : z ≠ 0) :
    paramZ ζ (angleParam (p := p) (angleOf ζ z)) = z := by
  rw [paramZ_angleParam]; dsimp only [angleOf]
  rw [show Complex.I * (-Complex.I * Complex.log (z / ζ)) = Complex.log (z / ζ) by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  rw [Complex.exp_log (div_ne_zero hz hζ), mul_div_cancel₀ _ hζ]

theorem angleOf_self {ζ : ℂ} : angleOf ζ ζ = 0 := by
  simp [angleOf]

theorem angleOf_diffAt {ζ z : ℂ} (hζ : ζ ≠ 0) (h : z / ζ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (angleOf ζ) z :=
  ((Complex.differentiableAt_log h).comp z (differentiableAt_id.div_const ζ)).const_mul _

theorem hasDerivAt_angleOf_self {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (angleOf ζ) (-Complex.I / ζ) ζ := by
  have h1 : HasDerivAt (fun z : ℂ => z / ζ) (1 / ζ) ζ := (hasDerivAt_id ζ).div_const ζ
  have h3 : HasDerivAt (fun z : ℂ => Complex.log (z / ζ)) ((1 / ζ) / (ζ / ζ)) ζ :=
    h1.clog (by rw [div_self hζ]; exact Complex.one_mem_slitPlane)
  have h4 := h3.const_mul (-Complex.I)
  rw [div_self hζ, div_one, one_div, ← div_eq_mul_inv] at h4
  exact h4

/-- Explicit two-sided chord ratio bound (eq. 4.2) for `t ∈ ball 0 (2 * s)`. -/
theorem chord_ratio_bounds {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t : Param p} (ht : t ∈ ball (0 : Param p) (2 * s))
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ‖x - y‖ * (‖x - y‖ / K) ^ (‖t‖ / s) ≤ ‖F t x - F t y‖ ∧
    ‖F t x - F t y‖ ≤ ‖x - y‖ * (K / ‖x - y‖) ^ (‖t‖ / s) := by
  have hK : 0 < K := by linarith [hF.large]
  have hs : 0 < s := by linarith [hF.pos]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have htn : ‖t‖ < 2 * s := mem_ball_zero_iff.mp ht
  have ht4 : t ∈ ball (0 : Param p) (4 * s) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨L, _, _, hexp, hLbd⟩ := hF.chord hx hy hxy
  have hlog_pos : 0 < Real.log (K / ‖x - y‖) := by
    apply Real.log_pos; rw [one_lt_div hpos]
    linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy, hF.large]
  have hL_le : ‖L t‖ ≤ (‖t‖ / s) * Real.log (K / ‖x - y‖) := by
    have h1 := hLbd t ht4
    have h2 : 2 * ‖t‖ / (4 * s - ‖t‖) ≤ ‖t‖ / s := by
      rw [div_le_div_iff₀ (by linarith) hs]; nlinarith [norm_nonneg t]
    calc ‖L t‖ ≤ 2 * Real.log (K / ‖x - y‖) * ‖t‖ / (4 * s - ‖t‖) := h1
      _ = (2 * ‖t‖ / (4 * s - ‖t‖)) * Real.log (K / ‖x - y‖) := by ring
      _ ≤ (‖t‖ / s) * Real.log (K / ‖x - y‖) := mul_le_mul_of_nonneg_right h2 hlog_pos.le
  have hnorm_eq : ‖F t x - F t y‖ = ‖x - y‖ * Real.exp (L t).re := by
    have h := congrArg (‖·‖) (hexp t ht4)
    rw [Complex.norm_exp, norm_div] at h
    calc ‖F t x - F t y‖ = Real.exp (L t).re * ‖x - y‖ := (div_eq_iff hpos.ne').mp h.symm
      _ = ‖x - y‖ * Real.exp (L t).re := mul_comm _ _
  have hre_abs : |(L t).re| ≤ (‖t‖ / s) * Real.log (K / ‖x - y‖) :=
    (Complex.abs_re_le_norm (L t)).trans hL_le
  rw [hnorm_eq]
  constructor
  · have hlow : -((‖t‖ / s) * Real.log (K / ‖x - y‖)) ≤ (L t).re := (abs_le.mp hre_abs).1
    have hrhs : (‖x - y‖ / K) ^ (‖t‖ / s) = Real.exp (-((‖t‖ / s) * Real.log (K / ‖x - y‖))) := by
      rw [Real.rpow_def_of_pos (div_pos hpos hK), ← inv_div K ‖x - y‖, Real.log_inv]; ring_nf
    rw [hrhs]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlow) hpos.le
  · have hhi : (L t).re ≤ (‖t‖ / s) * Real.log (K / ‖x - y‖) := (abs_le.mp hre_abs).2
    have hrhs : (K / ‖x - y‖) ^ (‖t‖ / s) = Real.exp ((‖t‖ / s) * Real.log (K / ‖x - y‖)) := by
      rw [Real.rpow_def_of_pos (div_pos hK hpos)]; ring_nf
    rw [hrhs]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi) hpos.le

/-- Uniform Hölder bound for `‖t‖ ≤ s / 2`: `‖F t x - F t y‖ ≤ K^(1/2) * ‖x - y‖^(1/2)`. -/
theorem chord_holder_half {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t : Param p} (ht : ‖t‖ ≤ s / 2)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) :
    ‖F t x - F t y‖ ≤ Real.sqrt (2 * K) * Real.sqrt ‖x - y‖ := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hhi := (chord_ratio_bounds hF (mem_ball_zero_iff.mpr (by linarith)) hx hy hxy).2
    have hK_ge1 : 1 ≤ K / ‖x - y‖ := by
      rw [one_le_div hpos]
      linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy, hF.large]
    have hpow : (K / ‖x - y‖) ^ (‖t‖ / s) ≤ (K / ‖x - y‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by rw [div_le_iff₀ hs]; linarith)
    calc ‖F t x - F t y‖
        ≤ ‖x - y‖ * (K / ‖x - y‖) ^ (1 / 2 : ℝ) := hhi.trans (mul_le_mul_of_nonneg_left hpow hpos.le)
      _ = Real.sqrt K * Real.sqrt ‖x - y‖ := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div hK.le]
          have hsq : ‖x - y‖ = Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖ := (Real.mul_self_sqrt hpos.le).symm
          have hsn : Real.sqrt ‖x - y‖ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          calc ‖x - y‖ * (Real.sqrt K / Real.sqrt ‖x - y‖)
              = Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖ * (Real.sqrt K / Real.sqrt ‖x - y‖) := by rw [← hsq]
            _ = Real.sqrt K * Real.sqrt ‖x - y‖ := by field_simp [hsn]
      _ ≤ Real.sqrt (2 * K) * Real.sqrt ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

/-- Uniform lower bound on `‖F t x - F t y‖` for `‖t‖ ≤ s / 2`. -/
theorem chord_lower_half {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t : Param p} (ht : ‖t‖ ≤ s / 2)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) :
    ‖x - y‖ ^ (3 / 2 : ℝ) / Real.sqrt K ≤ ‖F t x - F t y‖ := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlow := (chord_ratio_bounds hF (mem_ball_zero_iff.mpr (by linarith)) hx hy hxy).1
    have hle1 : ‖x - y‖ / K ≤ 1 := (div_le_one hK).mpr
      (by linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy, hF.large])
    have hpow : (‖x - y‖ / K) ^ (1 / 2 : ℝ) ≤ (‖x - y‖ / K) ^ (‖t‖ / s) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hK) hle1 (by rw [div_le_iff₀ hs]; linarith)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpow hpos.le).trans hlow)
    rw [Real.div_rpow hpos.le hK.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
    ring_nf; exact le_rfl

/-- Joint continuity of `F : Param p → ℂ → ℂ` on `closedBall 0 (s / 2) ×ˢ E`. -/
theorem bounded_joint_cont {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F) :
    ContinuousOn (fun q : Param p × ℂ => F q.1 q.2) (closedBall (0 : Param p) (s / 2) ×ˢ E) := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C_lip : ℝ := K / (2 * s)
  have hClip : 0 < C_lip := by positivity
  let δ_t : ℝ := min (s / 2) (ε / (2 * C_lip))
  let δ_x : ℝ := (ε / (2 * Real.sqrt (2 * K))) ^ 2
  refine ⟨min δ_t δ_x, lt_min (lt_min (half_pos hs) (by positivity)) (by positivity), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdt : dist t t₀ < δ_t := hdist.1.trans_le (min_le_left _ _)
  have hdx : ‖x - x₀‖ < δ_x := by
    rw [← dist_eq_norm]; exact hdist.2.trans_le (min_le_right _ _)
  have ht_2s : t ∈ ball (0 : Param p) (4 * s / 2) :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt (by linarith))
  have ht0_2s : t₀ ∈ ball (0 : Param p) (4 * s / 2) :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht₀).trans_lt (by linarith))
  have h1 : dist (F t x₀) (F t₀ x₀) < ε / 2 := by
    have hlip := hF.lipschitz hx₀ ht0_2s ht_2s (by
      have := hdt.trans_le (min_le_left _ _); linarith)
    rw [show K / (4 * s / 2) = C_lip by dsimp only [C_lip]; ring] at hlip
    calc dist (F t x₀) (F t₀ x₀) ≤ C_lip * dist t t₀ := hlip
      _ < C_lip * (ε / (2 * C_lip)) :=
          mul_lt_mul_of_pos_left (hdt.trans_le (min_le_right _ _)) hClip
      _ = ε / 2 := by field_simp [hClip.ne']
  have h2 : dist (F t x) (F t x₀) < ε / 2 := by
    rw [dist_eq_norm]
    have hh := chord_holder_half hF (mem_closedBall_zero_iff.mp ht) hx hx₀
    have hsq : Real.sqrt ‖x - x₀‖ < ε / (2 * Real.sqrt (2 * K)) := by
      have := Real.sqrt_lt_sqrt (norm_nonneg _) hdx
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsp : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
    calc ‖F t x - F t x₀‖ ≤ Real.sqrt (2 * K) * Real.sqrt ‖x - x₀‖ := hh
      _ < Real.sqrt (2 * K) * (ε / (2 * Real.sqrt (2 * K))) := mul_lt_mul_of_pos_left hsq hsp
      _ = ε / 2 := by field_simp [hsp.ne']
  calc dist (F t x) (F t₀ x₀) ≤ dist (F t x) (F t x₀) + dist (F t x₀) (F t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- Holomorphic `Bounded` motion yields a homeomorphism `E ≃ₜ F t '' E` for `‖t‖ ≤ s / 2`. -/
def bounded_E_homeomorph {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F)
    {t : Param p} (ht : ‖t‖ ≤ s / 2) : E ≃ₜ (F t '' E : Set ℂ) := by
  have hs : 0 < s := by linarith [hF.pos]
  have hcont : Continuous (fun x : E => (⟨F t x.1, x.1, x.2, rfl⟩ : F t '' E)) :=
    continuous_induced_rng.mpr ((bounded_joint_cont hF).comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x => ⟨mem_closedBall_zero_iff.mpr ht, x.2⟩)
  have hbij : Function.Bijective (fun x : E => (⟨F t x.1, x.1, x.2, rfl⟩ : F t '' E)) := by
    refine ⟨fun x₁ x₂ h => Subtype.ext (hF.inj t (mem_ball_zero_iff.mpr (by linarith)) x₁.2 x₂.2 (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨x, hx, hfx⟩ := y.2; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  have : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont

/-- For real `t = angleParam θ` with `|θ| ≤ s / 2`, `F t '' U = U` and `F t '' T = T` and `F t '' E = E`. -/
theorem bounded_real_image_eq {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F)
    {t : Param p} (ht : ‖t‖ ≤ s / 2) (hstar : star t = t) :
    F t '' U = U ∧ F t '' E = E ∧ F t '' T = T := by
  have hs : 0 < s := by linarith [hF.pos]
  have hU : F t '' U = U := hF.image_U_eq_of_star (by linarith) hstar
  have hE : F t '' E = E := by
    have hcont : ContinuousOn (F t) E :=
      (bounded_joint_cont hF).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨mem_closedBall_zero_iff.mpr ht, hx⟩
    have h1 : F t '' E ⊆ E := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_cl : x ∈ closure U := by rwa [closure_ball (0 : ℂ) one_ne_zero]
      have hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      have htend : Tendsto (F t) (𝓝[U] x) (𝓝 (F t x)) :=
        ((hcont x hx).mono ball_subset_closedBall).tendsto
      have hev : ∀ᶠ y in 𝓝[U] x, F t y ∈ U :=
        Filter.mem_of_superset self_mem_nhdsWithin fun y hy => hU ▸ ⟨y, hy, rfl⟩
      have hmem_cl : F t x ∈ closure U := mem_closure_of_tendsto htend hev
      rwa [closure_ball (0 : ℂ) one_ne_zero] at hmem_cl
    have h2 : E ⊆ F t '' E := by
      have hcomp : IsCompact (F t '' E) := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont
      calc E = closure U := (closure_ball (0 : ℂ) one_ne_zero).symm
        _ = closure (F t '' U) := by rw [hU]
        _ ⊆ closure (F t '' E) := closure_mono (image_mono ball_subset_closedBall)
        _ = F t '' E := hcomp.isClosed.closure_eq
    exact Subset.antisymm h1 h2
  have hT : F t '' T = T := by
    have hinj := hF.inj t (mem_ball_zero_iff.mpr (by linarith))
    have hU_sub : U ⊆ E := ball_subset_closedBall
    have hT_eq : T = E \ U := by
      ext x; simp only [T, E, U, mem_sphere_zero_iff_norm, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff]
      constructor
      · intro hx; exact ⟨hx.le, by linarith⟩
      · rintro ⟨h1, h2⟩; linarith
    rw [hT_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hxE, hxU⟩, rfl⟩
      refine ⟨hE ▸ ⟨x, hxE, rfl⟩, ?_⟩
      intro hyU
      obtain ⟨x', hx'U, heq⟩ := (hU.symm ▸ hyU : F t x ∈ F t '' U)
      exact hxU (hinj (hU_sub hx'U) hxE heq ▸ hx'U)
    · rintro y ⟨hyE, hyU⟩
      obtain ⟨x, hxE, rfl⟩ := (hE.symm ▸ hyE : y ∈ F t '' E)
      exact ⟨x, ⟨hxE, fun hxU => hyU (hU ▸ ⟨x, hxU, rfl⟩)⟩, rfl⟩
  exact ⟨hU, hE, hT⟩

/-! ### 2. Joint continuity of the angular derivative and recentering -/

/-- Complex angular derivative `∂_τ|_{τ=0} F(t + angleParam τ, x)`. -/
def angleDeriv (F : Param p → ℂ → ℂ) (t : Param p) (x : ℂ) : ℂ :=
  deriv (fun τ : ℂ => F (t + angleParam τ) x) 0

/-- Second complex angular derivative `∂²_τ|_{τ=0} F(t + angleParam τ, x)`. -/
def angleDeriv2 (F : Param p → ℂ → ℂ) (t : Param p) (x : ℂ) : ℂ :=
  deriv (fun τ : ℂ => deriv (fun σ : ℂ => F (t + angleParam σ) x) τ) 0

/-- Joint continuity and uniform bounds for `angleDeriv` and `angleDeriv2` on
`closedBall 0 (s / 2) ×ˢ E`. -/
theorem angleDeriv_props {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F) :
    ContinuousOn (fun q : Param p × ℂ => angleDeriv F q.1 q.2)
      (closedBall (0 : Param p) (s / 2) ×ˢ E) ∧
    (∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E, ‖angleDeriv F t x‖ ≤ K / s) ∧
    (∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E,
      ∀ τ : ℂ, ‖τ‖ ≤ s / 4 →
        ‖F (t + angleParam τ) x - F t x - angleDeriv F t x * τ‖ ≤ (4 * K / s ^ 2) * ‖τ‖ ^ 2) ∧
    (∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E,
      DifferentiableOn ℂ (fun τ : ℂ => F (t + angleParam τ) x) (ball 0 s)) := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  have hF_diff : ∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E,
      DifferentiableOn ℂ (fun τ : ℂ => F (t + angleParam τ) x) (ball 0 (2 * s)) := fun t ht x hx =>
    (hF.diff x hx).comp (differentiableOn_const t |>.add angleParam_diff.differentiableOn)
      fun τ hτ => mem_ball_zero_iff.mpr (by
        calc ‖t + angleParam τ‖ ≤ ‖t‖ + ‖angleParam τ‖ := norm_add_le _ _
          _ = ‖t‖ + ‖τ‖ := by rw [norm_angleParam]
          _ < s / 2 + 2 * s := add_lt_add_of_le_of_lt (mem_closedBall_zero_iff.mp ht) (mem_ball_zero_iff.mp hτ)
          _ < 4 * s := by linarith)
  let s_c : ℝ := s / 2
  have hs_c : 0 < s_c := half_pos hs
  -- Cauchy formula on `C(0, s / 2)`: `angleDeriv F t x = (2πi)⁻¹ ∮_{C(0, s/2)} σ⁻² F(t + angleParam σ, x) dσ`.
  have hcauchy : ∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E,
      angleDeriv F t x = (2 * Real.pi * Complex.I)⁻¹ *
        ∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • F (t + angleParam σ) x := fun t ht x hx => by
    have hd := hF_diff t ht x hx
    have hci : CircleIntegrable (fun σ => F (t + angleParam σ) x) 0 s_c :=
      (hd.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [s_c]; linarith)))).circleIntegrable hs_c.le
    have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci
      (by rw [abs_of_pos hs_c, mem_sphere, dist_self]; exact hs_c.ne)).const_mul
      ((2 * Real.pi * Complex.I)⁻¹)
    have hev : (fun τ => F (t + angleParam τ) x) =ᶠ[𝓝 0]
        fun τ => (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(0, s_c), (σ - τ)⁻¹ • F (t + angleParam σ) x := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hs_c)] with τ hτ
      have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hτ
        (hd.continuousOn.mono (closedBall_subset_ball (by dsimp only [s_c]; linarith)))
        (fun σ hσ => hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by dsimp only [s_c]; linarith) hσ.1)))
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    have hfinal := (hder.congr_of_eventuallyEq hev).deriv
    simpa [angleDeriv, sub_zero, show (-2 : ℤ) = -(2 : ℤ) by norm_num] using hfinal
  -- Uniform bound on `angleDeriv F t x`.
  have hbd : ∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E, ‖angleDeriv F t x‖ ≤ K / s := fun t ht x hx => by
    rw [hcauchy t ht x hx, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hci_bd : ‖∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • F (t + angleParam σ) x‖ ≤
        2 * Real.pi * s_c * (s_c ^ (-2 : ℤ) * (K / 2)) :=
      circleIntegral.norm_integral_le_of_norm_le_const hs_c.le fun σ hσ => by
        have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right, abs_of_pos hs_c] using hσ
        rw [norm_smul, norm_zpow, hsn]
        refine mul_le_mul_of_nonneg_left (hF.bound _ (mem_ball_zero_iff.mpr (by
          calc ‖t + angleParam σ‖ ≤ ‖t‖ + ‖angleParam σ‖ := norm_add_le _ _
            _ = ‖t‖ + s_c := by rw [norm_angleParam, hsn]
            _ < 4 * s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp ht])) x hx) (zpow_nonneg hs_c.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • F (t + angleParam σ) x‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s_c * (s_c ^ (-2 : ℤ) * (K / 2))) :=
          mul_le_mul_of_nonneg_left hci_bd (by positivity)
      _ = K / (2 * s_c) := by
          rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
          field_simp [Real.pi_ne_zero, hs_c.ne']
      _ = K / s := by dsimp only [s_c]; ring
  -- Joint continuity via dominated convergence on `circleIntegral` (with `‖t + σ‖ ≤ s`, exponent `2/3`).
  have hcont : ContinuousOn (fun q : Param p × ℂ => angleDeriv F q.1 q.2)
      (closedBall (0 : Param p) (s / 2) ×ˢ E) := by
    have hF_c3 : ContinuousOn (fun q : Param p × ℂ => F q.1 q.2) (closedBall (0 : Param p) s ×ˢ E) := by
      rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let C_lip : ℝ := K / (2 * s)
      have hClip : 0 < C_lip := by positivity
      let δ_t : ℝ := min (s / 2) (ε / (2 * C_lip))
      have hhold : ∀ t ∈ closedBall (0 : Param p) s, ∀ x ∈ E, ∀ y ∈ E,
          ‖F t x - F t y‖ ≤ K ^ (2 / 3 : ℝ) * ‖x - y‖ ^ (1 / 3 : ℝ) := fun t ht x hx y hy => by
        by_cases hxy : x = y
        · subst hxy; simp
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have htn : ‖t‖ ≤ s := mem_closedBall_zero_iff.mp ht
          have ht4 : t ∈ ball (0 : Param p) (4 * s) := mem_ball_zero_iff.mpr (by linarith)
          obtain ⟨L, _, _, hexp, hLbd⟩ := hF.chord hx hy hxy
          have hlog_pos : 0 < Real.log (K / ‖x - y‖) := by
            apply Real.log_pos; rw [one_lt_div hpos]
            linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy, hF.large]
          have hrat : 2 * ‖t‖ / (4 * s - ‖t‖) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
          have hnorm_eq : ‖F t x - F t y‖ = ‖x - y‖ * Real.exp (L t).re := by
            have h := congrArg (‖·‖) (hexp t ht4)
            rw [Complex.norm_exp, norm_div] at h
            calc ‖F t x - F t y‖ = Real.exp (L t).re * ‖x - y‖ := (div_eq_iff hpos.ne').mp h.symm
              _ = ‖x - y‖ * Real.exp (L t).re := mul_comm _ _
          have hre : (L t).re ≤ (2 / 3 : ℝ) * Real.log (K / ‖x - y‖) := by
            calc (L t).re ≤ ‖L t‖ := Complex.re_le_norm _
              _ ≤ 2 * Real.log (K / ‖x - y‖) * ‖t‖ / (4 * s - ‖t‖) := hLbd t ht4
              _ = (2 * ‖t‖ / (4 * s - ‖t‖)) * Real.log (K / ‖x - y‖) := by ring
              _ ≤ (2 / 3 : ℝ) * Real.log (K / ‖x - y‖) := mul_le_mul_of_nonneg_right hrat hlog_pos.le
          rw [hnorm_eq]
          have h1 : Real.exp ((2 / 3 : ℝ) * Real.log (K / ‖x - y‖)) = (K / ‖x - y‖) ^ (2 / 3 : ℝ) := by
            rw [Real.rpow_def_of_pos (div_pos hK hpos)]; ring_nf
          calc ‖x - y‖ * Real.exp (L t).re
              ≤ ‖x - y‖ * (K / ‖x - y‖) ^ (2 / 3 : ℝ) := by
                rw [← h1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hpos.le
            _ = K ^ (2 / 3 : ℝ) * ‖x - y‖ ^ (1 / 3 : ℝ) := by
                rw [Real.div_rpow hK.le hpos.le, mul_div_assoc', mul_comm ‖x - y‖, mul_div_assoc]
                congr 1
                have h2 : ‖x - y‖ = ‖x - y‖ ^ (2 / 3 : ℝ) * ‖x - y‖ ^ (1 / 3 : ℝ) := by
                  rw [← Real.rpow_add hpos]; norm_num
                calc ‖x - y‖ / ‖x - y‖ ^ (2 / 3 : ℝ)
                    = (‖x - y‖ ^ (2 / 3 : ℝ) * ‖x - y‖ ^ (1 / 3 : ℝ)) / ‖x - y‖ ^ (2 / 3 : ℝ) := by rw [← h2]
                  _ = ‖x - y‖ ^ (1 / 3 : ℝ) := by
                      field_simp [(Real.rpow_pos_of_pos hpos (2 / 3 : ℝ)).ne']
      let δ_x : ℝ := (ε / (2 * K ^ (2 / 3 : ℝ))) ^ (3 : ℝ)
      have hK23 : 0 < K ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hK _
      refine ⟨min δ_t δ_x, lt_min (lt_min (half_pos hs) (by positivity)) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
      rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
      rw [Prod.dist_eq, max_lt_iff] at hdist
      have hdt : dist t t₀ < δ_t := hdist.1.trans_le (min_le_left _ _)
      have hdx : ‖x - x₀‖ < δ_x := by rw [← dist_eq_norm]; exact hdist.2.trans_le (min_le_right _ _)
      have h1 : dist (F t x₀) (F t₀ x₀) < ε / 2 := by
        have hlip := hF.lipschitz hx₀
          (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht₀).trans_lt (by linarith)))
          (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt (by linarith)))
          (by have := hdt.trans_le (min_le_left _ _); linarith)
        rw [show K / (4 * s / 2) = C_lip by dsimp only [C_lip]; ring] at hlip
        calc dist (F t x₀) (F t₀ x₀) ≤ C_lip * dist t t₀ := hlip
          _ < C_lip * (ε / (2 * C_lip)) := mul_lt_mul_of_pos_left (hdt.trans_le (min_le_right _ _)) hClip
          _ = ε / 2 := by field_simp [hClip.ne']
      have h2 : dist (F t x) (F t x₀) < ε / 2 := by
        rw [dist_eq_norm]
        have hh := hhold t ht x hx x₀ hx₀
        have hp : ‖x - x₀‖ ^ (1 / 3 : ℝ) < ε / (2 * K ^ (2 / 3 : ℝ)) := by
          have := Real.rpow_lt_rpow (norm_nonneg _) hdx (by norm_num : (0 : ℝ) < 1 / 3)
          rwa [← Real.rpow_mul (by positivity : 0 ≤ ε / (2 * K ^ (2 / 3 : ℝ))),
            show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
        calc ‖F t x - F t x₀‖ ≤ K ^ (2 / 3 : ℝ) * ‖x - x₀‖ ^ (1 / 3 : ℝ) := hh
          _ < K ^ (2 / 3 : ℝ) * (ε / (2 * K ^ (2 / 3 : ℝ))) := mul_lt_mul_of_pos_left hp hK23
          _ = ε / 2 := by field_simp [hK23.ne']
      calc dist (F t x) (F t₀ x₀) ≤ dist (F t x) (F t x₀) + dist (F t x₀) (F t₀ x₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h2 h1
        _ = ε := add_halves ε
    have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 s_c θ‖ = s_c := fun θ => by
      rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_c.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    let I_fn : Param p × ℂ → ℂ := fun q => (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 s_c) θ • ((circleMap 0 s_c θ) ^ (-2 : ℤ) • F (q.1 + angleParam (circleMap 0 s_c θ)) q.2)
    have hI_cont : ContinuousOn I_fn (closedBall (0 : Param p) (s / 2) ×ˢ E) := by
      refine ContinuousOn.mul continuousOn_const fun q₀ hq₀ => ?_
      refine (intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => s_c * (s_c ^ (-2 : ℤ) * (K / 2))) ?_ ?_ intervalIntegrable_const ?_)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        refine Continuous.aestronglyMeasurable ?_
        have hsm : Continuous (fun θ => deriv (circleMap 0 s_c) θ) := by simp_rw [deriv_circleMap]; fun_prop
        have hz : Continuous (fun θ => (circleMap 0 s_c θ) ^ (-2 : ℤ)) :=
          (continuous_circleMap 0 s_c).zpow₀ _ fun θ => Or.inl (norm_ne_zero_iff.mp (by rw [hcm_norm θ]; exact hs_c.ne'))
        have hf : Continuous (fun θ => F (q.1 + angleParam (circleMap 0 s_c θ)) q.2) :=
          hF_c3.comp_continuous ((continuous_const.add (angleParam_diff.continuous.comp (continuous_circleMap 0 s_c))).prodMk continuous_const)
            fun θ => ⟨mem_closedBall_zero_iff.mpr (by
              calc ‖q.1 + angleParam (circleMap 0 s_c θ)‖ ≤ ‖q.1‖ + ‖angleParam (circleMap 0 s_c θ)‖ := norm_add_le _ _
                _ = ‖q.1‖ + s_c := by rw [norm_angleParam, hcm_norm θ]
                _ ≤ s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp hq.1]), hq.2⟩
        exact hsm.smul (hz.smul hf)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        filter_upwards with θ _
        rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos hs_c, norm_smul, norm_zpow, hcm_norm θ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hF.bound _ (mem_ball_zero_iff.mpr (by
            calc ‖q.1 + angleParam (circleMap 0 s_c θ)‖ ≤ ‖q.1‖ + ‖angleParam (circleMap 0 s_c θ)‖ := norm_add_le _ _
              _ = ‖q.1‖ + s_c := by rw [norm_angleParam, hcm_norm θ]
              _ < 4 * s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp hq.1])) q.2 hq.2)
          (zpow_nonneg hs_c.le _)) hs_c.le
      · filter_upwards with θ _
        have hmem_c : (q₀.1 + angleParam (circleMap 0 s_c θ), q₀.2) ∈ closedBall (0 : Param p) s ×ˢ E :=
          ⟨mem_closedBall_zero_iff.mpr (by
            calc ‖q₀.1 + angleParam (circleMap 0 s_c θ)‖ ≤ ‖q₀.1‖ + ‖angleParam (circleMap 0 s_c θ)‖ := norm_add_le _ _
              _ = ‖q₀.1‖ + s_c := by rw [norm_angleParam, hcm_norm θ]
              _ ≤ s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp hq₀.1]), hq₀.2⟩
        have hmaps : MapsTo (fun q : Param p × ℂ => (q.1 + angleParam (circleMap 0 s_c θ), q.2))
            (closedBall (0 : Param p) (s / 2) ×ˢ E) (closedBall (0 : Param p) s ×ˢ E) := fun q hq =>
          ⟨mem_closedBall_zero_iff.mpr (by
            calc ‖q.1 + angleParam (circleMap 0 s_c θ)‖ ≤ ‖q.1‖ + ‖angleParam (circleMap 0 s_c θ)‖ := norm_add_le _ _
              _ = ‖q.1‖ + s_c := by rw [norm_angleParam, hcm_norm θ]
              _ ≤ s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp hq.1]), hq.2⟩
        have hf_c : ContinuousWithinAt (fun q : Param p × ℂ => F (q.1 + angleParam (circleMap 0 s_c θ)) q.2)
            (closedBall (0 : Param p) (s / 2) ×ˢ E) q₀ :=
          ContinuousWithinAt.comp (g := fun p : Param p × ℂ => F p.1 p.2)
            (f := fun q : Param p × ℂ => (q.1 + angleParam (circleMap 0 s_c θ), q.2))
            (hF_c3 _ hmem_c)
            ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousWithinAt hmaps
        exact (continuousWithinAt_const (b := deriv (circleMap 0 s_c) θ)).smul
          ((continuousWithinAt_const (b := (circleMap 0 s_c θ) ^ (-2 : ℤ))).smul hf_c)
    exact hI_cont.congr fun q hq => by
      dsimp only [I_fn]; rw [hcauchy q.1 hq.1 q.2 hq.2, circleIntegral]
  -- Quadratic Taylor remainder bound via Cauchy integral formula on `C(0, s / 2)`.
  have htay : ∀ t ∈ closedBall (0 : Param p) (s / 2), ∀ x ∈ E, ∀ τ : ℂ, ‖τ‖ ≤ s / 4 →
      ‖F (t + angleParam τ) x - F t x - angleDeriv F t x * τ‖ ≤ (4 * K / s ^ 2) * ‖τ‖ ^ 2 := by
    intro t ht x hx τ hτ
    let g : ℂ → ℂ := fun σ => F (t + angleParam σ) x
    have hg_d : DifferentiableOn ℂ g (ball 0 (2 * s)) := hF_diff t ht x hx
    have hci_f : ∀ w ∈ ball (0 : ℂ) s_c,
        g w = (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(0, s_c), (σ - w)⁻¹ • g σ := fun w hw => by
      have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hw
        (hg_d.continuousOn.mono (closedBall_subset_ball (by dsimp only [s_c]; linarith)))
        (fun σ hσ => hg_d.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by dsimp only [s_c]; linarith) hσ.1)))
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    have hτ_s : τ ∈ ball (0 : ℂ) s_c := mem_ball_zero_iff.mpr (by dsimp only [s_c]; linarith)
    have hgc : ContinuousOn g (sphere 0 s_c) :=
      hg_d.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [s_c]; linarith)))
    have hrem : g τ - g 0 - angleDeriv F t x * τ =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(0, s_c), (τ ^ 2 / (σ ^ 2 * (σ - τ))) • g σ := by
      rw [hci_f τ hτ_s, hci_f 0 (mem_ball_self hs_c), hcauchy t ht x hx]
      have hci1 : CircleIntegrable (fun σ => (σ - τ)⁻¹ • g σ) 0 s_c :=
        (((continuousOn_id.sub continuousOn_const).inv₀ fun σ hσ =>
          norm_pos_iff.mp (by
            have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right, abs_of_pos hs_c] using hσ
            change 0 < ‖σ - τ‖; have := norm_sub_norm_le σ τ; dsimp only [s_c] at hsn; linarith)).smul hgc).circleIntegrable hs_c.le
      have hci2 : CircleIntegrable (fun σ => (σ - 0)⁻¹ • g σ) 0 s_c :=
        (((continuousOn_id.sub continuousOn_const).inv₀ fun σ hσ =>
          norm_pos_iff.mp (by
            have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right, abs_of_pos hs_c] using hσ
            change 0 < ‖σ - 0‖; rw [sub_zero, hsn]; exact hs_c)).smul hgc).circleIntegrable hs_c.le
      have hci3 : CircleIntegrable (fun σ => σ ^ (-2 : ℤ) • g σ) 0 s_c :=
        ((continuousOn_id.zpow₀ _ fun σ hσ => Or.inl (norm_pos_iff.mp (by
          have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right, abs_of_pos hs_c] using hσ
          change 0 < ‖σ‖; linarith))).smul hgc).circleIntegrable hs_c.le
      rw [show (2 * Real.pi * Complex.I)⁻¹ * (∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • g σ) * τ =
        (2 * Real.pi * Complex.I)⁻¹ * ((∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • g σ) * τ) by ring,
        ← mul_sub, ← mul_sub]
      congr 1
      have hlin : (∮ σ in C(0, s_c), (σ - τ)⁻¹ • g σ) - (∮ σ in C(0, s_c), (σ - 0)⁻¹ • g σ) -
          (∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • g σ) * τ =
          ∮ σ in C(0, s_c), ((σ - τ)⁻¹ - σ⁻¹ - τ * σ ^ (-2 : ℤ)) • g σ := by
        have hmr : (∮ σ in C(0, s_c), σ ^ (-2 : ℤ) • g σ) * τ =
            ∮ σ in C(0, s_c), (σ ^ (-2 : ℤ) • g σ) * τ := by
          simp only [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_mul_const, mul_assoc]
        have hci3_mul : CircleIntegrable (fun σ => (σ ^ (-2 : ℤ) • g σ) * τ) 0 s_c := by
          simpa only [CircleIntegrable, smul_eq_mul, mul_assoc] using hci3.mul_const τ
        have hsub1 : (∮ σ in C(0, s_c), (σ - τ)⁻¹ • g σ) - (∮ σ in C(0, s_c), (σ - 0)⁻¹ • g σ) =
            ∮ σ in C(0, s_c), ((σ - τ)⁻¹ • g σ - (σ - 0)⁻¹ • g σ) :=
          (circleIntegral.integral_sub hci1 hci2).symm
        have hsub2 : (∮ σ in C(0, s_c), ((σ - τ)⁻¹ • g σ - (σ - 0)⁻¹ • g σ)) -
            (∮ σ in C(0, s_c), (σ ^ (-2 : ℤ) • g σ) * τ) =
            ∮ σ in C(0, s_c), (((σ - τ)⁻¹ • g σ - (σ - 0)⁻¹ • g σ) - (σ ^ (-2 : ℤ) • g σ) * τ) :=
          (circleIntegral.integral_sub (f := fun σ => (σ - τ)⁻¹ • g σ - (σ - 0)⁻¹ • g σ)
            (g := fun σ => (σ ^ (-2 : ℤ) • g σ) * τ) (hci1.sub hci2) hci3_mul).symm
        rw [hmr, hsub1, hsub2]
        refine circleIntegral.integral_congr hs_c.le fun σ _ => ?_
        simp only [sub_zero, smul_eq_mul]; ring
      rw [hlin]
      refine circleIntegral.integral_congr hs_c.le fun σ hσ => ?_
      have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right] using hσ
      have hσ0 : σ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hστ : σ - τ ≠ 0 := norm_ne_zero_iff.mp (by
        have := norm_sub_norm_le σ τ; dsimp only [s_c] at hsn; linarith)
      simp only [smul_eq_mul]; congr 1
      rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
      field_simp [hσ0, hστ]; ring
    have hbd_int : ‖∮ σ in C(0, s_c), (τ ^ 2 / (σ ^ 2 * (σ - τ))) • g σ‖ ≤
        2 * Real.pi * s_c * ((‖τ‖ ^ 2 / (s_c ^ 2 * (s_c / 2))) * (K / 2)) :=
      circleIntegral.norm_integral_le_of_norm_le_const hs_c.le fun σ hσ => by
        have hsn : ‖σ‖ = s_c := by simpa [mem_sphere, dist_zero_right, abs_of_pos hs_c] using hσ
        have hsub : s_c / 2 ≤ ‖σ - τ‖ := by
          have := norm_sub_norm_le σ τ; dsimp only [s_c] at hsn ⊢; linarith
        rw [norm_smul, norm_div, norm_pow, norm_mul, norm_pow, hsn]
        refine mul_le_mul ?_ (hF.bound _ (mem_ball_zero_iff.mpr (by
          calc ‖t + angleParam σ‖ ≤ ‖t‖ + ‖angleParam σ‖ := norm_add_le _ _
            _ = ‖t‖ + s_c := by rw [norm_angleParam, hsn]
            _ < 4 * s := by dsimp only [s_c]; linarith [mem_closedBall_zero_iff.mp ht])) x hx) (norm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hsub (sq_nonneg s_c))
    rw [show F t x = g 0 by simp [g, angleParam_zero], show F (t + angleParam τ) x = g τ from rfl,
      hrem, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc (2 * Real.pi)⁻¹ * ‖∮ σ in C(0, s_c), (τ ^ 2 / (σ ^ 2 * (σ - τ))) • g σ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s_c * ((‖τ‖ ^ 2 / (s_c ^ 2 * (s_c / 2))) * (K / 2))) :=
          mul_le_mul_of_nonneg_left hbd_int (by positivity)
      _ = (K / s_c ^ 2) * ‖τ‖ ^ 2 := by field_simp [Real.pi_ne_zero, hs_c.ne']
      _ = (4 * K / s ^ 2) * ‖τ‖ ^ 2 := by dsimp only [s_c]; field_simp [hs.ne']; ring
  exact ⟨hcont, hbd, htay, fun t ht x hx => (hF_diff t ht x hx).mono (ball_subset_ball (by linarith))⟩

/-- Recenter a `Bounded (4 * s) K F` motion at a real parameter `t₀` with `‖t₀‖ ≤ s / 2`. -/
theorem recenter_bounded_at {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F)
    {t₀ : Param p} (ht₀ : ‖t₀‖ ≤ s / 2) (hstar : star t₀ = t₀) :
    ∃ (G : Param p → ℂ → ℂ) (g_inv : ℂ → ℂ),
      Bounded (2 * s) K G ∧
      (∀ t ∈ ball (0 : Param p) (2 * s), ∀ x ∈ E, G t (F t₀ x) = F (t₀ + t) x) ∧
      (∀ t ∈ ball (0 : Param p) (2 * s), G t '' U = F (t₀ + t) '' U) ∧
      (∀ t ∈ ball (0 : Param p) (2 * s), ∀ x ∈ E, G t x = F (t₀ + t) (g_inv x)) ∧
      (∀ x ∈ E, g_inv x ∈ E ∧ F t₀ (g_inv x) = x) ∧
      (∀ x ∈ E, g_inv (F t₀ x) = x) ∧
      (∀ x ∈ U, g_inv x ∈ U) ∧
      (∀ x ∈ T, g_inv x ∈ T) := by
  have hs : 0 < s := by linarith [hF.pos]
  let eE := bounded_E_homeomorph hF ht₀
  have hE_img : F t₀ '' E = E := (bounded_real_image_eq hF ht₀ hstar).2.1
  have hU_img : F t₀ '' U = U := (bounded_real_image_eq hF ht₀ hstar).1
  have hT_img : F t₀ '' T = T := (bounded_real_image_eq hF ht₀ hstar).2.2
  classical
  let g_inv : ℂ → ℂ := fun x => if hx : x ∈ E then (eE.symm ⟨x, hE_img.symm ▸ hx⟩).1 else x
  have hginv_E : ∀ x ∈ E, g_inv x ∈ E := fun x hx => by
    dsimp only [g_inv]; rw [dite_eq_left hx]; exact (eE.symm ⟨x, hE_img.symm ▸ hx⟩).2
  have hginv_r : ∀ x ∈ E, F t₀ (g_inv x) = x := fun x hx => by
    dsimp only [g_inv]; rw [dite_eq_left hx]
    exact congrArg Subtype.val (eE.apply_symm_apply ⟨x, hE_img.symm ▸ hx⟩)
  have hginv_l : ∀ x ∈ E, g_inv (F t₀ x) = x := fun x hx => by
    have hFxE : F t₀ x ∈ E := hE_img ▸ ⟨x, hx, rfl⟩
    dsimp only [g_inv]; rw [dite_eq_left hFxE]
    exact congrArg Subtype.val (eE.symm_apply_apply ⟨x, hx⟩)
  have hginv_U : ∀ x ∈ U, g_inv x ∈ U := fun x hx => by
    have hx' : x ∈ F t₀ '' U := by rwa [hU_img]
    obtain ⟨y, hy, rfl⟩ := hx'
    rwa [hginv_l y (ball_subset_closedBall hy)]
  have hginv_T : ∀ x ∈ T, g_inv x ∈ T := fun x hx => by
    have hx' : x ∈ F t₀ '' T := by rwa [hT_img]
    obtain ⟨y, hy, rfl⟩ := hx'
    rwa [hginv_l y (sphere_subset_closedBall hy)]
  let G : Param p → ℂ → ℂ := fun t x => F (t₀ + t) (g_inv x)
  have hadd_4s : ∀ t ∈ ball (0 : Param p) (2 * s), t₀ + t ∈ ball (0 : Param p) (4 * s) := fun t ht =>
    mem_ball_zero_iff.mpr (by
      calc ‖t₀ + t‖ ≤ ‖t₀‖ + ‖t‖ := norm_add_le _ _
        _ < s / 2 + 2 * s := add_lt_add_of_le_of_lt ht₀ (mem_ball_zero_iff.mp ht)
        _ < 4 * s := by linarith)
  have hG_bdd : Bounded (2 * s) K G :=
    ⟨⟨by positivity,
      fun x hx => (hF.diff (g_inv x) (hginv_E x hx)).comp (differentiableOn_const t₀ |>.add differentiableOn_id)
        (fun t ht => hadd_4s t ht),
      fun t ht => by
        dsimp only [G]
        have h0 : g_inv 0 = 0 := by
          have := hginv_l 0 zero_E; rwa [hF.zero t₀ (mem_ball_zero_iff.mpr (by linarith))] at this
        rw [h0, hF.zero _ (hadd_4s t ht)],
      fun x hx => by dsimp only [G]; rw [add_zero]; exact hginv_r x hx,
      fun t ht x hx y hy heq => by
        have := hF.inj _ (hadd_4s t ht) (hginv_E x hx) (hginv_E y hy) heq
        have h1 := congrArg (F t₀) this
        rwa [hginv_r x hx, hginv_r y hy] at h1,
      fun t ht x hx y hy => by
        have hst : star (t₀ + t) = t₀ + star t := by rw [star_add, hstar]
        dsimp only [G]; rw [← hst]
        rw [hF.pair _ (hadd_4s t ht) _ (hginv_E x hx) _ (hginv_E y hy)]
        have hp0 := hF.pair t₀ (mem_ball_zero_iff.mpr (by linarith)) (g_inv x) (hginv_E x hx) (g_inv y) (hginv_E y hy)
        rw [hstar, hginv_r x hx, hginv_r y hy] at hp0
        exact hp0.symm⟩,
    hF.large,
    fun t ht x hx => hF.bound _ (hadd_4s t ht) (g_inv x) (hginv_E x hx)⟩
  refine ⟨G, g_inv, hG_bdd, fun t _ x hx => by dsimp only [G]; rw [hginv_l x hx],
    fun t _ => ?_, fun _ _ _ _ => rfl, fun x hx => ⟨hginv_E x hx, hginv_r x hx⟩,
    hginv_l, hginv_U, hginv_T⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨g_inv x, hginv_U x hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨F t₀ x, hU_img ▸ ⟨x, hx, rfl⟩, ?_⟩
    dsimp only [G]; rw [hginv_l x (ball_subset_closedBall hx)]

/-- Joint continuity of the inverse map `(θ, x) ↦ (F (angleParam θ))⁻¹ x` on `Icc (-r) r ×ˢ E`. -/
theorem inverse_angle_joint_cont {s K r : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F)
    (hr : r ≤ s / 2) {g_inv : ℝ → ℂ → ℂ}
    (hinv : ∀ θ ∈ Icc (-r) r, ∀ x ∈ E, g_inv θ x ∈ E ∧ F (angleParam θ) (g_inv θ x) = x) :
    ContinuousOn (fun q : ℝ × ℂ => g_inv q.1 q.2) (Icc (-r) r ×ˢ E) := by
  have hs : 0 < s := by linarith [hF.pos]
  rintro ⟨θ₀, x₀⟩ ⟨hθ₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hnc
  push Not at hnc
  choose qn hqn_m hqn_d hqn_e using fun n : ℕ => hnc (1 / (n + 1 : ℝ)) (by positivity)
  have hqn_t : Tendsto qn atTop (𝓝 (θ₀, x₀)) := Metric.tendsto_atTop.mpr fun δ hδ => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn => (hqn_d n).trans ?_⟩
    rw [one_div_lt (by positivity) hδ]; exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
  obtain ⟨y_lim, hy_lim_E, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun n => (hinv (qn n).1 (hqn_m n).1 (qn n).2 (hqn_m n).2).1)
  have hF_lim : Tendsto (fun n => F (angleParam (qn (φ n)).1) (g_inv (qn (φ n)).1 (qn (φ n)).2)) atTop
      (𝓝 (F (angleParam θ₀) y_lim)) :=
    ((bounded_joint_cont hF).continuousWithinAt ⟨mem_closedBall_zero_iff.mpr (by
      change ‖angleParam (p := p) (θ₀ : ℂ)‖ ≤ s / 2
      rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hθ₀).trans hr), hy_lim_E⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((angleParam_diff.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp (hqn_t.comp hφ.tendsto_atTop))).prodMk_nhds hlim)
        (Eventually.of_forall fun n => ⟨mem_closedBall_zero_iff.mpr (by
          change ‖angleParam (p := p) ((qn (φ n)).1 : ℂ)‖ ≤ s / 2
          rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_le.mpr (hqn_m (φ n)).1).trans hr), (hinv _ (hqn_m (φ n)).1 _ (hqn_m (φ n)).2).1⟩))
  have hF_x : Tendsto (fun n => F (angleParam (qn (φ n)).1) (g_inv (qn (φ n)).1 (qn (φ n)).2)) atTop (𝓝 x₀) := by
    have : (fun n => F (angleParam (qn (φ n)).1) (g_inv (qn (φ n)).1 (qn (φ n)).2)) = fun n => (qn (φ n)).2 := by
      ext n; exact (hinv _ (hqn_m (φ n)).1 _ (hqn_m (φ n)).2).2
    rw [this]; exact continuous_snd.continuousAt.tendsto.comp (hqn_t.comp hφ.tendsto_atTop)
  have heq_y : y_lim = g_inv θ₀ x₀ :=
    hF.inj (angleParam θ₀) (mem_ball_zero_iff.mpr (by
      rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
      linarith [(abs_le.mpr hθ₀).trans hr])) hy_lim_E (hinv θ₀ hθ₀ x₀ hx₀).1
      ((tendsto_nhds_unique hF_lim hF_x).trans (hinv θ₀ hθ₀ x₀ hx₀).2.symm)
  rw [heq_y] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  exact (not_lt.mpr (hqn_e (φ N))) (hN N le_rfl)

/-! ### 3. Uniform `DiskFiberCover` and `horoball_bounds` across `T` -/

/-- Any `CoverFamily` with `p ≥ 3` and separated rows restricts to a `DiskFiberCover` at every `ζ ∈ T`. -/
theorem diskFiberCover {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    {ζ : ℂ} (hζ : ζ ∈ T) :
    DiskFiberCover (punctureSet V c₀ i₀ ζ 0) (C.π ζ 0) := by
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have hl0 : |Real.log ‖ζ‖| < C.s₀ := by rw [hζ_n, Real.log_one, abs_zero]; exact C.hs₀
  have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hGU : C.G ζ 0 = U := C.hG_unit ζ 0 hζ_n hE0 (fun _ => by simp)
  have hdiff : DifferentiableOn ℂ (C.π ζ 0) U := fun w hw =>
    ((C.hπ_diff_z.differentiableAt (C.hdom_z_open.mem_nhds ⟨hζ_ne, hl0, hGU.symm ▸ hw⟩)).comp w
      ((differentiableAt_const ζ).prodMk differentiableAt_id)).differentiableWithinAt
  have hcov : IsCoveringMapOn (fun w : U => C.π ζ 0 w.1) (punctureSet V c₀ i₀ ζ 0)ᶜ :=
    (C.hπ_cov ζ 0 hζ_ne hl0 hE0).comp_homeomorph (Homeomorph.setCongr hGU.symm)
  have htwo : ∃ s₁ ∈ punctureSet V c₀ i₀ ζ 0, ∃ s₂ ∈ punctureSet V c₀ i₀ ζ 0, s₁ ≠ s₂ := by
    have hcard : 2 ≤ (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i₀).card)
    have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hki : k ≠ i₀ := Finset.ne_of_mem_erase hk
    have hc_ne : product (vRow V ζ 0 i₀) (values c₀ ζ) ≠ 0 := by
      simp [vRow, rows, hc ζ]
    have hdet_ne : ∀ a b : Fin p, a ≠ b → det (vRow V ζ 0 a) (vRow V ζ 0 b) ≠ 0 := fun a b hab => by
      simpa [vRow] using hsep a b hab ζ hζ_n
    refine ⟨puncture V c₀ i₀ ζ 0 j, ⟨⟨j, hji⟩, mem_univ _, rfl⟩, puncture V c₀ i₀ ζ 0 k, ⟨⟨k, hki⟩, mem_univ _, rfl⟩,
      puncture_distinct hc_ne (hdet_ne i₀ j hji.symm) (hdet_ne i₀ k hki.symm) (hdet_ne j k hjk)⟩
  exact ⟨punctureSet_finite .., htwo, hdiff,
    fun w hw => C.hπ_avoids ζ 0 hζ_ne hl0 hE0 w (hGU.symm ▸ hw), hcov⟩

/-- Uniform `horoball_bounds` constants over all `ζ ∈ T`. -/
theorem uniform_horoball_constants {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1) :
    ∃ (r_inj c_sep c_bd C_63 H_max : ℝ),
      0 < r_inj ∧ r_inj ≤ 1 ∧ 0 < c_sep ∧ 0 < c_bd ∧ 0 < C_63 ∧ 0 < H_max ∧
      (∀ ζ ∈ T, InjOn (C.π ζ 0) (ball 0 r_inj)) ∧
      (∀ ζ (hζ : ζ ∈ T),
        (∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h) ∧
        (∀ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h → h ≤ H_max) ∧
        (∀ ξ₁ h₁ ξ₂ h₂, IsPrimitiveCusp (C.π ζ 0) ξ₁ h₁ → IsPrimitiveCusp (C.π ζ 0) ξ₂ h₂ →
          ξ₁ ≠ ξ₂ →
          Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x} ∧
          2 * Real.sqrt (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖) ∧
        (∀ x ∈ U, BddAbove {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x}) ∧
        (∀ x ∈ U, Real.log (2 + ‖C.π ζ 0 x‖ +
            ∑ s ∈ (diskFiberCover C hp hsep hc hζ).fin.toFinset, ‖C.π ζ 0 x - s‖⁻¹) ≤
          C_63 * (1 + sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x}))) := by
  -- Step 1: Uniform injectivity radius on `ball 0 r_inj` by compactness of `T`.
  have hloc_inj : ∀ ζ₀ ∈ T, ∃ ρ > 0, ∀ ζ ∈ T, dist ζ ζ₀ < ρ → InjOn (C.π ζ 0) (ball 0 ρ) := by
    intro ζ₀ hζ₀
    have hζ₀_n : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀
    have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀_n]; norm_num)
    have hl0 : |Real.log ‖ζ₀‖| < C.s₀ := by rw [hζ₀_n, Real.log_one, abs_zero]; exact C.hs₀
    have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
    have h0G : (0 : ℂ) ∈ C.G ζ₀ 0 := C.hG_zero ζ₀ 0 hζ₀_ne hl0 hE0
    obtain ⟨W, _, _, _, _, _, hleft⟩ := C.local_inverse_branch hζ₀_ne hl0 h0G
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.mp hleft
    refine ⟨min ρ 1, lt_min hρ one_pos, fun ζ _ hd x₁ hx₁ x₂ hx₂ heq => ?_⟩
    have h1 : dist (ζ, x₁) (ζ₀, 0) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hd.trans_le (min_le_left _ _), (mem_ball.mp hx₁).trans_le (min_le_left _ _)⟩
    have h2 : dist (ζ, x₂) (ζ₀, 0) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hd.trans_le (min_le_left _ _), (mem_ball.mp hx₂).trans_le (min_le_left _ _)⟩
    have hl1 : W (ζ, C.π ζ 0 x₁) = x₁ := hρ' h1
    have hl2 : W (ζ, C.π ζ 0 x₂) = x₂ := hρ' h2
    rw [← hl1, ← hl2, heq]
  choose ρ_of hρ_pos hρ_inj using fun ζ : T => hloc_inj ζ.1 ζ.2
  obtain ⟨S_fin, hS_cov⟩ := isCompact_iff_finite_subcover.mp (isCompact_univ : IsCompact (univ : Set T))
    (fun ζ : T => ball ζ (ρ_of ζ / 2)) (fun _ => isOpen_ball)
    (fun ζ _ => mem_iUnion.mpr ⟨ζ, mem_ball_self (half_pos (hρ_pos ζ))⟩)
  have hT_ne : (univ : Set T).Nonempty := ⟨⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩, mem_univ _⟩
  have hSne : S_fin.Nonempty := by
    obtain ⟨ζ₀, _⟩ := hT_ne
    obtain ⟨ζ, hζ, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ ζ₀))
    exact ⟨ζ, hζ⟩
  let r_inj : ℝ := (S_fin.image fun ζ => ρ_of ζ / 2).min' (hSne.image _)
  have hr_inj_pos : 0 < r_inj := by
    change 0 < (S_fin.image _).min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨ζ, _, rfl⟩ := Finset.mem_image.mp hx; exact half_pos (hρ_pos ζ)
  let r_i : ℝ := min r_inj 1
  have hr_i_pos : 0 < r_i := lt_min hr_inj_pos one_pos
  have hr_i_le : r_i ≤ 1 := min_le_right _ _
  have hinj_all : ∀ ζ ∈ T, InjOn (C.π ζ 0) (ball 0 r_i) := fun ζ hζ => by
    obtain ⟨ζ₀, hζ₀_S, hd⟩ := mem_iUnion₂.mp (hS_cov (mem_univ ⟨ζ, hζ⟩))
    have hle : r_i ≤ ρ_of ζ₀ / 2 := (min_le_left _ _).trans
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hζ₀_S))
    have hd' : dist ζ ζ₀.1 < ρ_of ζ₀ := by
      have : dist ζ ζ₀.1 < ρ_of ζ₀ / 2 := by simpa [Subtype.dist_eq] using mem_ball.mp hd
      linarith [hρ_pos ζ₀]
    exact (hρ_inj ζ₀ ζ hζ hd').mono (ball_subset_ball (hle.trans (half_le_self (hρ_pos ζ₀).le)))
  -- Step 2: Uniform separation and bound on `punctureSet V c₀ i₀ ζ 0` for `ζ ∈ T`.
  obtain ⟨w_sep, hw_sep, _, η₀, hη₀, hsep_u⟩ := uniform_separation hsep hc
  let c_sep : ℝ := η₀ / 2
  have hc_sep : 0 < c_sep := half_pos hη₀
  have hS_sep : ∀ ζ ∈ T, ∀ s₁ ∈ punctureSet V c₀ i₀ ζ 0, ∀ s₂ ∈ punctureSet V c₀ i₀ ζ 0,
      s₁ ≠ s₂ → 2 * c_sep ≤ ‖s₁ - s₂‖ := by
    intro ζ hζ s₁ ⟨⟨j, hj⟩, _, hs₁⟩ s₂ ⟨⟨k, hk⟩, _, hs₂⟩ hne
    subst hs₁; subst hs₂
    have hjk : j ≠ k := fun h => hne (by subst h; rfl)
    have h1 : |‖ζ‖ - 1| = 0 := by rw [mem_sphere_zero_iff_norm.mp hζ, sub_self, abs_zero]
    have hres := (hsep_u ζ (by linarith [h1]) 0 (fun _ => by simpa using hw_sep.le)).2.2 j k hjk hj hk
    have h2c : 2 * c_sep = η₀ := by dsimp only [c_sep]; ring
    rw [h2c]; exact hres
  -- Bound `‖puncture V c₀ i₀ ζ 0 j‖` uniformly over `ζ ∈ T`.
  have hbd_each : ∀ j : Fin p, j ≠ i₀ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ζ ∈ T, ‖puncture V c₀ i₀ ζ 0 j‖ ≤ M := fun j hj => by
    have hcont : ContinuousOn (fun ζ : ℂ => ‖puncture V c₀ i₀ ζ 0 j‖) T := by
      have hden_ne : ∀ ζ ∈ T, det (vRow V ζ 0 i₀) (vRow V ζ 0 j) ≠ 0 := fun ζ hζ => by
        have h1 : |‖ζ‖ - 1| = 0 := by rw [mem_sphere_zero_iff_norm.mp hζ, sub_self, abs_zero]
        have hd := (hsep_u ζ (by linarith [h1]) 0 (fun _ => by simp; linarith)).2.1 i₀ j hj.symm
        exact norm_pos_iff.mp (hη₀.trans_le hd)
      refine ContinuousOn.norm ?_
      have hc_atC : ∀ P : Polynomial ℝ, Continuous (fun ζ : ℂ => atC P ζ) := fun P =>
        P.continuous_eval₂ (algebraMap ℝ ℂ)
      have hc_v : ∀ i : Fin p, Continuous (fun ζ : ℂ => (vRow V ζ 0 i).1) ∧ Continuous (fun ζ : ℂ => (vRow V ζ 0 i).2) :=
        fun i => ⟨by simpa [vRow, rows, values] using hc_atC (V i).1,
                  by simpa [vRow, rows, values] using hc_atC (V i).2⟩
      have hc_c0 : Continuous (fun ζ : ℂ => (values c₀ ζ).1) ∧ Continuous (fun ζ : ℂ => (values c₀ ζ).2) :=
        ⟨hc_atC c₀.1, hc_atC c₀.2⟩
      have hc_num : Continuous (fun ζ : ℂ => -product (vRow V ζ 0 j) (cCol V c₀ i₀ ζ 0)) := by
        have hpi0 : Continuous (fun ζ : ℂ => product (vRow V ζ 0 i₀) (values c₀ ζ)) := by
          unfold product; exact ((hc_v i₀).1.mul hc_c0.1).add ((hc_v i₀).2.mul hc_c0.2)
        have hpi0_ne : ∀ ζ : ℂ, product (vRow V ζ 0 i₀) (values c₀ ζ) ≠ 0 := fun ζ => by
          simp [vRow, rows, hc ζ]
        have hc1 : Continuous (fun ζ : ℂ => (cCol V c₀ i₀ ζ 0).1) := by
          change Continuous (fun ζ => (product (vRow V ζ 0 i₀) (values c₀ ζ))⁻¹ * (values c₀ ζ).1)
          exact (hpi0.inv₀ hpi0_ne).mul hc_c0.1
        have hc2 : Continuous (fun ζ : ℂ => (cCol V c₀ i₀ ζ 0).2) := by
          change Continuous (fun ζ => (product (vRow V ζ 0 i₀) (values c₀ ζ))⁻¹ * (values c₀ ζ).2)
          exact (hpi0.inv₀ hpi0_ne).mul hc_c0.2
        unfold product
        exact (((hc_v j).1.mul hc1).add ((hc_v j).2.mul hc2)).neg
      have hc_den : Continuous (fun ζ : ℂ => det (vRow V ζ 0 i₀) (vRow V ζ 0 j)) := by
        unfold det
        exact ((hc_v i₀).1.mul (hc_v j).2).sub ((hc_v i₀).2.mul (hc_v j).1)
      exact (hc_num.continuousOn.div hc_den.continuousOn hden_ne)
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun ζ hζ => ?_⟩
    have := hM ζ hζ; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  let M_all : ℝ := ∑ j : Fin p, if h : j ≠ i₀ then (hbd_each j h).choose else 0
  have hM_nn : 0 ≤ M_all := Finset.sum_nonneg fun j _ => by
    split_ifs with h
    · exact (hbd_each j h).choose_spec.1
    · exact le_rfl
  let c_bd : ℝ := M_all + c_sep + 1
  have hc_bd : 0 < c_bd := by positivity
  have hS_bd : ∀ ζ ∈ T, ∀ s ∈ punctureSet V c₀ i₀ ζ 0, ‖s‖ + c_sep ≤ c_bd := by
    intro ζ hζ s ⟨⟨j, hj⟩, _, hs⟩
    subst hs
    have h1 : ‖puncture V c₀ i₀ ζ 0 j‖ ≤ (hbd_each j hj).choose := (hbd_each j hj).choose_spec.2 ζ hζ
    have h2 : (hbd_each j hj).choose ≤ M_all := by
      dsimp only [M_all]
      have := Finset.single_le_sum (f := fun k : Fin p => if h : k ≠ i₀ then (hbd_each k h).choose else 0)
        (fun k _ => by split_ifs with h; exact (hbd_each k h).choose_spec.1; exact le_rfl)
        (Finset.mem_univ j)
      rwa [dite_eq_left hj] at this
    dsimp only [c_bd]; linarith
  let C_63 : ℝ := max (Real.log (2 + c_bd + ((p + 1 : ℕ) : ℝ) / c_sep)) (2 * Real.pi) + 1
  let H_max : ℝ := 1 / (2 * r_i)
  have hC63_pos : 0 < C_63 := by
    dsimp only [C_63]; linarith [le_max_right (Real.log (2 + c_bd + ((p + 1 : ℕ) : ℝ) / c_sep)) (2 * Real.pi), Real.pi_pos]
  refine ⟨r_i, c_sep, c_bd, C_63, H_max, hr_i_pos, hr_i_le, hc_sep, hc_bd, hC63_pos, by positivity,
    hinj_all, fun ζ hζ => ?_⟩
  have hb := horoball_bounds (diskFiberCover C hp hsep hc hζ) hr_i_pos hr_i_le (hinj_all ζ hζ)
    hc_sep (hS_sep ζ hζ) hc_bd (hS_bd ζ hζ)
  refine ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun x hx => ?_⟩
  refine (hb.2.2.2.2.2 x hx).trans ?_
  have hcard : (diskFiberCover C hp hsep hc hζ).fin.toFinset.card ≤ p := by
    have hsub : (diskFiberCover C hp hsep hc hζ).fin.toFinset ⊆
        Finset.univ.image (fun j : {j : Fin p // j ≠ i₀} => puncture V c₀ i₀ ζ 0 j.1) := by
      intro s hs
      obtain ⟨j, _, rfl⟩ := (diskFiberCover C hp hsep hc hζ).fin.mem_toFinset.mp hs
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    calc (diskFiberCover C hp hsep hc hζ).fin.toFinset.card
        ≤ (Finset.univ.image (fun j : {j : Fin p // j ≠ i₀} => puncture V c₀ i₀ ζ 0 j.1)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset {j : Fin p // j ≠ i₀}).card := Finset.card_image_le
      _ ≤ Fintype.card (Fin p) := Fintype.card_subtype_le _
      _ = p := Fintype.card_fin p
  have hC_le : max (Real.log (2 + c_bd + (((diskFiberCover C hp hsep hc hζ).fin.toFinset.card + 1 : ℕ) : ℝ) / c_sep))
      (2 * Real.pi) + 1 ≤ C_63 := by
    dsimp only [C_63]; gcongr
  have hS_nn : 0 ≤ sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x} := by
    obtain ⟨ξ, h, hcusp⟩ := hb.2.1
    exact (horoHeight_pos hcusp.1 hcusp.2.1 hx).le.trans (le_csSup (hb.2.2.2.2.1 x hx) ⟨ξ, h, hcusp, rfl⟩)
  exact mul_le_mul_of_nonneg_right hC_le (by linarith)

/-! ### 4. Transport of primitive cusps along `T` (eq. 6.4) -/

/-- Logarithmic weight stability under a small angular step (eq. 6.4). -/
theorem transport_cusp {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    {s K H_max : ℝ}
    {F : Param p → ℂ → ℂ} {h_map : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) (hH_max : 0 < H_max)
    {ζ : ℂ} (hζ : ζ ∈ T)
    (hG_eq : ∀ t ∈ ball (0 : Param p) (4 * s), C.G (paramZ ζ t) (paramE t) = F t '' U)
    (hh_bij : ∀ t ∈ ball (0 : Param p) (4 * s), Function.Bijective (h_map t))
    (hh_comm : ∀ t ∈ ball (0 : Param p) (4 * s), ∀ x ∈ U,
      C.π (paramZ ζ t) (paramE t) (F t x) = h_map t (C.π ζ 0 x))
    (hbd_H : ∀ ζ' ∈ T, ∀ ξ' h', IsPrimitiveCusp (C.π ζ' 0) ξ' h' → h' ≤ H_max)
    {ξ : ℂ} {h₀ : ℝ} (H₀ : IsPrimitiveCusp (C.π ζ 0) ξ h₀)
    {θ : ℝ} (hθ : |θ| ≤ s / 2) :
    let t₀ := angleParam (p := p) (θ : ℂ)
    let ζ' := ζ * Complex.exp (Complex.I * (θ : ℂ))
    F t₀ ξ ∈ T ∧
    ∃ h' : ℝ, IsPrimitiveCusp (C.π ζ' 0) (F t₀ ξ) h' ∧
      |Real.log (h' / h₀)| ≤ ((1 + 4 * H_max ^ 2) / s) * |θ| *
        Real.log (K * Real.sqrt (1 + 4 * H_max ^ 2) / (2 * h₀)) := by
  intro t₀ ζ'
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ'_T : ζ' ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ']; rw [norm_mul, hζ_n, one_mul, Complex.norm_exp]; simp [Complex.mul_re])
  have ht₀_norm : ‖t₀‖ ≤ s / 2 := by
    dsimp only [t₀]; rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have ht₀_4s : t₀ ∈ ball (0 : Param p) (4 * s) := mem_ball_zero_iff.mpr (by linarith)
  have hstar : star t₀ = t₀ := star_angleParam_real θ
  obtain ⟨hU_img, hE_img, hT_img⟩ := bounded_real_image_eq hF ht₀_norm hstar
  classical
  let eE := bounded_E_homeomorph hF ht₀_norm
  let g : ℂ → ℂ := F t₀
  let g_inv : ℂ → ℂ := fun x => if hx : x ∈ E then (eE.symm ⟨x, hE_img.symm ▸ hx⟩).1 else x
  have hginv_E : ∀ x ∈ E, g_inv x ∈ E := fun x hx => by
    dsimp only [g_inv]; rw [dite_eq_left hx]; exact (eE.symm ⟨x, hE_img.symm ▸ hx⟩).2
  have hginv_r : ∀ x ∈ E, g (g_inv x) = x := fun x hx => by
    dsimp only [g_inv, g]; rw [dite_eq_left hx]
    exact congrArg Subtype.val (eE.apply_symm_apply ⟨x, hE_img.symm ▸ hx⟩)
  have hginv_l : ∀ x ∈ E, g_inv (g x) = x := fun x hx => by
    have hgxE : g x ∈ E := hE_img ▸ ⟨x, hx, rfl⟩
    dsimp only [g_inv, g]; rw [dite_eq_left hgxE]
    exact congrArg Subtype.val (eE.symm_apply_apply ⟨x, hx⟩)
  have hginv_U : ∀ x ∈ U, g_inv x ∈ U := fun x hx => by
    have hx' : x ∈ F t₀ '' U := by rwa [hU_img]
    obtain ⟨y, hy, rfl⟩ := hx'
    rwa [hginv_l y (ball_subset_closedBall hy)]
  have hg_c : ContinuousOn g E :=
    (bounded_joint_cont hF).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨mem_closedBall_zero_iff.mpr ht₀_norm, hx⟩
  have hginv_c : ContinuousOn g_inv E :=
    continuousOn_iff_continuous_domRestrict.mpr (by
      have hc : Continuous (fun x : E => (eE.symm ⟨x.1, hE_img.symm ▸ x.2⟩).1) :=
        continuous_subtype_val.comp (eE.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
      exact hc.congr fun x => by change (eE.symm ⟨x.1, _⟩).1 = g_inv x.1; dsimp only [g_inv]; rw [dite_eq_left x.2])
  have hξ_T : g ξ ∈ T := hT_img ▸ ⟨ξ, mem_sphere_zero_iff_norm.mpr H₀.1, rfl⟩
  have hξ_n : ‖g ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ_T
  -- Conjugate `parabAut ξ h₀⁻¹` by `g` to get a holomorphic deck map `γ'` of `C.π ζ' 0`.
  have hparam_z : paramZ ζ t₀ = ζ' := paramZ_angleParam ζ (θ : ℂ)
  have hparam_e : paramE t₀ = 0 := paramE_angleParam (θ : ℂ)
  have hh_conj_deck : ∀ (φ φ_inv : ℂ → ℂ),
      IsDeck (C.π ζ 0) φ →
      ContinuousOn φ_inv U → MapsTo φ_inv U U →
      (∀ x ∈ U, φ (φ_inv x) = x) → (∀ x ∈ U, φ_inv (φ x) = x) →
      IsDeck (C.π ζ' 0) (fun x => g (φ (g_inv x))) := fun φ φ_inv hφ hφi_c hφi_m hri hli =>
    isDeck_of_continuous_bijection (diskFiberCover C hp hsep hc hζ'_T)
      (γ_inv := fun x => g (φ_inv (g_inv x)))
      ((hg_c.mono ball_subset_closedBall).comp
        ((hφ.1.continuousOn).comp (hginv_c.mono ball_subset_closedBall) fun _ hx => hginv_U _ hx)
        fun _ hx => hφ.2.1 (hginv_U _ hx))
      (fun _ hx => hU_img ▸ ⟨_, hφ.2.1 (hginv_U _ hx), rfl⟩)
      ((hg_c.mono ball_subset_closedBall).comp
        (hφi_c.comp (hginv_c.mono ball_subset_closedBall) fun _ hx => hginv_U _ hx)
        fun _ hx => hφi_m (hginv_U _ hx))
      (fun _ hx => hU_img ▸ ⟨_, hφi_m (hginv_U _ hx), rfl⟩)
      (fun x hx => by
        rw [hginv_l _ (ball_subset_closedBall (hφ.2.1 (hginv_U x hx))),
          hli _ (hginv_U x hx), hginv_r x (ball_subset_closedBall hx)])
      (fun x hx => by
        rw [hginv_l _ (ball_subset_closedBall (hφi_m (hginv_U x hx))),
          hri _ (hginv_U x hx), hginv_r x (ball_subset_closedBall hx)])
      (fun x hx => by
        have h1 := hh_comm t₀ ht₀_4s (φ (g_inv x)) (hφ.2.1 (hginv_U x hx))
        have h2 := hh_comm t₀ ht₀_4s (g_inv x) (hginv_U x hx)
        rw [hparam_z, hparam_e] at h1 h2
        rw [show g (φ (g_inv x)) = F t₀ (φ (g_inv x)) from rfl, h1, hφ.2.2.1 _ (hginv_U x hx), ← h2]
        exact congrArg (C.π ζ' 0) (hginv_r x (ball_subset_closedBall hx)))
  have hh_conj_back : ∀ (ψ ψ_inv : ℂ → ℂ),
      IsDeck (C.π ζ' 0) ψ →
      ContinuousOn ψ_inv U → MapsTo ψ_inv U U →
      (∀ x ∈ U, ψ (ψ_inv x) = x) → (∀ x ∈ U, ψ_inv (ψ x) = x) →
      IsDeck (C.π ζ 0) (fun x => g_inv (ψ (g x))) := fun ψ ψ_inv hψ hψi_c hψi_m hri hli =>
    isDeck_of_continuous_bijection (diskFiberCover C hp hsep hc hζ)
      (γ_inv := fun x => g_inv (ψ_inv (g x)))
      ((hginv_c.mono ball_subset_closedBall).comp
        ((hψ.1.continuousOn).comp (hg_c.mono ball_subset_closedBall) fun _ hx => hU_img ▸ ⟨_, hx, rfl⟩)
        fun _ hx => hψ.2.1 (hU_img ▸ ⟨_, hx, rfl⟩))
      (fun _ hx => hginv_U _ (hψ.2.1 (hU_img ▸ ⟨_, hx, rfl⟩)))
      ((hginv_c.mono ball_subset_closedBall).comp
        (hψi_c.comp (hg_c.mono ball_subset_closedBall) fun _ hx => hU_img ▸ ⟨_, hx, rfl⟩)
        fun _ hx => hψi_m (hU_img ▸ ⟨_, hx, rfl⟩))
      (fun _ hx => hginv_U _ (hψi_m (hU_img ▸ ⟨_, hx, rfl⟩)))
      (fun x hx => by
        have hgxU : g x ∈ U := hU_img ▸ ⟨x, hx, rfl⟩
        rw [show g (g_inv (ψ (g x))) = ψ (g x) from hginv_r _ (ball_subset_closedBall (hψ.2.1 hgxU)),
          hli _ hgxU, hginv_l x (ball_subset_closedBall hx)])
      (fun x hx => by
        have hgxU : g x ∈ U := hU_img ▸ ⟨x, hx, rfl⟩
        rw [show g (g_inv (ψ_inv (g x))) = ψ_inv (g x) from hginv_r _ (ball_subset_closedBall (hψi_m hgxU)),
          hri _ hgxU, hginv_l x (ball_subset_closedBall hx)])
      (fun x hx => by
        have hgxU : g x ∈ U := hU_img ▸ ⟨x, hx, rfl⟩
        have h1 := hh_comm t₀ ht₀_4s (g_inv (ψ (g x))) (hginv_U _ (hψ.2.1 hgxU))
        have h2 := hh_comm t₀ ht₀_4s x hx
        rw [hparam_z, hparam_e, show F t₀ (g_inv (ψ (g x))) = ψ (g x) from hginv_r _ (ball_subset_closedBall (hψ.2.1 hgxU)),
          hψ.2.2.1 _ hgxU] at h1
        rw [hparam_z, hparam_e] at h2
        exact (hh_bij t₀ ht₀_4s).1 (h1.symm.trans h2))
  let γ' : ℂ → ℂ := fun x => g (parabAut ξ h₀⁻¹ (g_inv x))
  let γ'_inv : ℂ → ℂ := fun x => g (parabAut ξ (-h₀⁻¹) (g_inv x))
  have hparab_E : ∀ (ξ₀ : ℂ), ‖ξ₀‖ = 1 → ∀ b : ℝ, ∀ x ∈ E, parabAut ξ₀ b x ∈ E := fun ξ₀ hξ₀ b x hx => by
    have hx_cl : x ∈ closure U := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hmem : parabAut ξ₀ b x ∈ closure U := mem_closure_of_tendsto
      (((parabAut_continuousOn_closedBall hξ₀ b) x hx).mono ball_subset_closedBall).tendsto
      (Filter.mem_of_superset self_mem_nhdsWithin fun y hy => parabAut_mem_U hξ₀ b hy)
    rwa [closure_ball (0 : ℂ) one_ne_zero] at hmem
  have hparab_add_E : ∀ (ξ₀ : ℂ), ‖ξ₀‖ = 1 → ∀ b₁ b₂ : ℝ, ∀ x ∈ E,
      parabAut ξ₀ b₁ (parabAut ξ₀ b₂ x) = parabAut ξ₀ (b₁ + b₂) x := fun ξ₀ hξ₀ b₁ b₂ x hx => by
    have hcont1 : ContinuousOn (fun y => parabAut ξ₀ b₁ (parabAut ξ₀ b₂ y)) E :=
      (parabAut_continuousOn_closedBall hξ₀ b₁).comp (parabAut_continuousOn_closedBall hξ₀ b₂)
        fun y hy => hparab_E ξ₀ hξ₀ b₂ y hy
    have hcont2 : ContinuousOn (parabAut ξ₀ (b₁ + b₂)) E :=
      parabAut_continuousOn_closedBall hξ₀ (b₁ + b₂)
    have hx_cl : x ∈ closure U := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have h1 : Tendsto (fun y => parabAut ξ₀ b₁ (parabAut ξ₀ b₂ y)) (𝓝[U] x) (𝓝 (parabAut ξ₀ b₁ (parabAut ξ₀ b₂ x))) :=
      ((hcont1 x hx).mono ball_subset_closedBall).tendsto
    have h2 : Tendsto (parabAut ξ₀ (b₁ + b₂)) (𝓝[U] x) (𝓝 (parabAut ξ₀ (b₁ + b₂) x)) :=
      ((hcont2 x hx).mono ball_subset_closedBall).tendsto
    have heq : (fun y => parabAut ξ₀ b₁ (parabAut ξ₀ b₂ y)) =ᶠ[𝓝[U] x] parabAut ξ₀ (b₁ + b₂) :=
      Filter.mem_of_superset self_mem_nhdsWithin fun y hy => parabAut_add hξ₀ b₁ b₂ hy
    exact tendsto_nhds_unique (h1.congr' heq) h2
  have hγ'_deck : IsDeck (C.π ζ' 0) γ' :=
    hh_conj_deck (parabAut ξ h₀⁻¹) (parabAut ξ (-h₀⁻¹)) H₀.2.2.1
      ((parabAut_continuousOn_closedBall H₀.1 (-h₀⁻¹)).mono ball_subset_closedBall)
      (fun _ hx => parabAut_mem_U H₀.1 (-h₀⁻¹) hx)
      (fun x hx => by rw [parabAut_add H₀.1 h₀⁻¹ (-h₀⁻¹) hx, add_neg_cancel, parabAut_zero_param])
      (fun x hx => by rw [parabAut_add H₀.1 (-h₀⁻¹) h₀⁻¹ hx, neg_add_cancel, parabAut_zero_param])
  have hparab_neg_deck : IsDeck (C.π ζ 0) (parabAut ξ (-h₀⁻¹)) := by
    obtain ⟨gi, hgi, hgi_m, hri', hli'⟩ := H₀.2.2.1.2.2.2
    have heq : EqOn (parabAut ξ (-h₀⁻¹)) gi U := fun x hx => by
      have h1 := hli' (parabAut ξ (-h₀⁻¹) x) (parabAut_mem_U H₀.1 (-h₀⁻¹) hx)
      rw [parabAut_add H₀.1 h₀⁻¹ (-h₀⁻¹) hx, add_neg_cancel, parabAut_zero_param] at h1
      exact h1.symm
    exact ⟨hgi.congr heq, fun x hx => by rw [heq hx]; exact hgi_m hx,
      fun x hx => by rw [heq hx]; exact (H₀.2.2.1.2.2.1 _ (hgi_m hx)).symm.trans (by rw [hri' x hx]),
      parabAut ξ h₀⁻¹, parabAut_diffOn H₀.1 h₀⁻¹, fun _ hx => parabAut_mem_U H₀.1 h₀⁻¹ hx,
      fun x hx => by rw [parabAut_add H₀.1 (-h₀⁻¹) h₀⁻¹ hx, neg_add_cancel, parabAut_zero_param],
      fun x hx => by rw [parabAut_add H₀.1 h₀⁻¹ (-h₀⁻¹) hx, add_neg_cancel, parabAut_zero_param]⟩
  have hγ'i_deck : IsDeck (C.π ζ' 0) γ'_inv :=
    hh_conj_deck (parabAut ξ (-h₀⁻¹)) (parabAut ξ h₀⁻¹) hparab_neg_deck
      ((parabAut_continuousOn_closedBall H₀.1 h₀⁻¹).mono ball_subset_closedBall)
      (fun _ hx => parabAut_mem_U H₀.1 h₀⁻¹ hx)
      (fun x hx => by rw [parabAut_add H₀.1 (-h₀⁻¹) h₀⁻¹ hx, neg_add_cancel, parabAut_zero_param])
      (fun x hx => by rw [parabAut_add H₀.1 h₀⁻¹ (-h₀⁻¹) hx, add_neg_cancel, parabAut_zero_param])
  have hγ'_contE : ContinuousOn γ' E :=
    hg_c.comp ((parabAut_continuousOn_closedBall H₀.1 h₀⁻¹).comp hginv_c hginv_E)
      (fun _ hx => hparab_E ξ H₀.1 h₀⁻¹ _ (hginv_E _ hx))
  have hγ'_fix : γ' (g ξ) = g ξ := by
    dsimp only [γ']
    rw [hginv_l ξ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1)),
      (parabAut_fixed_iff H₀.1 (inv_ne_zero H₀.2.1.ne') (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1))).mpr rfl]
  have hγ'_uniq : ∀ x ∈ E, γ' x = x → x = g ξ := fun x hx hfx => by
    have h1 := congrArg g_inv hfx
    dsimp only [γ'] at h1
    rw [hginv_l _ (hparab_E ξ H₀.1 h₀⁻¹ _ (hginv_E x hx))] at h1
    have h2 := (parabAut_fixed_iff H₀.1 (inv_ne_zero H₀.2.1.ne') (hginv_E x hx)).mp h1
    have h3 := congrArg g h2
    rwa [hginv_r x hx] at h3
  have hγ'_li : ∀ x ∈ U, γ'_inv (γ' x) = x := fun x hx => by
    dsimp only [γ', γ'_inv]
    rw [hginv_l _ (hparab_E ξ H₀.1 h₀⁻¹ _ (hginv_E x (ball_subset_closedBall hx))),
      parabAut_add H₀.1 (-h₀⁻¹) h₀⁻¹ (hginv_U x hx),
      neg_add_cancel, parabAut_zero_param, hginv_r x (ball_subset_closedBall hx)]
  have hγ'_ri : ∀ x ∈ U, γ' (γ'_inv x) = x := fun x hx => by
    dsimp only [γ', γ'_inv]
    rw [hginv_l _ (hparab_E ξ H₀.1 (-h₀⁻¹) _ (hginv_E x (ball_subset_closedBall hx))),
      parabAut_add H₀.1 h₀⁻¹ (-h₀⁻¹) (hginv_U x hx),
      add_neg_cancel, parabAut_zero_param, hginv_r x (ball_subset_closedBall hx)]
  obtain ⟨b', hb'_ne, hγ'_eq⟩ := parabAut_of_unique_fixed_point_T hξ_n
    hγ'_deck.1 hγ'_deck.2.1 hγ'i_deck.1 hγ'i_deck.2.1 hγ'_li hγ'_ri hγ'_contE hγ'_fix hγ'_uniq
  -- Prove `IsPrimitiveCusp (C.π ζ' 0) (g ξ) |b'|⁻¹`.
  have hdeck_b' : IsDeck (C.π ζ' 0) (parabAut (g ξ) b') :=
    ⟨parabAut_diffOn hξ_n b', fun _ hx => parabAut_mem_U hξ_n b' hx,
     fun x hx => by rw [← hγ'_eq x (ball_subset_closedBall hx)]; exact hγ'_deck.2.2.1 x hx,
     parabAut (g ξ) (-b'), parabAut_diffOn hξ_n (-b'), fun _ hx => parabAut_mem_U hξ_n (-b') hx,
     fun x hx => by rw [parabAut_add hξ_n b' (-b') hx, add_neg_cancel, parabAut_zero_param],
     fun x hx => by rw [parabAut_add hξ_n (-b') b' hx, neg_add_cancel, parabAut_zero_param]⟩
  have hdeck_abs : IsDeck (C.π ζ' 0) (parabAut (g ξ) |b'|) := by
    by_cases hbp : 0 < b'
    · rwa [abs_of_pos hbp]
    · push Not at hbp
      rw [abs_of_nonpos hbp]
      have heq : EqOn (parabAut (g ξ) (-b')) γ'_inv U := fun x hx => by
        have h1 := hγ'_li (parabAut (g ξ) (-b') x) (parabAut_mem_U hξ_n (-b') hx)
        rw [hγ'_eq _ (ball_subset_closedBall (parabAut_mem_U hξ_n (-b') hx)),
          parabAut_add hξ_n b' (-b') hx, add_neg_cancel, parabAut_zero_param] at h1
        exact h1.symm
      exact ⟨parabAut_diffOn hξ_n (-b'), fun _ hx => parabAut_mem_U hξ_n (-b') hx,
        fun x hx => by rw [heq hx]; exact hγ'i_deck.2.2.1 x hx,
        parabAut (g ξ) b', parabAut_diffOn hξ_n b', fun _ hx => parabAut_mem_U hξ_n b' hx,
        fun x hx => by rw [parabAut_add hξ_n (-b') b' hx, neg_add_cancel, parabAut_zero_param],
        fun x hx => by rw [parabAut_add hξ_n b' (-b') hx, add_neg_cancel, parabAut_zero_param]⟩
  let h' : ℝ := |b'|⁻¹
  have hh'_pos : 0 < h' := inv_pos.mpr (abs_pos.mpr hb'_ne)
  have hcusp' : IsPrimitiveCusp (C.π ζ' 0) (g ξ) h' := by
    refine ⟨hξ_n, hh'_pos, by simpa [h'] using hdeck_abs, ?_⟩
    intro b'' hb''
    by_cases hb''0 : b'' = 0
    · exact ⟨0, by simp [hb''0]⟩
    let η : ℂ → ℂ := fun x => g_inv (parabAut (g ξ) b'' (g x))
    let η_inv : ℂ → ℂ := fun x => g_inv (parabAut (g ξ) (-b'') (g x))
    have hη_deck : IsDeck (C.π ζ 0) η :=
      hh_conj_back (parabAut (g ξ) b'') (parabAut (g ξ) (-b'')) hb''
        ((parabAut_continuousOn_closedBall hξ_n (-b'')).mono ball_subset_closedBall)
        (fun _ hx => parabAut_mem_U hξ_n (-b'') hx)
        (fun x hx => by rw [parabAut_add hξ_n b'' (-b'') hx, add_neg_cancel, parabAut_zero_param])
        (fun x hx => by rw [parabAut_add hξ_n (-b'') b'' hx, neg_add_cancel, parabAut_zero_param])
    have hp_neg_b'' : IsDeck (C.π ζ' 0) (parabAut (g ξ) (-b'')) := by
      obtain ⟨gi, hgi, hgi_m, hri', hli'⟩ := hb''.2.2.2
      have heq : EqOn (parabAut (g ξ) (-b'')) gi U := fun x hx => by
        have h1 := hli' (parabAut (g ξ) (-b'') x) (parabAut_mem_U hξ_n (-b'') hx)
        rw [parabAut_add hξ_n b'' (-b'') hx, add_neg_cancel, parabAut_zero_param] at h1
        exact h1.symm
      exact ⟨parabAut_diffOn hξ_n (-b''), fun _ hx => parabAut_mem_U hξ_n (-b'') hx,
        fun x hx => by rw [heq hx]; exact (hb''.2.2.1 _ (hgi_m hx)).symm.trans (by rw [hri' x hx]),
        parabAut (g ξ) b'', parabAut_diffOn hξ_n b'', fun _ hx => parabAut_mem_U hξ_n b'' hx,
        fun x hx => by rw [parabAut_add hξ_n (-b'') b'' hx, neg_add_cancel, parabAut_zero_param],
        fun x hx => by rw [parabAut_add hξ_n b'' (-b'') hx, add_neg_cancel, parabAut_zero_param]⟩
    have hηi_deck : IsDeck (C.π ζ 0) η_inv :=
      hh_conj_back (parabAut (g ξ) (-b'')) (parabAut (g ξ) b'') hp_neg_b''
        ((parabAut_continuousOn_closedBall hξ_n b'').mono ball_subset_closedBall)
        (fun _ hx => parabAut_mem_U hξ_n b'' hx)
        (fun x hx => by rw [parabAut_add hξ_n (-b'') b'' hx, neg_add_cancel, parabAut_zero_param])
        (fun x hx => by rw [parabAut_add hξ_n b'' (-b'') hx, add_neg_cancel, parabAut_zero_param])
    have hη_contE : ContinuousOn η E :=
      hginv_c.comp ((parabAut_continuousOn_closedBall hξ_n b'').comp hg_c (fun x hx => by change F t₀ x ∈ E; rw [← hE_img]; exact ⟨x, hx, rfl⟩))
        (fun x hx => hparab_E (g ξ) hξ_n b'' (g x) (by change F t₀ x ∈ E; rw [← hE_img]; exact ⟨x, hx, rfl⟩))
    have hη_fix : η ξ = ξ := by
      dsimp only [η]
      rw [(parabAut_fixed_iff hξ_n hb''0 (sphere_subset_closedBall hξ_T)).mpr rfl,
        hginv_l ξ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1))]
    have hη_uniq : ∀ x ∈ E, η x = x → x = ξ := fun x hx hfx => by
      have hgxE : g x ∈ E := by rw [← hE_img]; exact ⟨x, hx, rfl⟩
      have h1 := congrArg g hfx; dsimp only [η] at h1
      rw [hginv_r _ (hparab_E (g ξ) hξ_n b'' (g x) hgxE)] at h1
      have h2 := (parabAut_fixed_iff hξ_n hb''0 hgxE).mp h1
      have h3 := congrArg g_inv h2
      rwa [hginv_l x hx, hginv_l ξ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1))] at h3
    have hη_li : ∀ x ∈ U, η_inv (η x) = x := fun x hx => by
      have hgxU : g x ∈ U := hU_img ▸ ⟨x, hx, rfl⟩
      dsimp only [η, η_inv]
      rw [hginv_r _ (hparab_E (g ξ) hξ_n b'' _ (ball_subset_closedBall hgxU)), parabAut_add hξ_n (-b'') b'' hgxU,
        neg_add_cancel, parabAut_zero_param, hginv_l x (ball_subset_closedBall hx)]
    have hη_ri : ∀ x ∈ U, η (η_inv x) = x := fun x hx => by
      have hgxU : g x ∈ U := hU_img ▸ ⟨x, hx, rfl⟩
      dsimp only [η, η_inv]
      rw [hginv_r _ (hparab_E (g ξ) hξ_n (-b'') _ (ball_subset_closedBall hgxU)), parabAut_add hξ_n b'' (-b'') hgxU,
        add_neg_cancel, parabAut_zero_param, hginv_l x (ball_subset_closedBall hx)]
    obtain ⟨c, _, hη_eq⟩ := parabAut_of_unique_fixed_point_T H₀.1
      hη_deck.1 hη_deck.2.1 hηi_deck.1 hηi_deck.2.1 hη_li hη_ri hη_contE hη_fix hη_uniq
    have hc_deck : IsDeck (C.π ζ 0) (parabAut ξ c) :=
      ⟨parabAut_diffOn H₀.1 c, fun _ hx => parabAut_mem_U H₀.1 c hx,
       fun x hx => by rw [← hη_eq x (ball_subset_closedBall hx)]; exact hη_deck.2.2.1 x hx,
       parabAut ξ (-c), parabAut_diffOn H₀.1 (-c), fun _ hx => parabAut_mem_U H₀.1 (-c) hx,
       fun x hx => by rw [parabAut_add H₀.1 c (-c) hx, add_neg_cancel, parabAut_zero_param],
       fun x hx => by rw [parabAut_add H₀.1 (-c) c hx, neg_add_cancel, parabAut_zero_param]⟩
    obtain ⟨m, hm⟩ := H₀.2.2.2 c hc_deck
    -- Conjugate `parabAut ξ (m * h₀⁻¹)` back forward by `g` to get `parabAut (g ξ) (m * b') = parabAut (g ξ) b''`.
    have hconj_m : ∀ x ∈ U, parabAut (g ξ) b'' x = parabAut (g ξ) ((m : ℝ) * b') x := fun x hx => by
      have h0 : parabAut (g ξ) b'' x = g (parabAut ξ ((m : ℝ) * h₀⁻¹) (g_inv x)) := by
        rw [← hm, ← hη_eq _ (hginv_E x (ball_subset_closedBall hx))]
        dsimp only [η]; rw [hginv_r _ (ball_subset_closedBall hx), hginv_r _ (hparab_E (g ξ) hξ_n b'' x (ball_subset_closedBall hx))]
      rw [h0]
      by_cases hm0 : 0 ≤ m
      · have hpos_m : ∀ (n : ℕ), ∀ y ∈ U,
            g (parabAut ξ ((n : ℝ) * h₀⁻¹) (g_inv y)) = parabAut (g ξ) ((n : ℝ) * b') y := fun n => by
          induction n with
          | zero => intro y hy; simp [parabAut_zero_param, hginv_r y (ball_subset_closedBall hy)]
          | succ n ih =>
            intro y hy
            rw [show (((n + 1 : ℕ) : ℝ) * h₀⁻¹) = h₀⁻¹ + (n : ℝ) * h₀⁻¹ by push_cast; ring,
              ← parabAut_add H₀.1 h₀⁻¹ ((n : ℝ) * h₀⁻¹) (hginv_U y hy),
              ← hginv_l _ (hparab_E ξ H₀.1 _ _ (hginv_E y (ball_subset_closedBall hy))),
              show g (parabAut ξ h₀⁻¹ (g_inv (g (parabAut ξ ((n : ℝ) * h₀⁻¹) (g_inv y))))) =
                γ' (g (parabAut ξ ((n : ℝ) * h₀⁻¹) (g_inv y))) from rfl,
              hγ'_eq _ (ball_subset_closedBall (by change F t₀ _ ∈ U; rw [← hU_img]; exact ⟨_, parabAut_mem_U H₀.1 _ (hginv_U y hy), rfl⟩)),
              ih y hy, parabAut_add hξ_n _ _ hy]
            push_cast; ring_nf
        have hmt : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
        rw [← hmt]; exact hpos_m m.toNat x hx
      · have hneg_m : ∀ (n : ℕ), ∀ y ∈ U,
            g (parabAut ξ ((n : ℝ) * (-h₀⁻¹)) (g_inv y)) = parabAut (g ξ) ((n : ℝ) * (-b')) y := fun n => by
          have hγ'i_eq : ∀ z ∈ U, γ'_inv z = parabAut (g ξ) (-b') z := fun z hz => by
            have h1 := hγ'_li (parabAut (g ξ) (-b') z) (parabAut_mem_U hξ_n (-b') hz)
            rw [hγ'_eq _ (ball_subset_closedBall (parabAut_mem_U hξ_n (-b') hz)),
              parabAut_add hξ_n b' (-b') hz, add_neg_cancel, parabAut_zero_param] at h1
            exact h1
          induction n with
          | zero => intro y hy; simp [parabAut_zero_param, hginv_r y (ball_subset_closedBall hy)]
          | succ n ih =>
            intro y hy
            rw [show (((n + 1 : ℕ) : ℝ) * (-h₀⁻¹)) = (-h₀⁻¹) + (n : ℝ) * (-h₀⁻¹) by push_cast; ring,
              ← parabAut_add H₀.1 (-h₀⁻¹) ((n : ℝ) * (-h₀⁻¹)) (hginv_U y hy),
              ← hginv_l _ (hparab_E ξ H₀.1 _ _ (hginv_E y (ball_subset_closedBall hy))),
              show g (parabAut ξ (-h₀⁻¹) (g_inv (g (parabAut ξ ((n : ℝ) * (-h₀⁻¹)) (g_inv y))))) =
                γ'_inv (g (parabAut ξ ((n : ℝ) * (-h₀⁻¹)) (g_inv y))) from rfl,
              hγ'i_eq _ (hU_img ▸ ⟨_, parabAut_mem_U H₀.1 _ (hginv_U y hy), rfl⟩),
              ih y hy, parabAut_add hξ_n _ _ hy]
            push_cast; ring_nf
        have hmt : ((-m).toNat : ℝ) = -(m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [show (m : ℝ) * h₀⁻¹ = ((-m).toNat : ℝ) * (-h₀⁻¹) by rw [hmt]; ring,
          show (m : ℝ) * b' = ((-m).toNat : ℝ) * (-b') by rw [hmt]; ring]
        exact hneg_m (-m).toNat x hx
    have hval := congrArg (cayleyToH (g ξ)) (hconj_m 0 (mem_ball_self one_pos))
    have him1 : cayleyToH (g ξ) 0 + (b'' : ℂ) ∈ UHP := by
      show 0 < (cayleyToH (g ξ) 0 + (b'' : ℂ)).im; rw [cayleyToH_zero hξ_n]; simp
    have him2 : cayleyToH (g ξ) 0 + (((m : ℝ) * b' : ℝ) : ℂ) ∈ UHP := by
      show 0 < (cayleyToH (g ξ) 0 + (((m : ℝ) * b' : ℝ) : ℂ)).im; rw [cayleyToH_zero hξ_n]; simp
    rw [parabAut_eq_cayley hξ_n b'' (mem_ball_self one_pos),
      parabAut_eq_cayley hξ_n ((m : ℝ) * b') (mem_ball_self one_pos),
      cayleyToH_cayleyToU hξ_n him1,
      cayleyToH_cayleyToU hξ_n him2,
      cayleyToH_zero hξ_n] at hval
    have hb''_eq : b'' = (m : ℝ) * b' := by
      have := congrArg Complex.re hval; simpa using this
    refine ⟨if 0 < b' then m else -m, ?_⟩
    rw [inv_inv, hb''_eq]
    split_ifs with hbp
    · rw [abs_of_pos hbp]
    · rw [abs_of_nonpos (not_lt.mp hbp)]; push_cast; ring
  -- Quantitative eq. (6.4) via `chord_ratio_bounds` and MVT on `φ(u) = u - (1/2) * log (1 + 4 * exp(2u))`.
  refine ⟨hξ_T, h', hcusp', ?_⟩
  have hh₀_pos : 0 < h₀ := H₀.2.1
  have hh₀_le : h₀ ≤ H_max := hbd_H ζ hζ ξ h₀ H₀
  have hh'_le : h' ≤ H_max := hbd_H ζ' hζ'_T (g ξ) h' hcusp'
  let y₀ : ℂ := parabAut ξ h₀⁻¹ 0
  have hy₀_U : y₀ ∈ U := parabAut_mem_U H₀.1 h₀⁻¹ (mem_ball_self one_pos)
  have hgy₀ : g y₀ = parabAut (g ξ) b' 0 := by
    have h0 : g_inv 0 = 0 := by
      have := hginv_l 0 zero_E; rwa [show g 0 = 0 from hF.zero t₀ ht₀_4s] at this
    calc g y₀ = g (parabAut ξ h₀⁻¹ (g_inv 0)) := by rw [h0]
      _ = γ' 0 := rfl
      _ = parabAut (g ξ) b' 0 := hγ'_eq 0 zero_E
  have hd_formula : ∀ {ξ₀ : ℂ}, ‖ξ₀‖ = 1 → ∀ {b : ℝ}, b ≠ 0 →
      ‖ξ₀ - parabAut ξ₀ b 0‖ = 2 * |b|⁻¹ / Real.sqrt (1 + 4 * (|b|⁻¹) ^ 2) := by
    intro ξ₀ hξ₀ b hb
    rw [norm_sub_parabAut_zero hξ₀ b]
    have hab : 0 < |b| := abs_pos.mpr hb
    have hsq : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    rw [hsq, show |b| ^ 2 + 4 = |b| ^ 2 * (1 + 4 * (|b|⁻¹) ^ 2) by field_simp [hab.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hab.le]
    field_simp [hab.ne']
  let d₀ : ℝ := ‖ξ - y₀‖
  let d' : ℝ := ‖g ξ - g y₀‖
  have hd₀_eq : d₀ = 2 * h₀ / Real.sqrt (1 + 4 * h₀ ^ 2) := by
    dsimp only [d₀, y₀]; rw [hd_formula H₀.1 (inv_ne_zero hh₀_pos.ne'), abs_inv, abs_of_pos hh₀_pos, inv_inv]
  have hd'_eq : d' = 2 * h' / Real.sqrt (1 + 4 * h' ^ 2) := by
    dsimp only [d', h']; rw [hgy₀, hd_formula hξ_n hb'_ne]
  have hd₀_pos : 0 < d₀ := by rw [hd₀_eq]; positivity
  have hd'_pos : 0 < d' := by rw [hd'_eq]; positivity
  have hxy_ne : ξ ≠ y₀ := fun h => hd₀_pos.ne' (by simp [d₀, h])
  have hchord := chord_ratio_bounds hF (mem_ball_zero_iff.mpr (by linarith))
    (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1)) (ball_subset_closedBall hy₀_U) hxy_ne
  have hlog_d : |Real.log (d' / d₀)| ≤ (|θ| / s) * Real.log (K / d₀) := by
    have hnorm_t : ‖t₀‖ = |θ| := by dsimp only [t₀]; rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_t] at hchord
    have h1 : (d₀ / K) ^ (|θ| / s) ≤ d' / d₀ := (le_div_iff₀ hd₀_pos).mpr (by linarith [hchord.1])
    have h2 : d' / d₀ ≤ (K / d₀) ^ (|θ| / s) := (div_le_iff₀ hd₀_pos).mpr (by linarith [hchord.2])
    have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hd₀_pos hK) _) h1
    have hlog2 := Real.log_le_log (div_pos hd'_pos hd₀_pos) h2
    rw [Real.log_rpow (div_pos hd₀_pos hK), ← inv_div K d₀, Real.log_inv, mul_neg] at hlog1
    rw [Real.log_rpow (div_pos hK hd₀_pos)] at hlog2
    exact abs_le.mpr ⟨by linarith, hlog2⟩
  -- MVT on `φ(u) = u - (1/2) * log (1 + 4 * exp(2u))`.
  let φ : ℝ → ℝ := fun u => u - (1 / 2 : ℝ) * Real.log (1 + 4 * Real.exp (2 * u))
  have hφ_eq : ∀ {r : ℝ}, 0 < r → φ (Real.log r) = Real.log (2 * r / Real.sqrt (1 + 4 * r ^ 2)) - Real.log 2 := by
    intro r hr
    dsimp only [φ]
    rw [show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hr),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hr.ne',
      Real.log_sqrt (by positivity)]
    ring
  have hφ_diff : φ (Real.log h') - φ (Real.log h₀) = Real.log (d' / d₀) := by
    rw [hφ_eq hh'_pos, hφ_eq hh₀_pos, ← hd'_eq, ← hd₀_eq, Real.log_div hd'_pos.ne' hd₀_pos.ne']; ring
  have hφ_der : ∀ u : ℝ, HasDerivAt φ (1 / (1 + 4 * Real.exp (2 * u))) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 4 * Real.exp (2 * t)) (4 * (Real.exp (2 * u) * 2)) u := by
      have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * u) * 2) u :=
        (Real.hasDerivAt_exp (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ))
      have hadd := (hasDerivAt_const u (1 : ℝ)).add (he.const_mul 4)
      rw [zero_add] at hadd; exact hadd
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + 4 * Real.exp (2 * t)))
        ((4 * (Real.exp (2 * u) * 2)) / (1 + 4 * Real.exp (2 * u))) u :=
      h1.log (by positivity)
    have h3 : HasDerivAt φ (1 - (1 / 2 : ℝ) * ((4 * (Real.exp (2 * u) * 2)) / (1 + 4 * Real.exp (2 * u)))) u :=
      (hasDerivAt_id u).sub (h2.const_mul (1 / 2 : ℝ))
    exact h3.congr_deriv (by field_simp [(by positivity : 0 < 1 + 4 * Real.exp (2 * u)).ne']; ring)
  have hmvt : |Real.log (h' / h₀)| ≤ (1 + 4 * H_max ^ 2) * |Real.log (d' / d₀)| := by
    rw [Real.log_div hh'_pos.ne' hh₀_pos.ne', ← hφ_diff]
    have hbound : ∀ u ∈ Icc (min (Real.log h₀) (Real.log h')) (max (Real.log h₀) (Real.log h')),
        1 / (1 + 4 * H_max ^ 2) ≤ 1 / (1 + 4 * Real.exp (2 * u)) := fun u hu => by
      have hu_le : u ≤ Real.log H_max := hu.2.trans (max_le (Real.log_le_log hh₀_pos hh₀_le) (Real.log_le_log hh'_pos hh'_le))
      have he : Real.exp (2 * u) ≤ H_max ^ 2 := by
        calc Real.exp (2 * u) ≤ Real.exp (2 * Real.log H_max) := Real.exp_le_exp.mpr (by linarith)
          _ = H_max ^ 2 := by rw [show 2 * Real.log H_max = Real.log (H_max ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hH_max)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rcases le_total (Real.log h₀) (Real.log h') with hle | hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · simp [heq]
      · obtain ⟨ξ_m, hξ_m, hslope⟩ := exists_deriv_eq_slope φ hlt
          (fun u _ => (hφ_der u).continuousAt.continuousWithinAt)
          (fun u _ => (hφ_der u).differentiableAt.differentiableWithinAt)
        rw [(hφ_der ξ_m).deriv] at hslope
        have hlo := hbound ξ_m ⟨by simp [min_eq_left hle, hξ_m.1.le], by simp [max_eq_right hle, hξ_m.2.le]⟩
        have hpos_d : 0 < Real.log h' - Real.log h₀ := sub_pos.mpr hlt
        have hge : (1 / (1 + 4 * H_max ^ 2)) * (Real.log h' - Real.log h₀) ≤ φ (Real.log h') - φ (Real.log h₀) := by
          have := (eq_div_iff hpos_d.ne').mp hslope
          calc _ ≤ (1 / (1 + 4 * Real.exp (2 * ξ_m))) * (Real.log h' - Real.log h₀) :=
                mul_le_mul_of_nonneg_right hlo hpos_d.le
            _ = _ := this
        rw [abs_of_nonneg hpos_d.le, abs_of_nonneg (le_trans (by positivity) hge)]
        have hpos_den : 0 < 1 + 4 * H_max ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hge hpos_den.le
        rwa [← mul_assoc, mul_one_div_cancel hpos_den.ne', one_mul] at hmul
    · rcases eq_or_lt_of_le hle with heq | hlt
      · simp [heq]
      · obtain ⟨ξ_m, hξ_m, hslope⟩ := exists_deriv_eq_slope φ hlt
          (fun u _ => (hφ_der u).continuousAt.continuousWithinAt)
          (fun u _ => (hφ_der u).differentiableAt.differentiableWithinAt)
        rw [(hφ_der ξ_m).deriv] at hslope
        have hlo := hbound ξ_m ⟨by simp [min_eq_right hle, hξ_m.1.le], by simp [max_eq_left hle, hξ_m.2.le]⟩
        have hpos_d : 0 < Real.log h₀ - Real.log h' := sub_pos.mpr hlt
        have hge : (1 / (1 + 4 * H_max ^ 2)) * (Real.log h₀ - Real.log h') ≤ φ (Real.log h₀) - φ (Real.log h') := by
          have := (eq_div_iff hpos_d.ne').mp hslope
          calc _ ≤ (1 / (1 + 4 * Real.exp (2 * ξ_m))) * (Real.log h₀ - Real.log h') :=
                mul_le_mul_of_nonneg_right hlo hpos_d.le
            _ = _ := this
        rw [show Real.log h' - Real.log h₀ = -(Real.log h₀ - Real.log h') by ring,
          show φ (Real.log h') - φ (Real.log h₀) = -(φ (Real.log h₀) - φ (Real.log h')) by ring,
          abs_neg, abs_neg, abs_of_nonneg hpos_d.le,
          abs_of_nonneg (le_trans (by positivity) hge)]
        have hpos_den : 0 < 1 + 4 * H_max ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hge hpos_den.le
        rwa [← mul_assoc, mul_one_div_cancel hpos_den.ne', one_mul] at hmul
  have hd₀_lb : 2 * h₀ / Real.sqrt (1 + 4 * H_max ^ 2) ≤ d₀ := by
    rw [hd₀_eq]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [sq_le_sq' (by linarith) hh₀_le]))
  have hlog_K : Real.log (K / d₀) ≤ Real.log (K * Real.sqrt (1 + 4 * H_max ^ 2) / (2 * h₀)) := by
    refine Real.log_le_log (div_pos hK hd₀_pos) ?_
    have : K / (2 * h₀ / Real.sqrt (1 + 4 * H_max ^ 2)) = K * Real.sqrt (1 + 4 * H_max ^ 2) / (2 * h₀) := by
      field_simp [hh₀_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + 4 * H_max ^ 2)).ne']
    rw [← this]; exact div_le_div_of_nonneg_left hK.le (by positivity) hd₀_lb
  calc |Real.log (h' / h₀)|
      ≤ (1 + 4 * H_max ^ 2) * |Real.log (d' / d₀)| := hmvt
    _ ≤ (1 + 4 * H_max ^ 2) * ((|θ| / s) * Real.log (K / d₀)) :=
        mul_le_mul_of_nonneg_left hlog_d (by positivity)
    _ ≤ (1 + 4 * H_max ^ 2) * ((|θ| / s) * Real.log (K * Real.sqrt (1 + 4 * H_max ^ 2) / (2 * h₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_K (by positivity)) (by positivity)
    _ = ((1 + 4 * H_max ^ 2) / s) * |θ| * Real.log (K * Real.sqrt (1 + 4 * H_max ^ 2) / (2 * h₀)) := by ring

/-! ### 5. Transversality (eq. 6.5), depth (eq. 6.6), and finite recentered atlas (§6.2) -/

/-- If `A ≠ 0`, `m ≥ 1`, and `(A * v^m).re ≤ 0` for all `v` in the open left half-plane,
then `m = 1` and `A` is a positive real number. -/
theorem pos_real_of_maps_left_halfplane {A : ℂ} {m : ℕ} (hA : A ≠ 0) (hm : 1 ≤ m)
    (hmap : ∀ v : ℂ, v.re < 0 → (A * v ^ m).re ≤ 0) :
    m = 1 ∧ A.im = 0 ∧ 0 < A.re := by
  have hr_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let B : ℂ := A * (-1 : ℂ) ^ m
  have hB_re : ∀ θ : ℝ, |θ| < Real.pi / 2 → (B * Complex.exp ((m : ℝ) * θ * Complex.I)).re ≤ 0 := by
    intro θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
    let v : ℂ := -Complex.exp ((θ : ℝ) * Complex.I)
    have hv_re : v.re < 0 := by
      dsimp only [v]; rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re]; linarith
    have h1 := hmap v hv_re
    have heq : A * v ^ m = B * Complex.exp ((m : ℝ) * θ * Complex.I) := by
      dsimp only [v, B]
      rw [show (-Complex.exp ((θ : ℝ) * Complex.I)) = (-1) * Complex.exp ((θ : ℝ) * Complex.I) by ring,
        mul_pow, ← Complex.exp_nat_mul,
        show (m : ℂ) * ((θ : ℝ) * Complex.I) = ((m : ℝ) : ℂ) * (θ : ℂ) * Complex.I by push_cast; ring]
      ring_nf
    rwa [heq] at h1
  let w : ℂ := -B
  have hw_ne : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hA (pow_ne_zero m (by norm_num)))
  have hw_re : ∀ θ : ℝ, |θ| < Real.pi / 2 → 0 ≤ (w * Complex.exp ((m : ℝ) * θ * Complex.I)).re := by
    intro θ hθ; have := hB_re θ hθ; dsimp only [w]; simp only [neg_mul, Complex.neg_re]; linarith
  have hw_cos : ∀ θ : ℝ, |θ| < Real.pi / 2 → 0 ≤ Real.cos (Complex.arg w + (m : ℝ) * θ) := by
    intro θ hθ
    have h1 := hw_re θ hθ
    have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    rw [hw_eq, mul_assoc, ← Complex.exp_add,
      show (Complex.arg w : ℂ) * Complex.I + ((m : ℝ) : ℂ) * (θ : ℂ) * Complex.I =
        ((Complex.arg w + (m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at h1
    exact nonneg_of_mul_nonneg_right h1 (norm_pos_iff.mpr hw_ne)
  let α : ℝ := Complex.arg w
  have hα_lo : -Real.pi < α := Complex.neg_pi_lt_arg w
  have hα_hi : α ≤ Real.pi := Complex.arg_le_pi w
  have hm1 : m = 1 := by
    by_contra hne
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    -- Choose `θ ∈ (-π/2, π/2)` so that `α + m * θ = π` or `-π`.
    have hchoose : ∃ θ : ℝ, |θ| < Real.pi / 2 ∧ Real.cos (α + (m : ℝ) * θ) < 0 := by
      by_cases hα0 : 0 ≤ α
      · by_cases hαp : α = 0
        · let θ := Real.pi / (m : ℝ)
          -- Wait: if `α = 0, m = 2`, `θ = π/2` is the endpoint, so just pick `α + m * θ = 3π/4`? Better: `cos (3π/4) < 0`!
          have hchoose0 : ∃ θ : ℝ, |θ| < Real.pi / 2 ∧ Real.cos ((m : ℝ) * θ) < 0 := by
            let θ := (3 * Real.pi / 4) / (m : ℝ)
            refine ⟨θ, ?_, ?_⟩
            · rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
            · rw [show (m : ℝ) * θ = 3 * Real.pi / 4 by dsimp only [θ]; field_simp [(by linarith : (m : ℝ) ≠ 0)]]
              exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          obtain ⟨θ, hθ, hneg⟩ := hchoose0
          exact ⟨θ, hθ, by rwa [hαp, zero_add]⟩
        · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαp)
          let θ := (Real.pi - α) / (m : ℝ)
          refine ⟨θ, ?_, ?_⟩
          · rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_lt_iff₀ (by linarith)]
            by_cases hm2' : m = 2
            · nlinarith [Real.pi_pos, hα_pos, show (m : ℝ) = 2 by exact_mod_cast hm2']
            · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
              nlinarith [Real.pi_pos, hα_pos]
          · rw [show α + (m : ℝ) * θ = Real.pi by dsimp only [θ]; field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring,
              Real.cos_pi]; norm_num
      · push Not at hα0
        let θ := (-Real.pi - α) / (m : ℝ)
        refine ⟨θ, ?_, ?_⟩
        · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
          rw [show -((-Real.pi - α) / (m : ℝ)) = (Real.pi + α) / (m : ℝ) by ring, div_lt_iff₀ (by linarith)]
          nlinarith [Real.pi_pos, hα_lo]
        · rw [show α + (m : ℝ) * θ = -Real.pi by dsimp only [θ]; field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring,
            Real.cos_neg, Real.cos_pi]; norm_num
    obtain ⟨θ, hθ, hneg⟩ := hchoose
    linarith [hw_cos θ hθ]
  have hα0 : α = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbad : ∃ t : ℝ, |t| < Real.pi / 2 ∧ Real.cos (α + t) < 0 := by
        by_cases h : α < -Real.pi / 2
        · refine ⟨0, by simp [Real.pi_pos], ?_⟩
          rw [add_zero]
          have : Real.cos (-α) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
          rwa [Real.cos_neg] at this
        · let t' := -Real.pi / 2 - α / 2
          refine ⟨t', ?_, ?_⟩
          · rw [abs_lt]; dsimp only [t']; constructor <;> linarith
          · have : Real.cos (-(α + t')) < 0 :=
              Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp only [t']; linarith) (by dsimp only [t']; linarith)
            rwa [Real.cos_neg] at this
      obtain ⟨t, ht, hneg⟩ := hbad
      have := hw_cos t ht; rw [hm1] at this; push_cast at this; rw [one_mul] at this; dsimp only [α] at hneg; linarith
    · have hbad : ∃ t : ℝ, |t| < Real.pi / 2 ∧ Real.cos (α + t) < 0 := by
        by_cases h : Real.pi / 2 < α
        · refine ⟨0, by simp [Real.pi_pos], ?_⟩
          rw [add_zero]
          by_cases he : α = Real.pi
          · rw [he, Real.cos_pi]; norm_num
          · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [lt_of_le_of_ne hα_hi he])
        · let t' := Real.pi / 2 - α / 2
          refine ⟨t', ?_, ?_⟩
          · rw [abs_lt]; dsimp only [t']; constructor <;> linarith
          · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp only [t']; linarith) (by dsimp only [t']; linarith)
      obtain ⟨t, ht, hneg⟩ := hbad
      have := hw_cos t ht; rw [hm1] at this; push_cast at this; rw [one_mul] at this; dsimp only [α] at hneg; linarith
  have hw_pos : w = (‖w‖ : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [show Complex.arg w = 0 from hα0] at this; simpa using this.symm
  have hA_eq : A = (‖w‖ : ℂ) := by
    have hAw : w = A := by dsimp only [w, B]; rw [hm1, pow_one]; ring
    rw [← hAw]; exact hw_pos
  refine ⟨hm1, ?_, ?_⟩
  · rw [hA_eq]; simp
  · rw [hA_eq]; simpa using norm_pos_iff.mpr hw_ne

/-- Derivative of `z ↦ F (angleParam (angleOf ζ z)) ξ` at `z = ζ`. -/
theorem hasDerivAt_orbit_self {s K : ℝ} {F : Param p → ℂ → ℂ} (hF : Bounded (4 * s) K F)
    {ζ ξ : ℂ} (hζ : ζ ≠ 0) (hξ : ξ ∈ E) :
    HasDerivAt (fun z => F (angleParam (angleOf ζ z)) ξ)
      ((-Complex.I / ζ) * angleDeriv F 0 ξ) ζ := by
  have hs : 0 < s := by linarith [hF.pos]
  have hf_d : HasDerivAt (fun τ : ℂ => F (angleParam τ) ξ) (angleDeriv F 0 ξ) 0 := by
    have hd : DifferentiableOn ℂ (fun τ : ℂ => F (angleParam τ) ξ) (ball 0 (4 * s)) :=
      (hF.diff ξ hξ).comp angleParam_diff.differentiableOn fun τ hτ =>
        mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)
    have h := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasDerivAt
    simpa [angleDeriv, zero_add] using h
  have hg_d := hasDerivAt_angleOf_self hζ
  have hf_d' : HasDerivAt (fun τ : ℂ => F (angleParam τ) ξ) (angleDeriv F 0 ξ) (angleOf ζ ζ) := by
    rw [angleOf_self]; exact hf_d
  have hcomp : HasDerivAt ((fun τ : ℂ => F (angleParam τ) ξ) ∘ angleOf ζ)
      (angleDeriv F 0 ξ * (-Complex.I / ζ)) ζ := hf_d'.comp ζ hg_d
  rw [mul_comm] at hcomp; exact hcomp

/-- **Pointwise eq. (6.5)**: for any `Bounded (4 * s) K F` motion matching `C.G` near `ζ ∈ T`,
`ζ * (w_ext' ζ - l' ζ) / w_ext ζ` is a strictly positive real number, where `l(z) = F(t_z, w_ext ζ)`. -/
theorem transverse_pointwise {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {s K r₁ R : ℝ} {F : Param p → ℂ → ℂ} {w_ext : ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {ζ : ℂ} (hζ : ζ ∈ T)
    (hG_eq : ∀ t ∈ ball (0 : Param p) (4 * s), C.G (paramZ ζ t) (paramE t) = F t '' U)
    (hr₁ : C.r₀ ≤ r₁) (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_eq : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z)
    (hw_T : ∀ z ∈ T, z ∈ T → w_ext z ∈ T) :
    let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv F 0 (w_ext ζ) / w_ext ζ
    q.im = 0 ∧ 0 < q.re := by
  intro q
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  let ξ : ℂ := w_ext ζ
  have hξ_T : ξ ∈ T := hw_T ζ hζ hζ
  have hξ_n : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ_T
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_n]; norm_num)
  have hξ_E : ξ ∈ E := sphere_subset_closedBall hξ_T
  let l : ℂ → ℂ := fun z => F (angleParam (angleOf ζ z)) ξ
  let g : ℂ → ℂ := fun z => w_ext z - l z
  have hl_ζ : l ζ = ξ := by simp [l, angleOf_self, angleParam_zero, hF.base ξ hξ_E]
  have hg_ζ : g ζ = 0 := by simp [g, hl_ζ, ξ]
  -- Holomorphy of `g` on a small ball `ball ζ ρ`.
  have hangle_cont : ContinuousAt (angleOf ζ) ζ := (hasDerivAt_angleOf_self hζ_ne).continuousAt
  have hopen_ann : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hgood_z : ∀ᶠ z in 𝓝 ζ,
      z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < R} ∧ z / ζ ∈ Complex.slitPlane ∧ ‖angleOf ζ z‖ < s := by
    have h1 := hopen_ann.mem_nhds ⟨by rw [hζ_n]; exact hr₁_lt, by rw [hζ_n]; exact hR⟩
    have h2 : ∀ᶠ z in 𝓝 ζ, z / ζ ∈ Complex.slitPlane :=
      (continuousAt_id.div_const ζ).eventually (Complex.isOpen_slitPlane.mem_nhds (by
        change ζ / ζ ∈ Complex.slitPlane; rw [div_self hζ_ne]; exact Complex.one_mem_slitPlane))
    have h3 : ∀ᶠ z in 𝓝 ζ, ‖angleOf ζ z‖ < s :=
      hangle_cont.norm.eventually (gt_mem_nhds (by
        change ‖angleOf ζ ζ‖ < s; rw [angleOf_self, norm_zero]; exact hs))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.mp hgood_z
  have hρ_le : ∀ z ∈ ball ζ ρ, z ≠ 0 ∧ r₁ < ‖z‖ ∧ ‖z‖ < R ∧ z / ζ ∈ Complex.slitPlane ∧ ‖angleOf ζ z‖ < s := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hρ' (mem_ball.mp hz)
    exact ⟨norm_pos_iff.mp ((C.hr₀.trans_le hr₁).trans h1), h1, h2, h3, h4⟩
  have hl_d : DifferentiableOn ℂ l (ball ζ ρ) := fun z hz => by
    obtain ⟨_, _, _, hslit, hang⟩ := hρ_le z hz
    have hF_t : DifferentiableAt ℂ (fun τ : ℂ => F (angleParam τ) ξ) (angleOf ζ z) :=
      ((hF.diff ξ hξ_E).comp angleParam_diff.differentiableOn fun τ hτ =>
        mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
    exact (hF_t.comp z (angleOf_diffAt hζ_ne hslit)).differentiableWithinAt
  have hg_d : DifferentiableOn ℂ g (ball ζ ρ) :=
    (hw_d.mono fun z hz => ⟨(hρ_le z hz).2.1, (hρ_le z hz).2.2.1⟩).sub hl_d
  have hg_an : AnalyticAt ℂ g ζ := (hg_d.analyticOnNhd isOpen_ball) ζ (mem_ball_self hρ)
  -- For `z ∈ ball ζ ρ ∩ U`, `w_ext z = F t_z x` with `x ∈ U`, so `g z ≠ 0` by injectivity of `F t_z`.
  have hg_in_U : ∀ z ∈ ball ζ ρ, ‖z‖ < 1 →
      ∃ x ∈ U, F (angleParam (angleOf ζ z)) x = w_ext z ∧ g z ≠ 0 := fun z hz hz1 => by
    obtain ⟨hz_ne, hz_r1, _, _, hang⟩ := hρ_le z hz
    have ht_4s : angleParam (p := p) (angleOf ζ z) ∈ ball (0 : Param p) (4 * s) :=
      mem_ball_zero_iff.mpr (by rw [norm_angleParam]; linarith)
    have hw_mem : w_ext z ∈ F (angleParam (p := p) (angleOf ζ z)) '' U := by
      rw [← hG_eq _ ht_4s, paramZ_angleOf hζ_ne hz_ne, paramE_angleParam, hw_eq z hz_r1 hz1]
      exact C.hw_mem z (hr₁.trans_lt hz_r1) hz1
    obtain ⟨x, hxU, hx_eq⟩ := hw_mem
    refine ⟨x, hxU, hx_eq, ?_⟩
    intro h0
    have heq : F (angleParam (angleOf ζ z)) x = F (angleParam (angleOf ζ z)) ξ := by
      rw [hx_eq]; exact sub_eq_zero.mp h0
    have hxξ : x = ξ := hF.inj _ ht_4s (ball_subset_closedBall hxU) hξ_E heq
    have := mem_ball_zero_iff.mp hxU; rw [hxξ, hξ_n] at this; linarith
  -- `g` is not eventually zero near `ζ`, so extract its finite vanishing order `m ≥ 1`.
  have hg_not_zero : ¬ ∀ᶠ z in 𝓝 ζ, g z = 0 := fun hev => by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    let d : ℝ := min (min ρ δ / 2) (1 / 2)
    have hd : 0 < d := lt_min (half_pos (lt_min hρ hδ)) (by norm_num)
    let z : ℂ := ((1 - d : ℝ) : ℂ) * ζ
    have hz_ball : z ∈ ball ζ ρ := by
      rw [mem_ball, dist_eq_norm, show z - ζ = ((-d : ℝ) : ℂ) * ζ by dsimp only [z]; push_cast; ring,
        norm_mul, hζ_n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt ((half_lt_self (lt_min hρ hδ)).trans_le (min_le_left _ _))
    have hz_δ : dist z ζ < δ := by
      rw [dist_eq_norm, show z - ζ = ((-d : ℝ) : ℂ) * ζ by dsimp only [z]; push_cast; ring,
        norm_mul, hζ_n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt ((half_lt_self (lt_min hρ hδ)).trans_le (min_le_right _ _))
    have hz_1 : ‖z‖ < 1 := by
      dsimp only [z]; rw [norm_mul, hζ_n, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [min_le_right (min ρ δ / 2) (1 / 2)])]; linarith
    obtain ⟨_, _, _, hne⟩ := hg_in_U z hz_ball hz_1
    exact hne (hδ' hz_δ)
  have hord : ∃ (m : ℕ) (h_fn : ℂ → ℂ), AnalyticAt ℂ h_fn ζ ∧ h_fn ζ ≠ 0 ∧ ∀ᶠ z in 𝓝 ζ, g z = (z - ζ) ^ m • h_fn z := by
    by_contra hno
    exact hg_not_zero (not_not.mp ((hg_an.exists_eventuallyEq_pow_smul_ne_zero_iff).not.mp (by simpa [not_exists] using hno)))
  obtain ⟨m, h_fn, hh_an, hh_ne, hg_fac⟩ := hord
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hval := hg_fac.self_of_nhds
    simp [hm0, hg_ζ] at hval
    exact hh_ne hval.symm
  -- Leading coefficient `A = h_fn ζ * ζ^m / ξ ≠ 0`.
  let A : ℂ := h_fn ζ * ζ ^ m / ξ
  have hA_ne : A ≠ 0 := div_ne_zero (mul_ne_zero hh_ne (pow_ne_zero m hζ_ne)) hξ_ne
  -- Show `(A * v^m).re ≤ 0` for every `v` with `v.re < 0`.
  have hmap : ∀ v : ℂ, v.re < 0 → (A * v ^ m).re ≤ 0 := by
    intro v hv
    have hv_ne : v ≠ 0 := fun h => by subst h; simp at hv
    -- Sequence `d_n = 1 / (n + 1)` approaching `0+` with `z_n = ζ * (1 + d_n * v)`.
    let d_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hd_pos : ∀ n, 0 < d_seq n := fun n => by positivity
    have hd_lim : Tendsto d_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let z_seq : ℕ → ℂ := fun n => ζ * (1 + (d_seq n : ℂ) * v)
    have hz_lim : Tendsto z_seq atTop (𝓝 ζ) := by
      have : Tendsto (fun n => ζ * (1 + (d_seq n : ℂ) * v)) atTop (𝓝 (ζ * (1 + (0 : ℂ) * v))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hd_lim).mul tendsto_const_nhds))
      simpa [z_seq] using this
    have hz_in : ∀ᶠ n in atTop, z_seq n ∈ ball ζ ρ ∧ ‖z_seq n‖ < 1 ∧
        g (z_seq n) = (z_seq n - ζ) ^ m * h_fn (z_seq n) ∧
        ‖h_fn (z_seq n)‖ ≥ ‖h_fn ζ‖ / 2 ∧
        ‖angleOf ζ (z_seq n)‖ ≤ (2 * ‖v‖) * d_seq n ∧
        ‖angleOf ζ (z_seq n)‖ ≤ s / 2 := by
      have h1 : ∀ᶠ n in atTop, z_seq n ∈ ball ζ ρ := hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
      have h2 : ∀ᶠ n in atTop, ‖z_seq n‖ < 1 := by
        have hsmall : ∀ᶠ n in atTop, d_seq n * ‖v‖ ^ 2 < -2 * v.re :=
          (by simpa using hd_lim.mul_const (‖v‖ ^ 2) : Tendsto (fun n => d_seq n * ‖v‖ ^ 2) atTop (𝓝 0)).eventually
            (gt_mem_nhds (by linarith))
        filter_upwards [hsmall] with n hn
        have hsq : ‖z_seq n‖ ^ 2 = 1 + d_seq n * (2 * v.re + d_seq n * ‖v‖ ^ 2) := by
          dsimp only [z_seq]; rw [norm_mul, hζ_n, one_mul, Complex.sq_norm, Complex.normSq_apply,
            Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have : ‖z_seq n‖ ^ 2 < 1 := by nlinarith [hd_pos n]
        nlinarith [norm_nonneg (z_seq n)]
      have h3 : ∀ᶠ n in atTop, g (z_seq n) = (z_seq n - ζ) ^ m * h_fn (z_seq n) :=
        hz_lim.eventually (hg_fac.mono fun z hz => by simpa [smul_eq_mul] using hz)
      have h4 : ∀ᶠ n in atTop, ‖h_fn ζ‖ / 2 ≤ ‖h_fn (z_seq n)‖ :=
        (hh_an.continuousAt.norm.tendsto.comp hz_lim).eventually
          (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hh_ne)))
      have h5 : ∀ᶠ n in atTop, ‖angleOf ζ (z_seq n)‖ ≤ (2 * ‖v‖) * d_seq n := by
        have hlog_bd : ∀ᶠ n in atTop, ‖Complex.log (1 + (d_seq n : ℂ) * v)‖ ≤ 2 * ‖(d_seq n : ℂ) * v‖ := by
          have hs_t : Tendsto (fun n => (d_seq n : ℂ) * v) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hd_lim).mul tendsto_const_nhds
          filter_upwards [hs_t.eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))] with n hn
          have hnorm := mem_ball_zero_iff.mp hn
          have h1 := Complex.norm_log_one_add_half_le_self (z := (d_seq n : ℂ) * v) hnorm.le
          linarith [norm_nonneg ((d_seq n : ℂ) * v)]
        filter_upwards [hlog_bd] with n hn
        dsimp only [angleOf, z_seq]
        rw [mul_div_cancel_left₀ _ hζ_ne, norm_mul, norm_neg, Complex.norm_I, one_mul]
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd_pos n).le, mul_comm, mul_left_comm, mul_assoc] using hn
      have h6 : ∀ᶠ n in atTop, ‖angleOf ζ (z_seq n)‖ ≤ s / 2 :=
        ((hasDerivAt_angleOf_self hζ_ne).continuousAt.norm.tendsto.comp hz_lim).eventually
          (ge_mem_nhds (by rw [angleOf_self, norm_zero]; exact half_pos hs))
      filter_upwards [h1, h2, h3, h4, h5, h6] with n a1 a2 a3 a4 a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    -- Obtain `x_seq n ∈ U` and chord ratio `L_seq n → 0`.
    have hunit_lim : Tendsto (fun n => (g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m))) atTop (𝓝 (A * v ^ m)) := by
      have hh_lim : Tendsto (fun n => h_fn (z_seq n)) atTop (𝓝 (h_fn ζ)) := hh_an.continuousAt.tendsto.comp hz_lim
      have hlim' : Tendsto (fun n => (ζ ^ m * v ^ m / ξ) * h_fn (z_seq n)) atTop (𝓝 ((ζ ^ m * v ^ m / ξ) * h_fn ζ)) :=
        tendsto_const_nhds.mul hh_lim
      rw [show (ζ ^ m * v ^ m / ξ) * h_fn ζ = A * v ^ m by dsimp only [A]; ring] at hlim'
      refine hlim'.congr' ?_
      filter_upwards [hz_in] with n ⟨_, _, hgz, _, _, _⟩
      have hsub : z_seq n - ζ = ζ * ((d_seq n : ℂ) * v) := by dsimp only [z_seq]; ring
      have hd_ne : (d_seq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos n).ne'
      rw [hgz, hsub, mul_pow, mul_pow]
      field_simp [hξ_ne, hd_ne]
    let c_min : ℝ := ‖h_fn ζ‖ / 2 * ‖v‖ ^ m
    have hc_min : 0 < c_min := by positivity
    have hx_err : ∀ ε > 0, ∀ᶠ n in atTop, ∃ u_n : ℂ, u_n.re < 0 ∧
        ‖(g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m)) - u_n‖ ≤ ε * ‖g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m)‖ := by
      intro ε hε
      let δ_L : ℝ := min (1 / 2) (ε / 2)
      have hδ_L : 0 < δ_L := lt_min (by norm_num) (half_pos hε)
      have hL_small : ∀ᶠ n in atTop, (4 * ‖v‖ / s) * d_seq n *
          Real.log (2 * K ^ 2 / (c_min * d_seq n ^ m) ^ 2) < δ_L := by
        have h_log0 : Tendsto (fun x : ℝ => x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
            have := Real.continuous_mul_log.tendsto 0; rwa [zero_mul] at this
          have h : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := hc.mono_left nhdsWithin_le_nhds
          have hneg : Tendsto (fun x : ℝ => -(x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
            simpa only [neg_zero] using h.neg
          exact hneg.congr fun x => by simp [one_div, Real.log_inv]
        have hd_nhds : Tendsto d_seq atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hd_lim, Eventually.of_forall hd_pos⟩
        have ht1 : Tendsto (fun n => d_seq n * Real.log (1 / d_seq n)) atTop (𝓝 0) := h_log0.comp hd_nhds
        let K_eff : ℝ := 2 * K ^ 2 / c_min ^ 2
        have hK_eff : 0 < K_eff := by positivity
        let C_1 : ℝ := (4 * ‖v‖ / s) * Real.log K_eff
        let C_2 : ℝ := (4 * ‖v‖ / s) * (2 * (m : ℝ))
        have hsum_t : Tendsto (fun n => C_1 * d_seq n + C_2 * (d_seq n * Real.log (1 / d_seq n))) atTop (𝓝 0) := by
          simpa using (hd_lim.const_mul C_1).add (ht1.const_mul C_2)
        filter_upwards [hsum_t.eventually (gt_mem_nhds hδ_L)] with n hn
        have heq_arg : 2 * K ^ 2 / (c_min * d_seq n ^ m) ^ 2 =
            K_eff * (1 / d_seq n) ^ (2 * m) := by
          dsimp only [K_eff]
          rw [mul_pow, one_div, inv_pow, ← pow_mul, mul_comm 2 m, pow_mul]
          ring
        rw [heq_arg, Real.log_mul hK_eff.ne' (pow_pos (div_pos one_pos (hd_pos n)) _).ne',
          Real.log_pow]
        calc (4 * ‖v‖ / s) * d_seq n * (Real.log K_eff + ((2 * m : ℕ) : ℝ) * Real.log (1 / d_seq n))
            = C_1 * d_seq n + C_2 * (d_seq n * Real.log (1 / d_seq n)) := by
              dsimp only [C_1, C_2]; push_cast; ring
          _ < δ_L := hn
      filter_upwards [hz_in, hL_small] with n ⟨hz_b, hz_1, hgz, hhn_lb, hang_le, hang_s2⟩ hLs
      obtain ⟨x, hxU, hx_eq, hgx_ne⟩ := hg_in_U (z_seq n) hz_b hz_1
      have hgx_lb : c_min * d_seq n ^ m ≤ ‖g (z_seq n)‖ := by
        have hsub : ‖z_seq n - ζ‖ = ‖v‖ * d_seq n := by
          rw [show z_seq n - ζ = ζ * ((d_seq n : ℂ) * v) by dsimp only [z_seq]; ring,
            norm_mul, hζ_n, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd_pos n).le, mul_comm]
        rw [hgz, norm_mul, norm_pow, hsub, mul_pow]
        dsimp only [c_min]
        calc ‖h_fn ζ‖ / 2 * ‖v‖ ^ m * d_seq n ^ m
            = ‖v‖ ^ m * d_seq n ^ m * (‖h_fn ζ‖ / 2) := by ring
          _ ≤ ‖v‖ ^ m * d_seq n ^ m * ‖h_fn (z_seq n)‖ :=
              mul_le_mul_of_nonneg_left hhn_lb (by positivity)
      have hup_ch := chord_holder_half hF (by rw [norm_angleParam]; exact hang_s2)
        (ball_subset_closedBall hxU) hξ_E
      rw [hx_eq] at hup_ch
      have hxξ_ne : x ≠ ξ := fun h => by
        subst h; have hlt := mem_ball_zero_iff.mp hxU; rw [hξ_n] at hlt; exact lt_irrefl 1 hlt
      have hxξ_pos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxξ_ne)
      have hK_div_le : K / ‖x - ξ‖ ≤ 2 * K ^ 2 / (c_min * d_seq n ^ m) ^ 2 := by
        have h1 : c_min * d_seq n ^ m ≤ Real.sqrt (2 * K) * Real.sqrt ‖x - ξ‖ :=
          hgx_lb.trans hup_ch
        have h2 : (c_min * d_seq n ^ m) ^ 2 ≤ 2 * K * ‖x - ξ‖ := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)] at this
          exact this
        rw [div_le_div_iff₀ hxξ_pos (by positivity : 0 < (c_min * d_seq n ^ m) ^ 2)]
        nlinarith [hK]
      obtain ⟨L_f, _, _, hexp_f, hL_bd⟩ := hF.chord (ball_subset_closedBall hxU) hξ_E hxξ_ne
      let t_n : Param p := angleParam (angleOf ζ (z_seq n))
      have ht_n_4s : t_n ∈ ball (0 : Param p) (4 * s) := mem_ball_zero_iff.mpr (by rw [norm_angleParam]; linarith)
      have hlog_pos : 0 < Real.log (K / ‖x - ξ‖) := by
        apply Real.log_pos; rw [one_lt_div hxξ_pos]
        linarith [norm_sub_le x ξ, mem_closedBall_zero_iff.mp (ball_subset_closedBall hxU),
          mem_closedBall_zero_iff.mp hξ_E, hF.large]
      have hL_norm : ‖L_f t_n‖ ≤ δ_L := by
        have h1 := hL_bd t_n ht_n_4s
        have htn_eq : ‖t_n‖ = ‖angleOf ζ (z_seq n)‖ := norm_angleParam _
        rw [htn_eq] at h1
        have h2 : 2 * ‖angleOf ζ (z_seq n)‖ / (4 * s - ‖angleOf ζ (z_seq n)‖) ≤ (4 * ‖v‖ / s) * d_seq n := by
          calc 2 * ‖angleOf ζ (z_seq n)‖ / (4 * s - ‖angleOf ζ (z_seq n)‖)
              ≤ 2 * (2 * ‖v‖ * d_seq n) / s := div_le_div₀ (by positivity) (by linarith) hs (by linarith)
            _ = (4 * ‖v‖ / s) * d_seq n := by ring
        calc ‖L_f t_n‖ ≤ (2 * ‖angleOf ζ (z_seq n)‖ / (4 * s - ‖angleOf ζ (z_seq n)‖)) * Real.log (K / ‖x - ξ‖) := by
              rw [show (2 * ‖angleOf ζ (z_seq n)‖ / (4 * s - ‖angleOf ζ (z_seq n)‖)) * Real.log (K / ‖x - ξ‖) =
                2 * Real.log (K / ‖x - ξ‖) * ‖angleOf ζ (z_seq n)‖ / (4 * s - ‖angleOf ζ (z_seq n)‖) by ring]; exact h1
          _ ≤ (4 * ‖v‖ / s) * d_seq n * Real.log (K / ‖x - ξ‖) := mul_le_mul_of_nonneg_right h2 hlog_pos.le
          _ ≤ (4 * ‖v‖ / s) * d_seq n * Real.log (2 * K ^ 2 / (c_min * d_seq n ^ m) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hK hxξ_pos) hK_div_le) (by positivity)
          _ ≤ δ_L := hLs.le
      have hexp_eq : Complex.exp (L_f t_n) = g (z_seq n) / (x - ξ) := by
        simpa [g, l, hx_eq, t_n] using hexp_f t_n ht_n_4s
      have hre_x : ((x - ξ) / ξ).re < 0 := by
        have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x, mem_ball_zero_iff.mp hxU]
        have h2 : ‖1 + (x - ξ) / ξ‖ ^ 2 = 1 + 2 * ((x - ξ) / ξ).re + ‖(x - ξ) / ξ‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; ring
        have h3 : ‖1 + (x - ξ) / ξ‖ = ‖x‖ := by
          rw [show 1 + (x - ξ) / ξ = x / ξ by field_simp [hξ_ne]; ring, norm_div, hξ_n, div_one]
        rw [h3] at h2; nlinarith [sq_nonneg ‖(x - ξ) / ξ‖]
      let u_n : ℂ := ((x - ξ) / ξ) / (d_seq n : ℂ) ^ m
      have hu_re : u_n.re < 0 := by
        dsimp only [u_n]
        rw [show (d_seq n : ℂ) ^ m = (((d_seq n) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
        exact div_neg_of_neg_of_pos hre_x (pow_pos (hd_pos n) m)
      have herr_exp : ‖1 - Complex.exp (-L_f t_n)‖ ≤ ε := by
        have h1 : ‖Complex.exp (-L_f t_n) - 1‖ ≤ 2 * ‖-L_f t_n‖ :=
          Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hL_norm.trans (min_le_left _ _) |>.trans (by norm_num))
        rw [norm_sub_rev, norm_neg] at h1
        exact h1.trans (by linarith [hL_norm.trans (min_le_right _ _)])
      refine ⟨u_n, hu_re, ?_⟩
      have hdiff_eq : g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m) - u_n =
          (g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m)) * (1 - Complex.exp (-L_f t_n)) := by
        have hinv : (x - ξ) = g (z_seq n) * Complex.exp (-L_f t_n) := by
          rw [Complex.exp_neg, hexp_eq]; field_simp [hgx_ne, sub_ne_zero.mpr hxξ_ne]
        dsimp only [u_n]; rw [hinv]; ring
      rw [hdiff_eq, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right herr_exp (norm_nonneg _)
    -- Let `ε → 0`: `(A * v^m).re ≤ ε * ‖A * v^m‖` for every `ε > 0`, hence `(A * v^m).re ≤ 0`!
    by_contra hpos_re; push Not at hpos_re
    let ε := (A * v ^ m).re / (2 * (‖A * v ^ m‖ + 1))
    have hε : 0 < ε := div_pos hpos_re (by positivity)
    have hbad : ∀ᶠ n in atTop, (g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m)).re < ε * ‖g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m)‖ := by
      filter_upwards [hx_err ε hε] with n ⟨u_n, hu_re, herr⟩
      have hre_d := (Complex.abs_re_le_norm (g (z_seq n) / (ξ * (d_seq n : ℂ) ^ m) - u_n)).trans herr
      rw [Complex.sub_re] at hre_d
      linarith [(abs_le.mp hre_d).2]
    have hlim_le : (A * v ^ m).re ≤ ε * ‖A * v ^ m‖ :=
      le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hunit_lim)
        ((hunit_lim.norm).const_mul ε) (hbad.mono fun _ h => h.le)
    have hlt : ε * ‖A * v ^ m‖ < (A * v ^ m).re := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (A * v ^ m)]
    linarith
  obtain ⟨hm1, hAim, hAre⟩ := pos_real_of_maps_left_halfplane hA_ne hm_pos hmap
  -- Since `m = 1`, `h_fn ζ = deriv g ζ = deriv w_ext ζ - (-I / ζ) * angleDeriv F 0 ξ`.
  have hh_eq_deriv : h_fn ζ = deriv w_ext ζ - (-Complex.I / ζ) * angleDeriv F 0 ξ := by
    have hdg : HasDerivAt g (h_fn ζ) ζ := by
      have h1 : HasDerivAt (fun z => (z - ζ) * h_fn z) (1 * h_fn ζ + (ζ - ζ) * deriv h_fn ζ) ζ :=
        ((hasDerivAt_id ζ).sub_const ζ).mul hh_an.differentiableAt.hasDerivAt
      rw [one_mul, sub_self, zero_mul, add_zero] at h1
      exact h1.congr_of_eventuallyEq (hg_fac.mono fun z hz => by simpa [hm1, smul_eq_mul] using hz)
    have hdw : HasDerivAt w_ext (deriv w_ext ζ) ζ :=
      (hw_d.differentiableAt (hopen_ann.mem_nhds ⟨by rw [hζ_n]; exact hr₁_lt, by rw [hζ_n]; exact hR⟩)).hasDerivAt
    have hdl := hasDerivAt_orbit_self hF hζ_ne hξ_E
    exact hdg.unique (hdw.sub hdl)
  have hq_eq : q = A := by
    dsimp only [A, q]; rw [hm1, pow_one, hh_eq_deriv]
    change ζ * deriv w_ext ζ / ξ + Complex.I * angleDeriv F 0 ξ / ξ = _
    field_simp [hζ_ne, hξ_ne]; ring
  rw [hq_eq]; exact ⟨hAim, hAre⟩

/-- Uniform quadratic Taylor remainder for a holomorphic function on an annulus containing `T`. -/
theorem holo_annulus_taylor_bound {r₁ R : ℝ} {f : ℂ → ℂ}
    (hr₁ : r₁ < 1) (hR : 1 < R)
    (hf : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R}) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 < M ∧
      (∀ ζ ∈ T, ∀ w : ℂ, ‖w - ζ‖ ≤ δ →
        ‖f w - f ζ - deriv f ζ * (w - ζ)‖ ≤ M * ‖w - ζ‖ ^ 2) ∧
      (∀ ζ ∈ T, ‖deriv f ζ‖ ≤ M) := by
  let ρ : ℝ := min (1 - r₁) (R - 1) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hR))
  have hsub : ∀ ζ ∈ T, closedBall ζ ρ ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := fun ζ hζ z hz => by
    have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hdz : ‖z - ζ‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h1 : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by have := norm_add_le (z - ζ) ζ; rwa [sub_add_cancel] at this
    have h2 : ‖ζ‖ - ‖z - ζ‖ ≤ ‖z‖ := by have := norm_sub_norm_le ζ z; rw [norm_sub_rev ζ z] at this; linarith
    have hρ1 : ρ < 1 - r₁ := (half_lt_self (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hR))).trans_le (min_le_left _ _)
    have hρ2 : ρ < R - 1 := (half_lt_self (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hR))).trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hK_comp : IsCompact {z : ℂ | 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ρ} :=
    (isCompact_closedBall (0 : ℂ) (1 + ρ)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hK_sub : {z : ℂ | 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ρ} ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
    have hρ1 : ρ < 1 - r₁ := (half_lt_self (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hR))).trans_le (min_le_left _ _)
    have hρ2 : ρ < R - 1 := (half_lt_self (lt_min (sub_pos.mpr hr₁) (sub_pos.mpr hR))).trans_le (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hf.continuousOn.mono hK_sub)
  let B' : ℝ := max B 1
  have hB' : 0 < B' := by positivity
  have hf_bd : ∀ ζ ∈ T, ∀ σ ∈ sphere ζ ρ, ‖f σ‖ ≤ B' := fun ζ hζ σ hσ => by
    have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hσ
    have h1 : ‖σ‖ ≤ ‖σ - ζ‖ + ‖ζ‖ := by have := norm_add_le (σ - ζ) ζ; rwa [sub_add_cancel] at this
    have h2 : ‖ζ‖ - ‖σ - ζ‖ ≤ ‖σ‖ := by have := norm_sub_norm_le ζ σ; rw [norm_sub_rev ζ σ] at this; linarith
    exact (hB σ ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  let M : ℝ := max (2 * B' / ρ ^ 2) (B' / ρ)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨ρ / 2, M, half_pos hρ, hM, ?_, ?_⟩
  · intro ζ hζ w hw
    have hsub_ζ : closedBall ζ ρ ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := hsub ζ hζ
    have hw_b : w ∈ ball ζ ρ := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hci_f : ∀ u ∈ ball ζ ρ, f u = (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), (σ - u)⁻¹ • f σ := fun u hu => by
      have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hu (hf.continuousOn.mono hsub_ζ)
        (fun σ hσ => hf.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds (hsub_ζ (ball_subset_closedBall hσ.1))))
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    have hci_int : CircleIntegrable f ζ ρ := (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_ζ)).circleIntegrable hρ.le
    have hder_f : deriv f ζ = (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ := by
      have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int
        (by rw [abs_of_pos hρ, mem_sphere, dist_self]; exact hρ.ne)).const_mul
        ((2 * Real.pi * Complex.I)⁻¹)
      have hev : f =ᶠ[𝓝 ζ] fun u => (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), (σ - u)⁻¹ • f σ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with u hu; exact hci_f u hu
      simpa only [show (-2 : ℤ) = -(2 : ℤ) by norm_num] using (hder.congr_of_eventuallyEq hev).deriv
    have hrem : f w - f ζ - deriv f ζ * (w - ζ) =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), ((w - ζ) ^ 2 / ((σ - ζ) ^ 2 * (σ - w))) • f σ := by
      rw [hci_f w hw_b, hci_f ζ (mem_ball_self hρ), hder_f]
      have hci1 : CircleIntegrable (fun σ => (σ - w)⁻¹ • f σ) ζ ρ :=
        (((continuousOn_id.sub continuousOn_const).inv₀ fun σ hσ =>
          norm_pos_iff.mp (by
            have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hσ
            change 0 < ‖σ - w‖
            have htri := norm_sub_le (σ - w) (ζ - w)
            rw [show (σ - w) - (ζ - w) = σ - ζ by ring, norm_sub_rev ζ w] at htri; linarith)).smul
          (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_ζ))).circleIntegrable hρ.le
      have hci2 : CircleIntegrable (fun σ => (σ - ζ)⁻¹ • f σ) ζ ρ :=
        (((continuousOn_id.sub continuousOn_const).inv₀ fun σ hσ =>
          norm_pos_iff.mp (by
            have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hσ
            change 0 < ‖σ - ζ‖; linarith)).smul
          (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_ζ))).circleIntegrable hρ.le
      have hci3 : CircleIntegrable (fun σ => (σ - ζ) ^ (-2 : ℤ) • f σ) ζ ρ :=
        (((continuousOn_id.sub continuousOn_const).zpow₀ _ fun σ hσ => Or.inl (norm_pos_iff.mp (by
          have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hσ
          change 0 < ‖σ - ζ‖; linarith))).smul
          (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_ζ))).circleIntegrable hρ.le
      rw [show (2 * Real.pi * Complex.I)⁻¹ * (∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ) =
        (2 * Real.pi * Complex.I)⁻¹ * ((∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ)) by ring,
        ← mul_sub, ← mul_sub]; congr 1
      have hlin : (∮ σ in C(ζ, ρ), (σ - w)⁻¹ • f σ) - (∮ σ in C(ζ, ρ), (σ - ζ)⁻¹ • f σ) -
          (∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ) =
          ∮ σ in C(ζ, ρ), ((σ - w)⁻¹ - (σ - ζ)⁻¹ - (w - ζ) * (σ - ζ) ^ (-2 : ℤ)) • f σ := by
        have hmr : (∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ) =
            ∮ σ in C(ζ, ρ), ((σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ) := by
          simp only [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_mul_const, mul_assoc]
        have hci3_mul : CircleIntegrable (fun σ => ((σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ)) ζ ρ := by
          simpa only [CircleIntegrable, smul_eq_mul, mul_assoc] using hci3.mul_const (w - ζ)
        have hsub1 : (∮ σ in C(ζ, ρ), (σ - w)⁻¹ • f σ) - (∮ σ in C(ζ, ρ), (σ - ζ)⁻¹ • f σ) =
            ∮ σ in C(ζ, ρ), ((σ - w)⁻¹ • f σ - (σ - ζ)⁻¹ • f σ) :=
          (circleIntegral.integral_sub hci1 hci2).symm
        have hsub2 : (∮ σ in C(ζ, ρ), ((σ - w)⁻¹ • f σ - (σ - ζ)⁻¹ • f σ)) -
            (∮ σ in C(ζ, ρ), ((σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ)) =
            ∮ σ in C(ζ, ρ), (((σ - w)⁻¹ • f σ - (σ - ζ)⁻¹ • f σ) - ((σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ)) :=
          (circleIntegral.integral_sub (f := fun σ => (σ - w)⁻¹ • f σ - (σ - ζ)⁻¹ • f σ)
            (g := fun σ => ((σ - ζ) ^ (-2 : ℤ) • f σ) * (w - ζ)) (hci1.sub hci2) hci3_mul).symm
        rw [hmr, hsub1, hsub2]
        refine circleIntegral.integral_congr hρ.le fun σ _ => ?_
        simp only [smul_eq_mul]; ring
      rw [hlin]
      refine circleIntegral.integral_congr hρ.le fun σ hσ => ?_
      have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hσ
      have hσζ : σ - ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hσw : σ - w ≠ 0 := norm_ne_zero_iff.mp (by
        have htri := norm_sub_le (σ - w) (ζ - w)
        rw [show (σ - w) - (ζ - w) = σ - ζ by ring, norm_sub_rev ζ w] at htri; linarith)
      simp only [smul_eq_mul]
      rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
      field_simp [hσζ, hσw]; ring
    rw [hrem, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hbd : ‖∮ σ in C(ζ, ρ), ((w - ζ) ^ 2 / ((σ - ζ) ^ 2 * (σ - w))) • f σ‖ ≤
        2 * Real.pi * ρ * ((‖w - ζ‖ ^ 2 / (ρ ^ 2 * (ρ / 2))) * B') :=
      circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun σ hσ => by
        have hσs : σ ∈ sphere ζ ρ := by simpa [mem_sphere, abs_of_pos hρ] using hσ
        have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hσs
        have hsub : ρ / 2 ≤ ‖σ - w‖ := by
          have htri := norm_sub_le (σ - w) (ζ - w)
          rw [show (σ - w) - (ζ - w) = σ - ζ by ring, norm_sub_rev ζ w] at htri; linarith
        rw [norm_smul, norm_div, norm_pow, norm_mul, norm_pow, hsn]
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hsub (sq_nonneg ρ))) (hf_bd ζ hζ σ hσs) (norm_nonneg _) (by positivity)
    calc (2 * Real.pi)⁻¹ * ‖∮ σ in C(ζ, ρ), ((w - ζ) ^ 2 / ((σ - ζ) ^ 2 * (σ - w))) • f σ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * ((‖w - ζ‖ ^ 2 / (ρ ^ 2 * (ρ / 2))) * B')) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * B' / ρ ^ 2) * ‖w - ζ‖ ^ 2 := by field_simp [Real.pi_ne_zero, hρ.ne']
      _ ≤ M * ‖w - ζ‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · intro ζ hζ
    have hsub_ζ : closedBall ζ ρ ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := hsub ζ hζ
    have hci_int : CircleIntegrable f ζ ρ := (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_ζ)).circleIntegrable hρ.le
    have hder_f : deriv f ζ = (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ := by
      have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int
        (by rw [abs_of_pos hρ, mem_sphere, dist_self]; exact hρ.ne)).const_mul
        ((2 * Real.pi * Complex.I)⁻¹)
      have hev : f =ᶠ[𝓝 ζ] fun u => (2 * Real.pi * Complex.I)⁻¹ * ∮ σ in C(ζ, ρ), (σ - u)⁻¹ • f σ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with u hu
        have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (s := ∅) countable_empty hu (hf.continuousOn.mono hsub_ζ)
          (fun σ hσ => hf.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds (hsub_ζ (ball_subset_closedBall hσ.1))))
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
      simpa only [show (-2 : ℤ) = -(2 : ℤ) by norm_num] using (hder.congr_of_eventuallyEq hev).deriv
    rw [hder_f, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hbd : ‖∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ‖ ≤ 2 * Real.pi * ρ * (ρ ^ (-2 : ℤ) * B') :=
      circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun σ hσ => by
        have hσs : σ ∈ sphere ζ ρ := by simpa [mem_sphere, abs_of_pos hρ] using hσ
        have hsn : ‖σ - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hσs
        rw [norm_smul, norm_zpow, hsn]
        exact mul_le_mul_of_nonneg_left (hf_bd ζ hζ σ hσs) (zpow_nonneg hρ.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ σ in C(ζ, ρ), (σ - ζ) ^ (-2 : ℤ) • f σ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ ^ (-2 : ℤ) * B')) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = B' / ρ := by
          rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two]
          field_simp [Real.pi_ne_zero, hρ.ne']
      _ ≤ M := le_max_right _ _

/-- Finite recentered atlas covering `T` with uniform eqs. (6.3)–(6.6) and continuous
angular derivatives for §6.2–§9. -/
structure CuspAtlas {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (C : CoverFamily V c₀ i₀ u) (T_cov : CoverTransport C)
    (w_ext : ℂ → ℂ) (r₁ R : ℝ) where
  centers : Finset ℂ
  hcenters_T : ∀ ζ ∈ centers, ζ ∈ T
  r_arc : ℝ
  hr_arc : 0 < r_arc
  hcover : ∀ ζ ∈ T, ∃ ζ_m ∈ centers, ∃ θ : ℝ, |θ| < r_arc ∧ ζ_m * Complex.exp (Complex.I * θ) = ζ
  s₂ : ℝ
  hs₂ : 0 < s₂
  K₂ : ℝ
  hK₂ : 2 < K₂
  F_rc : ℂ → ℝ → Param p → ℂ → ℂ
  g_inv_rc : ℂ → ℝ → ℂ → ℂ
  h_rc : ℂ → ℝ → Param p → ℂ → ℂ
  hF_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc, Bounded (4 * s₂) K₂ (F_rc ζ_m θ)
  hF_rc_eq : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    ∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ x ∈ E,
      F_rc ζ_m θ t x = T_cov.F ζ_m (angleParam (θ : ℂ) + t) (g_inv_rc ζ_m θ x)
  hginv_spec : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    (∀ x ∈ E, g_inv_rc ζ_m θ x ∈ E ∧ T_cov.F ζ_m (angleParam (θ : ℂ)) (g_inv_rc ζ_m θ x) = x) ∧
    (∀ x ∈ E, g_inv_rc ζ_m θ (T_cov.F ζ_m (angleParam (θ : ℂ)) x) = x) ∧
    (∀ x ∈ U, g_inv_rc ζ_m θ x ∈ U) ∧ (∀ x ∈ T, g_inv_rc ζ_m θ x ∈ T)
  hginv_cont : ∀ ζ_m ∈ centers,
    ContinuousOn (fun q : ℝ × ℂ => g_inv_rc ζ_m q.1 q.2) (Icc (-r_arc) r_arc ×ˢ E)
  hG_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    ∀ t ∈ ball (0 : Param p) (4 * s₂),
      C.G (paramZ (ζ_m * Complex.exp (Complex.I * θ)) t) (paramE t) = F_rc ζ_m θ t '' U
  hh_bij_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    ∀ t ∈ ball (0 : Param p) (4 * s₂), Function.Bijective (h_rc ζ_m θ t)
  hh_zero_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ y : ℂ, h_rc ζ_m θ 0 y = y
  hh_lip_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    ∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ y₁ y₂ : ℂ,
      (1 / 9 : ℝ) * ‖y₁ - y₂‖ ≤ ‖h_rc ζ_m θ t y₁ - h_rc ζ_m θ t y₂‖ ∧
      ‖h_rc ζ_m θ t y₁ - h_rc ζ_m θ t y₂‖ ≤ 9 * ‖y₁ - y₂‖
  hh_comm_rc : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    ∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ x ∈ U,
      C.π (paramZ (ζ_m * Complex.exp (Complex.I * θ)) t) (paramE t) (F_rc ζ_m θ t x) =
        h_rc ζ_m θ t (C.π (ζ_m * Complex.exp (Complex.I * θ)) 0 x)
  hangle_cont : ∀ ζ_m ∈ centers,
    ContinuousOn (fun q : ℝ × ℂ => angleDeriv (F_rc ζ_m q.1) 0 q.2) (Icc (-r_arc) r_arc ×ˢ E)
  -- Uniform horoball & eq. (6.3) constants
  r_inj : ℝ
  c_sep : ℝ
  c_bd : ℝ
  C_63 : ℝ
  H_max : ℝ
  hr_inj : 0 < r_inj
  hr_inj_le : r_inj ≤ 1
  hc_sep : 0 < c_sep
  hc_bd : 0 < c_bd
  hC_63 : 0 < C_63
  hH_max : 0 < H_max
  hhoroball : ∀ ζ (hζ : ζ ∈ T),
    (∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h) ∧
    (∀ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h → h ≤ H_max) ∧
    (∀ ξ₁ h₁ ξ₂ h₂, IsPrimitiveCusp (C.π ζ 0) ξ₁ h₁ → IsPrimitiveCusp (C.π ζ 0) ξ₂ h₂ →
      ξ₁ ≠ ξ₂ →
      Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x} ∧
      2 * Real.sqrt (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖) ∧
    (∀ x ∈ U, BddAbove {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x}) ∧
    (∀ x ∈ U, Real.log (2 + ‖C.π ζ 0 x‖ +
        ∑ s ∈ (diskFiberCover C hp hsep hc hζ).fin.toFinset, ‖C.π ζ 0 x - s‖⁻¹) ≤
      C_63 * (1 + sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x}))
  -- Uniform eq. (6.4) constants
  C_64 : ℝ
  K_64 : ℝ
  hC_64 : 0 < C_64
  hK_64 : 2 < K_64
  -- Uniform eq. (6.5) & perturbed angular derivative constants
  c_65 : ℝ
  C_65 : ℝ
  δ_ang : ℝ
  hc_65 : 0 < c_65
  hC_65 : c_65 ≤ C_65
  hδ_ang : 0 < δ_ang
  h65 : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc,
    let ζ := ζ_m * Complex.exp (Complex.I * θ)
    let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ
    q.im = 0 ∧ c_65 ≤ q.re ∧ q.re ≤ C_65
  h65_perturb : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ ξ ∈ T,
    let ζ := ζ_m * Complex.exp (Complex.I * θ)
    ‖ξ - w_ext ζ‖ ≤ δ_ang →
    let q_re := (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 ξ / ξ).re
    c_65 / 2 ≤ q_re ∧ q_re ≤ 2 * C_65
  -- Uniform eq. (6.6) constants
  d₀ : ℝ
  c_66 : ℝ
  C_66 : ℝ
  hd₀ : 0 < d₀
  hd₀_lt_r₁ : d₀ < 1 - r₁
  hd₀_lt_s₂ : d₀ < s₂ / 2
  hc_66 : 0 < c_66
  hC_66 : c_66 ≤ C_66
  h66 : ∀ ζ_m ∈ centers, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ d : ℝ, 0 < d → d ≤ d₀ →
    let ζ := ζ_m * Complex.exp (Complex.I * θ)
    let z := ((1 - d : ℝ) : ℂ) * ζ
    ∃ x ∈ U, F_rc ζ_m θ (angleParam (angleOf ζ z)) x = w_ext z ∧
      c_66 * d ≤ 1 - ‖x‖ ∧ 1 - ‖x‖ ≤ C_66 * d ∧ ‖x - w_ext ζ‖ ≤ C_66 * d

/-- Standalone depth estimate (eq. 6.6) for a single recentered motion `F`, avoiding
`Classical.choose` unfolding inside `exists_cuspAtlas`. -/
private theorem depth_estimate_of_transverse {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {s₂ K₂ r₁ : ℝ} {F : Param p → ℂ → ℂ} {w_ext : ℂ → ℂ}
    {ζ : ℂ} {c_65 C_65 δ_w M_w d₀ : ℝ}
    (hF : Bounded (4 * s₂) K₂ F) (hs₂ : 0 < s₂) (hK₂ : 2 ≤ K₂)
    (hr₁ : C.r₀ ≤ r₁) (hζ_T : ζ ∈ T)
    (hG : ∀ t ∈ ball (0 : Param p) (4 * s₂), C.G (paramZ ζ t) (paramE t) = F t '' U)
    (hw_eq : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z)
    (hw_T : ∀ z ∈ T, w_ext z ∈ T)
    (hc_65 : 0 < c_65) (hC_65 : c_65 ≤ C_65)
    (hq_spec :
      let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv F 0 (w_ext ζ) / w_ext ζ
      q.im = 0 ∧ c_65 ≤ q.re ∧ q.re ≤ C_65)
    (hw_tay : ∀ w : ℂ, ‖w - ζ‖ ≤ δ_w → ‖w_ext w - w_ext ζ - deriv w_ext ζ * (w - ζ)‖ ≤ M_w * ‖w - ζ‖ ^ 2)
    (hM_w : 0 < M_w)
    (hd₀_r₁ : d₀ < 1 - r₁) (hd₀_s₂ : d₀ < s₂ / 8) (hd₀_δw : d₀ ≤ δ_w) (hd₀_q : d₀ ≤ 1 / 4)
    (hd₀_CT : d₀ ≤ c_65 / (8 * (M_w + (4 * K₂ / s₂ ^ 2) * 4 + (K₂ / s₂) * 2)))
    (hd₀_C65 : d₀ ≤ c_65 / (8 * C_65 ^ 2 + 1))
    (hd_L' : ∀ d : ℝ, 0 < d → d ≤ d₀ →
      (2 * d / s₂) * Real.log ((2 * K₂ ^ 2 / (c_65 / 2) ^ 2) * (1 / d) ^ 2) ≤
        min (1 / 2) (c_65 / (32 * C_65)))
    {d : ℝ} (hd : 0 < d) (hd_le : d ≤ d₀) :
    let z := ((1 - d : ℝ) : ℂ) * ζ
    ∃ x ∈ U, F (angleParam (angleOf ζ z)) x = w_ext z ∧
      (c_65 / 2) * d ≤ 1 - ‖x‖ ∧ 1 - ‖x‖ ≤ (3 * C_65) * d ∧ ‖x - w_ext ζ‖ ≤ (3 * C_65) * d := by
  intro z
  let C_T : ℝ := M_w + (4 * K₂ / s₂ ^ 2) * 4 + (K₂ / s₂) * 2
  have hC_T : 0 < C_T := by positivity
  let c_min66 : ℝ := c_65 / 2
  have hc_min66 : 0 < c_min66 := half_pos hc_65
  let K_eff66 : ℝ := 2 * K₂ ^ 2 / c_min66 ^ 2
  have hK_eff66 : 0 < K_eff66 := by positivity
  have hK₂_pos : 0 < K₂ := by linarith
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have h1md : 0 < 1 - d := by linarith
  have hz_n : ‖z‖ = 1 - d := by
    dsimp only [z]; rw [norm_mul, hζ_n, mul_one, Complex.norm_real, Real.norm_of_nonneg h1md.le]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_n]; linarith)
  have hz_r₁ : r₁ < ‖z‖ := by rw [hz_n]; linarith
  have hz_1 : ‖z‖ < 1 := by rw [hz_n]; linarith
  have hτ_eq : angleOf ζ z = -Complex.I * (Real.log (1 - d) : ℂ) := by
    dsimp only [angleOf, z]; rw [mul_div_cancel_right₀ _ hζ_ne, Complex.ofReal_log h1md.le]
  have hlog_err : |Real.log (1 - d) + d| ≤ 2 * d ^ 2 := by
    have h1 : Real.log (1 - d) ≤ -d := by linarith [Real.log_le_sub_one_of_pos h1md]
    have h2 : -d - 2 * d ^ 2 ≤ Real.log (1 - d) := by
      have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr h1md)
      rw [Real.log_inv] at hlo
      have : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp [h1md.ne']; ring
      rw [this] at hlo
      have hbd : d / (1 - d) ≤ d + 2 * d ^ 2 := by
        rw [div_le_iff₀ h1md]; nlinarith [hd_le.trans hd₀_q]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hτ_norm : ‖angleOf ζ z‖ ≤ 2 * d := by
    rw [hτ_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.mp hlog_err; rw [abs_le]; constructor <;> nlinarith [hd_le.trans hd₀_q]
  have hτ_s2 : ‖angleParam (p := p) (angleOf ζ z)‖ ≤ s₂ / 2 := by
    rw [norm_angleParam]; linarith [hd_le.trans_lt hd₀_s₂, hτ_norm]
  have hτ_4s2 : angleParam (p := p) (angleOf ζ z) ∈ ball (0 : Param p) (4 * s₂) :=
    mem_ball_zero_iff.mpr (by linarith)
  have hw_mem : w_ext z ∈ F (angleParam (p := p) (angleOf ζ z)) '' U := by
    rw [← hG _ hτ_4s2, paramZ_angleOf hζ_ne hz_ne, paramE_angleParam, hw_eq z hz_r₁ hz_1]
    exact C.hw_mem z (hr₁.trans_lt hz_r₁) hz_1
  obtain ⟨x, hxU, hx_eq⟩ := hw_mem
  let ξ : ℂ := w_ext ζ
  have hξ_T : ξ ∈ T := hw_T ζ hζ_T
  have hξ_n : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ_T
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_n]; norm_num)
  have hξ_E : ξ ∈ E := sphere_subset_closedBall hξ_T
  let q : ℂ := ζ * deriv w_ext ζ / ξ + Complex.I * angleDeriv F 0 ξ / ξ
  have hq_im : q.im = 0 := hq_spec.1
  have hq_lo : c_65 ≤ q.re := hq_spec.2.1
  have hq_hi : q.re ≤ C_65 := hq_spec.2.2
  have hq_re_eq : q = (q.re : ℂ) := Complex.ext rfl hq_im
  have hz_sub : z - ζ = -(d : ℂ) * ζ := by dsimp only [z]; push_cast; ring
  have hdw_tay : ‖w_ext z - ξ - deriv w_ext ζ * (-(d : ℂ) * ζ)‖ ≤ M_w * d ^ 2 := by
    have := hw_tay z (by rw [hz_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hd.le, hζ_n, mul_one]; exact hd_le.trans hd₀_δw)
    rw [hz_sub] at this
    simpa [ξ, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hd.le, hζ_n, mul_one] using this
  have hl_tay : ‖F (angleParam (angleOf ζ z)) ξ - ξ - angleDeriv F 0 ξ * angleOf ζ z‖ ≤
      (4 * K₂ / s₂ ^ 2) * (2 * d) ^ 2 := by
    have h1 := (angleDeriv_props hF).2.2.1 0 (mem_closedBall_self (half_pos hs₂).le) ξ hξ_E (angleOf ζ z)
      (by linarith [hd_le.trans_lt hd₀_s₂, hτ_norm])
    rw [zero_add, hF.base ξ hξ_E] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hτ_norm 2) (by positivity))
  have hlin_err : ‖angleDeriv F 0 ξ * (angleOf ζ z - Complex.I * (d : ℂ))‖ ≤
      (K₂ / s₂) * (2 * d ^ 2) := by
    rw [norm_mul]
    have h1 := (angleDeriv_props hF).2.1 0 (mem_closedBall_self (half_pos hs₂).le) ξ hξ_E
    have h2 : ‖angleOf ζ z - Complex.I * (d : ℂ)‖ ≤ 2 * d ^ 2 := by
      rw [hτ_eq, show -Complex.I * (Real.log (1 - d) : ℂ) - Complex.I * (d : ℂ) =
        -Complex.I * (((Real.log (1 - d) + d) : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hlog_err
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  let g_val : ℂ := w_ext z - F (angleParam (angleOf ζ z)) ξ
  have hg_tay : ‖g_val + (d : ℂ) * q * ξ‖ ≤ C_T * d ^ 2 := by
    have hid : g_val + (d : ℂ) * q * ξ =
        (w_ext z - ξ - deriv w_ext ζ * (-(d : ℂ) * ζ)) -
        (F (angleParam (angleOf ζ z)) ξ - ξ - angleDeriv F 0 ξ * angleOf ζ z) -
        (angleDeriv F 0 ξ * (angleOf ζ z - Complex.I * (d : ℂ))) := by
      dsimp only [g_val, q]; field_simp [hξ_ne]; ring
    rw [hid]
    calc _ ≤ ‖w_ext z - ξ - deriv w_ext ζ * (-(d : ℂ) * ζ)‖ +
            ‖F (angleParam (angleOf ζ z)) ξ - ξ - angleDeriv F 0 ξ * angleOf ζ z‖ +
            ‖angleDeriv F 0 ξ * (angleOf ζ z - Complex.I * (d : ℂ))‖ := by
          have h1 := norm_sub_le (w_ext z - ξ - deriv w_ext ζ * (-(d : ℂ) * ζ) -
              (F (angleParam (angleOf ζ z)) ξ - ξ - angleDeriv F 0 ξ * angleOf ζ z))
            (angleDeriv F 0 ξ * (angleOf ζ z - Complex.I * (d : ℂ)))
          have h2 := norm_sub_le (w_ext z - ξ - deriv w_ext ζ * (-(d : ℂ) * ζ))
            (F (angleParam (angleOf ζ z)) ξ - ξ - angleDeriv F 0 ξ * angleOf ζ z)
          linarith
      _ ≤ M_w * d ^ 2 + (4 * K₂ / s₂ ^ 2) * (2 * d) ^ 2 + (K₂ / s₂) * (2 * d ^ 2) := by linarith
      _ = C_T * d ^ 2 := by dsimp only [C_T]; ring
  have hCT_d : C_T * d ≤ c_65 / 8 := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * C_T)).mp (hd_le.trans hd₀_CT); linarith
  have hdq_norm : ‖(d : ℂ) * q * ξ‖ = q.re * d := by
    rw [norm_mul, norm_mul, hξ_n, mul_one, Complex.norm_real, Real.norm_of_nonneg hd.le,
      hq_re_eq, Complex.norm_real, Real.norm_of_nonneg (hc_65.trans_le hq_lo).le, Complex.ofReal_re, mul_comm]
  have hg_lb : c_min66 * d ≤ ‖g_val‖ := by
    have htri := norm_sub_norm_le ((d : ℂ) * q * ξ) (-g_val)
    rw [sub_neg_eq_add, add_comm, norm_neg, hdq_norm] at htri
    have : c_65 * d - C_T * d ^ 2 ≤ ‖g_val‖ := by nlinarith [hq_lo, hg_tay, htri]
    dsimp only [c_min66]; nlinarith
  have hup_ch := chord_holder_half hF hτ_s2 (ball_subset_closedBall hxU) hξ_E
  rw [hx_eq] at hup_ch
  have hxξ_ne : x ≠ ξ := fun h => by
    subst h; have hlt := mem_ball_zero_iff.mp hxU; rw [hξ_n] at hlt; exact lt_irrefl 1 hlt
  have hxξ_pos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxξ_ne)
  have hK_div : K₂ / ‖x - ξ‖ ≤ K_eff66 * (1 / d) ^ 2 := by
    have h1 : c_min66 * d ≤ Real.sqrt (2 * K₂) * Real.sqrt ‖x - ξ‖ := hg_lb.trans hup_ch
    have h2 : (c_min66 * d) ^ 2 ≤ 2 * K₂ * ‖x - ξ‖ := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)] at this
      exact this
    calc K₂ / ‖x - ξ‖ ≤ 2 * K₂ ^ 2 / (c_min66 * d) ^ 2 := by
          rw [div_le_div_iff₀ hxξ_pos (by positivity)]; nlinarith [hK₂_pos]
      _ = K_eff66 * (1 / d) ^ 2 := by dsimp only [K_eff66]; rw [mul_pow, one_div, inv_pow]; ring
  obtain ⟨L_f, _, _, hexp_f, hL_bd⟩ := hF.chord (ball_subset_closedBall hxU) hξ_E hxξ_ne
  let t_z : Param p := angleParam (angleOf ζ z)
  have hlog_pos : 0 < Real.log (K₂ / ‖x - ξ‖) := by
    apply Real.log_pos; rw [one_lt_div hxξ_pos]
    linarith [norm_sub_le x ξ, mem_closedBall_zero_iff.mp (ball_subset_closedBall hxU),
      mem_closedBall_zero_iff.mp hξ_E, hF.large]
  have hL_norm : ‖L_f t_z‖ ≤ min (1 / 2) (c_65 / (32 * C_65)) := by
    have h1 := hL_bd t_z hτ_4s2
    have htz_le : ‖t_z‖ ≤ 2 * d := by dsimp only [t_z]; rw [norm_angleParam]; exact hτ_norm
    have htz_s2 : ‖t_z‖ ≤ s₂ / 2 := by linarith [hd_le.trans_lt hd₀_s₂]
    have h2 : 2 * ‖t_z‖ / (4 * s₂ - ‖t_z‖) ≤ 2 * d / s₂ := by
      rw [div_le_div_iff₀ (by linarith) hs₂]; nlinarith
    calc ‖L_f t_z‖ ≤ (2 * ‖t_z‖ / (4 * s₂ - ‖t_z‖)) * Real.log (K₂ / ‖x - ξ‖) := by
          rw [show (2 * ‖t_z‖ / (4 * s₂ - ‖t_z‖)) * Real.log (K₂ / ‖x - ξ‖) =
            2 * Real.log (K₂ / ‖x - ξ‖) * ‖t_z‖ / (4 * s₂ - ‖t_z‖) by ring]; exact h1
      _ ≤ (2 * d / s₂) * Real.log (K₂ / ‖x - ξ‖) := mul_le_mul_of_nonneg_right h2 hlog_pos.le
      _ ≤ (2 * d / s₂) * Real.log (K_eff66 * (1 / d) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hK₂_pos hxξ_pos) hK_div) (by positivity)
      _ ≤ min (1 / 2) (c_65 / (32 * C_65)) := hd_L' d hd hd_le
  have hexp_eq : Complex.exp (L_f t_z) = g_val / (x - ξ) := by simpa [g_val, hx_eq, t_z] using hexp_f t_z hτ_4s2
  have hinv_exp : ‖1 - Complex.exp (-L_f t_z)‖ ≤ c_65 / (16 * C_65) := by
    have h1 : ‖Complex.exp (-L_f t_z) - 1‖ ≤ 2 * ‖-L_f t_z‖ :=
      Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hL_norm.trans (min_le_left _ _) |>.trans (by norm_num))
    rw [norm_sub_rev, norm_neg] at h1
    calc ‖1 - Complex.exp (-L_f t_z)‖ ≤ 2 * ‖L_f t_z‖ := h1
      _ ≤ 2 * (c_65 / (32 * C_65)) := mul_le_mul_of_nonneg_left (hL_norm.trans (min_le_right _ _)) (by norm_num)
      _ = c_65 / (16 * C_65) := by ring
  let s_err : ℂ := (x / ξ - (1 - (d : ℂ) * (q.re : ℂ))) / (d : ℂ)
  have hs_norm : ‖s_err‖ ≤ c_65 / 4 := by
    have hgx_ne : g_val ≠ 0 := fun h0 =>
      hxξ_ne (hF.inj t_z hτ_4s2 (ball_subset_closedBall hxU) hξ_E (by rw [hx_eq]; exact sub_eq_zero.mp h0))
    have hx_eq_g : x - ξ = g_val * Complex.exp (-L_f t_z) := by
      rw [Complex.exp_neg, hexp_eq]; field_simp [hgx_ne, sub_ne_zero.mpr hxξ_ne]
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hdecomp : d * ‖s_err‖ = ‖(x - ξ) + (d : ℂ) * q * ξ‖ := by
      have h1 : (x - ξ) + (d : ℂ) * q * ξ = ξ * (d : ℂ) * s_err := by
        dsimp only [s_err]; rw [← hq_re_eq]; field_simp [hξ_ne, hd_ne]; ring
      rw [h1, norm_mul, norm_mul, hξ_n, one_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    have hsplit : (x - ξ) + (d : ℂ) * q * ξ =
        (g_val + (d : ℂ) * q * ξ) - g_val * (1 - Complex.exp (-L_f t_z)) := by rw [hx_eq_g]; ring
    have hg_ub : ‖g_val‖ ≤ (C_65 + c_65 / 8) * d := by
      have htri := norm_add_le (g_val + (d : ℂ) * q * ξ) (-(d : ℂ) * q * ξ)
      rw [show (g_val + (d : ℂ) * q * ξ) + (-(d : ℂ) * q * ξ) = g_val by ring,
        show -(d : ℂ) * q * ξ = -((d : ℂ) * q * ξ) by ring, norm_neg, hdq_norm] at htri
      nlinarith [hq_hi, hg_tay, hCT_d]
    have hbd_all : d * ‖s_err‖ ≤ (c_65 / 4) * d := by
      rw [hdecomp, hsplit]
      calc ‖(g_val + (d : ℂ) * q * ξ) - g_val * (1 - Complex.exp (-L_f t_z))‖
          ≤ ‖g_val + (d : ℂ) * q * ξ‖ + ‖g_val‖ * ‖1 - Complex.exp (-L_f t_z)‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ C_T * d ^ 2 + (C_65 + c_65 / 8) * d * (c_65 / (16 * C_65)) :=
            add_le_add hg_tay (mul_le_mul hg_ub hinv_exp (norm_nonneg _) (mul_nonneg (by linarith) hd.le))
        _ ≤ (c_65 / 8) * d + (c_65 / 8) * d := by
            have h1 : C_T * d ^ 2 ≤ (c_65 / 8) * d := by
              rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCT_d hd.le
            have h2 : (C_65 + c_65 / 8) * (c_65 / (16 * C_65)) ≤ c_65 / 8 := by
              have hposC : 0 < C_65 := hc_65.trans_le hC_65
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
              have hle2 : C_65 + c_65 / 8 ≤ 2 * C_65 := by linarith
              calc (C_65 + c_65 / 8) * c_65 * 8
                  ≤ (2 * C_65) * c_65 * 8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 hc_65.le) (by norm_num)
                _ = c_65 * (16 * C_65) := by ring
            have h2' : (C_65 + c_65 / 8) * d * (c_65 / (16 * C_65)) ≤ (c_65 / 8) * d := by
              calc (C_65 + c_65 / 8) * d * (c_65 / (16 * C_65))
                  = (C_65 + c_65 / 8) * (c_65 / (16 * C_65)) * d := by ring
                _ ≤ (c_65 / 8) * d := mul_le_mul_of_nonneg_right h2 hd.le
            exact add_le_add h1 h2'
        _ = (c_65 / 4) * d := by ring
    nlinarith
  have hx_div : x / ξ = 1 - (d : ℂ) * ((q.re : ℂ) - s_err) := by
    dsimp only [s_err]; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
  have hnorm_qs : ‖(q.re : ℂ) - s_err‖ ≤ 2 * C_65 := by
    calc ‖(q.re : ℂ) - s_err‖ ≤ ‖(q.re : ℂ)‖ + ‖s_err‖ := norm_sub_le _ _
      _ = q.re + ‖s_err‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hc_65.trans_le hq_lo).le]
      _ ≤ C_65 + c_65 / 4 := add_le_add hq_hi hs_norm
      _ ≤ 2 * C_65 := by linarith
  have hsq : ‖x‖ ^ 2 = 1 - 2 * d * (q.re - s_err.re) + d ^ 2 * ‖(q.re : ℂ) - s_err‖ ^ 2 := by
    have hx_n : ‖x‖ = ‖x / ξ‖ := by rw [norm_div, hξ_n, div_one]
    rw [hx_n, hx_div, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsre : |s_err.re| ≤ c_65 / 4 := (Complex.abs_re_le_norm s_err).trans hs_norm
  refine ⟨x, hxU, hx_eq, ?_, ?_, ?_⟩
  · have hd_sq : d * (2 * C_65) ^ 2 ≤ c_65 / 2 := by
      have h1 : d * (8 * C_65 ^ 2 + 1) ≤ c_65 :=
        (le_div_iff₀ (by positivity : 0 < 8 * C_65 ^ 2 + 1)).mp (hd_le.trans hd₀_C65)
      have h2 : d * (8 * C_65 ^ 2) ≤ c_65 := (mul_le_mul_of_nonneg_left (by linarith) hd.le).trans h1
      linarith
    have h1mx2 : c_65 * d ≤ 1 - ‖x‖ ^ 2 := by
      have hdsq_bd : d ^ 2 * ‖(q.re : ℂ) - s_err‖ ^ 2 ≤ (c_65 / 2) * d := by
        calc d ^ 2 * ‖(q.re : ℂ) - s_err‖ ^ 2
            ≤ d ^ 2 * (2 * C_65) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_qs 2) (sq_nonneg d)
          _ = (d * (2 * C_65) ^ 2) * d := by ring
          _ ≤ (c_65 / 2) * d := mul_le_mul_of_nonneg_right hd_sq hd.le
      have hlin : (3 / 2 : ℝ) * c_65 * d ≤ 2 * d * (q.re - s_err.re) := by
        have hqsub : (3 / 4 : ℝ) * c_65 ≤ q.re - s_err.re := by linarith [hq_lo, (abs_le.mp hsre).2]
        calc (3 / 2 : ℝ) * c_65 * d = (2 * d) * ((3 / 4 : ℝ) * c_65) := by ring
          _ ≤ (2 * d) * (q.re - s_err.re) := mul_le_mul_of_nonneg_left hqsub (by linarith)
      linarith [hsq, hdsq_bd, hlin]
    have hfac : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by
      have h1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxU).le
      have h2 : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr h1
      have h3 : 1 + ‖x‖ ≤ 2 := by linarith
      calc 1 - ‖x‖ ^ 2 = (1 + ‖x‖) * (1 - ‖x‖) := by ring
        _ ≤ 2 * (1 - ‖x‖) := mul_le_mul_of_nonneg_right h3 h2
    linarith [h1mx2, hfac]
  · have h1mx2 : 1 - ‖x‖ ^ 2 ≤ 3 * C_65 * d := by
      have hnn : 0 ≤ d ^ 2 * ‖(q.re : ℂ) - s_err‖ ^ 2 := mul_nonneg (sq_nonneg d) (sq_nonneg _)
      have hlin : 2 * d * (q.re - s_err.re) ≤ 3 * C_65 * d := by
        have hqsub : q.re - s_err.re ≤ (3 / 2 : ℝ) * C_65 := by linarith [hq_hi, (abs_le.mp hsre).1, hC_65]
        calc 2 * d * (q.re - s_err.re) ≤ 2 * d * ((3 / 2 : ℝ) * C_65) :=
              mul_le_mul_of_nonneg_left hqsub (by linarith)
          _ = 3 * C_65 * d := by ring
      linarith [hsq, hnn, hlin]
    have hfac : 1 - ‖x‖ ≤ 1 - ‖x‖ ^ 2 := by
      have h1 : 0 ≤ ‖x‖ := norm_nonneg x
      have h2 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxU).le
      have hsq_le : ‖x‖ ^ 2 ≤ ‖x‖ := by
        calc ‖x‖ ^ 2 = ‖x‖ * ‖x‖ := sq ‖x‖
          _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left h2 h1
          _ = ‖x‖ := mul_one ‖x‖
      linarith [hsq_le]
    linarith [h1mx2, hfac]
  · have hx_sub : x - ξ = -ξ * (d : ℂ) * ((q.re : ℂ) - s_err) := by
      have := congrArg (· * ξ) hx_div
      rw [div_mul_cancel₀ _ hξ_ne] at this; linear_combination this
    rw [hx_sub, norm_mul, norm_mul, norm_neg, hξ_n, one_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    calc d * ‖(q.re : ℂ) - s_err‖ ≤ d * (2 * C_65) := mul_le_mul_of_nonneg_left hnorm_qs hd.le
      _ ≤ (3 * C_65) * d := by linarith [mul_nonneg (hc_65.trans_le hC_65).le hd.le]

/-- Existence of a uniform `CuspAtlas` for any critical separated family with
`CoverFamily`, `CoverTransport`, and extended lift `w_ext`. -/
theorem exists_cuspAtlas {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) (T_cov : CoverTransport C)
    (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (hr₁ : C.r₀ ≤ r₁) (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_eq : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z)
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T) :
    Nonempty (CuspAtlas hp hsep hc C T_cov w_ext r₁ R) := by
  let s₂ : ℝ := T_cov.s₁ / 2
  let r_arc : ℝ := T_cov.s₁ / 4
  have hs₂ : 0 < s₂ := half_pos T_cov.hs₁
  have hr_arc : 0 < r_arc := by dsimp only [r_arc]; linarith [T_cov.hs₁]
  have h4s₂ : 4 * s₂ = 2 * T_cov.s₁ := by dsimp only [s₂]; ring
  -- Cover `T` by finitely many open arcs of half-width `r_arc`.
  obtain ⟨centers, hcov⟩ := isCompact_iff_finite_subcover.mp (isCompact_univ : IsCompact (univ : Set T))
    (fun ζ_m : T => {z : T | ∃ θ : ℝ, |θ| < r_arc ∧ ζ_m.1 * Complex.exp (Complex.I * θ) = z.1})
    (fun ζ_m => isOpen_shortArc ζ_m.2 hr_arc)
    (fun z _ => mem_iUnion.mpr ⟨z, 0, by simpa using hr_arc, by simp⟩)
  let centersC : Finset ℂ := centers.image Subtype.val
  have hcenters_T : ∀ ζ ∈ centersC, ζ ∈ T := fun ζ hζ => by
    obtain ⟨ζ_m, _, rfl⟩ := Finset.mem_image.mp hζ; exact ζ_m.2
  have hcover : ∀ ζ ∈ T, ∃ ζ_m ∈ centersC, ∃ θ : ℝ, |θ| < r_arc ∧ ζ_m * Complex.exp (Complex.I * θ) = ζ :=
    fun ζ hζ => by
      obtain ⟨ζ_m, hζ_m, θ, hθ, heq⟩ := mem_iUnion₂.mp (hcov (mem_univ ⟨ζ, hζ⟩))
      exact ⟨ζ_m.1, Finset.mem_image_of_mem _ hζ_m, θ, hθ, heq⟩
  -- Construct recentered motion `F_rc`, `g_inv_rc`, `h_rc` for every `(ζ_m, θ)`.
  have hrc_ex : ∀ ζ_m : ℂ, ∀ θ : ℝ, ∃ triple : (Param p → ℂ → ℂ) × (ℂ → ℂ) × (Param p → ℂ → ℂ),
      (ζ_m ∈ T → θ ∈ Icc (-r_arc) r_arc →
        Bounded (4 * s₂) T_cov.K₁ triple.1 ∧
        (∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ x ∈ E,
          triple.1 t x = T_cov.F ζ_m (angleParam (θ : ℂ) + t) (triple.2.1 x)) ∧
        (∀ x ∈ E, triple.2.1 x ∈ E ∧ T_cov.F ζ_m (angleParam (θ : ℂ)) (triple.2.1 x) = x) ∧
        (∀ x ∈ E, triple.2.1 (T_cov.F ζ_m (angleParam (θ : ℂ)) x) = x) ∧
        (∀ x ∈ U, triple.2.1 x ∈ U) ∧ (∀ x ∈ T, triple.2.1 x ∈ T) ∧
        (∀ t ∈ ball (0 : Param p) (4 * s₂),
          C.G (paramZ (ζ_m * Complex.exp (Complex.I * θ)) t) (paramE t) = triple.1 t '' U) ∧
        (∀ t ∈ ball (0 : Param p) (4 * s₂), Function.Bijective (triple.2.2 t)) ∧
        (∀ y : ℂ, triple.2.2 0 y = y) ∧
        (∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ y₁ y₂ : ℂ,
          (1 / 9 : ℝ) * ‖y₁ - y₂‖ ≤ ‖triple.2.2 t y₁ - triple.2.2 t y₂‖ ∧
          ‖triple.2.2 t y₁ - triple.2.2 t y₂‖ ≤ 9 * ‖y₁ - y₂‖) ∧
        (∀ t ∈ ball (0 : Param p) (4 * s₂), ∀ x ∈ U,
          C.π (paramZ (ζ_m * Complex.exp (Complex.I * θ)) t) (paramE t) (triple.1 t x) =
            triple.2.2 t (C.π (ζ_m * Complex.exp (Complex.I * θ)) 0 x))) := fun ζ_m θ => by
    by_cases h : ζ_m ∈ T ∧ θ ∈ Icc (-r_arc) r_arc
    · obtain ⟨hζ_m, hθ⟩ := h
      let t₀ : Param p := angleParam (θ : ℂ)
      have ht₀_norm : ‖t₀‖ ≤ T_cov.s₁ / 2 := by
        dsimp only [t₀]; rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.mpr hθ).trans (by dsimp only [r_arc]; linarith [T_cov.hs₁])
      have ht₀_4s : t₀ ∈ ball (0 : Param p) (4 * T_cov.s₁) := mem_ball_zero_iff.mpr (by linarith [T_cov.hs₁])
      obtain ⟨G, g_inv, hG_bdd, _, hG_img, hG_def, hgi_r, hgi_l, hgi_U, hgi_T⟩ :=
        recenter_bounded_at (T_cov.hF ζ_m hζ_m) ht₀_norm (star_angleParam_real θ)
      have hadd_4s : ∀ t ∈ ball (0 : Param p) (4 * s₂), t₀ + t ∈ ball (0 : Param p) (4 * T_cov.s₁) := fun t ht =>
        mem_ball_zero_iff.mpr (by
          have ht' : ‖t‖ < 2 * T_cov.s₁ := by rw [← h4s₂]; exact mem_ball_zero_iff.mp ht
          calc ‖t₀ + t‖ ≤ ‖t₀‖ + ‖t‖ := norm_add_le _ _
            _ < T_cov.s₁ / 2 + 2 * T_cov.s₁ := add_lt_add_of_le_of_lt ht₀_norm ht'
            _ < 4 * T_cov.s₁ := by linarith [T_cov.hs₁])
      have hparam : ∀ t : Param p,
          paramZ ζ_m (t₀ + t) = paramZ (ζ_m * Complex.exp (Complex.I * θ)) t ∧ paramE (t₀ + t) = paramE t := fun t => by
        constructor
        · unfold paramZ; rw [Pi.add_apply, show t₀ 0 = (θ : ℂ) by simp [t₀, angleParam],
            mul_add, Complex.exp_add, ← mul_assoc]
        · ext i <;> simp [paramE, t₀, angleParam]
      let h_fn : Param p → ℂ → ℂ := fun t y => T_cov.h ζ_m (t₀ + t) (T_cov.invH ζ_m t₀ y)
      refine ⟨(G, g_inv, h_fn), fun _ _ => ⟨by rwa [h4s₂], fun t ht x hx => hG_def t (by rwa [← h4s₂]) x hx,
        hgi_r, hgi_l, hgi_U, hgi_T, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro t ht
        have := T_cov.hG_eq ζ_m hζ_m (t₀ + t) (hadd_4s t ht)
        rw [(hparam t).1, (hparam t).2] at this
        exact this.trans (hG_img t (by rwa [← h4s₂])).symm
      · intro t ht
        refine (T_cov.hh_bij ζ_m hζ_m (t₀ + t) (hadd_4s t ht)).comp ?_
        have hinv_bij : Function.Bijective (T_cov.invH ζ_m t₀) :=
          Function.bijective_iff_has_inverse.mpr ⟨T_cov.h ζ_m t₀,
            fun y => T_cov.h_invH hζ_m ht₀_4s y, fun y => T_cov.invH_h hζ_m ht₀_4s y⟩
        exact hinv_bij
      · intro y; dsimp only [h_fn]; rw [add_zero, T_cov.h_invH hζ_m ht₀_4s y]
      · intro t ht y₁ y₂
        dsimp only [h_fn]
        have h0 := T_cov.hh_lip ζ_m hζ_m t₀ ht₀_4s (T_cov.invH ζ_m t₀ y₁) (T_cov.invH ζ_m t₀ y₂)
        rw [T_cov.h_invH hζ_m ht₀_4s, T_cov.h_invH hζ_m ht₀_4s] at h0
        have h1 := T_cov.hh_lip ζ_m hζ_m (t₀ + t) (hadd_4s t ht) (T_cov.invH ζ_m t₀ y₁) (T_cov.invH ζ_m t₀ y₂)
        exact ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
      · intro t ht x hx
        dsimp only [h_fn]
        have hgi_xU : g_inv x ∈ U := hgi_U x hx
        have h1 := T_cov.hh_comm ζ_m hζ_m (t₀ + t) (hadd_4s t ht) (g_inv x) hgi_xU
        have h2 := T_cov.hh_comm ζ_m hζ_m t₀ ht₀_4s (g_inv x) hgi_xU
        rw [(hparam t).1, (hparam t).2] at h1
        have h0p := hparam 0
        rw [add_zero, paramZ_zero, show paramE (0 : Param p) = 0 by ext i <;> simp [paramE]] at h0p
        rw [h0p.1, h0p.2, (hgi_r x (ball_subset_closedBall hx)).2] at h2
        rw [hG_def t (by rwa [← h4s₂]) x (ball_subset_closedBall hx), h1]
        congr 1
        exact (T_cov.hh_bij ζ_m hζ_m t₀ ht₀_4s).1 (by rw [← h2, T_cov.h_invH hζ_m ht₀_4s])
    · exact ⟨(fun _ x => x, fun x => x, fun _ y => y), fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose triple htriple using hrc_ex
  let F_rc : ℂ → ℝ → Param p → ℂ → ℂ := fun ζ_m θ => (triple ζ_m θ).1
  let g_inv_rc : ℂ → ℝ → ℂ → ℂ := fun ζ_m θ => (triple ζ_m θ).2.1
  let h_rc : ℂ → ℝ → Param p → ℂ → ℂ := fun ζ_m θ => (triple ζ_m θ).2.2
  have hginv_cont : ∀ ζ_m ∈ centersC,
      ContinuousOn (fun q : ℝ × ℂ => g_inv_rc ζ_m q.1 q.2) (Icc (-r_arc) r_arc ×ˢ E) := fun ζ_m hζ_m =>
    inverse_angle_joint_cont (T_cov.hF ζ_m (hcenters_T ζ_m hζ_m))
      (by dsimp only [r_arc]; linarith [T_cov.hs₁])
      (fun θ hθ x hx => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.1 x hx)
  have hangle_eq : ∀ ζ_m ∈ centersC, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ x ∈ E,
      angleDeriv (F_rc ζ_m θ) 0 x = angleDeriv (T_cov.F ζ_m) (angleParam (θ : ℂ)) (g_inv_rc ζ_m θ x) :=
    fun ζ_m hζ_m θ hθ x hx => by
      have hspec := htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ
      have hev : (fun τ : ℂ => F_rc ζ_m θ (0 + angleParam τ) x) =ᶠ[𝓝 0]
          fun τ : ℂ => T_cov.F ζ_m (angleParam (θ : ℂ) + angleParam τ) (g_inv_rc ζ_m θ x) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 4 * s₂))] with τ hτ
        rw [zero_add]
        exact hspec.2.1 (angleParam τ) (mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)) x hx
      exact hev.deriv_eq
  have hangle_cont : ∀ ζ_m ∈ centersC,
      ContinuousOn (fun q : ℝ × ℂ => angleDeriv (F_rc ζ_m q.1) 0 q.2) (Icc (-r_arc) r_arc ×ˢ E) :=
    fun ζ_m hζ_m => by
      have h1 := (angleDeriv_props (T_cov.hF ζ_m (hcenters_T ζ_m hζ_m))).1
      have hcomp := h1.comp
        (((angleParam_diff.continuous.comp Complex.continuous_ofReal).comp continuous_fst).continuousOn.prodMk
          (hginv_cont ζ_m hζ_m))
        (fun q hq => ⟨mem_closedBall_zero_iff.mpr (by
          change ‖angleParam (p := p) (q.1 : ℂ)‖ ≤ T_cov.s₁ / 2
          rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_le.mpr hq.1).trans (by dsimp only [r_arc]; linarith [T_cov.hs₁])),
          ((htriple ζ_m q.1 (hcenters_T ζ_m hζ_m) hq.1).2.2.1 q.2 hq.2).1⟩)
      exact hcomp.congr fun q hq => hangle_eq ζ_m hζ_m q.1 hq.1 q.2 hq.2
  -- Uniform horoball bounds.
  obtain ⟨r_inj, c_sep, c_bd, C_63, H_max, hr_inj, hr_inj_le, hc_sep, hc_bd, hC_63, hH_max,
    _, hhoroball⟩ := uniform_horoball_constants C hp hsep hc
  -- Uniform eq. (6.5) bounds on the finite union of compact intervals `Icc (-r_arc) r_arc`.
  have hq_cont : ∀ ζ_m ∈ centersC,
      ContinuousOn (fun θ : ℝ =>
        let ζ := ζ_m * Complex.exp (Complex.I * θ)
        ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ)
        (Icc (-r_arc) r_arc) := fun ζ_m hζ_m => by
    have hζ_c : Continuous (fun θ : ℝ => ζ_m * Complex.exp (Complex.I * θ)) := by fun_prop
    have hζ_T : ∀ θ : ℝ, ζ_m * Complex.exp (Complex.I * θ) ∈ T := fun θ =>
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_mul, mem_sphere_zero_iff_norm.mp (hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
        simp [Complex.mul_re])
    have hopen_ann : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hsub_ann : ∀ θ : ℝ, ζ_m * Complex.exp (Complex.I * θ) ∈ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R} := fun θ => by
      have hn := mem_sphere_zero_iff_norm.mp (hζ_T θ); exact ⟨by linarith, by linarith⟩
    have hw_c : Continuous (fun θ : ℝ => w_ext (ζ_m * Complex.exp (Complex.I * θ))) :=
      hw_d.continuousOn.comp_continuous hζ_c hsub_ann
    have hdw_c : Continuous (fun θ : ℝ => deriv w_ext (ζ_m * Complex.exp (Complex.I * θ))) :=
      ((hw_d.analyticOnNhd hopen_ann).deriv.differentiableOn.continuousOn).comp_continuous hζ_c hsub_ann
    have hw_ne : ∀ θ : ℝ, w_ext (ζ_m * Complex.exp (Complex.I * θ)) ≠ 0 := fun θ =>
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (hw_T _ (hζ_T θ))]; norm_num)
    have hF_c : ContinuousOn (fun θ : ℝ => angleDeriv (F_rc ζ_m θ) 0 (w_ext (ζ_m * Complex.exp (Complex.I * θ))))
        (Icc (-r_arc) r_arc) :=
      (hangle_cont ζ_m hζ_m).comp (continuous_id.prodMk hw_c).continuousOn
        fun θ hθ => ⟨hθ, sphere_subset_closedBall (hw_T _ (hζ_T θ))⟩
    exact (((hζ_c.continuousOn.mul hdw_c.continuousOn).div hw_c.continuousOn fun θ _ => hw_ne θ).add
      ((continuousOn_const.mul hF_c).div hw_c.continuousOn fun θ _ => hw_ne θ))
  have h65_each : ∀ ζ_m ∈ centersC, ∃ c C_u : ℝ, 0 < c ∧ c ≤ C_u ∧
      ∀ θ ∈ Icc (-r_arc) r_arc,
        let ζ := ζ_m * Complex.exp (Complex.I * θ)
        let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ
        q.im = 0 ∧ c ≤ q.re ∧ q.re ≤ C_u := fun ζ_m hζ_m => by
    have hne : (Icc (-r_arc) r_arc).Nonempty := ⟨0, by linarith, by linarith⟩
    have hc_re : ContinuousOn (fun θ : ℝ =>
        let ζ := ζ_m * Complex.exp (Complex.I * θ)
        (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ).re)
        (Icc (-r_arc) r_arc) := Complex.continuous_re.comp_continuousOn (hq_cont ζ_m hζ_m)
    obtain ⟨θ_min, hθ_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc_re
    obtain ⟨θ_max, hθ_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc_re
    have hpt : ∀ θ ∈ Icc (-r_arc) r_arc,
        let ζ := ζ_m * Complex.exp (Complex.I * θ)
        let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ
        q.im = 0 ∧ 0 < q.re := fun θ hθ => by
      have hspec := htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ
      have hζ_T : ζ_m * Complex.exp (Complex.I * θ) ∈ T := mem_sphere_zero_iff_norm.mpr (by
        rw [norm_mul, mem_sphere_zero_iff_norm.mp (hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
        simp [Complex.mul_re])
      exact transverse_pointwise C hspec.1 hζ_T hspec.2.2.2.2.2.2.1 hr₁ hr₁_lt hR hw_d hw_eq
        (fun z hz _ => hw_T z hz)
    refine ⟨_, _, (hpt θ_min hθ_min).2, hmin hθ_max, fun θ hθ =>
      ⟨(hpt θ hθ).1, hmin hθ, hmax hθ⟩⟩
  have hCne : centersC.Nonempty := by
    obtain ⟨ζ_m, hζ_m, _⟩ := hcover 1 (mem_sphere_zero_iff_norm.mpr norm_one); exact ⟨ζ_m, hζ_m⟩
  let c_65 : ℝ := (centersC.attach.image fun m => (h65_each m.1 m.2).choose).min' (hCne.attach.image _)
  let C_65 : ℝ := (centersC.attach.image fun m => (h65_each m.1 m.2).choose_spec.choose).max' (hCne.attach.image _)
  have hc_65 : 0 < c_65 := by
    change 0 < (centersC.attach.image _).min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact (h65_each m.1 m.2).choose_spec.choose_spec.1
  have h65 : ∀ ζ_m ∈ centersC, ∀ θ ∈ Icc (-r_arc) r_arc,
      let ζ := ζ_m * Complex.exp (Complex.I * θ)
      let q := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ
      q.im = 0 ∧ c_65 ≤ q.re ∧ q.re ≤ C_65 := fun ζ_m hζ_m θ hθ => by
    have hs := (h65_each ζ_m hζ_m).choose_spec.choose_spec.2.2 θ hθ
    exact ⟨hs.1, (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨ζ_m, hζ_m⟩))).trans hs.2.1,
      hs.2.2.trans (Finset.le_max' (centersC.attach.image fun m => (h65_each m.1 m.2).choose_spec.choose)
        _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨ζ_m, hζ_m⟩)))⟩
  have hC_65 : c_65 ≤ C_65 := by
    obtain ⟨ζ_m, hζ_m⟩ := hCne
    have h := h65 ζ_m hζ_m 0 ⟨by linarith, by linarith⟩; linarith [h.2.1, h.2.2]
  -- Uniform `δ_ang > 0` by uniform continuity of `(θ, ξ) ↦ I * angleDeriv (F_rc ζ_m θ) 0 ξ / ξ` on `Icc × T`.
  have hδ_each : ∀ ζ_m ∈ centersC, ∃ δ > 0,
      ∀ θ ∈ Icc (-r_arc) r_arc, ∀ ξ ∈ T,
        let ζ := ζ_m * Complex.exp (Complex.I * θ)
        ‖ξ - w_ext ζ‖ ≤ δ →
        ‖Complex.I * angleDeriv (F_rc ζ_m θ) 0 ξ / ξ -
          Complex.I * angleDeriv (F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ‖ ≤ c_65 / 2 := fun ζ_m hζ_m => by
    have hcomp : IsCompact (Icc (-r_arc) r_arc ×ˢ T) := isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)
    have hc : ContinuousOn (fun q : ℝ × ℂ => Complex.I * angleDeriv (F_rc ζ_m q.1) 0 q.2 / q.2)
        (Icc (-r_arc) r_arc ×ˢ T) :=
      (continuousOn_const.mul ((hangle_cont ζ_m hζ_m).mono (prod_mono Subset.rfl sphere_subset_closedBall))).div
        continuousOn_snd fun q hq => norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hq.2]; norm_num)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hc)
      (c_65 / 2) (half_pos hc_65)
    refine ⟨δ / 2, half_pos hδ, fun θ hθ ξ hξ hd => ?_⟩
    have hζ_T : ζ_m * Complex.exp (Complex.I * θ) ∈ T := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, mem_sphere_zero_iff_norm.mp (hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
      simp [Complex.mul_re])
    have hpd : dist (θ, ξ) (θ, w_ext (ζ_m * Complex.exp (Complex.I * θ))) < δ := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hδ], by rw [dist_eq_norm]; linarith⟩
    have hres := hδ' (θ, ξ) ⟨hθ, hξ⟩
      (θ, w_ext (ζ_m * Complex.exp (Complex.I * θ))) ⟨hθ, hw_T _ hζ_T⟩ hpd
    simpa [dist_eq_norm] using hres.le
  let δ_ang : ℝ := (centersC.attach.image fun m => (hδ_each m.1 m.2).choose).min' (hCne.attach.image _)
  have hδ_ang : 0 < δ_ang := by
    change 0 < (centersC.attach.image _).min' _; rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact (hδ_each m.1 m.2).choose_spec.1
  have h65_perturb : ∀ ζ_m ∈ centersC, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ ξ ∈ T,
      let ζ := ζ_m * Complex.exp (Complex.I * θ)
      ‖ξ - w_ext ζ‖ ≤ δ_ang →
      let q_re := (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (F_rc ζ_m θ) 0 ξ / ξ).re
      c_65 / 2 ≤ q_re ∧ q_re ≤ 2 * C_65 := fun ζ_m hζ_m θ hθ ξ hξ hd => by
    have hle : δ_ang ≤ (hδ_each ζ_m hζ_m).choose :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨ζ_m, hζ_m⟩))
    have hdiff := (hδ_each ζ_m hζ_m).choose_spec.2 θ hθ ξ hξ (hd.trans hle)
    have hbase := h65 ζ_m hζ_m θ hθ
    have hre := (Complex.abs_re_le_norm _).trans hdiff
    simp only [Complex.sub_re] at hre
    have hre' := abs_le.mp hre
    simp only [Complex.add_re] at hbase ⊢
    constructor <;> linarith [hbase.2.1, hbase.2.2]
  -- Uniform eq. (6.6) via standalone `depth_estimate_of_transverse`.
  obtain ⟨δ_w, M_w, hδ_w, hM_w, hw_tay, _⟩ := holo_annulus_taylor_bound hr₁_lt hR hw_d
  let C_T : ℝ := M_w + (4 * T_cov.K₁ / s₂ ^ 2) * 4 + (T_cov.K₁ / s₂) * 2
  have hC_T : 0 < C_T := by have := T_cov.hK₁; positivity
  let c_min66 : ℝ := c_65 / 2
  let K_eff66 : ℝ := 2 * T_cov.K₁ ^ 2 / c_min66 ^ 2
  have hK_eff66 : 0 < K_eff66 := by have := T_cov.hK₁; positivity
  have hlog_small_ex : ∃ d_L : ℝ, 0 < d_L ∧ ∀ d : ℝ, 0 < d → d ≤ d_L →
      (2 * d / s₂) * Real.log (K_eff66 * (1 / d) ^ 2) ≤ min (1 / 2) (c_65 / (32 * C_65)) := by
    have h_log0 : Tendsto (fun x : ℝ => x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
        have := Real.continuous_mul_log.tendsto 0; rwa [zero_mul] at this
      have h : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := hc.mono_left nhdsWithin_le_nhds
      have hneg : Tendsto (fun x : ℝ => -(x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using h.neg
      exact hneg.congr fun x => by simp [one_div, Real.log_inv]
    let C1 := (2 / s₂) * Real.log K_eff66
    let C2 := (2 / s₂) * (2 : ℝ)
    have ht : Tendsto (fun d : ℝ => C1 * d + C2 * (d * Real.log (1 / d))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.continuousWithinAt (s := Ioi 0)).tendsto.const_mul C1).add (h_log0.const_mul C2)
    have hpos_m : 0 < min (1 / 2 : ℝ) (c_65 / (32 * C_65)) :=
      lt_min (by norm_num) (div_pos hc_65 (by linarith))
    obtain ⟨d_L, hd_L, hd_L'⟩ := Metric.mem_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hpos_m))
    refine ⟨d_L / 2, half_pos hd_L, fun d hd hle => ?_⟩
    have hmem : d ∈ ball (0 : ℝ) d_L ∩ Ioi 0 :=
      ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hd.le]; linarith, hd⟩
    have hlt := hd_L' hmem
    rw [Real.log_mul hK_eff66.ne' (pow_pos (div_pos one_pos hd) _).ne',
      Real.log_pow]
    calc (2 * d / s₂) * (Real.log K_eff66 + ((2 : ℕ) : ℝ) * Real.log (1 / d))
        = C1 * d + C2 * (d * Real.log (1 / d)) := by dsimp only [C1, C2]; push_cast; ring
      _ ≤ min (1 / 2) (c_65 / (32 * C_65)) := hlt.le
  obtain ⟨d_L, hd_L, hd_L'⟩ := hlog_small_ex
  let d₀ : ℝ := min (min (min ((1 - r₁) / 2) (s₂ / 16)) (min δ_w (1 / 4)))
    (min (min d_L (c_65 / (8 * C_T))) (c_65 / (8 * C_65 ^ 2 + 1)))
  have hd₀ : 0 < d₀ := lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min hδ_w (by norm_num)))
    (lt_min (lt_min hd_L (by positivity)) (by positivity))
  have hd₀_r₁ : d₀ < 1 - r₁ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hd₀_s₂ : d₀ < s₂ / 8 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hd₀_δw : d₀ ≤ δ_w := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₀_q : d₀ ≤ 1 / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd₀_dL : d₀ ≤ d_L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd₀_CT : d₀ ≤ c_65 / (8 * C_T) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd₀_C65 : d₀ ≤ c_65 / (8 * C_65 ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let c_66 : ℝ := c_65 / 2
  let C_66 : ℝ := 3 * C_65
  have h66 : ∀ ζ_m ∈ centersC, ∀ θ ∈ Icc (-r_arc) r_arc, ∀ d : ℝ, 0 < d → d ≤ d₀ →
      let ζ := ζ_m * Complex.exp (Complex.I * θ)
      let z := ((1 - d : ℝ) : ℂ) * ζ
      ∃ x ∈ U, F_rc ζ_m θ (angleParam (angleOf ζ z)) x = w_ext z ∧
        c_66 * d ≤ 1 - ‖x‖ ∧ 1 - ‖x‖ ≤ C_66 * d ∧ ‖x - w_ext ζ‖ ≤ C_66 * d := by
    intro ζ_m hζ_m θ hθ d hd hd_le ζ z
    have hspec := htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ
    have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
      dsimp only [ζ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (hcenters_T ζ_m hζ_m), one_mul, Complex.norm_exp]
      simp [Complex.mul_re])
    exact depth_estimate_of_transverse C hspec.1 hs₂ T_cov.hK₁.le hr₁ hζ_T
      hspec.2.2.2.2.2.2.1 hw_eq hw_T hc_65 hC_65 (h65 ζ_m hζ_m θ hθ)
      (hw_tay ζ hζ_T) hM_w hd₀_r₁ hd₀_s₂ hd₀_δw hd₀_q hd₀_CT hd₀_C65
      (fun d' hd' hle' => hd_L' d' hd' (hle'.trans hd₀_dL)) hd hd_le
  exact ⟨{
    centers := centersC
    hcenters_T := hcenters_T
    r_arc := r_arc
    hr_arc := hr_arc
    hcover := hcover
    s₂ := s₂
    hs₂ := hs₂
    K₂ := T_cov.K₁
    hK₂ := T_cov.hK₁
    F_rc := F_rc
    g_inv_rc := g_inv_rc
    h_rc := h_rc
    hF_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).1
    hF_rc_eq := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.1
    hginv_spec := fun ζ_m hζ_m θ hθ =>
      ⟨(htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.1,
       (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.1,
       (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.1,
       (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.1⟩
    hginv_cont := hginv_cont
    hG_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.2.1
    hh_bij_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.2.2.1
    hh_zero_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.2.2.2.1
    hh_lip_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.2.2.2.2.1
    hh_comm_rc := fun ζ_m hζ_m θ hθ => (htriple ζ_m θ (hcenters_T ζ_m hζ_m) hθ).2.2.2.2.2.2.2.2.2.2
    hangle_cont := hangle_cont
    r_inj := r_inj
    c_sep := c_sep
    c_bd := c_bd
    C_63 := C_63
    H_max := H_max
    hr_inj := hr_inj
    hr_inj_le := hr_inj_le
    hc_sep := hc_sep
    hc_bd := hc_bd
    hC_63 := hC_63
    hH_max := hH_max
    hhoroball := hhoroball
    C_64 := (1 + 4 * H_max ^ 2) / s₂
    K_64 := max (T_cov.K₁ * Real.sqrt (1 + 4 * H_max ^ 2) / 2) 3
    hC_64 := by positivity
    hK_64 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    c_65 := c_65
    C_65 := C_65
    δ_ang := δ_ang
    hc_65 := hc_65
    hC_65 := hC_65
    hδ_ang := hδ_ang
    h65 := h65
    h65_perturb := h65_perturb
    d₀ := d₀
    c_66 := c_66
    C_66 := C_66
    hd₀ := hd₀
    hd₀_lt_r₁ := hd₀_r₁
    hd₀_lt_s₂ := by linarith [hd₀_s₂]
    hc_66 := by dsimp only [c_66]; linarith
    hC_66 := by dsimp only [c_66, C_66]; linarith
    h66 := h66
  }⟩

end Boundary12

