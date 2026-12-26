module

public import DegreeTools.WienerAlgebra
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Wiener–Hopf factorization (eq. 5.1), analytic substitution, and Lemma 5.1

Builds on `DegreeTools.WienerAlgebra` to prove:
1. `winding_eq_int`: logarithmic derivative integral around a circle is an integer.
2. `wiener_hopf_factor`: `M = z^k M_- M_+` on an annulus `r₁ < ‖z‖ < r₂`, with `WienerSeq`
   inverses, reality preservation, and `‖a ζ‖ = ‖a_+ ζ‖` on `T`.
3. `wiener_taylor_expand`: analytic substitution `W(z, f(z) + u) = w(z) + M(z) u + R(u)`
   in `WienerSeq` with quadratic norm and Lipschitz remainder bounds.
4. `wiener_matching` (**Lemma 5.1**): implicit-function matching via
   `ContractingWith.exists_fixedPoint'`, preserving reality and giving `‖q_-‖_r = O(t^2)`
   for linear variations `w₀ = w + t a h + O(t^2)`.
-/

@[expose] public section
noncomputable section

open Complex Metric Set Filter
open scoped ComplexConjugate Topology ENNReal

namespace WienerAlgebra

/-! ### 1. Winding number and Wiener–Hopf factorization (eq. 5.1) -/

/-- The logarithmic derivative integral `(2πi)⁻¹ ∮_{|w|=r} M'(w)/M(w) dw` is an integer. -/
theorem winding_eq_int {r₁ r₂ r : ℝ} {M : ℂ → ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hM_d : DifferentiableOn ℂ M {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hM_ne : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → M w ≠ 0) :
    ∃ k : ℤ, (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), deriv M w / M w) = k := by
  have hr : 0 < r := hr₁.trans h1
  have hopen : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let γ : ℝ → ℂ := fun θ => M (circleMap 0 r θ)
  let γ' : ℝ → ℂ := fun θ => deriv (circleMap 0 r) θ * deriv M (circleMap 0 r θ)
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun θ => by
    have hn : ‖circleMap 0 r θ‖ = r := by
      rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by linarith [hn], by linarith [hn]⟩
  have hγ_d : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ => by
    have hcm : HasDerivAt (circleMap 0 r) (deriv (circleMap 0 r) θ) θ := by
      rw [deriv_circleMap]; exact hasDerivAt_circleMap 0 r θ
    have hs := (hM_d.differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt.scomp θ hcm
    rw [smul_eq_mul] at hs
    exact hs
  have hγ_ne : ∀ θ : ℝ, γ θ ≠ 0 := fun θ => hM_ne _ (hmem θ).1 (hmem θ).2
  have hγ'_cont : Continuous (fun θ => γ' θ / γ θ) := by
    have hc1 : Continuous (fun θ => deriv (circleMap 0 r) θ) := by
      simp_rw [deriv_circleMap]; fun_prop
    have hc2 : Continuous (fun θ => deriv M (circleMap 0 r θ)) :=
      ((hM_d.analyticOnNhd hopen).deriv.continuousOn).comp_continuous (continuous_circleMap 0 r) hmem
    have hc3 : Continuous γ :=
      hM_d.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
    exact (hc1.mul hc2).div hc3 hγ_ne
  let L : ℝ → ℂ := fun θ => ∫ s in (0 : ℝ)..θ, γ' s / γ s
  have hL_d : ∀ θ : ℝ, HasDerivAt L (γ' θ / γ θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hγ'_cont.intervalIntegrable 0 θ)
      (hγ'_cont.stronglyMeasurableAtFilter _ _) hγ'_cont.continuousAt
  have hconst_d : ∀ θ : ℝ, HasDerivAt (fun s => γ s * exp (-L s)) 0 θ := fun θ => by
    have h := (hγ_d θ).mul ((hL_d θ).neg.cexp)
    convert h using 1
    have := hγ_ne θ; field_simp [this]; ring
  have hconst : γ (2 * Real.pi) * exp (-L (2 * Real.pi)) = γ 0 * exp (-L 0) :=
    is_const_of_deriv_eq_zero (fun θ => (hconst_d θ).differentiableAt)
      (fun θ => (hconst_d θ).deriv) (2 * Real.pi) 0
  have hper : γ (2 * Real.pi) = γ 0 := by
    dsimp only [γ]; rw [show 2 * Real.pi = 0 + 2 * Real.pi by ring, periodic_circleMap]
  rw [hper, show L 0 = 0 by simp [L], neg_zero, exp_zero, mul_one] at hconst
  have hexp1 : exp (L (2 * Real.pi)) = 1 := by
    have h := mul_left_cancel₀ (hγ_ne 0) (show γ 0 * exp (-L (2 * Real.pi)) = γ 0 * 1 by simpa using hconst)
    rwa [Complex.exp_neg, inv_eq_one] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  refine ⟨k, ?_⟩
  have hL_eq : L (2 * Real.pi) = ∮ w in C(0, r), deriv M w / M w := by
    dsimp only [L, circleIntegral, γ', γ]; congr 1; ext θ; simp [smul_eq_mul, mul_div_assoc]
  rw [← hL_eq, hk]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_comm (k : ℂ), inv_mul_cancel_left₀ hpi]

/-- **Wiener–Hopf factorization (eq. 5.1)** on an annulus `r₁ < ‖z‖ < r₂`:
`M(z) = z^k * M_neg(z) * M_pos(z)` with `M_pos` holomorphic and nonvanishing on `ball 0 r₂`,
`M_neg` holomorphic and nonvanishing on `{z | r₁ < ‖z‖}` with `M_neg(∞) = 1`, and preserving reality. -/
theorem wiener_hopf_factor {r₁ r₂ r : ℝ} {M : ℂ → ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hM_d : DifferentiableOn ℂ M {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hM_ne : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → M w ≠ 0) :
    ∃ (k : ℤ) (M_neg M_pos : ℂ → ℂ),
      (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), deriv M w / M w) = k ∧
      DifferentiableOn ℂ M_pos (ball 0 r₂) ∧
      (∀ z ∈ ball 0 r₂, M_pos z ≠ 0) ∧
      DifferentiableOn ℂ M_neg {z : ℂ | r₁ < ‖z‖} ∧
      (∀ z : ℂ, r₁ < ‖z‖ → M_neg z ≠ 0) ∧
      Tendsto M_neg (Bornology.cobounded ℂ) (𝓝 1) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k * M_neg z * M_pos z) ∧
      ((∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M (conj z) = conj (M z)) →
        (∀ z ∈ ball 0 r₂, M_pos (conj z) = conj (M_pos z)) ∧
        (∀ z : ℂ, r₁ < ‖z‖ → M_neg (conj z) = conj (M_neg z))) := by
  obtain ⟨k, hk⟩ := winding_eq_int hr₁ h1 h2 hM_d hM_ne
  let N : ℂ → ℂ := fun z => z ^ (-k) * M z
  have hr_pos : 0 < r := hr₁.trans h1
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hopen : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hN_d : DifferentiableOn ℂ N {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-k)) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} from
      fun w hw => (hasDerivAt_zpow (-k) w (Or.inl (norm_pos_iff.mp (hr₁.trans hw.1)))).differentiableAt.differentiableWithinAt).mul hM_d
  have hN_ne : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → N w ≠ 0 := fun w hlo hhi =>
    mul_ne_zero (zpow_ne_zero _ (norm_pos_iff.mp (hr₁.trans hlo))) (hM_ne w hlo hhi)
  let q : ℂ → ℂ := fun z => deriv N z / N z
  have hq_d : DifferentiableOn ℂ q {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    ((hN_d.analyticOnNhd hopen).deriv.differentiableOn).div hN_d (fun w hw => hN_ne w hw.1 hw.2)
  have hq_m1 : laurentCoeff r q (-1) = 0 := by
    have hq_eq : ∀ w ∈ sphere (0 : ℂ) r, q w = -(k : ℂ) * w⁻¹ + deriv M w / M w := fun w hw => by
      have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hw_mem : w ∈ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := ⟨hwn.symm ▸ h1, hwn ▸ h2⟩
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (hr₁.trans hw_mem.1)
      have hder : HasDerivAt N ((-k : ℂ) * w ^ (-k - 1) * M w + w ^ (-k) * deriv M w) w := by
        have hd1 : HasDerivAt (fun z : ℂ => z ^ (-k)) ((-k : ℂ) * w ^ (-k - 1)) w := by
          simpa [Int.cast_neg] using hasDerivAt_zpow (-k) w (Or.inl hw_ne)
        exact hd1.mul (hM_d.differentiableAt (hopen.mem_nhds hw_mem)).hasDerivAt
      dsimp only [q, N]; rw [hder.deriv]
      have hmw := hM_ne w hw_mem.1 hw_mem.2
      have hwp := zpow_ne_zero (-k) hw_ne
      rw [show w ^ (-k - 1) = w ^ (-k) * w⁻¹ by rw [zpow_sub₀ hw_ne, zpow_one, div_eq_mul_inv]]
      field_simp [hmw, hwp, hw_ne]
    dsimp only [laurentCoeff]
    have hcongr : (∮ w in C(0, r), w ^ (-(-1 : ℤ) - 1) * q w) =
        ∮ w in C(0, r), (-(k : ℂ) * w⁻¹ + deriv M w / M w) :=
      circleIntegral.integral_congr hr_pos.le fun w hw => by
        simp [hq_eq w hw]
    rw [hcongr]
    have hci1 : CircleIntegrable (fun w : ℂ => -(k : ℂ) * w⁻¹) 0 r :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun w hw =>
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_pos.ne'))).circleIntegrable hr_pos.le
    have hci2 : CircleIntegrable (fun w : ℂ => deriv M w / M w) 0 r :=
      (((hM_d.analyticOnNhd hopen).deriv.continuousOn.div hM_d.continuousOn
        fun w hw => hM_ne w hw.1 hw.2).mono fun w hw => by
          have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
          exact ⟨hwn.symm ▸ h1, hwn ▸ h2⟩).circleIntegrable hr_pos.le
    rw [circleIntegral.integral_add hci1 hci2, circleIntegral.integral_const_mul]
    have hinv : (∮ w in C(0, r), w⁻¹) = 2 * Real.pi * I := by
      have := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (c := (0 : ℂ)) (w := (0 : ℂ)) (R := r)
        (s := ∅) countable_empty (mem_ball_self hr_pos) (f := fun _ : ℂ => (1 : ℂ))
        continuousOn_const (fun _ _ => differentiableAt_const 1)
      simpa [smul_eq_mul] using this
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hinv_k : (2 * (Real.pi : ℂ) * I)⁻¹ * (-(k : ℂ) * (2 * Real.pi * I)) = -(k : ℂ) := by
      rw [mul_comm (-(k : ℂ)), inv_mul_cancel_left₀ hpi]
    rw [hinv, mul_add, hinv_k, hk]
    ring
  let b : ℤ → ℂ := fun m => laurentCoeff r q m * (r : ℂ) ^ (-m)
  let ℓ_pos : ℂ → ℂ := fun z => ∑' n : ℕ, (b n / ((n : ℂ) + 1)) * z ^ (n + 1)
  let g_neg : ℂ → ℂ := fun w => ∑' n : ℕ, (b (-(n : ℤ) - 2) / (-(n : ℂ) - 1)) * w ^ (n + 1)
  let ℓ_neg : ℂ → ℂ := fun z => g_neg z⁻¹
  have hb_pos_bd : ∀ s : ℝ, r₁ < s → s < r₂ → ∃ B ≥ 0, ∀ n : ℕ, ‖b n‖ ≤ B / s ^ n := fun s hs1 hs2 => by
    let s₁ := (r₁ + r) / 2
    let s' := if r < s then s else (r + r₂) / 2
    have hs'_gt : r < s' := by dsimp only [s']; split_ifs with h <;> linarith
    have hs'_lt : s' < r₂ := by dsimp only [s']; split_ifs with h <;> linarith
    have hK' : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s'} :=
      (isCompact_closedBall (0 : ℂ) s').of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    obtain ⟨B', hB'⟩ := hK'.exists_bound_of_continuousOn
      (hq_d.continuousOn.mono fun w hw => ⟨by dsimp only [s₁] at *; linarith [hw.1], hw.2.trans_lt hs'_lt⟩)
    refine ⟨max B' 0, le_max_right _ _, fun n => ?_⟩
    have hpos := (laurentCoeff_bounds hr₁ (by dsimp only [s₁]; linarith) (by dsimp only [s₁]; linarith)
      hs'_gt hs'_lt (le_max_right B' 0) hq_d (fun w a c => (hB' w ⟨a, c⟩).trans (le_max_left _ _))).1 n
    dsimp only [b]; rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hss' : s ≤ s' := by dsimp only [s']; split_ifs with h <;> linarith
    have h1' : ‖laurentCoeff r q n‖ * (r ^ n)⁻¹ ≤ max B' 0 / s' ^ n := by
      calc ‖laurentCoeff r q n‖ * (r ^ n)⁻¹
          ≤ (max B' 0 * (r / s') ^ n) * (r ^ n)⁻¹ := by gcongr
        _ = max B' 0 / s' ^ n := by
            rw [div_pow]; field_simp [(pow_pos hr_pos n).ne', (pow_pos (hr_pos.trans hs'_gt) n).ne']
    exact h1'.trans (div_le_div_of_nonneg_left (le_max_right _ _) (pow_pos (hr₁.trans hs1) n)
      (pow_le_pow_left₀ (hr₁.trans hs1).le hss' n))
  have hb_neg_bd : ∀ s : ℝ, r₁ < s → s < r₂ → ∃ B ≥ 0, ∀ n : ℕ, ‖b (-(n : ℤ) - 2)‖ ≤ B * s ^ (n + 2) :=
    fun s hs1 hs2 => by
      let s' := if s < r then s else (r₁ + r) / 2
      have hs'_gt : r₁ < s' := by dsimp only [s']; split_ifs with h <;> linarith
      have hs'_lt : s' < r := by dsimp only [s']; split_ifs with h <;> linarith
      let s₂ := (r + r₂) / 2
      have hK' : IsCompact {w : ℂ | s' ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
        (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨B', hB'⟩ := hK'.exists_bound_of_continuousOn
        (hq_d.continuousOn.mono fun w hw => ⟨hs'_gt.trans_le hw.1, hw.2.trans_lt (by dsimp only [s₂]; linarith)⟩)
      refine ⟨max B' 0, le_max_right _ _, fun n => ?_⟩
      have hneg := (laurentCoeff_bounds hr₁ hs'_gt hs'_lt (by dsimp only [s₂]; linarith)
        (by dsimp only [s₂]; linarith) (le_max_right B' 0) hq_d
        (fun w a c => (hB' w ⟨a, c⟩).trans (le_max_left _ _))).2.1 (n + 1)
      rw [show -((n + 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 2 by push_cast; ring] at hneg
      dsimp only [b]; rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hs's : s' ≤ s := by dsimp only [s']; split_ifs with h <;> linarith
      have hs'_nn : 0 ≤ s' := (hr₁.trans hs'_gt).le
      calc ‖laurentCoeff r q (-(n : ℤ) - 2)‖ * r ^ (-(-(n : ℤ) - 2))
          ≤ (max B' 0 * (s' / r) ^ (n + 2)) * r ^ (n + 2) := by
            rw [show -(-(n : ℤ) - 2) = ((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
            exact mul_le_mul_of_nonneg_right hneg (pow_pos hr_pos (n + 2)).le
        _ = max B' 0 * s' ^ (n + 2) := by rw [div_pow]; field_simp [(pow_pos hr_pos (n + 2)).ne']
        _ ≤ max B' 0 * s ^ (n + 2) := by gcongr
  have hℓ_pos_has : ∀ z ∈ ball (0 : ℂ) r₂, HasDerivAt ℓ_pos (∑' n : ℕ, b n * z ^ n) z := fun z hz => by
    let s := (‖z‖ + r₂) / 2
    let t := (s + r₂) / 2
    have hzs : ‖z‖ < s := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
    have hs_lt : s < r₂ := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
    have hst : s < t := by dsimp only [t]; linarith
    have htr : t < r₂ := by dsimp only [t]; linarith
    have hs_pos : 0 < s := (norm_nonneg z).trans_lt hzs
    have ht_pos : 0 < t := hs_pos.trans hst
    have htr1 : r₁ < (max r₁ t + r₂) / 2 := by
      have ha : r₁ ≤ max r₁ t := le_max_left _ _
      have hb : max r₁ t < r₂ := max_lt (h1.trans h2) htr
      linarith
    let t' := (max r₁ t + r₂) / 2
    have htt' : t < t' := by
      have ha : t ≤ max r₁ t := le_max_right _ _
      have hb : max r₁ t < r₂ := max_lt (h1.trans h2) htr
      dsimp only [t']; linarith
    have ht'_lt : t' < r₂ := by
      have hb : max r₁ t < r₂ := max_lt (h1.trans h2) htr
      dsimp only [t']; linarith
    obtain ⟨B, hB_nn, hB⟩ := hb_pos_bd t' htr1 ht'_lt
    have hq_lt : s / t' < 1 := (div_lt_one (ht_pos.trans htt')).mpr (hst.trans htt')
    have hq_nn : 0 ≤ s / t' := div_nonneg hs_pos.le (ht_pos.trans htt').le
    have hu_pos : Summable (fun n : ℕ => B * (s / t') ^ n) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left B
    have hsum_z : Summable (fun n : ℕ => (b n / ((n : ℂ) + 1)) * z ^ (n + 1)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_div, norm_pow]
        have hge1 : 1 ≤ ‖(n : ℂ) + 1‖ := by
          rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos n
        calc ‖b n‖ / ‖(n : ℂ) + 1‖ * ‖z‖ ^ (n + 1)
            ≤ ‖b n‖ * s ^ (n + 1) :=
              mul_le_mul (div_le_self (norm_nonneg _) hge1)
                (pow_le_pow_left₀ (norm_nonneg _) hzs.le _) (by positivity) (norm_nonneg _)
          _ ≤ (B / t' ^ n) * s ^ (n + 1) :=
              mul_le_mul_of_nonneg_right (hB n) (pow_nonneg hs_pos.le (n + 1))
          _ = (B * s) * (s / t') ^ n := by
              rw [pow_succ', div_pow s t' n]
              ring)
        ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left (B * s)))
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) w => (b n / ((n : ℂ) + 1)) * w ^ (n + 1))
      (g' := fun (n : ℕ) w => b n * w ^ n)
      hu_pos isOpen_ball (convex_ball 0 s).isPreconnected
      (fun n w _ => by
        have h := (hasDerivAt_pow (n + 1) w).const_mul (b n / ((n : ℂ) + 1))
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hval : b n / ((n : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) * w ^ (n + 1 - 1)) = b n * w ^ n := by
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hne]
        rw [hval] at h; exact h)
      (fun n w hw => by
        rw [norm_mul, norm_pow]
        calc ‖b n‖ * ‖w‖ ^ n
            ≤ (B / t' ^ n) * s ^ n :=
              mul_le_mul (hB n) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le _)
                (by positivity) (div_nonneg hB_nn (pow_pos (ht_pos.trans htt') n).le)
          _ = B * (s / t') ^ n := by
              rw [div_pow s t' n]
              ring)
      (mem_ball_zero_iff.mpr hzs) hsum_z (mem_ball_zero_iff.mpr hzs)
  have hg_neg_has : ∀ w ∈ ball (0 : ℂ) (1 / r₁),
      HasDerivAt g_neg (∑' n : ℕ, -(b (-(n : ℤ) - 2)) * w ^ n) w := fun w hw => by
    let u := (‖w‖ + 1 / r₁) / 2
    have hwu : ‖w‖ < u := by dsimp only [u]; linarith [mem_ball_zero_iff.mp hw]
    have hu_lt : u < 1 / r₁ := by dsimp only [u]; linarith [mem_ball_zero_iff.mp hw]
    have hu_pos : 0 < u := (norm_nonneg w).trans_lt hwu
    let s := (r₁ + min (1 / u) r₂) / 2
    have hr1_lt_inv : r₁ < 1 / u := by
      rw [lt_div_iff₀ hu_pos]; have := (lt_div_iff₀ hr₁).mp hu_lt; linarith
    have hs1 : r₁ < s := by
      have hm : r₁ < min (1 / u) r₂ := lt_min hr1_lt_inv (h1.trans h2)
      dsimp only [s]; linarith
    have hs2 : s < r₂ := by
      have hm : min (1 / u) r₂ ≤ r₂ := min_le_right _ _
      have hm' : r₁ < min (1 / u) r₂ := lt_min hr1_lt_inv (h1.trans h2)
      dsimp only [s]; linarith
    have hsu : s * u < 1 := by
      have hm : min (1 / u) r₂ ≤ 1 / u := min_le_left _ _
      have hm' : r₁ < min (1 / u) r₂ := lt_min hr1_lt_inv (h1.trans h2)
      exact (lt_div_iff₀ hu_pos).mp (by dsimp only [s]; linarith)
    obtain ⟨B, hB_nn, hB⟩ := hb_neg_bd s hs1 hs2
    have hsu_nn : 0 ≤ s * u := mul_nonneg (hr₁.trans hs1).le hu_pos.le
    have hu_neg : Summable (fun n : ℕ => (B * s ^ 2) * (s * u) ^ n) :=
      (summable_geometric_of_lt_one hsu_nn hsu).mul_left (B * s ^ 2)
    have hsum_w : Summable (fun n : ℕ => (b (-(n : ℤ) - 2) / (-(n : ℂ) - 1)) * w ^ (n + 1)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_div, norm_pow]
        have hge1 : 1 ≤ ‖-(n : ℂ) - 1‖ := by
          rw [show -(n : ℂ) - 1 = -(((n + 1 : ℕ) : ℂ)) by push_cast; ring, norm_neg, Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos n
        calc ‖b (-(n : ℤ) - 2)‖ / ‖-(n : ℂ) - 1‖ * ‖w‖ ^ (n + 1)
            ≤ ‖b (-(n : ℤ) - 2)‖ * u ^ (n + 1) :=
              mul_le_mul (div_le_self (norm_nonneg _) hge1)
                (pow_le_pow_left₀ (norm_nonneg _) hwu.le _) (by positivity) (norm_nonneg _)
          _ ≤ (B * s ^ (n + 2)) * u ^ (n + 1) := by gcongr; exact hB n
          _ = (B * s ^ 2 * u) * (s * u) ^ n := by rw [pow_add, pow_succ', mul_pow]; ring)
        ((summable_geometric_of_lt_one hsu_nn hsu).mul_left (B * s ^ 2 * u)))
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) x => (b (-(n : ℤ) - 2) / (-(n : ℂ) - 1)) * x ^ (n + 1))
      (g' := fun (n : ℕ) x => -(b (-(n : ℤ) - 2)) * x ^ n)
      hu_neg isOpen_ball (convex_ball 0 u).isPreconnected
      (fun n x _ => by
        have h := (hasDerivAt_pow (n + 1) x).const_mul (b (-(n : ℤ) - 2) / (-(n : ℂ) - 1))
        have hne : (-(n : ℂ) - 1) ≠ 0 := by
          rw [show -(n : ℂ) - 1 = -(((n + 1 : ℕ) : ℂ)) by push_cast; ring]
          exact neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
        have hval : b (-(n : ℤ) - 2) / (-(n : ℂ) - 1) * (((n + 1 : ℕ) : ℂ) * x ^ (n + 1 - 1)) =
            -(b (-(n : ℤ) - 2)) * x ^ n := by
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hne]; ring
        rw [hval] at h; exact h)
      (fun n x hx => by
        rw [norm_mul, norm_neg, norm_pow]
        calc ‖b (-(n : ℤ) - 2)‖ * ‖x‖ ^ n
            ≤ (B * s ^ (n + 2)) * u ^ n :=
              mul_le_mul (hB n) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le _)
                (by positivity) (mul_nonneg hB_nn (pow_nonneg (hr₁.trans hs1).le _))
          _ = (B * s ^ 2) * (s * u) ^ n := by rw [pow_add, mul_pow]; ring)
      (mem_ball_zero_iff.mpr hwu) hsum_w (mem_ball_zero_iff.mpr hwu)
  have hℓ_neg_has : ∀ z : ℂ, r₁ < ‖z‖ →
      HasDerivAt ℓ_neg (∑' n : ℕ, b (-(n : ℤ) - 2) * z ^ (-(n : ℤ) - 2)) z := fun z hz => by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans hz)
    have hinv_mem : z⁻¹ ∈ ball (0 : ℂ) (1 / r₁) := by
      rw [mem_ball_zero_iff, norm_inv, one_div]; exact inv_strictAnti₀ hr₁ hz
    have hcomp := (hg_neg_has z⁻¹ hinv_mem).comp z (hasDerivAt_inv hz_ne)
    have heq_d : (∑' n : ℕ, -(b (-(n : ℤ) - 2)) * z⁻¹ ^ n) * -(z ^ 2)⁻¹ =
        ∑' n : ℕ, b (-(n : ℤ) - 2) * z ^ (-(n : ℤ) - 2) := by
      rw [← tsum_mul_right]; refine tsum_congr fun n => ?_
      rw [show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        pow_add, inv_pow, mul_inv]; ring
    rw [heq_d] at hcomp; exact hcomp
  have hℓ_sum_d : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ →
      HasDerivAt (fun w => ℓ_pos w + ℓ_neg w) (q z) z := fun z hlo hhi => by
    have hd := (hℓ_pos_has z (mem_ball_zero_iff.mpr hhi)).add (hℓ_neg_has z hlo)
    convert hd using 1
    let s₁ := (r₁ + min ‖z‖ r) / 2
    let s₂ := (max ‖z‖ r + r₂) / 2
    have hs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith [lt_min hlo h1]
    have hrs₁ : s₁ < r := by dsimp only [s₁]; linarith [min_le_right ‖z‖ r]
    have hrs₂ : r < s₂ := by dsimp only [s₂]; linarith [le_max_right ‖z‖ r]
    have hs₂ : s₂ < r₂ := by dsimp only [s₂]; linarith [max_lt hhi h2]
    have hz₁ : s₁ < ‖z‖ := by dsimp only [s₁]; linarith [min_le_left ‖z‖ r]
    have hz₂ : ‖z‖ < s₂ := by dsimp only [s₂]; linarith [le_max_left ‖z‖ r]
    have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
      (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hq_d.continuousOn.mono fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩)
    have hev := evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right B 0) hq_d
      (fun w a c => (hB w ⟨a, c⟩).trans (le_max_left B 0)) hz₁ hz₂
    obtain ⟨hpos, hneg, _⟩ := laurentCoeff_bounds hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right B 0) hq_d
      (fun w a c => (hB w ⟨a, c⟩).trans (le_max_left B 0))
    have hs_pos : Summable (fun n : ℕ => laurentCoeff r q n * (z / (r : ℂ)) ^ (n : ℤ)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_zpow, zpow_natCast, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        calc ‖laurentCoeff r q n‖ * (‖z‖ / r) ^ n
            ≤ (max B 0 * (r / s₂) ^ n) * (‖z‖ / r) ^ n := mul_le_mul_of_nonneg_right (hpos n) (by positivity)
          _ = max B 0 * (‖z‖ / s₂) ^ n := by rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hr_pos.ne'])
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) (hr_pos.trans hrs₂).le)
          ((div_lt_one (hr_pos.trans hrs₂)).mpr hz₂)).mul_left _))
    have hs_neg : Summable (fun n : ℕ => laurentCoeff r q (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        have hn := hneg n; rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hn
        calc ‖laurentCoeff r q (-((n + 1 : ℕ) : ℤ))‖ * (r / ‖z‖) ^ (n + 1)
            ≤ (max B 0 * (s₁ / r) ^ (n + 1)) * (r / ‖z‖) ^ (n + 1) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = max B 0 * (s₁ / ‖z‖) ^ (n + 1) := by rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hr_pos.ne'])
        (((summable_geometric_of_lt_one (div_nonneg (hr₁.trans hs₁).le (hr₁.trans (hs₁.trans hz₁)).le)
          ((div_lt_one (hr₁.trans (hs₁.trans hz₁))).mpr hz₁)).comp_injective
          Nat.succ_injective).mul_left _))
    rw [← hev, evalA]; simp only [laurentSeq_apply]
    rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => laurentCoeff r q m * (z / (r : ℂ)) ^ m) hs_pos hs_neg]
    have h1_eq : (∑' n : ℕ, laurentCoeff r q n * (z / (r : ℂ)) ^ (n : ℤ)) = ∑' n : ℕ, b n * z ^ n := by
      refine tsum_congr fun n => ?_; dsimp only [b]; rw [zpow_natCast, div_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero n hrc]
    have h2_eq : (∑' n : ℕ, laurentCoeff r q (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) =
        ∑' n : ℕ, b (-(n : ℤ) - 2) * z ^ (-(n : ℤ) - 2) := by
      rw [hs_neg.tsum_eq_zero_add]
      have h0 : laurentCoeff r q (-(((0 : ℕ) : ℤ) + 1)) * (z / (r : ℂ)) ^ (-(((0 : ℕ) : ℤ) + 1)) = 0 := by
        simpa using congrArg (· * (z / (r : ℂ)) ^ (-1 : ℤ)) hq_m1
      rw [h0, zero_add]; refine tsum_congr fun n => ?_; dsimp only [b]
      rw [show -(((n + 1 : ℕ) : ℤ) + 1) = -(n : ℤ) - 2 by push_cast; ring, div_zpow]
      have hrz : (r : ℂ) ^ (-(n : ℤ) - 2) * (r : ℂ) ^ (-(-(n : ℤ) - 2)) = 1 := by
        rw [← zpow_add₀ hrc, add_neg_cancel, zpow_zero]
      field_simp [zpow_ne_zero _ hrc]
      rw [mul_assoc, mul_assoc, hrz, mul_one]
    rw [h1_eq, h2_eq]
  let c₀ : ℂ := N r * exp (-(ℓ_pos r + ℓ_neg r))
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (hN_ne r (by simpa [abs_of_pos hr_pos] using h1)
    (by simpa [abs_of_pos hr_pos] using h2)) (exp_ne_zero _)
  let M_pos : ℂ → ℂ := fun z => c₀ * exp (ℓ_pos z)
  let M_neg : ℂ → ℂ := fun z => exp (ℓ_neg z)
  have hconn : IsPreconnected {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
    have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioo r₁ r₂ ×ˢ univ) =
        {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
      ext w; constructor
      · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
        have hn : ‖(ρ : ℂ) * exp ((θ : ℂ) * I)‖ = ρ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hρ.1).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by linarith [hn, hρ.1], by linarith [hn, hρ.2]⟩
      · intro hw; exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    rw [← himg]
    exact ((convex_Ioo r₁ r₂).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
  have hfac : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k * M_neg z * M_pos z := by
    have hconst_d : ∀ z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂},
        HasDerivAt (fun w => N w * exp (-(ℓ_pos w + ℓ_neg w))) 0 z := fun z hz => by
      have h1' := (hN_d.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
      have h2' := (hℓ_sum_d z hz.1 hz.2).neg.cexp
      convert h1'.mul h2' using 1
      dsimp only [q]; have := hN_ne z hz.1 hz.2; field_simp [this]; ring
    have heq : ∀ z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}, N z * exp (-(ℓ_pos z + ℓ_neg z)) = c₀ := fun z hz =>
      hopen.is_const_of_deriv_eq_zero hconn
        (fun w hw => (hconst_d w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hconst_d w hw).deriv)
        hz ⟨by simpa [abs_of_pos hr_pos] using h1, by simpa [abs_of_pos hr_pos] using h2⟩
    intro z hlo hhi
    have hN_eq : N z = c₀ * exp (ℓ_pos z + ℓ_neg z) := by
      have h := congrArg (fun x => x * exp (ℓ_pos z + ℓ_neg z)) (heq z ⟨hlo, hhi⟩)
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans hlo)
    dsimp only [M_pos, M_neg]
    calc M z = z ^ k * N z := by dsimp only [N]; rw [← mul_assoc, ← zpow_add₀ hz_ne, add_neg_cancel, zpow_zero, one_mul]
      _ = z ^ k * (c₀ * exp (ℓ_pos z + ℓ_neg z)) := by rw [hN_eq]
      _ = z ^ k * exp (ℓ_neg z) * (c₀ * exp (ℓ_pos z)) := by rw [exp_add]; ring
  have hM_neg_lim : Tendsto M_neg (Bornology.cobounded ℂ) (𝓝 1) := by
    have hg0 : g_neg 0 = 0 := by simp [g_neg]
    have hcont : ContinuousAt g_neg 0 := (hg_neg_has 0 (mem_ball_self (one_div_pos.mpr hr₁))).continuousAt
    have hinv_t : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded
    exact (by simpa [M_neg, ℓ_neg, hg0] using (Complex.continuous_exp.continuousAt.tendsto.comp (hcont.tendsto.comp hinv_t)) : _)
  refine ⟨k, M_neg, M_pos, hk,
    (fun z hz => (hℓ_pos_has z hz).cexp.const_mul c₀ |>.differentiableAt.differentiableWithinAt),
    fun z _ => mul_ne_zero hc₀_ne (exp_ne_zero _),
    (fun z hz => (hℓ_neg_has z hz).cexp.differentiableAt.differentiableWithinAt),
    fun z _ => exp_ne_zero _,
    hM_neg_lim,
    hfac,
    fun hreal => ?_⟩
  have hN_real : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → N (conj z) = conj (N z) := fun z hlo hhi => by
    dsimp only [N]; rw [map_mul, map_zpow₀, hreal z hlo hhi]
  have hq_real : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → q (conj z) = conj (q z) := fun z hlo hhi => by
    have hz_mem : z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := ⟨hlo, hhi⟩
    have hc_mem : conj z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by simpa [Complex.norm_conj] using hz_mem
    have hder : HasDerivAt (fun w => conj (N (conj w))) (conj (deriv N (conj z))) z := by
      have hd := (hN_d.differentiableAt (hopen.mem_nhds hc_mem)).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have hconj_0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Complex.continuous_conj.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
      have hconj_t := (Complex.continuous_conj.continuousAt.tendsto.comp hd).comp hconj_0
      refine hconj_t.congr' ?_
      filter_upwards with t
      simp [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add]
    have hev : N =ᶠ[𝓝 z] (fun w => conj (N (conj w))) := by
      filter_upwards [hopen.mem_nhds hz_mem] with w hw
      rw [hN_real w hw.1 hw.2, Complex.conj_conj]
    have hdn : conj (deriv N (conj z)) = deriv N z := (hder.congr_of_eventuallyEq hev).deriv.symm
    dsimp only [q]; rw [map_div₀, ← hN_real z hlo hhi, ← hdn, Complex.conj_conj]
  have hb_real : ∀ m : ℤ, (b m).im = 0 := fun m => by
    have h1' : (laurentCoeff r q m).im = 0 :=
      isReal_laurentCoeff hr_pos (fun z hz => hq_real z (hz.symm ▸ h1) (hz.symm ▸ h2)) m
    dsimp only [b]; rw [← Complex.conj_eq_iff_im, map_mul, map_zpow₀, Complex.conj_ofReal,
      Complex.conj_eq_iff_im.mpr h1']
  have hℓp_real : ∀ z : ℂ, ℓ_pos (conj z) = conj (ℓ_pos z) := fun z => by
    dsimp only [ℓ_pos]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_div₀, map_pow, Complex.conj_eq_iff_im.mpr (hb_real n),
      map_add, map_natCast, map_one]
  have hℓn_real : ∀ z : ℂ, ℓ_neg (conj z) = conj (ℓ_neg z) := fun z => by
    dsimp only [ℓ_neg, g_neg]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_div₀, map_pow, map_inv₀, Complex.conj_eq_iff_im.mpr (hb_real _),
      map_sub, map_neg, map_natCast, map_one]
  have hc₀_real : conj c₀ = c₀ := by
    dsimp only [c₀]; rw [map_mul, ← exp_conj, map_neg, map_add,
      ← hN_real (r : ℂ) (by simpa [abs_of_pos hr_pos] using h1) (by simpa [abs_of_pos hr_pos] using h2),
      ← hℓp_real (r : ℂ), ← hℓn_real (r : ℂ), Complex.conj_ofReal]
  refine ⟨fun z _ => by dsimp only [M_pos]; rw [map_mul, hc₀_real, ← exp_conj, hℓp_real],
          fun z _ => by dsimp only [M_neg]; rw [← exp_conj, hℓn_real]⟩

/-! ### 2. Analytic substitution in `WienerSeq` -/

/-- Analytic Taylor expansion `W(z, f(z) + u(z)) = w(z) + M(z) u(z) + R(u)(z)` in `WienerSeq`. -/
theorem wiener_taylor_expand {r₁ r₂ r ρ B_W : ℝ} {W : ℂ × ℂ → ℂ} {f w : ℂ → ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂) (hρ : 0 < ρ) (hB : 0 ≤ B_W)
    (hf_d : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hW_d : DifferentiableOn ℂ W {q : ℂ × ℂ | (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) ∧ ‖q.2 - f q.1‖ < ρ})
    (hW_bd : ∀ q : ℂ × ℂ, (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) → ‖q.2 - f q.1‖ ≤ ρ / 2 → ‖W q‖ ≤ B_W)
    (hw_eq : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → W (z, f z) = w z) :
    let hopen := (isOpen_lt (continuous_const (y := r₁)) (continuous_norm (E := ℂ))).inter
      (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := r₂)))
    let fSeq := laurentSeq r f (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hf_d⟩
    let wSeq := laurentSeq r w (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2,
      (hW_d.comp (differentiableOn_id.prodMk hf_d) fun z hz => ⟨hz, by simp [hρ]⟩).congr fun z hz => (hw_eq z hz.1 hz.2).symm⟩
    let M : ℂ → ℂ := fun z => deriv (fun y => W (z, y)) (f z)
    let ρ₀ := ρ / 2
    ∃ (MSeq : WienerSeq) (R : WienerSeq → WienerSeq) (C_R : ℝ),
      0 ≤ C_R ∧
      DifferentiableOn ℂ M {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} ∧
      (∀ z : ℂ, ‖z‖ = r → evalA r MSeq z = M z) ∧
      (∀ u : WienerSeq, ‖u‖ ≤ ρ₀ / 2 →
        (∀ z : ℂ, ‖z‖ = r → evalA r (wSeq + conv MSeq u + R u) z = W (z, evalA r (fSeq + u) z)) ∧
        ‖R u‖ ≤ C_R * ‖u‖ ^ 2) ∧
      (∀ u₁ u₂ : WienerSeq, ‖u₁‖ ≤ ρ₀ / 2 → ‖u₂‖ ≤ ρ₀ / 2 →
        ‖R u₁ - R u₂‖ ≤ C_R * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖) ∧
      ((∀ q : ℂ × ℂ, (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) → ‖q.2 - f q.1‖ < ρ → W (conj q.1, conj q.2) = conj (W q)) →
        (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → f (conj z) = conj (f z)) →
        ∀ u : WienerSeq, ‖u‖ ≤ ρ₀ / 2 → IsReal u → IsReal (R u)) := by
  classical
  intro hopen fSeq wSeq M ρ₀
  have hr_pos : 0 < r := hr₁.trans h1
  have hρ₀ : 0 < ρ₀ := half_pos hρ
  let c : ℕ → ℂ → ℂ := fun n z => (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ₀), ξ ^ (-(n : ℤ) - 1) * W (z, f z + ξ)
  have hΩ_open : IsOpen {q : ℂ × ℂ | (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) ∧ ‖q.2 - f q.1‖ < ρ} := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1' := hopen.mem_nhds hq.1
    have h2' : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 - f p.1‖) q :=
      (continuousAt_snd.sub ((hf_d.continuousOn.continuousAt h1').comp continuousAt_fst)).norm
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h1', h2'.eventually (gt_mem_nhds hq.2)] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  -- Each `c n` is holomorphic on `r₁ < ‖z‖ < r₂` (1D Cauchy derivative formula + dominated differentiation).
  have hc_diff : ∀ n : ℕ, DifferentiableOn ℂ (c n) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := fun n z hz => by
    let δ := min (min (r₂ - ‖z‖) (‖z‖ - r₁)) 1 / 4
    have hδ : 0 < δ := by
      have : 0 < min (min (r₂ - ‖z‖) (‖z‖ - r₁)) 1 :=
        lt_min (lt_min (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)) one_pos
      dsimp only [δ]; linarith
    have hcl_sub : closedBall z (2 * δ) ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw => by
      have hd : ‖w - z‖ ≤ 2 * δ := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri
      have htri2 := norm_add_le (z - w) w; rw [sub_add_cancel, norm_sub_rev] at htri2
      have h1d : 2 * δ ≤ (r₂ - ‖z‖) / 2 := by
        dsimp only [δ]; linarith [min_le_left (min (r₂ - ‖z‖) (‖z‖ - r₁)) 1, min_le_left (r₂ - ‖z‖) (‖z‖ - r₁)]
      have h2d : 2 * δ ≤ (‖z‖ - r₁) / 2 := by
        dsimp only [δ]; linarith [min_le_left (min (r₂ - ‖z‖) (‖z‖ - r₁)) 1, min_le_right (r₂ - ‖z‖) (‖z‖ - r₁)]
      exact ⟨by linarith, by linarith⟩
    have hdist_ge : ∀ w ∈ ball z δ, ∀ φ : ℝ, δ ≤ ‖circleMap z (2 * δ) φ - w‖ := fun w hw φ => by
      have h1' : ‖circleMap z (2 * δ) φ - z‖ = 2 * δ := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
      have h2' : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
      have htri := norm_sub_le (circleMap z (2 * δ) φ - w) (z - w)
      rw [show (circleMap z (2 * δ) φ - w) - (z - w) = circleMap z (2 * δ) φ - z by ring, norm_sub_rev z w] at htri
      linarith
    let G : ℂ → ℝ → ℂ := fun w θ => W (w, f w + circleMap 0 ρ₀ θ)
    have hG_bd : ∀ w ∈ closedBall z (2 * δ), ∀ θ : ℝ, ‖G w θ‖ ≤ B_W := fun w hw θ => by
      have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hW_bd (w, f w + circleMap 0 ρ₀ θ) (hcl_sub hw) (by simp [hξn, ρ₀])
    have hG_diff : ∀ θ : ℝ, DifferentiableOn ℂ (fun x => G x θ) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun θ =>
      hW_d.comp (differentiableOn_id.prodMk (hf_d.add_const (circleMap 0 ρ₀ θ))) fun x hx => by
        have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hx, by simp [hξn]; dsimp only [ρ₀]; linarith⟩
    let D : ℂ → ℝ → ℂ := fun w θ =>
      (2 * Real.pi * I)⁻¹ * ∮ ζ in C(z, 2 * δ), (ζ - w) ^ (-2 : ℤ) • G ζ θ
    have hG_has : ∀ w ∈ ball z δ, ∀ θ : ℝ, HasDerivAt (fun x => G x θ) (D w θ) w := fun w hw θ => by
      have hci : CircleIntegrable (fun ζ => G ζ θ) z (2 * δ) :=
        ((hG_diff θ).continuousOn.mono fun ζ hζ =>
          hcl_sub (sphere_subset_closedBall (by simpa [abs_of_pos (by linarith : 0 < 2 * δ)] using hζ))).circleIntegrable
          (by linarith)
      have hnot : w ∉ sphere z |2 * δ| := by
        rw [abs_of_pos (by linarith), mem_sphere, dist_eq_norm]
        have : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
        linarith
      have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hnot).const_mul (2 * Real.pi * I)⁻¹
      have hev : (fun x => G x θ) =ᶠ[𝓝 w]
          fun x => (2 * Real.pi * I)⁻¹ * ∮ ζ in C(z, 2 * δ), (ζ - x)⁻¹ • G ζ θ := by
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : δ ≤ 2 * δ) hw)] with x hx
        have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (s := ∅) countable_empty hx ((hG_diff θ).continuousOn.mono hcl_sub)
          (fun ζ hζ => (hG_diff θ).differentiableAt (hopen.mem_nhds (hcl_sub (ball_subset_closedBall hζ.1))))
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        rw [hc, smul_eq_mul, inv_mul_cancel_left₀ hpi]
      exact hder.congr_of_eventuallyEq hev
    have hD_bd : ∀ w ∈ ball z δ, ∀ θ : ℝ, ‖D w θ‖ ≤ 2 * B_W / δ := fun w hw θ => by
      dsimp only [D]
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hci : ‖∮ ζ in C(z, 2 * δ), (ζ - w) ^ (-2 : ℤ) • G ζ θ‖ ≤
          (2 * δ * (δ ^ (-2 : ℤ) * B_W)) * |2 * Real.pi - 0| := by
        unfold circleIntegral
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => ?_
        rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos (by linarith), norm_smul, norm_zpow]
        have hlb := hdist_ge w hw φ
        have hzp : ‖circleMap z (2 * δ) φ - w‖ ^ (-2 : ℤ) ≤ δ ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos hδ 2) (zpow_le_zpow_left₀ (by norm_num) hδ.le hlb)
        have hgb := hG_bd (circleMap z (2 * δ) φ) (sphere_subset_closedBall (by
          rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)])) θ
        exact mul_le_mul_of_nonneg_left (mul_le_mul hzp hgb (norm_nonneg _) (zpow_nonneg hδ.le _)) (by linarith)
      rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hci
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(z, 2 * δ), (ζ - w) ^ (-2 : ℤ) • G ζ θ‖
          ≤ (2 * Real.pi)⁻¹ * ((2 * δ * (δ ^ (-2 : ℤ) * B_W)) * (2 * Real.pi)) := by gcongr
        _ = 2 * B_W / δ := by
            rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat]
            field_simp [Real.pi_ne_zero, hδ.ne']
    have hcm := continuous_circleMap 0 ρ₀
    have hne : ∀ θ, circleMap 0 ρ₀ θ ≠ 0 := fun θ =>
      norm_ne_zero_iff.mp (by rw [circleMap_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ₀.ne')
    have hG_cont_pair : Continuous (fun p : ℝ × ℝ => G (circleMap z (2 * δ) p.1) p.2) :=
      hW_d.continuousOn.comp_continuous
        ((continuous_circleMap z (2 * δ) |>.comp continuous_fst).prodMk
          (((hf_d.continuousOn.mono hcl_sub).comp_continuous (continuous_circleMap z (2 * δ)) fun φ =>
            sphere_subset_closedBall (by
              rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)])).comp
            continuous_fst |>.add (hcm.comp continuous_snd)))
        fun p => by
          have hξn : ‖circleMap 0 ρ₀ p.2‖ = ρ₀ := by
            rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ⟨hcl_sub (sphere_subset_closedBall (by
              rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)])),
            by simp only [add_sub_cancel_left, hξn]; dsimp only [ρ₀]; linarith⟩
    have hD_cont : Continuous (fun θ : ℝ => D z θ) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun θ₀ => ?_)
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => (2 * δ) * (δ ^ (-2 : ℤ) * B_W))
        (Eventually.of_forall fun θ => Continuous.aestronglyMeasurable (by
          exact (by simp_rw [deriv_circleMap]; fun_prop : Continuous fun φ => deriv (circleMap z (2 * δ)) φ).smul
            (((continuous_circleMap z (2 * δ) |>.sub continuous_const).zpow₀ _
              fun φ => Or.inl (norm_pos_iff.mp (hδ.trans_le (hdist_ge z (mem_ball_self hδ) φ)))).smul
              (hG_cont_pair.comp (continuous_id.prodMk continuous_const)))))
        (Eventually.of_forall fun θ => Eventually.of_forall fun φ _ => by
          rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
            abs_of_pos (by linarith), norm_smul, norm_zpow]
          have hlb := hdist_ge z (mem_ball_self hδ) φ
          have hzp : ‖circleMap z (2 * δ) φ - z‖ ^ (-2 : ℤ) ≤ δ ^ (-2 : ℤ) := by
            rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_neg]
            exact inv_anti₀ (zpow_pos hδ 2) (zpow_le_zpow_left₀ (by norm_num) hδ.le hlb)
          have hgb := hG_bd (circleMap z (2 * δ) φ) (sphere_subset_closedBall (by
            rw [mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)])) θ
          exact mul_le_mul_of_nonneg_left (mul_le_mul hzp hgb (norm_nonneg _) (zpow_nonneg hδ.le _)) (by linarith))
        intervalIntegrable_const
        (Eventually.of_forall fun φ _ => by
          have hc_p : Continuous (fun x => G (circleMap z (2 * δ) φ) x) :=
            hG_cont_pair.comp (continuous_const.prodMk continuous_id)
          exact ((continuous_const (y := deriv (circleMap z (2 * δ)) φ)).smul
            ((continuous_const (y := (circleMap z (2 * δ) φ - z) ^ (-2 : ℤ))).smul hc_p)).continuousAt)
    let M_bd : ℝ := ρ₀ * (ρ₀ ^ (-(n : ℤ) - 1) * (2 * B_W / δ))
    have hstep := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w θ => deriv (circleMap 0 ρ₀) θ • ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * G w θ))
      (F' := fun w θ => deriv (circleMap 0 ρ₀) θ • ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * D w θ))
      (bound := fun _ => M_bd)
      (isOpen_ball.mem_nhds (mem_ball_self hδ))
      (by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
        refine Continuous.aestronglyMeasurable ?_
        have hWc : Continuous (fun θ => G w θ) :=
          hW_d.continuousOn.comp_continuous (continuous_const.prodMk (continuous_const.add hcm)) fun θ =>
            ⟨hcl_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hw)), by
              simp only [add_sub_cancel_left, circleMap_zero, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]; dsimp only [ρ₀]; linarith⟩
        exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 ρ₀) θ).smul
          ((hcm.zpow₀ _ fun θ => Or.inl (hne θ)).mul hWc)))
      (Continuous.intervalIntegrable (by
        have hWc : Continuous (fun θ => G z θ) :=
          hW_d.continuousOn.comp_continuous (continuous_const.prodMk (continuous_const.add hcm)) fun θ =>
            ⟨hz, by
              simp only [add_sub_cancel_left, circleMap_zero, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]; dsimp only [ρ₀]; linarith⟩
        exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 ρ₀) θ).smul
          ((hcm.zpow₀ _ fun θ => Or.inl (hne θ)).mul hWc))) 0 (2 * Real.pi))
      (Continuous.aestronglyMeasurable (
        ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 ρ₀) θ).smul
          ((hcm.zpow₀ _ fun θ => Or.inl (hne θ)).mul hD_cont))))
      (Eventually.of_forall fun θ _ w hw => by
        have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [deriv_circleMap, norm_smul, norm_mul, hξn, Complex.norm_I, mul_one,
          norm_mul, norm_zpow, hξn]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hD_bd w hw θ) (zpow_nonneg hρ₀.le _)) hρ₀.le)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Eventually.of_forall fun θ _ w hw => by
        have h := ((hG_has w hw θ).const_mul ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1))).const_mul (deriv (circleMap 0 ρ₀) θ)
        simpa only [smul_eq_mul] using h)).2
    exact (hstep.const_mul (2 * Real.pi * I)⁻¹).differentiableAt.differentiableWithinAt
  -- Uniform bound `‖c n z‖ ≤ B_W / ρ₀ ^ n` on the entire annulus `r₁ < ‖z‖ < r₂`.
  have hc_bd : ∀ n : ℕ, ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → ‖c n z‖ ≤ B_W / ρ₀ ^ n := fun n z hlo hhi => by
    dsimp only [c]; rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hci := norm_circleIntegral_le (f := fun ξ => ξ ^ (-(n : ℤ) - 1) * W (z, f z + ξ))
      hρ₀.le (M := ρ₀ ^ (-(n : ℤ) - 1) * B_W) fun ξ hξ => by
      have hξn : ‖ξ‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hξ
      rw [norm_mul, norm_zpow, hξn]
      exact mul_le_mul_of_nonneg_left (hW_bd (z, f z + ξ) ⟨hlo, hhi⟩ (by simp [hξn, ρ₀]))
        (zpow_nonneg hρ₀.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ ξ in C(0, ρ₀), ξ ^ (-(n : ℤ) - 1) * W (z, f z + ξ)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ₀ * (ρ₀ ^ (-(n : ℤ) - 1) * B_W)) := by gcongr
      _ = B_W / ρ₀ ^ n := by
          rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_succ']
          field_simp [Real.pi_ne_zero, hρ₀.ne', (pow_pos hρ₀ n).ne']
  -- Put `c n` into `WienerSeq` with uniform geometric norm bound `K_W / ρ₀ ^ n`.
  let s₁ := (r₁ + r) / 2; let s₂ := (r + r₂) / 2
  have hs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hrs₁ : s₁ < r := by dsimp only [s₁]; linarith
  have hrs₂ : r < s₂ := by dsimp only [s₂]; linarith
  have hs₂ : s₂ < r₂ := by dsimp only [s₂]; linarith
  let K_geo : ℝ := s₂ / (s₂ - r) + s₁ / (r - s₁)
  let K_W : ℝ := B_W * K_geo
  have hK_W_nn : 0 ≤ K_W := by
    have : 0 < s₂ := hr_pos.trans hrs₂
    have : 0 < s₁ := hr₁.trans hs₁
    have : 0 < s₂ - r := sub_pos.mpr hrs₂
    have : 0 < r - s₁ := sub_pos.mpr hrs₁
    positivity
  let cSeq : ℕ → WienerSeq := fun n =>
    laurentSeq r (c n) hr_pos ⟨r₁, r₂, hr₁, h1, h2, hc_diff n⟩
  have hcSeq_bd : ∀ n : ℕ, ‖cSeq n‖ ≤ K_W / ρ₀ ^ n := fun n => by
    have h := norm_laurentSeq_le hr₁ hs₁ hrs₁ hrs₂ hs₂ (div_nonneg hB (pow_nonneg hρ₀.le n))
      (hc_diff n) (fun w a b => hc_bd n w (hs₁.trans_le a) (b.trans_lt hs₂))
    simpa [cSeq, K_W, K_geo, div_mul_eq_mul_div] using h
  -- Identify `c 0 = w` and `c 1 = M`.
  have hc0 : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → c 0 z = w z := fun z hlo hhi => by
    have hWz : DifferentiableOn ℂ (fun ξ => W (z, f z + ξ)) (ball 0 ρ) :=
      hW_d.comp ((differentiableOn_const z).prodMk ((differentiableOn_const (f z)).add differentiableOn_id))
        fun ξ hξ => ⟨⟨hlo, hhi⟩, by simpa [mem_ball_zero_iff] using hξ⟩
    have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty (mem_ball_self hρ₀)
      (hWz.continuousOn.mono (closedBall_subset_ball (by dsimp only [ρ₀]; linarith)))
      (fun ξ hξ => hWz.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by dsimp only [ρ₀]; linarith) (ball_subset_closedBall hξ.1))))
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [c]
    rw [show (-((0 : ℕ) : ℤ) - 1 : ℤ) = -1 by ring]
    simp only [smul_eq_mul, sub_zero] at h
    have hcongr : (∮ ξ in C(0, ρ₀), ξ ^ (-1 : ℤ) * W (z, f z + ξ)) =
        ∮ ξ in C(0, ρ₀), ξ⁻¹ * W (z, f z + ξ) :=
      circleIntegral.integral_congr hρ₀.le fun ξ _ => by rw [zpow_neg_one]
    rw [hcongr, h, inv_mul_cancel_left₀ hpi, add_zero, hw_eq z hlo hhi]
  have hc1 : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → c 1 z = M z := fun z hlo hhi => by
    have hWz : DifferentiableOn ℂ (fun ξ => W (z, f z + ξ)) (ball 0 ρ) :=
      hW_d.comp ((differentiableOn_const z).prodMk ((differentiableOn_const (f z)).add differentiableOn_id))
        fun ξ hξ => ⟨⟨hlo, hhi⟩, by simpa [mem_ball_zero_iff] using hξ⟩
    have hci : CircleIntegrable (fun ξ => W (z, f z + ξ)) 0 ρ₀ :=
      (hWz.continuousOn.mono (sphere_subset_closedBall.trans
        (closedBall_subset_ball (by dsimp only [ρ₀]; linarith)))).circleIntegrable hρ₀.le
    have hnot : (0 : ℂ) ∉ sphere (0 : ℂ) |ρ₀| := by rw [abs_of_pos hρ₀, mem_sphere_zero_iff_norm, norm_zero]; exact hρ₀.ne
    have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hnot).const_mul (2 * Real.pi * I)⁻¹
    have hev : (fun ξ => W (z, f z + ξ)) =ᶠ[𝓝 0]
        fun y => (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ₀), (ξ - y)⁻¹ • W (z, f z + ξ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ₀)] with y hy
      have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty hy
        (hWz.continuousOn.mono (closedBall_subset_ball (by dsimp only [ρ₀]; linarith)))
        (fun ξ hξ => hWz.differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by dsimp only [ρ₀]; linarith) (ball_subset_closedBall hξ.1))))
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [h, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    have heq_d : deriv (fun ξ => W (z, f z + ξ)) 0 = c 1 z := by
      simpa [c, smul_eq_mul] using (hder.congr_of_eventuallyEq hev).deriv
    have hshift : deriv (fun ξ => W (z, f z + ξ)) 0 = M z := by
      have hd := (hWz.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
      have hsub : HasDerivAt (fun y => y - f z) 1 (f z) := by simpa using (hasDerivAt_id (f z)).sub_const (f z)
      have hd0 : HasDerivAt (fun ξ => W (z, f z + ξ)) (deriv (fun ξ => W (z, f z + ξ)) 0) ((fun y => y - f z) (f z)) := by
        simpa only [sub_self] using hd
      have hcomp := HasDerivAt.comp (h₂ := fun ξ => W (z, f z + ξ)) (h := fun y => y - f z) (f z) hd0 hsub
      have heq_f : ((fun ξ => W (z, f z + ξ)) ∘ fun y => y - f z) = fun y => W (z, y) := by
        ext y; simp
      rw [heq_f, mul_one] at hcomp
      exact hcomp.deriv.symm
    exact heq_d.symm.trans hshift
  -- Define the remainder `R(u) = ∑' n, conv (cSeq (n + 2)) (convPow u (n + 2))`.
  let R : WienerSeq → WienerSeq := fun u => ∑' n : ℕ, conv (cSeq (n + 2)) (convPow u (n + 2))
  let C_R : ℝ := 16 * K_W / ρ₀ ^ 2
  have hC_R_nn : 0 ≤ C_R := by positivity
  have hR_sum : ∀ u : WienerSeq, ‖u‖ ≤ ρ₀ / 2 →
      Summable (fun n : ℕ => ‖conv (cSeq (n + 2)) (convPow u (n + 2))‖) := fun u hu => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_two).mul_left (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2))
    calc ‖conv (cSeq (n + 2)) (convPow u (n + 2))‖
        ≤ ‖cSeq (n + 2)‖ * ‖u‖ ^ (n + 2) := (norm_conv_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_convPow_le u _) (norm_nonneg _))
      _ ≤ (K_W / ρ₀ ^ (n + 2)) * ‖u‖ ^ (n + 2) := by gcongr; exact hcSeq_bd (n + 2)
      _ = (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) * (‖u‖ / ρ₀) ^ n := by
          rw [pow_add, pow_add, div_pow (‖u‖) ρ₀ n]
          rw [show (ρ / 2) ^ n = ρ₀ ^ n from rfl]
          ring
      _ ≤ (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
          have hdiv : ‖u‖ / ρ₀ ≤ 1 / 2 := (div_le_div_iff₀ hρ₀ (by norm_num)).mpr (by linarith)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv n) (by positivity)
  have hR_norm : ∀ u : WienerSeq, ‖u‖ ≤ ρ₀ / 2 → ‖R u‖ ≤ C_R * ‖u‖ ^ 2 := fun u hu => by
    have h1' := norm_tsum_le_tsum_norm (hR_sum u hu)
    have h2' := Summable.tsum_le_tsum (fun n => by
      calc ‖conv (cSeq (n + 2)) (convPow u (n + 2))‖
          ≤ (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
            calc ‖conv (cSeq (n + 2)) (convPow u (n + 2))‖
                ≤ ‖cSeq (n + 2)‖ * ‖u‖ ^ (n + 2) := (norm_conv_le _ _).trans
                    (mul_le_mul_of_nonneg_left (norm_convPow_le u _) (norm_nonneg _))
              _ ≤ (K_W / ρ₀ ^ (n + 2)) * ‖u‖ ^ (n + 2) := by gcongr; exact hcSeq_bd (n + 2)
              _ = (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) * (‖u‖ / ρ₀) ^ n := by
                  rw [pow_add, pow_add, div_pow (‖u‖) ρ₀ n]
                  rw [show (ρ / 2) ^ n = ρ₀ ^ n from rfl]
                  ring
              _ ≤ (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
                  have hdiv : ‖u‖ / ρ₀ ≤ 1 / 2 := (div_le_div_iff₀ hρ₀ (by norm_num)).mpr (by linarith)
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv n) (by positivity))
      (hR_sum u hu) ((summable_geometric_two).mul_left (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2))
    have hg : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := tsum_geometric_two
    rw [tsum_mul_left, hg] at h2'
    have hnn : 0 ≤ K_W / ρ₀ ^ 2 * ‖u‖ ^ 2 := by positivity
    exact (h1'.trans h2').trans (by
      rw [show C_R * ‖u‖ ^ 2 = 16 * (K_W / ρ₀ ^ 2 * ‖u‖ ^ 2) by dsimp only [C_R]; ring]; linarith)
  have hpow_lip : ∀ (n : ℕ) (u₁ u₂ : WienerSeq),
      ‖convPow u₁ n - convPow u₂ n‖ ≤ (n : ℝ) * (max ‖u₁‖ ‖u₂‖) ^ (n - 1) * ‖u₁ - u₂‖ := by
    intro n u₁ u₂; induction n with
    | zero => simp [convPow]
    | succ n ih =>
      simp only [convPow, Nat.add_sub_cancel]
      have hsplit : conv (convPow u₁ n) u₁ - conv (convPow u₂ n) u₂ =
          conv (convPow u₁ n - convPow u₂ n) u₁ + conv (convPow u₂ n) (u₁ - u₂) := by
        rw [sub_conv, conv_sub]; abel
      rw [hsplit]
      have hm1 : ‖u₁‖ ≤ max ‖u₁‖ ‖u₂‖ := le_max_left _ _
      have hm2 : ‖u₂‖ ≤ max ‖u₁‖ ‖u₂‖ := le_max_right _ _
      have hm_nn : 0 ≤ max ‖u₁‖ ‖u₂‖ := (norm_nonneg u₁).trans hm1
      calc ‖conv (convPow u₁ n - convPow u₂ n) u₁ + conv (convPow u₂ n) (u₁ - u₂)‖
          ≤ ‖convPow u₁ n - convPow u₂ n‖ * ‖u₁‖ + ‖convPow u₂ n‖ * ‖u₁ - u₂‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_conv_le _ _) (norm_conv_le _ _))
        _ ≤ ((n : ℝ) * max ‖u₁‖ ‖u₂‖ ^ (n - 1) * ‖u₁ - u₂‖) * max ‖u₁‖ ‖u₂‖ +
            max ‖u₁‖ ‖u₂‖ ^ n * ‖u₁ - u₂‖ := by
            apply add_le_add
            · exact mul_le_mul ih hm1 (norm_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_right
                ((norm_convPow_le u₂ n).trans (pow_le_pow_left₀ (norm_nonneg _) hm2 n)) (norm_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) * max ‖u₁‖ ‖u₂‖ ^ n * ‖u₁ - u₂‖ := by
            cases n with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
  have hR_lip : ∀ u₁ u₂ : WienerSeq, ‖u₁‖ ≤ ρ₀ / 2 → ‖u₂‖ ≤ ρ₀ / 2 →
      ‖R u₁ - R u₂‖ ≤ C_R * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := fun u₁ u₂ hu₁ hu₂ => by
    have hs1 := Summable.of_norm (hR_sum u₁ hu₁)
    have hs2 := Summable.of_norm (hR_sum u₂ hu₂)
    dsimp only [R]; rw [← Summable.tsum_sub hs1 hs2]
    let m := max ‖u₁‖ ‖u₂‖
    have hm_le : m ≤ ρ₀ / 2 := max_le hu₁ hu₂
    have hm_sum : m ≤ ‖u₁‖ + ‖u₂‖ := max_le (by linarith [norm_nonneg u₂]) (by linarith [norm_nonneg u₁])
    have hbd_n : ∀ n : ℕ, ‖conv (cSeq (n + 2)) (convPow u₁ (n + 2)) - conv (cSeq (n + 2)) (convPow u₂ (n + 2))‖ ≤
        (K_W / ρ₀ ^ 2 * m * ‖u₁ - u₂‖) * (4 * (3 / 4 : ℝ) ^ n) := fun n => by
      rw [← conv_sub]
      have hm_div : m / ρ₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ₀ (by norm_num)]; linarith
      have hbern : (n + 2 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ n := by
        have h1' := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
        have h2' : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1'
        linarith
      have hpow_le : ((n + 2 : ℕ) : ℝ) * (m / ρ₀) ^ n ≤ 4 * (3 / 4 : ℝ) ^ n := by
        calc ((n + 2 : ℕ) : ℝ) * (m / ρ₀) ^ n
            ≤ ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr
          _ ≤ (4 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by push_cast; gcongr
          _ = 4 * (3 / 4 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
      calc ‖conv (cSeq (n + 2)) (convPow u₁ (n + 2) - convPow u₂ (n + 2))‖
          ≤ (K_W / ρ₀ ^ (n + 2)) * (((n + 2 : ℕ) : ℝ) * m ^ (n + 1) * ‖u₁ - u₂‖) :=
            (norm_conv_le _ _).trans (mul_le_mul (hcSeq_bd (n + 2)) (hpow_lip (n + 2) u₁ u₂)
              (norm_nonneg _) (by positivity))
        _ = (K_W / ρ₀ ^ 2 * m * ‖u₁ - u₂‖) * (((n + 2 : ℕ) : ℝ) * (m / ρ₀) ^ n) := by
            rw [pow_add, pow_succ', div_pow m ρ₀ n]
            rw [show (ρ / 2) ^ n = ρ₀ ^ n from rfl]
            ring
        _ ≤ (K_W / ρ₀ ^ 2 * m * ‖u₁ - u₂‖) * (4 * (3 / 4 : ℝ) ^ n) := by gcongr
    have hsum_bd : Summable (fun n : ℕ => (K_W / ρ₀ ^ 2 * m * ‖u₁ - u₂‖) * (4 * (3 / 4 : ℝ) ^ n)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left 4).mul_left _
    have hsum_diff : Summable (fun n : ℕ =>
        ‖conv (cSeq (n + 2)) (convPow u₁ (n + 2)) - conv (cSeq (n + 2)) (convPow u₂ (n + 2))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_n hsum_bd
    have h1' := norm_tsum_le_tsum_norm hsum_diff
    have h2' := Summable.tsum_le_tsum hbd_n hsum_diff hsum_bd
    have hgeom : (∑' n : ℕ, (4 : ℝ) * (3 / 4 : ℝ) ^ n) = 16 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)]; norm_num
    rw [tsum_mul_left, hgeom] at h2'
    calc ‖∑' n : ℕ, (conv (cSeq (n + 2)) (convPow u₁ (n + 2)) - conv (cSeq (n + 2)) (convPow u₂ (n + 2)))‖
        ≤ (K_W / ρ₀ ^ 2 * m * ‖u₁ - u₂‖) * 16 := h1'.trans h2'
      _ = C_R * m * ‖u₁ - u₂‖ := by dsimp only [C_R]; ring
      _ ≤ C_R * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by gcongr
  refine ⟨cSeq 1, R, C_R, hC_R_nn,
    (hc_diff 1).congr (fun z hz => (hc1 z hz.1 hz.2).symm),
    fun z hz => by
      rw [evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (div_nonneg hB hρ₀.le) (hc_diff 1)
        (fun w a b => by simpa [pow_one] using hc_bd 1 w (hs₁.trans_le a) (b.trans_lt hs₂))
        (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂), hc1 z (hz.symm ▸ h1) (hz.symm ▸ h2)],
    fun u hu => ⟨fun z hz => ?_, hR_norm u hu⟩,
    hR_lip,
    fun hWr hfr u hule hu => ?_⟩
  · -- Evaluate `wSeq + conv (cSeq 1) u + R u` at `z` with `‖z‖ = r`.
    have hsum_R := Summable.of_norm (hR_sum u hu)
    let hL : WienerSeq →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun x => evalA r x z
          map_add' := fun a b => evalA_add r a b hz hr_pos
          map_smul' := fun a x => by rw [RingHom.id_apply, evalA_smul]; rfl }
        1 (fun x => by rw [one_mul]; exact norm_evalA_le hr_pos x hz)
    have hR_ev : evalA r (R u) z = ∑' n : ℕ, c (n + 2) z * (evalA r u z) ^ (n + 2) := by
      have h := hL.map_tsum hsum_R
      have hLeq : ∀ x : WienerSeq, hL x = evalA r x z := fun _ => rfl
      rw [hLeq] at h
      dsimp only [R]; rw [h]; refine tsum_congr fun n => ?_; rw [hLeq]
      have hcp : ∀ k : ℕ, evalA r (convPow u k) z = (evalA r u z) ^ k := fun k => by
        induction k with
        | zero => simp [convPow, evalA_oneSeq]
        | succ k ih => rw [convPow, evalA_conv hr_pos _ _ hz, ih, pow_succ]
      rw [evalA_conv hr_pos _ _ hz, hcp,
        evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (div_nonneg hB (pow_nonneg hρ₀.le (n + 2)))
          (hc_diff (n + 2)) (fun w a b => hc_bd (n + 2) w (hs₁.trans_le a) (b.trans_lt hs₂))
          (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂)]
    have hw_ev : evalA r wSeq z = c 0 z := by
      rw [evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (by
        -- bound `w` by `B_W`
        exact hB)
        ((hW_d.comp (differentiableOn_id.prodMk hf_d) fun x hx => ⟨hx, by simp [hρ]⟩).congr
          fun x hx => (hw_eq x hx.1 hx.2).symm)
        (fun x a b => by
          rw [← hw_eq x (hs₁.trans_le a) (b.trans_lt hs₂)]
          exact hW_bd (x, f x) ⟨hs₁.trans_le a, b.trans_lt hs₂⟩ (by simp; linarith))
        (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂), hc0 z (hz.symm ▸ h1) (hz.symm ▸ h2)]
    have hf_ev : evalA r fSeq z = f z := by
      let Kf := {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}
      have hKf : IsCompact Kf := (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
      obtain ⟨Bf, hBf⟩ := hKf.exists_bound_of_continuousOn
        (hf_d.continuousOn.mono fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩)
      exact evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right Bf 0) hf_d
        (fun w a b => (hBf w ⟨a, b⟩).trans (le_max_left Bf 0)) (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂)
    have hM_ev : evalA r (cSeq 1) z = c 1 z :=
      evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (div_nonneg hB hρ₀.le) (hc_diff 1)
        (fun w a b => by simpa [pow_one] using hc_bd 1 w (hs₁.trans_le a) (b.trans_lt hs₂))
        (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂)
    rw [evalA_add r _ _ hz hr_pos, evalA_add r _ _ hz hr_pos, evalA_add r _ _ hz hr_pos,
      evalA_conv hr_pos _ _ hz, hw_ev, hM_ev, hf_ev, hR_ev]
    -- Show `∑' n, c n z * (evalA r u z)^n = W (z, f z + evalA r u z)` by geometric Cauchy kernel!
    have hWz : DifferentiableOn ℂ (fun ξ => W (z, f z + ξ)) (ball 0 ρ) :=
      hW_d.comp ((differentiableOn_const z).prodMk ((differentiableOn_const (f z)).add differentiableOn_id))
        fun ξ hξ => ⟨⟨hz.symm ▸ h1, hz.symm ▸ h2⟩, by simpa [mem_ball_zero_iff] using hξ⟩
    have hu_lt : ‖evalA r u z‖ < ρ₀ := by
      calc ‖evalA r u z‖ ≤ ‖u‖ := norm_evalA_le hr_pos u hz
        _ ≤ ρ₀ / 2 := hu
        _ < ρ₀ := half_lt_self hρ₀
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty (mem_ball_zero_iff.mpr hu_lt)
      (hWz.continuousOn.mono (closedBall_subset_ball (by dsimp only [ρ₀]; linarith)))
      (fun ξ hξ => hWz.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by dsimp only [ρ₀]; linarith) (ball_subset_closedBall hξ.1))))
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hW_int : W (z, f z + evalA r u z) =
        (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ₀), (ξ - evalA r u z)⁻¹ • W (z, f z + ξ) := by
      rw [hcauchy, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
      (F := fun (n : ℕ) θ => deriv (circleMap 0 ρ₀) θ •
        (((evalA r u z) ^ n * (circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1)) * W (z, f z + circleMap 0 ρ₀ θ)))
      (f := fun θ => deriv (circleMap 0 ρ₀) θ •
        ((circleMap 0 ρ₀ θ - evalA r u z)⁻¹ • W (z, f z + circleMap 0 ρ₀ θ)))
      (bound := fun (n : ℕ) _ => (‖evalA r u z‖ / ρ₀) ^ n * B_W)
      (fun n => Continuous.aestronglyMeasurable (by
        have hcm := continuous_circleMap 0 ρ₀
        have hne : ∀ θ, circleMap 0 ρ₀ θ ≠ 0 := fun θ =>
          norm_ne_zero_iff.mp (by rw [circleMap_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ₀.ne')
        have hWc : Continuous (fun θ => W (z, f z + circleMap 0 ρ₀ θ)) :=
          hWz.continuousOn.comp_continuous hcm fun θ => by
            rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hρ₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]; dsimp only [ρ₀]; linarith
        exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ => deriv (circleMap 0 ρ₀) θ).smul
          ((continuous_const.mul (hcm.zpow₀ _ fun θ => Or.inl (hne θ))).mul hWc))))
      (fun n => Eventually.of_forall fun θ _ => by
        have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [deriv_circleMap, norm_smul, norm_mul, hξn, Complex.norm_I, mul_one, norm_mul, norm_mul,
          norm_pow, norm_zpow, hξn, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ]
        have hwb := hW_bd (z, f z + circleMap 0 ρ₀ θ) ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩ (by simp [hξn, ρ₀])
        calc ρ₀ * (‖evalA r u z‖ ^ n * (ρ₀ ^ n * ρ₀)⁻¹ * ‖W (z, f z + circleMap 0 ρ₀ θ)‖)
            ≤ ρ₀ * (‖evalA r u z‖ ^ n * (ρ₀ ^ n * ρ₀)⁻¹ * B_W) := by gcongr
          _ = (‖evalA r u z‖ / ρ₀) ^ n * B_W := by
              rw [div_pow ‖evalA r u z‖ ρ₀ n]
              have hne : ρ₀ ≠ 0 := hρ₀.ne'
              have : ρ₀ * (‖evalA r u z‖ ^ n * (ρ₀ ^ n * ρ₀)⁻¹ * B_W) = ‖evalA r u z‖ ^ n / ρ₀ ^ n * B_W := by
                field_simp [hne, (pow_pos hρ₀ n).ne']
              exact this)
      (Eventually.of_forall fun _ _ =>
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ₀).mpr hu_lt)).mul_right B_W)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Eventually.of_forall fun θ _ => by
        have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hξ_ne : circleMap 0 ρ₀ θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξn]; exact hρ₀.ne')
        have hgeom := hasSum_geometric_of_norm_lt_one (ξ := evalA r u z / circleMap 0 ρ₀ θ)
          (by rw [norm_div, hξn]; exact (div_lt_one hρ₀).mpr hu_lt)
        have hmul := ((hgeom.mul_left (circleMap 0 ρ₀ θ)⁻¹).mul_right
          (W (z, f z + circleMap 0 ρ₀ θ))).const_smul (deriv (circleMap 0 ρ₀) θ)
        convert hmul using 1
        · ext n; congr 1; rw [div_pow, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, pow_succ]; ring
        · congr 1; rw [smul_eq_mul, show (circleMap 0 ρ₀ θ)⁻¹ * (1 - evalA r u z / circleMap 0 ρ₀ θ)⁻¹ =
            (circleMap 0 ρ₀ θ - evalA r u z)⁻¹ by field_simp [hξ_ne]])
    have hts := (hsw.mul_left (2 * Real.pi * I)⁻¹).tsum_eq
    have hterm : ∀ n : ℕ, (2 * Real.pi * I)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 ρ₀) θ •
        (((evalA r u z) ^ n * (circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1)) * W (z, f z + circleMap 0 ρ₀ θ))) =
        c n z * (evalA r u z) ^ n := fun n => by
      have : (fun θ => deriv (circleMap 0 ρ₀) θ •
          (((evalA r u z) ^ n * (circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1)) * W (z, f z + circleMap 0 ρ₀ θ))) =
          fun θ => (evalA r u z) ^ n * (deriv (circleMap 0 ρ₀) θ •
            ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * W (z, f z + circleMap 0 ρ₀ θ))) := by
        ext θ; simp [smul_eq_mul]; ring
      rw [this, intervalIntegral.integral_const_mul]; dsimp only [c, circleIntegral]; ring
    simp_rw [hterm] at hts
    have hsum_c : Summable (fun n : ℕ => c n z * (evalA r u z) ^ n) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow]
        calc ‖c n z‖ * ‖evalA r u z‖ ^ n
            ≤ (B_W / ρ₀ ^ n) * ‖evalA r u z‖ ^ n := by gcongr; exact hc_bd n z (hz.symm ▸ h1) (hz.symm ▸ h2)
          _ = B_W * (‖evalA r u z‖ / ρ₀) ^ n := by rw [div_pow ‖evalA r u z‖ ρ₀ n]; ring)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ₀).mpr hu_lt)).mul_left B_W))
    rw [hW_int, show (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ₀), (ξ - evalA r u z)⁻¹ • W (z, f z + ξ) =
      ∑' n : ℕ, c n z * (evalA r u z) ^ n by simpa [circleIntegral] using hts.symm]
    rw [hsum_c.tsum_eq_zero_add,
      show (∑' b : ℕ, c (b + 1) z * evalA r u z ^ (b + 1)) =
        c (0 + 1) z * evalA r u z ^ (0 + 1) + ∑' n : ℕ, c (n + 1 + 1) z * evalA r u z ^ (n + 1 + 1) from
        (hsum_c.comp_injective Nat.succ_injective).tsum_eq_zero_add]
    simp [add_assoc]
  · -- Reality of `R u` when `W, f, u` are real.
    have hc_real : ∀ n : ℕ, IsReal (cSeq n) := fun n k =>
      isReal_laurentCoeff hr_pos (fun z hz => by
        dsimp only [c]
        rw [map_mul, map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        have hc_int : conj (∮ ξ in C(0, ρ₀), ξ ^ (-(n : ℤ) - 1) * W (z, f z + ξ)) =
            -(∮ ξ in C(0, ρ₀), ξ ^ (-(n : ℤ) - 1) * W (conj z, f (conj z) + ξ)) := by
          unfold circleIntegral; rw [← intervalIntegral.intervalIntegral_conj]
          have h1' : ∀ θ : ℝ, conj (deriv (circleMap 0 ρ₀) θ •
              ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * W (z, f z + circleMap 0 ρ₀ θ))) =
              -(deriv (circleMap 0 ρ₀) (-θ) •
                ((circleMap 0 ρ₀ (-θ)) ^ (-(n : ℤ) - 1) * W (conj z, f (conj z) + circleMap 0 ρ₀ (-θ)))) := fun θ => by
            have hcc : conj (circleMap 0 ρ₀ θ) = circleMap 0 ρ₀ (-θ) := by simp [circleMap_zero, ← exp_conj]
            have hξn : ‖circleMap 0 ρ₀ θ‖ = ρ₀ := by
              rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
              map_mul, map_zpow₀, hcc, ← hWr (z, f z + circleMap 0 ρ₀ θ) ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩
                (by simp [hξn]; dsimp only [ρ₀]; linarith),
              map_add, ← hfr z (hz.symm ▸ h1) (hz.symm ▸ h2), hcc, Complex.conj_I]
            ring
          simp_rw [h1', intervalIntegral.integral_neg]; congr 1
          have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
            (f := fun θ => deriv (circleMap 0 ρ₀) θ •
              ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * W (conj z, f (conj z) + circleMap 0 ρ₀ θ)))
          rw [hcomp]
          have hper : Function.Periodic
              (fun θ => deriv (circleMap 0 ρ₀) θ •
                ((circleMap 0 ρ₀ θ) ^ (-(n : ℤ) - 1) * W (conj z, f (conj z) + circleMap 0 ρ₀ θ)))
              (2 * Real.pi) := fun θ => by
            dsimp only; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 ρ₀ θ]
          simpa [sub_eq_add_neg] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
        rw [hc_int]; ring) k
    have hcp_real : ∀ k : ℕ, IsReal (convPow u k) := fun k => by
      induction k with
      | zero => exact IsReal.oneSeq
      | succ k ih => exact ih.conv hu
    intro k
    have hev : Continuous (fun x : WienerSeq => (x k).im) :=
      Complex.continuous_im.comp (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℤ => ℂ) 1 k).continuous
    exact isClosed_isReal.mem_of_tendsto
      (show Tendsto (fun N => ∑ n ∈ Finset.range N, conv (cSeq (n + 2)) (convPow u (n + 2))) atTop (𝓝 (R u)) from
        (Summable.of_norm (hR_sum u hule)).hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun N => by
        induction N with
        | zero => simp [IsReal.zero]
        | succ N ih => rw [Finset.sum_range_succ]; exact ih.add ((hc_real _).conv (hcp_real _))) k

/-! ### 3. Lemma 5.1: Matching at an inner circle -/

/-- **Lemma 5.1 (`lem:match`)**: Given `W(z, y)` holomorphic near `{(z, f z) | r₁ < ‖z‖ < r₂}`
with `W(z, f z) = w z` and `M(z) = ∂_y W(z, f z) ≠ 0`, factored as `M = z^k M_- M_+ = a M_+`,
every `w₀ ∈ WienerSeq` close to `wSeq` admits `f₀ ∈ P_+ A_r` and `q_- ∈ P_- A_r` with
`W(z, f₀(z)) = w₀(z) + a(z) q_-(z)` on `‖z‖ = r`, linear norm control, reality preservation,
and quadratic error `‖q_-‖ = O(t^2)` for variations `w₀ = w + t a h + O(t^2)` (`h ∈ P_+ A_r`). -/
theorem wiener_matching {r₁ r₂ r ρ B_W : ℝ} {W : ℂ × ℂ → ℂ} {f w : ℂ → ℂ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂) (hρ : 0 < ρ) (hB : 0 ≤ B_W)
    (hf_d : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hW_d : DifferentiableOn ℂ W {q : ℂ × ℂ | (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) ∧ ‖q.2 - f q.1‖ < ρ})
    (hW_bd : ∀ q : ℂ × ℂ, (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) → ‖q.2 - f q.1‖ ≤ ρ / 2 → ‖W q‖ ≤ B_W)
    (hw_eq : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → W (z, f z) = w z)
    (hM_ne : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → deriv (fun y => W (z, y)) (f z) ≠ 0)
    (hWr : ∀ q : ℂ × ℂ, (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) → ‖q.2 - f q.1‖ < ρ → W (conj q.1, conj q.2) = conj (W q))
    (hfr : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → f (conj z) = conj (f z)) :
    let fSeq := laurentSeq r f (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hf_d⟩
    let wSeq := laurentSeq r w (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2,
      (hW_d.comp (differentiableOn_id.prodMk hf_d) fun z hz => ⟨hz, by simp [hρ]⟩).congr fun z hz => (hw_eq z hz.1 hz.2).symm⟩
    let M : ℂ → ℂ := fun z => deriv (fun y => W (z, y)) (f z)
    ∃ (k : ℤ) (M_neg M_pos : ℂ → ℂ) (aSeq aInv MPosSeq MPosInv : WienerSeq) (δ₀ C C₂ : ℝ),
      0 < δ₀ ∧ 0 < C ∧ 0 < C₂ ∧
      DifferentiableOn ℂ M_pos (ball 0 r₂) ∧
      (∀ z ∈ ball 0 r₂, M_pos z ≠ 0) ∧
      (∀ z ∈ ball 0 r₂, M_pos (conj z) = conj (M_pos z)) ∧
      DifferentiableOn ℂ M_neg {z : ℂ | r₁ < ‖z‖} ∧
      (∀ z : ℂ, r₁ < ‖z‖ → M_neg z ≠ 0) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → M_neg (conj z) = conj (M_neg z)) ∧
      Tendsto M_neg (Bornology.cobounded ℂ) (𝓝 1) ∧
      (∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M z = z ^ k * M_neg z * M_pos z) ∧
      (∀ z : ℂ, ‖z‖ = r → evalA r aSeq z = z ^ k * M_neg z) ∧
      (∀ z : ℂ, ‖z‖ = r → evalA r aInv z = (z ^ k * M_neg z)⁻¹) ∧
      (∀ z : ℂ, ‖z‖ = r → evalA r MPosSeq z = M_pos z) ∧
      (∀ z : ℂ, ‖z‖ = r → evalA r MPosInv z = (M_pos z)⁻¹) ∧
      conv aSeq aInv = oneSeq ∧
      conv MPosSeq MPosInv = oneSeq ∧
      projNeg MPosSeq = 0 ∧ projNeg MPosInv = 0 ∧
      IsReal aSeq ∧ IsReal aInv ∧ IsReal MPosSeq ∧ IsReal MPosInv ∧
      (∀ w₀ : WienerSeq, ‖w₀ - wSeq‖ < δ₀ →
        ∃ f₀ q_neg : WienerSeq,
          projNeg (f₀ - fSeq) = 0 ∧
          projNonneg q_neg = 0 ∧
          ‖f₀ - fSeq‖ + ‖q_neg‖ ≤ C * ‖w₀ - wSeq‖ ∧
          (∀ z : ℂ, ‖z‖ = r → W (z, evalA r f₀ z) = evalA r w₀ z + (z ^ k * M_neg z) * evalA r q_neg z) ∧
          (IsReal w₀ → IsReal (f₀ - fSeq) ∧ IsReal q_neg) ∧
          (∀ (h : WienerSeq) (t : ℝ) (e : WienerSeq),
            projNeg h = 0 → w₀ = wSeq + (t : ℂ) • conv aSeq h + e →
            ‖q_neg‖ ≤ C₂ * (‖w₀ - wSeq‖ ^ 2 + ‖e‖))) := by
  intro fSeq wSeq M
  have hopen := (isOpen_lt (continuous_const (y := r₁)) (continuous_norm (E := ℂ))).inter
    (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := r₂)))
  have hr_pos : 0 < r := hr₁.trans h1
  obtain ⟨MSeq, R, C_R, hC_R_nn, hM_d, hMSeq_ev, hR_eval, hR_lip, hR_real⟩ :=
    wiener_taylor_expand hr₁ h1 h2 hρ hB hf_d hW_d hW_bd hw_eq
  have hMr : ∀ z : ℂ, r₁ < ‖z‖ → ‖z‖ < r₂ → M (conj z) = conj (M z) := fun z hlo hhi => by
    have hΩ_open : IsOpen {q : ℂ × ℂ | (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) ∧ ‖q.2 - f q.1‖ < ρ} := by
      refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
      have h1' := hopen.mem_nhds hq.1
      have h2' : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 - f p.1‖) q :=
        (continuousAt_snd.sub ((hf_d.continuousOn.continuousAt h1').comp continuousAt_fst)).norm
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h1', h2'.eventually (gt_mem_nhds hq.2)] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    have hc_mem : (conj z, f (conj z)) ∈ {q : ℂ × ℂ | (r₁ < ‖q.1‖ ∧ ‖q.1‖ < r₂) ∧ ‖q.2 - f q.1‖ < ρ} :=
      ⟨by simpa [Complex.norm_conj] using And.intro hlo hhi, by simp [hρ]⟩
    have hd_raw := ((hW_d.differentiableAt (hΩ_open.mem_nhds hc_mem)).hasFDerivAt.comp (f (conj z))
      ((hasFDerivAt_const (conj z) (f (conj z))).prodMk (hasFDerivAt_id (f (conj z))))).hasDerivAt
    have hd : HasDerivAt (fun y => W (conj z, y)) (M (conj z)) (f (conj z)) := by
      have hdeq : deriv (fun y => W (conj z, y)) (f (conj z)) = _ := hd_raw.deriv
      rw [show M (conj z) = deriv (fun y => W (conj z, y)) (f (conj z)) from rfl, hdeq]
      exact hd_raw
    have hder : HasDerivAt (fun y => conj (W (conj z, conj y))) (conj (M (conj z))) (f z) := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have hconj_0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Complex.continuous_conj.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
      have hct := (Complex.continuous_conj.continuousAt.tendsto.comp hd).comp hconj_0
      refine hct.congr' ?_
      filter_upwards with t
      simp [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, hfr z hlo hhi]
    have hev : (fun y => W (z, y)) =ᶠ[𝓝 (f z)] (fun y => conj (W (conj z, conj y))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy
      have hlt : ‖y - f z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hy
      rw [hWr (z, y) ⟨hlo, hhi⟩ hlt, Complex.conj_conj]
    have heq := (hder.congr_of_eventuallyEq hev).deriv
    simpa [M] using congrArg conj heq.symm
  obtain ⟨k, M_neg, M_pos, _, hMp_d, hMp_ne, hMn_d, hMn_ne, hMn_lim, hfac, hreal_fac⟩ :=
    wiener_hopf_factor hr₁ h1 h2 hM_d hM_ne
  obtain ⟨hMp_r, hMn_r⟩ := hreal_fac hMr
  -- Put `a`, `a⁻¹`, `M_pos`, `M_pos⁻¹` into `WienerSeq`.
  have hAnn_sub : ∀ z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}, z ≠ 0 := fun z hz => norm_pos_iff.mp (hr₁.trans hz.1)
  have ha_d : DifferentiableOn ℂ (fun z => z ^ k * M_neg z) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (show DifferentiableOn ℂ (fun z : ℂ => z ^ k) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} from
      fun z hz => (hasDerivAt_zpow k z (Or.inl (hAnn_sub z hz))).differentiableAt.differentiableWithinAt).mul
      (hMn_d.mono fun z hz => hz.1)
  have ha_inv_d : DifferentiableOn ℂ (fun z => (z ^ k * M_neg z)⁻¹) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    ha_d.inv fun z hz => mul_ne_zero (zpow_ne_zero k (hAnn_sub z hz)) (hMn_ne z hz.1)
  have hMp_ann_d : DifferentiableOn ℂ M_pos {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    hMp_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2
  have hMp_inv_ann_d : DifferentiableOn ℂ (fun z => (M_pos z)⁻¹) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    hMp_ann_d.inv fun z hz => hMp_ne z (mem_ball_zero_iff.mpr hz.2)
  let aSeq := laurentSeq r (fun z => z ^ k * M_neg z) hr_pos ⟨r₁, r₂, hr₁, h1, h2, ha_d⟩
  let aInv := laurentSeq r (fun z => (z ^ k * M_neg z)⁻¹) hr_pos ⟨r₁, r₂, hr₁, h1, h2, ha_inv_d⟩
  let MPosSeq := laurentSeq r M_pos hr_pos ⟨r₁, r₂, hr₁, h1, h2, hMp_ann_d⟩
  let MPosInv := laurentSeq r (fun z => (M_pos z)⁻¹) hr_pos ⟨r₁, r₂, hr₁, h1, h2, hMp_inv_ann_d⟩
  have hev_fn : ∀ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
      (z : ℂ), ‖z‖ = r → evalA r (laurentSeq r g hr_pos ⟨r₁, r₂, hr₁, h1, h2, hg⟩) z = g z := by
    intro g hg z hz
    let s₁ := (r₁ + r) / 2; let s₂ := (r + r₂) / 2
    have hs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith
    have hrs₁ : s₁ < r := by dsimp only [s₁]; linarith
    have hrs₂ : r < s₂ := by dsimp only [s₂]; linarith
    have hs₂ : s₂ < r₂ := by dsimp only [s₂]; linarith
    have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
      (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn
      (hg.continuousOn.mono fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩)
    exact evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right Bg 0) hg
      (fun w a b => (hBg w ⟨a, b⟩).trans (le_max_left Bg 0)) (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂)
  have ha_ev := hev_fn _ ha_d
  have hai_ev := hev_fn _ ha_inv_d
  have hMp_ev := hev_fn _ hMp_ann_d
  have hMpi_ev := hev_fn _ hMp_inv_ann_d
  have ha_mul : conv aSeq aInv = oneSeq := eq_of_evalA_eq hr_pos fun z hz => by
    rw [evalA_conv hr_pos _ _ hz, ha_ev z hz, hai_ev z hz, evalA_oneSeq,
      mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero k (norm_pos_iff.mp (hr_pos.trans_eq hz.symm)))
        (hMn_ne z (hz.symm ▸ h1)))]
  have hMp_mul : conv MPosSeq MPosInv = oneSeq := eq_of_evalA_eq hr_pos fun z hz => by
    rw [evalA_conv hr_pos _ _ hz, hMp_ev z hz, hMpi_ev z hz, evalA_oneSeq,
      mul_inv_cancel₀ (hMp_ne z (mem_ball_zero_iff.mpr (hz.symm ▸ h2)))]
  have hM_eq_prod : MSeq = conv aSeq MPosSeq := eq_of_evalA_eq hr_pos fun z hz => by
    rw [hMSeq_ev z hz, evalA_conv hr_pos _ _ hz, ha_ev z hz, hMp_ev z hz]
    exact hfac z (hz.symm ▸ h1) (hz.symm ▸ h2)
  have hneg0_of_ball : ∀ (g : ℂ → ℂ) (hg_d : DifferentiableOn ℂ g (ball 0 r₂)),
      projNeg (laurentSeq r g hr_pos ⟨r₁, r₂, hr₁, h1, h2, hg_d.mono fun z hz => mem_ball_zero_iff.mpr hz.2⟩) = 0 := by
    intro g hg_d; ext n
    simp only [projNeg, projSet_apply, mem_ofPred_eq, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hn
    · simp only [laurentSeq_apply, laurentCoeff]
      let m : ℕ := (-n - 1).toNat
      have hm : (-n - 1 : ℤ) = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hcongr : (∮ w in C(0, r), w ^ (-n - 1) * g w) = ∮ w in C(0, r), w ^ m * g w :=
        circleIntegral.integral_congr hr_pos.le fun w _ => by rw [hm, zpow_natCast]
      have hdiff_m : DifferentiableOn ℂ (fun w => w ^ m * g w) (ball 0 r₂) :=
        (differentiableOn_id.pow m).mul hg_d
      have hz := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr_pos.le
        (s := ∅) countable_empty (hdiff_m.continuousOn.mono (closedBall_subset_ball h2))
        (fun w hw => hdiff_m.differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball h2 (ball_subset_closedBall hw.1))))
      rw [hcongr, hz]; simp
    · rfl
  have hMp_neg0 : projNeg MPosSeq = 0 := hneg0_of_ball M_pos hMp_d
  have hMpi_neg0 : projNeg MPosInv = 0 :=
    hneg0_of_ball (fun z => (M_pos z)⁻¹) (hMp_d.inv hMp_ne)
  have ha_real : IsReal aSeq := fun n =>
    isReal_laurentCoeff hr_pos (fun z hz => by rw [map_mul, map_zpow₀, hMn_r z (hz.symm ▸ h1)]) n
  have hai_real : IsReal aInv := fun n =>
    isReal_laurentCoeff hr_pos (fun z hz => by rw [map_inv₀, map_mul, map_zpow₀, hMn_r z (hz.symm ▸ h1)]) n
  have hMp_real : IsReal MPosSeq := fun n =>
    isReal_laurentCoeff hr_pos (fun z hz => hMp_r z (mem_ball_zero_iff.mpr (hz.symm ▸ h2))) n
  have hMpi_real : IsReal MPosInv := fun n =>
    isReal_laurentCoeff hr_pos (fun z hz => by rw [map_inv₀, hMp_r z (mem_ball_zero_iff.mpr (hz.symm ▸ h2))]) n
  -- Contraction mapping setup on `closedBall 0 η ∩ {δ | projNeg δ = 0}`!
  let L₁ := ‖MPosInv‖ * ‖aInv‖
  let K_lip := L₁ * C_R + 1
  have hK_lip_pos : 0 < K_lip := by positivity
  let η : ℝ := min (ρ / 4) (1 / (4 * K_lip))
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le_ρ : η ≤ (ρ / 2) / 2 := by dsimp only [η]; exact (min_le_left _ _).trans_eq (by ring)
  let δ₀ : ℝ := η / (2 * (L₁ + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let C : ℝ := 2 * (L₁ + 1) + ‖aInv‖ * (1 + (‖MSeq‖ + C_R * η) * (2 * (L₁ + 1))) + 1
  have hC_pos : 0 < C := by positivity
  let C₂ : ℝ := ‖aInv‖ * (C_R * (2 * (L₁ + 1)) ^ 2 + 1) + 1
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨k, M_neg, M_pos, aSeq, aInv, MPosSeq, MPosInv, δ₀, C, C₂,
    hδ₀_pos, hC_pos, hC₂_pos, hMp_d, hMp_ne, hMp_r, hMn_d, hMn_ne, hMn_r, hMn_lim,
    hfac, ha_ev, hai_ev, hMp_ev, hMpi_ev, ha_mul, hMp_mul, hMp_neg0, hMpi_neg0,
    ha_real, hai_real, hMp_real, hMpi_real, fun w₀ hw₀ => ?_⟩
  let T : WienerSeq → WienerSeq := fun δ => conv MPosInv (projNonneg (conv aInv (w₀ - wSeq - R δ)))
  have hT_maps : ∀ {S : Set WienerSeq}, S ⊆ closedBall 0 η ∩ {δ | projNeg δ = 0} →
      (∀ δ ∈ S, T δ ∈ S) → True := fun _ _ => trivial
  have hT_ball : MapsTo T (closedBall 0 η ∩ {δ | projNeg δ = 0}) (closedBall 0 η ∩ {δ | projNeg δ = 0}) := by
    intro δ ⟨hδ_b, _⟩
    have hδ_le : ‖δ‖ ≤ η := mem_closedBall_zero_iff.mp hδ_b
    refine ⟨mem_closedBall_zero_iff.mpr ?_, projNonneg_conv_of_nonneg hMpi_neg0 (projNeg_projNonneg _)⟩
    calc ‖T δ‖
        ≤ ‖MPosInv‖ * ‖projNonneg (conv aInv (w₀ - wSeq - R δ))‖ := norm_conv_le _ _
      _ ≤ ‖MPosInv‖ * ‖conv aInv (w₀ - wSeq - R δ)‖ :=
          mul_le_mul_of_nonneg_left (norm_projSet_le _ _) (norm_nonneg _)
      _ ≤ ‖MPosInv‖ * (‖aInv‖ * ‖w₀ - wSeq - R δ‖) :=
          mul_le_mul_of_nonneg_left (norm_conv_le _ _) (norm_nonneg _)
      _ = L₁ * ‖w₀ - wSeq - R δ‖ := by dsimp only [L₁]; ring
      _ ≤ L₁ * (‖w₀ - wSeq‖ + C_R * ‖δ‖ ^ 2) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl (hR_eval δ (hδ_le.trans hη_le_ρ)).2)
      _ ≤ η / 2 + L₁ * C_R * η * η := by
          have h1' : L₁ * ‖w₀ - wSeq‖ ≤ η / 2 := by
            calc L₁ * ‖w₀ - wSeq‖ ≤ (L₁ + 1) * δ₀ := by
                  exact mul_le_mul (by linarith) hw₀.le (norm_nonneg _) (by positivity)
              _ = η / 2 := by dsimp only [δ₀]; field_simp [show (L₁ + 1 : ℝ) ≠ 0 by positivity]
          have h2' : L₁ * (C_R * ‖δ‖ ^ 2) ≤ L₁ * C_R * η * η := by
            rw [sq]; calc L₁ * (C_R * (‖δ‖ * ‖δ‖)) = L₁ * C_R * ‖δ‖ * ‖δ‖ := by ring
              _ ≤ L₁ * C_R * η * η := by gcongr
          linarith
      _ ≤ η := by
          have hηK : K_lip * η ≤ 1 / 4 := by
            calc K_lip * η ≤ K_lip * (1 / (4 * K_lip)) := by gcongr; exact min_le_right _ _
              _ = 1 / 4 := by field_simp [hK_lip_pos.ne']
          have hLC : L₁ * C_R * η ≤ 1 / 4 := by dsimp only [K_lip] at hηK; nlinarith [hη_pos]
          nlinarith [hη_pos]
  have hT_lip : ∀ δ₁ ∈ closedBall (0 : WienerSeq) η, ∀ δ₂ ∈ closedBall (0 : WienerSeq) η,
      ‖T δ₁ - T δ₂‖ ≤ (1 / 2 : ℝ) * ‖δ₁ - δ₂‖ := fun δ₁ hδ₁ δ₂ hδ₂ => by
    have h1' : ‖δ₁‖ ≤ η := mem_closedBall_zero_iff.mp hδ₁
    have h2' : ‖δ₂‖ ≤ η := mem_closedBall_zero_iff.mp hδ₂
    have hsub : T δ₁ - T δ₂ = conv MPosInv (projNonneg (conv aInv (R δ₂ - R δ₁))) := by
      dsimp only [T]; rw [← conv_sub, ← projSet_sub, ← conv_sub]; congr 3; abel
    rw [hsub]
    have hηK : L₁ * C_R * (2 * η) ≤ 1 / 2 := by
      have : K_lip * η ≤ 1 / 4 := by
        calc K_lip * η ≤ K_lip * (1 / (4 * K_lip)) := by gcongr; exact min_le_right _ _
          _ = 1 / 4 := by field_simp [hK_lip_pos.ne']
      dsimp only [K_lip] at this; nlinarith [hη_pos]
    calc ‖conv MPosInv (projNonneg (conv aInv (R δ₂ - R δ₁)))‖
        ≤ L₁ * ‖R δ₂ - R δ₁‖ := by
          calc _ ≤ ‖MPosInv‖ * ‖projNonneg (conv aInv (R δ₂ - R δ₁))‖ := norm_conv_le _ _
            _ ≤ ‖MPosInv‖ * ‖conv aInv (R δ₂ - R δ₁)‖ :=
                mul_le_mul_of_nonneg_left (norm_projSet_le _ _) (norm_nonneg _)
            _ ≤ ‖MPosInv‖ * (‖aInv‖ * ‖R δ₂ - R δ₁‖) :=
                mul_le_mul_of_nonneg_left (norm_conv_le _ _) (norm_nonneg _)
            _ = L₁ * ‖R δ₂ - R δ₁‖ := by dsimp only [L₁]; ring
      _ ≤ L₁ * (C_R * (‖δ₂‖ + ‖δ₁‖) * ‖δ₂ - δ₁‖) := by
          gcongr; exact hR_lip δ₂ δ₁ (h2'.trans hη_le_ρ) (h1'.trans hη_le_ρ)
      _ ≤ (L₁ * C_R * (2 * η)) * ‖δ₁ - δ₂‖ := by
          rw [norm_sub_rev]
          have : ‖δ₂‖ + ‖δ₁‖ ≤ 2 * η := by linarith
          calc L₁ * (C_R * (‖δ₂‖ + ‖δ₁‖) * ‖δ₁ - δ₂‖)
              = (L₁ * C_R * (‖δ₂‖ + ‖δ₁‖)) * ‖δ₁ - δ₂‖ := by ring
            _ ≤ (L₁ * C_R * (2 * η)) * ‖δ₁ - δ₂‖ := by gcongr
      _ ≤ (1 / 2 : ℝ) * ‖δ₁ - δ₂‖ := by gcongr
  -- Solve fixed point in `closedBall 0 η ∩ {projNeg = 0}` (and `∩ {IsReal}` if `IsReal w₀`).
  have hfp_ex : ∃ δ : WienerSeq, δ ∈ closedBall 0 η ∧ projNeg δ = 0 ∧ T δ = δ ∧
      (IsReal w₀ → IsReal δ) := by
    have hw_r : IsReal wSeq := fun n =>
      isReal_laurentCoeff hr_pos (fun z hz => by
        rw [← hw_eq (conj z) (by simpa [Complex.norm_conj] using hz.symm ▸ h1)
              (by simpa [Complex.norm_conj] using hz.symm ▸ h2),
            ← hw_eq z (hz.symm ▸ h1) (hz.symm ▸ h2),
            hfr z (hz.symm ▸ h1) (hz.symm ▸ h2),
            hWr (z, f z) ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩ (by simp [hρ])]) n
    by_cases hwr : IsReal w₀
    · let S := closedBall (0 : WienerSeq) η ∩ {δ | projNeg δ = 0} ∩ {δ | IsReal δ}
      have hSc : IsComplete S :=
        ((isClosed_closedBall.inter isClosed_nonneg).inter isClosed_isReal).isComplete
      have hSm : MapsTo T S S := fun δ ⟨h1', hδr⟩ =>
        ⟨hT_ball h1', hMpi_real.conv ((hai_real.conv ((hwr.sub hw_r).sub
          (hR_real hWr hfr δ ((mem_closedBall_zero_iff.mp h1'.1).trans hη_le_ρ) hδr))).projSet _)⟩
      have hcontr : ContractingWith (1 / 2 : NNReal) (hSm.restrict T S S) :=
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => by
          simpa [dist_eq_norm, Subtype.dist_eq, MapsTo.val_restrict_apply] using
            hT_lip x.1 x.2.1.1 y.1 y.2.1.1⟩
      obtain ⟨δ, hδS, hfix, _, _⟩ := hcontr.exists_fixedPoint' hSc hSm
        ⟨⟨mem_closedBall_self hη_pos.le, by simp [projNeg, projSet_zero]⟩, IsReal.zero⟩
        (edist_ne_top _ _)
      exact ⟨δ, hδS.1.1, hδS.1.2, hfix, fun _ => hδS.2⟩
    · let S := closedBall (0 : WienerSeq) η ∩ {δ | projNeg δ = 0}
      have hSc : IsComplete S := (isClosed_closedBall.inter isClosed_nonneg).isComplete
      have hcontr : ContractingWith (1 / 2 : NNReal) (hT_ball.restrict T S S) :=
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => by
          simpa [dist_eq_norm, Subtype.dist_eq, MapsTo.val_restrict_apply] using
            hT_lip x.1 x.2.1 y.1 y.2.1⟩
      obtain ⟨δ, hδS, hfix, _, _⟩ := hcontr.exists_fixedPoint' hSc hT_ball
        ⟨mem_closedBall_self hη_pos.le, by simp [projNeg, projSet_zero]⟩
        (edist_ne_top _ _)
      exact ⟨δ, hδS.1, hδS.2, hfix, fun h => (hwr h).elim⟩
  obtain ⟨δ, hδ_b, hδ_neg0, hfix, hδ_real⟩ := hfp_ex
  have hδ_le : ‖δ‖ ≤ η := mem_closedBall_zero_iff.mp hδ_b
  let q_neg : WienerSeq := projNeg (conv aInv (wSeq + conv MSeq δ + R δ - w₀))
  have hT0 : ‖T 0‖ ≤ L₁ * ‖w₀ - wSeq‖ := by
    have hR0 : R 0 = 0 := by
      have := (hR_eval 0 (by simp; positivity)).2; simpa using this
    calc ‖T 0‖ ≤ ‖MPosInv‖ * ‖projNonneg (conv aInv (w₀ - wSeq - R 0))‖ := norm_conv_le _ _
      _ ≤ ‖MPosInv‖ * (‖aInv‖ * ‖w₀ - wSeq‖) := by
          rw [hR0, sub_zero]
          exact mul_le_mul_of_nonneg_left ((norm_projSet_le _ _).trans (norm_conv_le _ _)) (norm_nonneg _)
      _ = L₁ * ‖w₀ - wSeq‖ := by dsimp only [L₁]; ring
  have hδ_bnd : ‖δ‖ ≤ 2 * L₁ * ‖w₀ - wSeq‖ := by
    have h1' : ‖δ - T 0‖ ≤ (1 / 2 : ℝ) * ‖δ‖ := by
      have h := hT_lip δ hδ_b 0 (mem_closedBall_self hη_pos.le)
      rwa [hfix, sub_zero] at h
    have htri := norm_sub_norm_le δ (T 0)
    linarith [h1', hT0, htri]
  have hproj_eq : projNonneg (conv aInv (wSeq + conv MSeq δ + R δ - w₀)) = 0 := by
    have h1' : conv MPosSeq δ = projNonneg (conv aInv (w₀ - wSeq - R δ)) := by
      calc conv MPosSeq δ = conv MPosSeq (T δ) := by rw [hfix]
        _ = conv (conv MPosSeq MPosInv) (projNonneg (conv aInv (w₀ - wSeq - R δ))) := by
            dsimp only [T]; rw [conv_assoc]
        _ = projNonneg (conv aInv (w₀ - wSeq - R δ)) := by rw [hMp_mul, delta_zero_conv]
    have h2' : conv aInv (conv MSeq δ) = conv MPosSeq δ := by
      rw [hM_eq_prod, conv_assoc, ← conv_assoc aInv, conv_comm aInv aSeq, ha_mul, delta_zero_conv]
    have h3' : conv aInv (wSeq + conv MSeq δ + R δ - w₀) =
        conv MPosSeq δ - conv aInv (w₀ - wSeq - R δ) := by
      rw [← h2', ← conv_sub]; congr 1; abel
    rw [h3']; dsimp only [projNonneg]; rw [projSet_sub]
    change projNonneg (conv MPosSeq δ) - projNonneg (conv aInv (w₀ - wSeq - R δ)) = 0
    rw [projNonneg_eq_self_of_projNeg_zero (projNonneg_conv_of_nonneg hMp_neg0 hδ_neg0), h1', sub_self]
  have hmatch_seq : wSeq + conv MSeq δ + R δ = w₀ + conv aSeq q_neg := by
    have hq_eq : conv aInv (wSeq + conv MSeq δ + R δ - w₀) = q_neg := by
      rw [← projNonneg_add_projNeg (conv aInv (wSeq + conv MSeq δ + R δ - w₀)), hproj_eq, zero_add]
    have := congrArg (conv aSeq) hq_eq
    rw [← conv_assoc, ha_mul, delta_zero_conv] at this
    exact eq_add_of_sub_eq' this
  have hq_bnd : ‖q_neg‖ ≤ ‖aInv‖ * (‖w₀ - wSeq‖ + ‖MSeq‖ * ‖δ‖ + C_R * ‖δ‖ ^ 2) := by
    have hRδ := (hR_eval δ (hδ_le.trans hη_le_ρ)).2
    have hdiff : wSeq + conv MSeq δ + R δ - w₀ = conv MSeq δ + R δ - (w₀ - wSeq) := by abel
    calc ‖q_neg‖ ≤ ‖conv aInv (wSeq + conv MSeq δ + R δ - w₀)‖ := norm_projSet_le _ _
      _ ≤ ‖aInv‖ * ‖wSeq + conv MSeq δ + R δ - w₀‖ := norm_conv_le _ _
      _ ≤ ‖aInv‖ * (‖w₀ - wSeq‖ + ‖MSeq‖ * ‖δ‖ + C_R * ‖δ‖ ^ 2) := by
          gcongr; rw [hdiff]
          calc ‖conv MSeq δ + R δ - (w₀ - wSeq)‖
              ≤ ‖conv MSeq δ + R δ‖ + ‖w₀ - wSeq‖ := norm_sub_le _ _
            _ ≤ ‖conv MSeq δ‖ + ‖R δ‖ + ‖w₀ - wSeq‖ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ ‖MSeq‖ * ‖δ‖ + C_R * ‖δ‖ ^ 2 + ‖w₀ - wSeq‖ := by
                linarith [norm_conv_le MSeq δ, hRδ]
            _ = ‖w₀ - wSeq‖ + ‖MSeq‖ * ‖δ‖ + C_R * ‖δ‖ ^ 2 := by ring
  have hw_r : IsReal wSeq := fun n =>
    isReal_laurentCoeff hr_pos (fun z hz => by
      rw [← hw_eq (conj z) (by simpa [Complex.norm_conj] using hz.symm ▸ h1)
            (by simpa [Complex.norm_conj] using hz.symm ▸ h2),
          ← hw_eq z (hz.symm ▸ h1) (hz.symm ▸ h2),
          hfr z (hz.symm ▸ h1) (hz.symm ▸ h2),
          hWr (z, f z) ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩ (by simp [hρ])]) n
  have hM_real : IsReal MSeq := by
    rw [hM_eq_prod]; exact ha_real.conv hMp_real
  refine ⟨fSeq + δ, q_neg, by simpa using hδ_neg0, projNonneg_projNeg _, ?_, ?_, ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    have hL₁_nn : 0 ≤ L₁ := by positivity
    have hδ2 : C_R * ‖δ‖ ^ 2 ≤ C_R * η * (2 * L₁ * ‖w₀ - wSeq‖) := by
      rw [sq]; calc C_R * (‖δ‖ * ‖δ‖) ≤ C_R * (η * (2 * L₁ * ‖w₀ - wSeq‖)) := by gcongr
        _ = C_R * η * (2 * L₁ * ‖w₀ - wSeq‖) := by ring
    have hC_ge : 2 * L₁ + ‖aInv‖ * (1 + ‖MSeq‖ * (2 * L₁) + C_R * η * (2 * L₁)) ≤ C := by
      have h1' : ‖MSeq‖ * (2 * L₁) + C_R * η * (2 * L₁) ≤ (‖MSeq‖ + C_R * η) * (2 * (L₁ + 1)) := by
        have : (‖MSeq‖ + C_R * η) * (2 * L₁) ≤ (‖MSeq‖ + C_R * η) * (2 * (L₁ + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      dsimp only [C]
      have h2' := mul_le_mul_of_nonneg_left (add_le_add_left h1' 1) (norm_nonneg aInv)
      linarith
    calc ‖δ‖ + ‖q_neg‖
        ≤ 2 * L₁ * ‖w₀ - wSeq‖ + ‖aInv‖ * (‖w₀ - wSeq‖ + ‖MSeq‖ * ‖δ‖ + C_R * ‖δ‖ ^ 2) :=
          add_le_add hδ_bnd hq_bnd
      _ ≤ 2 * L₁ * ‖w₀ - wSeq‖ + ‖aInv‖ * (‖w₀ - wSeq‖ + ‖MSeq‖ * (2 * L₁ * ‖w₀ - wSeq‖) +
            C_R * η * (2 * L₁ * ‖w₀ - wSeq‖)) := by
          gcongr
      _ = (2 * L₁ + ‖aInv‖ * (1 + ‖MSeq‖ * (2 * L₁) + C_R * η * (2 * L₁))) * ‖w₀ - wSeq‖ := by ring
      _ ≤ C * ‖w₀ - wSeq‖ := mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _)
  · intro z hz
    have h := (hR_eval δ (hδ_le.trans hη_le_ρ)).1 z hz
    rw [← h, hmatch_seq, evalA_add r _ _ hz hr_pos, evalA_conv hr_pos _ _ hz, ha_ev z hz]
  · intro hwr
    have hδr := hδ_real hwr
    simp only [add_sub_cancel_left]
    exact ⟨hδr, (hai_real.conv (((hw_r.add (hM_real.conv hδr)).add
      (hR_real hWr hfr δ (hδ_le.trans hη_le_ρ) hδr)).sub hwr)).projSet _⟩
  · intro h t e hh hw₀_eq
    have hq_eq : q_neg = projNeg (conv aInv (R δ - e)) := by
      have hsub : wSeq + conv MSeq δ + R δ - w₀ =
          conv aSeq (conv MPosSeq δ - (t : ℂ) • h) + (R δ - e) := by
        rw [hw₀_eq, hM_eq_prod, conv_sub, conv_smul, ← conv_assoc]; abel
      dsimp only [q_neg]
      rw [hsub, conv_add, ← conv_assoc, conv_comm aInv aSeq, ha_mul, delta_zero_conv]
      dsimp only [projNeg]; rw [projSet_add]
      have hz : projSet {k | k < 0} (conv MPosSeq δ - (t : ℂ) • h) = 0 := by
        rw [projSet_sub, projSet_smul]
        change projNeg (conv MPosSeq δ) - (t : ℂ) • projNeg h = 0
        rw [projNonneg_conv_of_nonneg hMp_neg0 hδ_neg0, hh]; simp
      rw [hz, zero_add]
    rw [hq_eq]
    calc ‖projNeg (conv aInv (R δ - e))‖
        ≤ ‖aInv‖ * ‖R δ - e‖ := (norm_projSet_le _ _).trans (norm_conv_le _ _)
      _ ≤ ‖aInv‖ * (C_R * ‖δ‖ ^ 2 + ‖e‖) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add (hR_eval δ (hδ_le.trans hη_le_ρ)).2 le_rfl)
      _ ≤ ‖aInv‖ * (C_R * (2 * L₁ * ‖w₀ - wSeq‖) ^ 2 + ‖e‖) := by gcongr
      _ ≤ C₂ * (‖w₀ - wSeq‖ ^ 2 + ‖e‖) := by
          have hL₁_nn : 0 ≤ L₁ := by positivity
          have hsq : (2 * L₁ * ‖w₀ - wSeq‖) ^ 2 ≤ (2 * (L₁ + 1)) ^ 2 * ‖w₀ - wSeq‖ ^ 2 := by
            rw [mul_pow]; gcongr; linarith
          calc ‖aInv‖ * (C_R * (2 * L₁ * ‖w₀ - wSeq‖) ^ 2 + ‖e‖)
              ≤ ‖aInv‖ * (C_R * ((2 * (L₁ + 1)) ^ 2 * ‖w₀ - wSeq‖ ^ 2) + ‖e‖) := by gcongr
            _ ≤ ‖aInv‖ * ((C_R * (2 * (L₁ + 1)) ^ 2 + 1) * (‖w₀ - wSeq‖ ^ 2 + ‖e‖)) := by
                have hcr : 0 ≤ C_R * (2 * (L₁ + 1)) ^ 2 := by positivity
                gcongr; nlinarith [hcr, sq_nonneg ‖w₀ - wSeq‖, norm_nonneg e]
            _ = (‖aInv‖ * (C_R * (2 * (L₁ + 1)) ^ 2 + 1)) * (‖w₀ - wSeq‖ ^ 2 + ‖e‖) := by ring
            _ ≤ C₂ * (‖w₀ - wSeq‖ ^ 2 + ‖e‖) := by
                gcongr; dsimp only [C₂]; linarith

end WienerAlgebra
