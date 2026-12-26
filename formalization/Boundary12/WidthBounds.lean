module

public import Boundary12.Centers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 8.1 (eqs. 8.1–8.5, Lemma 8.1): continuation of retained phase-0 centers
under allowed phases `ϕ`, conjugation pairing for odd `ϕ`, omitted-center bound,
width `B`, density `M₀`, height envelope `H = B M₀`, dyadic-shell sums (8.3),
uniform Lipschitz bound on `B`, and logarithmic integral bounds (8.4)–(8.5). -/

@[expose] public section
noncomputable section
open Metric Set Filter MeasureTheory DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

/-! ### 1. Conjugation symmetry of primitive cusps and centers -/

/-- Complex conjugation sends `parabAut ξ b x` to `parabAut (conj ξ) (-b) (conj x)`. -/
theorem parabAut_conj (ξ : ℂ) (b : ℝ) (x : ℂ) :
    conj (parabAut ξ b x) = parabAut (conj ξ) (-b) (conj x) := by
  unfold parabAut
  simp only [map_div₀, map_add, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj, Complex.ofReal_neg]
  have h1 : (b : ℂ) * conj ξ + (-2 * Complex.I - b) * conj x =
      -((-b : ℂ) * conj ξ + (2 * Complex.I - -b) * conj x) := by ring
  have h2 : (b : ℂ) + -2 * Complex.I - b * ξ * conj x =
      -(((-b : ℂ) + 2 * Complex.I) - -b * ξ * conj x) := by ring
  simp only [mul_neg] at h1 h2 ⊢
  rw [show (b : ℂ) * conj ξ + (-(2 * Complex.I) - b) * conj x =
      -((-b : ℂ) * conj ξ + (2 * Complex.I - -b) * conj x) by ring,
    show (b : ℂ) + -(2 * Complex.I) - b * ξ * conj x =
      -(((-b : ℂ) + 2 * Complex.I) - -b * ξ * conj x) by ring,
    neg_div_neg_eq]

/-- Conjugation preserves `U`. -/
private theorem conj_mem_U {x : ℂ} (hx : x ∈ U) : conj x ∈ U := by
  simpa [mem_ball_zero_iff] using hx

/-- Conjugation preserves `IsPrimitiveCusp` for a conjugation-symmetric covering family `C`. -/
theorem isPrimitiveCusp_conj {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    (C : CoverFamily V c₀ i₀ u) {ζ ξ : ℂ} {h : ℝ} (hζ : ζ ∈ T)
    (H : IsPrimitiveCusp (C.π ζ 0) ξ h) :
    IsPrimitiveCusp (C.π (conj ζ) 0) (conj ξ) h := by
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have hl0 : |Real.log ‖ζ‖| < C.s₀ := by simp [hζ_n, C.hs₀]
  have hE0 : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hE0_c : (fun i : Fin p => (conj ((0 : Fin p → ℂ × ℂ) i).1, conj ((0 : Fin p → ℂ × ℂ) i).2)) = 0 := by
    ext i <;> simp
  have hG_U : C.G ζ 0 = U := C.hG_unit ζ 0 hζ_n hE0 (fun _ => by simp)
  have hG_cU : C.G (conj ζ) 0 = U := C.hG_unit (conj ζ) 0 (by simp [hζ_n]) hE0 (fun _ => by simp)
  have hπ_sym : ∀ x ∈ U, C.π (conj ζ) 0 (conj x) = conj (C.π ζ 0 x) := fun x hx => by
    have := C.hπ_conj ζ 0 hζ_ne hl0 hE0 x (hG_U.symm ▸ hx)
    rwa [hE0_c] at this
  have hdeck_conj : ∀ b : ℝ, IsDeck (C.π ζ 0) (parabAut ξ b) →
      IsDeck (C.π (conj ζ) 0) (parabAut (conj ξ) (-b)) := by
    intro b hd
    have hξc_n : ‖conj ξ‖ = 1 := by simp [H.1]
    refine ⟨parabAut_diffOn hξc_n (-b), fun x hx => parabAut_mem_U hξc_n (-b) hx, fun x hx => ?_,
      parabAut (conj ξ) b, parabAut_diffOn hξc_n b, fun x hx => parabAut_mem_U hξc_n b hx,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hcx : conj x ∈ U := conj_mem_U hx
      have h1 := hπ_sym (parabAut ξ b (conj x)) (hd.2.1 hcx)
      rw [parabAut_conj ξ b (conj x), Complex.conj_conj] at h1
      rw [h1, hd.2.2.1 (conj x) hcx, ← hπ_sym (conj x) hcx, Complex.conj_conj]
    · rw [parabAut_add hξc_n (-b) b hx, neg_add_cancel, parabAut_zero_param]
    · rw [parabAut_add hξc_n b (-b) hx, add_neg_cancel, parabAut_zero_param]
  have hdeck_unconj : ∀ b : ℝ, IsDeck (C.π (conj ζ) 0) (parabAut (conj ξ) b) →
      IsDeck (C.π ζ 0) (parabAut ξ (-b)) := by
    intro b hd
    have hξ_n : ‖ξ‖ = 1 := H.1
    refine ⟨parabAut_diffOn hξ_n (-b), fun x hx => parabAut_mem_U hξ_n (-b) hx, fun x hx => ?_,
      parabAut ξ b, parabAut_diffOn hξ_n b, fun x hx => parabAut_mem_U hξ_n b hx,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hcx : conj x ∈ U := conj_mem_U hx
      have h1 := hπ_sym (parabAut ξ (-b) x) (parabAut_mem_U hξ_n (-b) hx)
      rw [parabAut_conj ξ (-b) x, neg_neg] at h1
      have h2 := congrArg conj h1
      rw [Complex.conj_conj, hd.2.2.1 (conj x) hcx, hπ_sym x hx, Complex.conj_conj] at h2
      exact h2.symm
    · rw [parabAut_add hξ_n (-b) b hx, neg_add_cancel, parabAut_zero_param]
    · rw [parabAut_add hξ_n b (-b) hx, add_neg_cancel, parabAut_zero_param]
  refine ⟨by simp [H.1], H.2.1, ?_, fun b hb => ?_⟩
  · have hinv_deck : IsDeck (C.π ζ 0) (parabAut ξ (-h⁻¹)) := by
      have hξ_n : ‖ξ‖ = 1 := H.1
      refine ⟨parabAut_diffOn hξ_n (-h⁻¹), fun x hx => parabAut_mem_U hξ_n (-h⁻¹) hx, fun x hx => ?_,
        parabAut ξ h⁻¹, parabAut_diffOn hξ_n h⁻¹, fun x hx => parabAut_mem_U hξ_n h⁻¹ hx,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hmem := parabAut_mem_U hξ_n (-h⁻¹) hx
        have hcomp := H.2.2.1.2.2.1 (parabAut ξ (-h⁻¹) x) hmem
        rw [parabAut_add hξ_n h⁻¹ (-h⁻¹) hx, add_neg_cancel, parabAut_zero_param] at hcomp
        exact hcomp.symm
      · rw [parabAut_add hξ_n (-h⁻¹) h⁻¹ hx, neg_add_cancel, parabAut_zero_param]
      · rw [parabAut_add hξ_n h⁻¹ (-h⁻¹) hx, add_neg_cancel, parabAut_zero_param]
    simpa only [neg_neg] using hdeck_conj (-h⁻¹) hinv_deck
  · obtain ⟨k, hk⟩ := H.2.2.2 (-b) (hdeck_unconj b hb)
    exact ⟨-k, by push_cast; linarith⟩

/-- For an odd phase `ϕ` and conjugation-symmetric `w_ext`, `W_phi (-t) = conj (W_phi t)`. -/
theorem W_phi_neg_of_odd {w_ext : ℂ → ℂ} {ϕ : ℝ → ℝ}
    (hw_sym : ∀ ζ ∈ T, w_ext (conj ζ) = conj (w_ext ζ))
    (hodd : ∀ t : ℝ, ϕ (-t) = -ϕ t) (t : ℝ) :
    W_phi w_ext ϕ (-t) = conj (W_phi w_ext ϕ t) := by
  dsimp only [W_phi]
  have he : Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  rw [he, hw_sym _ (exp_I_mul_mem_T t), hodd t, map_mul, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_I]

/-- For an odd phase `ϕ` and conjugation-symmetric `w_ext`, centers are symmetric under `t ↦ -t`. -/
theorem isCenter_neg_of_odd {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {C : CoverFamily V c₀ i₀ u} {w_ext : ℂ → ℂ} {ϕ : ℝ → ℝ}
    (hw_sym : ∀ ζ ∈ T, w_ext (conj ζ) = conj (w_ext ζ))
    (hodd : ∀ t : ℝ, ϕ (-t) = -ϕ t) {t a : ℝ} (hc : IsCenter C w_ext ϕ t a) :
    IsCenter C w_ext ϕ (-t) a := by
  unfold IsCenter at hc ⊢
  have he : Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  rw [he, W_phi_neg_of_odd hw_sym hodd t]
  exact isPrimitiveCusp_conj C (exp_I_mul_mem_T t) hc

/-! ### 2. Elementary Lipschitz bound for `B` -/

/-- `circDist · t₀` is 1-Lipschitz. -/
theorem circDist_lipschitz (t₀ t₁ t₂ : ℝ) :
    |circDist t₁ t₀ - circDist t₂ t₀| ≤ circDist t₁ t₂ := by
  have := abs_sub_abs_le_abs_sub (circDist t₁ t₀) (circDist t₂ t₀)
  rw [abs_of_nonneg (circDist_nonneg t₁ t₀), abs_of_nonneg (circDist_nonneg t₂ t₀)] at this
  have h1 : circDist t₁ t₀ ≤ circDist t₁ t₂ + circDist t₂ t₀ := circDist_triangle t₁ t₂ t₀
  have h2 : circDist t₂ t₀ ≤ circDist t₂ t₁ + circDist t₁ t₀ := circDist_triangle t₂ t₁ t₀
  rw [circDist_symm t₂ t₁] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Algebraic Lipschitz inequality for `x ↦ x⁻²` on `(0, ∞)`. -/
theorem abs_inv_sq_sub_inv_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a⁻¹ ^ 2 - b⁻¹ ^ 2| ≤ 2 * |b - a| * (a⁻¹ ^ 3 + b⁻¹ ^ 3) := by
  have h1 : a⁻¹ ^ 2 - b⁻¹ ^ 2 = (b - a) * (a + b) / (a ^ 2 * b ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  have h2 : (a + b) / (a ^ 2 * b ^ 2) = a⁻¹ * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ := by
    field_simp [ha.ne', hb.ne']
  rw [h1, show (b - a) * (a + b) / (a ^ 2 * b ^ 2) = (b - a) * ((a + b) / (a ^ 2 * b ^ 2)) by ring,
    abs_mul, abs_of_pos (div_pos (by linarith) (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb))), h2]
  have h3 : a⁻¹ * b⁻¹ ^ 2 ≤ a⁻¹ ^ 3 + b⁻¹ ^ 3 := by
    rcases le_total a b with hab | hba
    · have hle : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
      have hmul : a⁻¹ * b⁻¹ ^ 2 ≤ a⁻¹ ^ 3 := by
        have h1' : b⁻¹ ^ 2 ≤ a⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hb).le hle 2
        have h2' := mul_le_mul_of_nonneg_left h1' (inv_pos.mpr ha).le
        linarith
      linarith [pow_pos (inv_pos.mpr hb) 3]
    · have hle : a⁻¹ ≤ b⁻¹ := inv_anti₀ hb hba
      have hmul : a⁻¹ * b⁻¹ ^ 2 ≤ b⁻¹ ^ 3 := by
        have h1' : a⁻¹ * b⁻¹ ≤ b⁻¹ * b⁻¹ := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hb).le
        have h2' := mul_le_mul_of_nonneg_right h1' (inv_pos.mpr hb).le
        linarith
      linarith [pow_pos (inv_pos.mpr ha) 3]
  have h4 : a⁻¹ ^ 2 * b⁻¹ ≤ a⁻¹ ^ 3 + b⁻¹ ^ 3 := by
    rcases le_total a b with hab | hba
    · have : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
      have hmul : a⁻¹ ^ 2 * b⁻¹ ≤ a⁻¹ ^ 3 := by nlinarith [inv_pos.mpr ha, inv_pos.mpr hb]
      linarith [pow_pos (inv_pos.mpr hb) 3]
    · have : a⁻¹ ≤ b⁻¹ := inv_anti₀ hb hba
      have hmul : a⁻¹ ^ 2 * b⁻¹ ≤ b⁻¹ ^ 3 := by
        have h1 : a⁻¹ ^ 2 ≤ b⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr ha).le this 2
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hb).le
        linarith
      linarith [pow_pos (inv_pos.mpr ha) 3]
  have hbd : a⁻¹ * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ≤ 2 * (a⁻¹ ^ 3 + b⁻¹ ^ 3) := by linarith
  calc |b - a| * (a⁻¹ * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹)
      ≤ |b - a| * (2 * (a⁻¹ ^ 3 + b⁻¹ ^ 3)) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    _ = 2 * |b - a| * (a⁻¹ ^ 3 + b⁻¹ ^ 3) := by ring

/-! ### 3. Elementary harmonic, bucket, and logarithmic integral bounds -/

/-- `∑_{m=1}^{M} 1 / m^2 ≤ 2`. -/
theorem sum_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 2 n, (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; norm_num
          · have hsplit : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
              ext x; simp [Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]), ihr (by omega)]
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp [hr0, hr1]; ring
      have hsub : ∑ m ∈ Finset.Icc 2 (k + 1), ((m : ℝ) ^ 2)⁻¹ ≤
          ∑ m ∈ Finset.Icc 2 (k + 1), (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) :=
        Finset.sum_le_sum fun m hm => by
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hm1 : 0 < (m : ℝ) - 1 := by linarith
          have hm0 : 0 < (m : ℝ) := by linarith
          rw [show ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = 1 / ((m - 1) * m) by field_simp; ring, one_div]
          exact inv_anti₀ (mul_pos hm1 hm0) (by nlinarith)
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have ht := htel (k + 1) (by omega)
      have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith

/-- `∑_{m=1}^{M} 1 / m ≤ 1 + log M` for `M ≥ 1`. -/
theorem sum_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
        rw [Real.log_div hk_pos.ne' (by positivity : (0 : ℝ) < k + 1).ne'] at h1
        have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast; field_simp; ring
        have h2' : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by
          simpa [Nat.cast_add, Nat.cast_one] using h2
        rw [h2'] at h1
        have hstep' : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by linarith
        simpa [Nat.cast_add, Nat.cast_one] using hstep'
      have hk_ih := ih (by omega)
      have hstep' : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hstep
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hstep', hk_ih]

/-- Injective integer-bucket bound for a `δ`-separated finite subset of `(-π, π]`. -/
theorem bucket_sum_inv_sq_and_inv {ι : Type*} [DecidableEq ι] (S : Finset ι) (θ : ι → ℝ) {δ ℓ c_ex : ℝ}
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hc_ex : 0 ≤ c_ex)
    (hbd : ∀ j ∈ S, |θ j| ≤ Real.pi)
    (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |θ j - θ k|)
    (hex : ∀ j ∈ S, c_ex ≤ |θ j|) :
    (∑ j ∈ S, (ℓ + |θ j|)⁻¹ ^ 2 ≤ 3 / (ℓ + c_ex) ^ 2 + 4 / δ ^ 2) ∧
    (∑ j ∈ S, (ℓ + |θ j|)⁻¹ ≤ 3 / (ℓ + c_ex) + (2 / δ) * (1 + Real.log (Real.pi / δ + 2))) := by
  let bkt : ι → ℤ := fun j => ⌊θ j / δ⌋
  have hinj : Set.InjOn bkt (S : Set ι) := by
    intro j hj k hk heq
    by_contra hne
    have h1 := Int.floor_le (θ j / δ)
    have h2 := Int.lt_floor_add_one (θ j / δ)
    have h3 := Int.floor_le (θ k / δ)
    have h4 := Int.lt_floor_add_one (θ k / δ)
    have he' : ⌊θ j / δ⌋ = ⌊θ k / δ⌋ := heq
    rw [he'] at h1 h2
    have hlt : |θ j / δ - θ k / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    linarith [hsep j hj k hk hne]
  have hlo_of_bkt : ∀ j, ((|bkt j| : ℤ) - 1 : ℝ) * δ ≤ |θ j| := by
    intro j
    have h1 := Int.floor_le (θ j / δ)
    have h2 := Int.lt_floor_add_one (θ j / δ)
    by_cases hnn : 0 ≤ bkt j
    · have hcast : ((|bkt j| : ℤ) : ℝ) = (bkt j : ℝ) := by exact_mod_cast abs_of_nonneg hnn
      rw [hcast]
      have h3 : (bkt j : ℝ) * δ ≤ θ j := (le_div_iff₀ hδ).mp h1
      linarith [le_abs_self (θ j), hδ]
    · push Not at hnn
      have h3 : θ j < ((bkt j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h2
      have h4 : ((|bkt j| : ℤ) : ℝ) = -(bkt j : ℝ) := by exact_mod_cast abs_of_neg hnn
      have : ((|bkt j| : ℤ) : ℝ) - 1 = -((bkt j : ℝ) + 1) := by linarith [h4]
      rw [this]; linarith [neg_le_abs (θ j)]
  let M : ℕ := ⌈Real.pi / δ⌉₊ + 1
  have hbkt_abs : ∀ j ∈ S, |bkt j| ≤ (M : ℤ) := by
    intro j hj
    have h1 := Int.floor_le (θ j / δ)
    have h2 := Int.lt_floor_add_one (θ j / δ)
    have h3 : |θ j / δ| ≤ Real.pi / δ := by rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right (hbd j hj) hδ.le
    have h4 : (bkt j : ℝ) ≤ Real.pi / δ := h1.trans (abs_le.mp h3).2
    have h5 : -(Real.pi / δ) - 1 < (bkt j : ℝ) := by linarith [(abs_le.mp h3).1, h2]
    have h6 : (bkt j : ℝ) ≤ (M : ℝ) := h4.trans (by dsimp only [M]; push_cast; linarith [Nat.le_ceil (Real.pi / δ)])
    have h7 : -(M : ℝ) ≤ (bkt j : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (Real.pi / δ)]
    exact abs_le.mpr ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
  let S0 : Finset ι := S.filter (fun j => |bkt j| ≤ 1)
  let Sp : Finset ι := S.filter (fun j => 2 ≤ bkt j)
  let Sn : Finset ι := S.filter (fun j => bkt j ≤ -2)
  have hS_split : ∀ (f : ι → ℝ), ∑ j ∈ S, f j = ∑ j ∈ S0, f j + ∑ j ∈ Sp, f j + ∑ j ∈ Sn, f j := by
    intro f
    have h1 : S = S0 ∪ (Sp ∪ Sn) := by
      ext j; simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj; by_cases h : |bkt j| ≤ 1
        · exact Or.inl ⟨hj, h⟩
        · push Not at h; rcases lt_or_ge (bkt j) 0 with hn | hp
          · exact Or.inr (Or.inr ⟨hj, by linarith [abs_of_neg hn]⟩)
          · exact Or.inr (Or.inl ⟨hj, by linarith [abs_of_nonneg hp]⟩)
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint S0 (Sp ∪ Sn) := Finset.disjoint_left.mpr fun j hj0 hjpn => by
      have h0 := (Finset.mem_filter.mp hj0).2
      rcases Finset.mem_union.mp hjpn with hp | hn
      · have := (Finset.mem_filter.mp hp).2
        linarith [(abs_le.mp h0).2]
      · have := (Finset.mem_filter.mp hn).2
        linarith [(abs_le.mp h0).1]
    have hd2 : Disjoint Sp Sn := Finset.disjoint_left.mpr fun j hp hn => by
      have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hn).2; linarith
    rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  have hcard0 : S0.card ≤ 3 := by
    have himg : S0.image bkt ⊆ ({-1, 0, 1} : Finset ℤ) := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have h := abs_le.mp (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 := h.1; have h2 := h.2; omega
    rw [← Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    exact (Finset.card_le_card himg).trans (by decide)
  have hmap_p : ∀ (g : ℕ → ℝ), (∀ m, 0 ≤ g m) →
      ∑ j ∈ Sp, g ((bkt j - 1).toNat) ≤ ∑ m ∈ Finset.Icc 1 M, g m := by
    intro g hg
    let φ : ι → ℕ := fun j => (bkt j - 1).toNat
    have hφ_inj : Set.InjOn φ (Sp : Set ι) := fun j hj k hk heq => by
      have hj2 := (Finset.mem_filter.mp hj).2; have hk2 := (Finset.mem_filter.mp hk).2
      have hb : bkt j = bkt k := by dsimp only [φ] at heq; omega
      exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 hb
    have hφ_sub : Sp.image φ ⊆ Finset.Icc 1 M := fun m hm => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have h2 := (Finset.mem_filter.mp hj).2
      have hM := hbkt_abs j (Finset.mem_filter.mp hj).1
      rw [Finset.mem_Icc]; dsimp only [φ]
      have hM1 : bkt j ≤ (M : ℤ) := (abs_le.mp hM).2
      omega
    calc ∑ j ∈ Sp, g (φ j) = ∑ m ∈ Sp.image φ, g m := (Finset.sum_image hφ_inj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, g m := Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => hg _)
  have hmap_n : ∀ (g : ℕ → ℝ), (∀ m, 0 ≤ g m) →
      ∑ j ∈ Sn, g ((-bkt j - 1).toNat) ≤ ∑ m ∈ Finset.Icc 1 M, g m := by
    intro g hg
    let φ : ι → ℕ := fun j => (-bkt j - 1).toNat
    have hφ_inj : Set.InjOn φ (Sn : Set ι) := fun j hj k hk heq => by
      have hj2 := (Finset.mem_filter.mp hj).2; have hk2 := (Finset.mem_filter.mp hk).2
      have hb : bkt j = bkt k := by dsimp only [φ] at heq; omega
      exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 hb
    have hφ_sub : Sn.image φ ⊆ Finset.Icc 1 M := fun m hm => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have h2 := (Finset.mem_filter.mp hj).2
      have hM := hbkt_abs j (Finset.mem_filter.mp hj).1
      rw [Finset.mem_Icc]; dsimp only [φ]
      have hM1 : -(M : ℤ) ≤ bkt j := (abs_le.mp hM).1
      omega
    calc ∑ j ∈ Sn, g (φ j) = ∑ m ∈ Sn.image φ, g m := (Finset.sum_image hφ_inj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, g m := Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => hg _)
  have hM_le : (M : ℝ) ≤ Real.pi / δ + 2 := by
    dsimp only [M]; push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le hδ.le)]
  constructor
  · rw [hS_split]
    have h0 : ∑ j ∈ S0, (ℓ + |θ j|)⁻¹ ^ 2 ≤ 3 / (ℓ + c_ex) ^ 2 := by
      calc ∑ j ∈ S0, (ℓ + |θ j|)⁻¹ ^ 2
          ≤ ∑ _j ∈ S0, (ℓ + c_ex)⁻¹ ^ 2 := Finset.sum_le_sum fun j hj => by
            have hle : ℓ + c_ex ≤ ℓ + |θ j| := by linarith [hex j (Finset.mem_filter.mp hj).1]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hle) 2
        _ = (S0.card : ℝ) * (ℓ + c_ex)⁻¹ ^ 2 := by simp
        _ ≤ 3 * (ℓ + c_ex)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by positivity)
        _ = 3 / (ℓ + c_ex) ^ 2 := by rw [inv_pow]; ring
    have hp : ∑ j ∈ Sp, (ℓ + |θ j|)⁻¹ ^ 2 ≤ 2 / δ ^ 2 := by
      calc ∑ j ∈ Sp, (ℓ + |θ j|)⁻¹ ^ 2
          ≤ ∑ j ∈ Sp, ((((bkt j - 1).toNat : ℝ) * δ)⁻¹) ^ 2 := Finset.sum_le_sum fun j hj => by
            have h2 := (Finset.mem_filter.mp hj).2
            have hm_pos : (0 : ℝ) < ((bkt j - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (bkt j - 1).toNat)
            have hcast : ((bkt j - 1).toNat : ℝ) = (bkt j : ℝ) - 1 := by
              have : ((bkt j - 1).toNat : ℤ) = bkt j - 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have hlo : ((bkt j - 1).toNat : ℝ) * δ ≤ ℓ + |θ j| := by
              have hb := hlo_of_bkt j
              have hba : ((|bkt j| : ℤ) : ℝ) = (bkt j : ℝ) := by exact_mod_cast abs_of_nonneg (by omega : 0 ≤ bkt j)
              rw [hba] at hb; rw [hcast]; linarith
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (mul_pos hm_pos hδ) hlo) 2
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (((m : ℝ) * δ)⁻¹) ^ 2 := hmap_p (fun m => (((m : ℝ) * δ)⁻¹) ^ 2) (fun _ => by positivity)
        _ = δ⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring_nf
        _ ≤ δ⁻¹ ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by positivity)
        _ = 2 / δ ^ 2 := by rw [inv_pow]; ring
    have hn : ∑ j ∈ Sn, (ℓ + |θ j|)⁻¹ ^ 2 ≤ 2 / δ ^ 2 := by
      calc ∑ j ∈ Sn, (ℓ + |θ j|)⁻¹ ^ 2
          ≤ ∑ j ∈ Sn, ((((-bkt j - 1).toNat : ℝ) * δ)⁻¹) ^ 2 := Finset.sum_le_sum fun j hj => by
            have h2 := (Finset.mem_filter.mp hj).2
            have hm_pos : (0 : ℝ) < ((-bkt j - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (-bkt j - 1).toNat)
            have hcast : ((-bkt j - 1).toNat : ℝ) = -(bkt j : ℝ) - 1 := by
              have : ((-bkt j - 1).toNat : ℤ) = -bkt j - 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have hlo : ((-bkt j - 1).toNat : ℝ) * δ ≤ ℓ + |θ j| := by
              have hb := hlo_of_bkt j
              have hba : ((|bkt j| : ℤ) : ℝ) = -(bkt j : ℝ) := by exact_mod_cast abs_of_neg (by omega : bkt j < 0)
              rw [hba] at hb; rw [hcast]; linarith
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (mul_pos hm_pos hδ) hlo) 2
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (((m : ℝ) * δ)⁻¹) ^ 2 := hmap_n (fun m => (((m : ℝ) * δ)⁻¹) ^ 2) (fun _ => by positivity)
        _ = δ⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring_nf
        _ ≤ δ⁻¹ ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by positivity)
        _ = 2 / δ ^ 2 := by rw [inv_pow]; ring
    linarith [h0, hp, hn, show 2 / δ ^ 2 + 2 / δ ^ 2 = 4 / δ ^ 2 by ring]
  · rw [hS_split]
    have h0 : ∑ j ∈ S0, (ℓ + |θ j|)⁻¹ ≤ 3 / (ℓ + c_ex) := by
      calc ∑ j ∈ S0, (ℓ + |θ j|)⁻¹
          ≤ ∑ _j ∈ S0, (ℓ + c_ex)⁻¹ := Finset.sum_le_sum fun j hj => by
            have hle : ℓ + c_ex ≤ ℓ + |θ j| := by linarith [hex j (Finset.mem_filter.mp hj).1]
            exact inv_anti₀ (by linarith) hle
        _ = (S0.card : ℝ) * (ℓ + c_ex)⁻¹ := by simp
        _ ≤ 3 * (ℓ + c_ex)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by positivity)
        _ = 3 / (ℓ + c_ex) := by ring
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (Real.pi / δ + 2) :=
      Real.log_le_log (by positivity) hM_le
    have hp : ∑ j ∈ Sp, (ℓ + |θ j|)⁻¹ ≤ δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) := by
      calc ∑ j ∈ Sp, (ℓ + |θ j|)⁻¹
          ≤ ∑ j ∈ Sp, (((bkt j - 1).toNat : ℝ) * δ)⁻¹ := Finset.sum_le_sum fun j hj => by
            have h2 := (Finset.mem_filter.mp hj).2
            have hm_pos : (0 : ℝ) < ((bkt j - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (bkt j - 1).toNat)
            have hcast : ((bkt j - 1).toNat : ℝ) = (bkt j : ℝ) - 1 := by
              have : ((bkt j - 1).toNat : ℤ) = bkt j - 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have hlo : ((bkt j - 1).toNat : ℝ) * δ ≤ ℓ + |θ j| := by
              have hb := hlo_of_bkt j
              have hba : ((|bkt j| : ℤ) : ℝ) = (bkt j : ℝ) := by exact_mod_cast abs_of_nonneg (by omega : 0 ≤ bkt j)
              rw [hba] at hb; rw [hcast]; linarith
            exact inv_anti₀ (mul_pos hm_pos hδ) hlo
        _ ≤ ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) * δ)⁻¹ := hmap_p (fun m => ((m : ℝ) * δ)⁻¹) (fun _ => by positivity)
        _ = δ⁻¹ * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring_nf
        _ ≤ δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) :=
            mul_le_mul_of_nonneg_left ((sum_inv_le_one_add_log (by omega : 1 ≤ M)).trans (by linarith)) (by positivity)
    have hn : ∑ j ∈ Sn, (ℓ + |θ j|)⁻¹ ≤ δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) := by
      calc ∑ j ∈ Sn, (ℓ + |θ j|)⁻¹
          ≤ ∑ j ∈ Sn, (((-bkt j - 1).toNat : ℝ) * δ)⁻¹ := Finset.sum_le_sum fun j hj => by
            have h2 := (Finset.mem_filter.mp hj).2
            have hm_pos : (0 : ℝ) < ((-bkt j - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (-bkt j - 1).toNat)
            have hcast : ((-bkt j - 1).toNat : ℝ) = -(bkt j : ℝ) - 1 := by
              have : ((-bkt j - 1).toNat : ℤ) = -bkt j - 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have hlo : ((-bkt j - 1).toNat : ℝ) * δ ≤ ℓ + |θ j| := by
              have hb := hlo_of_bkt j
              have hba : ((|bkt j| : ℤ) : ℝ) = -(bkt j : ℝ) := by exact_mod_cast abs_of_neg (by omega : bkt j < 0)
              rw [hba] at hb; rw [hcast]; linarith
            exact inv_anti₀ (mul_pos hm_pos hδ) hlo
        _ ≤ ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) * δ)⁻¹ := hmap_n (fun m => ((m : ℝ) * δ)⁻¹) (fun _ => by positivity)
        _ = δ⁻¹ * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring_nf
        _ ≤ δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) :=
            mul_le_mul_of_nonneg_left ((sum_inv_le_one_add_log (by omega : 1 ≤ M)).trans (by linarith)) (by positivity)
    linarith [h0, hp, hn, show δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) + δ⁻¹ * (1 + Real.log (Real.pi / δ + 2)) =
      (2 / δ) * (1 + Real.log (Real.pi / δ + 2)) by ring]

/-- Elementary logarithmic integral bound: `∫₀^a log (8 / (η + x)) dx ≤ a (1 + log (8 / (η + a)))`. -/
theorem integral_log_shift_le {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, Real.log (8 / (η + x)) ≤ a * (1 + Real.log (8 / (η + a))) := by
  let G : ℝ → ℝ := fun x => (η + x) * (1 + Real.log (8 / (η + x)))
  have hder : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt G (Real.log (8 / (η + x))) x := fun x hx => by
    have hlo : 0 ≤ x := by rw [uIcc_of_le ha] at hx; exact hx.1
    have hp : 0 < η + x := by linarith
    have h1 : HasDerivAt (fun y => η + y) 1 x := (hasDerivAt_id x).const_add η
    have h2 : HasDerivAt (fun y => 8 / (η + y)) (-(8 : ℝ) / (η + x) ^ 2) x := by
      have := (hasDerivAt_const x (8 : ℝ)).div h1 hp.ne'
      exact this.congr_deriv (by ring)
    have h3 : HasDerivAt (fun y => Real.log (8 / (η + y))) (-((η + x)⁻¹)) x :=
      (h2.log (div_pos (by norm_num) hp).ne').congr_deriv (by field_simp [hp.ne'])
    have h4 := h1.mul (h3.const_add 1)
    exact h4.congr_deriv (by field_simp [hp.ne']; ring)
  have hcont : ContinuousOn (fun x => Real.log (8 / (η + x))) (uIcc 0 a) := by
    rw [uIcc_of_le ha]
    exact (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx => by
      change η + x ≠ 0; linarith [hx.1]).log
      fun x hx => (div_pos (by norm_num) (by change 0 < η + x; linarith [hx.1])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  dsimp only [G]
  have hlog_mono : Real.log (8 / (η + a)) ≤ Real.log (8 / (η + 0)) :=
    Real.log_le_log (div_pos (by norm_num) (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  nlinarith [hη, ha, hlog_mono]

/-- Helper: `∫₀^∞ 1 / (ℓ + x)^2 dx = 1 / ℓ`, truncated to `[0, a]`. -/
theorem integral_inv_shift_sq_le {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, 1 / (ℓ + x) ^ 2 ≤ 1 / ℓ := by
  have hder : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt (fun y => -1 / (ℓ + y)) (1 / (ℓ + x) ^ 2) x := fun x hx => by
    have hlo : 0 ≤ x := by rw [uIcc_of_le ha] at hx; exact hx.1
    have hp : 0 < ℓ + x := by linarith
    exact ((hasDerivAt_const x (-1 : ℝ)).div ((hasDerivAt_id x).const_add ℓ) hp.ne').congr_deriv (by
      change (0 * (ℓ + x) - (-1) * 1) / (ℓ + x) ^ 2 = 1 / (ℓ + x) ^ 2; ring)
  have hcont : ContinuousOn (fun x => 1 / (ℓ + x) ^ 2) (uIcc 0 a) := by
    rw [uIcc_of_le ha]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun x hx =>
      pow_ne_zero 2 (by change ℓ + x ≠ 0; linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hnn : 0 ≤ 1 / (ℓ + a) := by positivity
  rw [add_zero]; linarith [hnn, show -1 / (ℓ + a) - -1 / ℓ = 1 / ℓ - 1 / (ℓ + a) by ring]

/-- `circDist` is `2π`-periodic in both arguments. -/
theorem circDist_add_two_pi_left (t s : ℝ) : circDist (t + 2 * Real.pi) s = circDist t s := by
  dsimp only [circDist]
  have : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
    rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]

/-- Single-center logarithmic integral bound (eq. 8.5). -/
theorem single_center_log_integral {η ℓ t_j s : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      ℓ * Real.log (8 / (η + circDist t s)) / (ℓ + circDist t t_j) ^ 2 ≤
      64 * (1 + Real.log (8 / (η + circDist t_j s))) := by
  -- Shift to `[s - π, s + π]` by `2π`-periodicity.
  let f : ℝ → ℝ := fun t => ℓ * Real.log (8 / (η + circDist t s)) / (ℓ + circDist t t_j) ^ 2
  have hper : Function.Periodic f (2 * Real.pi) := fun t => by
    dsimp only [f]; rw [circDist_add_two_pi_left, circDist_add_two_pi_left]
  have hcont_f : Continuous f := by
    have hcd : ∀ c : ℝ, Continuous (fun t => circDist t c) := fun c =>
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm
    exact (continuous_const.mul (((continuous_const.div (continuous_const.add (hcd s))
      fun t => (show 0 < η + circDist t s by linarith [circDist_nonneg t s]).ne').log
      fun t => (div_pos (by norm_num) (show 0 < η + circDist t s by linarith [circDist_nonneg t s])).ne'))).div
      ((continuous_const.add (hcd t_j)).pow 2)
      fun t => pow_ne_zero 2 (show 0 < ℓ + circDist t t_j by linarith [circDist_nonneg t t_j]).ne'
  have hshift := hper.intervalIntegral_add_eq 0 (s - Real.pi)
  have hshift' : ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
      ∫ t in (s - Real.pi)..(s + Real.pi), f t := by
    have h1 : (s - Real.pi) + 2 * Real.pi = s + Real.pi := by ring
    rw [zero_add, h1] at hshift; exact hshift
  rw [hshift']
  have hlog_bd : ∀ t, 0 ≤ Real.log (8 / (η + circDist t s)) := fun t =>
    Real.log_nonneg (by
      rw [one_le_div (by linarith [circDist_nonneg t s])]
      have hcd2 : circDist t s ≤ 2 := by
        calc circDist t s = ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
          _ ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num
      linarith [hη_le, hcd2])
  have hlog_le_u : ∀ t, t ∈ Icc (s - Real.pi) (s + Real.pi) →
      Real.log (8 / (η + circDist t s)) ≤ Real.log (8 / (η + (2 / Real.pi) * |t - s|)) := fun t ht =>
    Real.log_le_log (div_pos (by norm_num) (by linarith [circDist_nonneg t s]))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
        have h1 : |t - s| ≤ (Real.pi / 2) * circDist t s :=
          abs_le_pi_div_two_mul_circDist (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 : (2 / Real.pi) * |t - s| ≤ circDist t s := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
          have h3 : (2 / Real.pi) * ((Real.pi / 2) * circDist t s) = circDist t s := by
            field_simp [Real.pi_ne_zero]
          linarith
        linarith))
  have hlog_at_s : ∀ a : ℝ, 0 ≤ a → a ≤ Real.pi →
      ∫ t in (s - a)..(s + a), Real.log (8 / (η + (2 / Real.pi) * |t - s|)) ≤
        4 * a * (1 + Real.log (8 / (η + a))) := fun a ha ha_pi => by
    have hsplit : ∫ t in (s - a)..(s + a), Real.log (8 / (η + (2 / Real.pi) * |t - s|)) =
        2 * ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) := by
      have hc : Continuous (fun t => Real.log (8 / (η + (2 / Real.pi) * |t - s|))) :=
        (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
          fun t => (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity).ne').log
          fun t => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity)).ne'
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (s - a) s) (hc.intervalIntegrable s (s + a))]
      have hL : ∫ t in (s - a)..s, Real.log (8 / (η + (2 / Real.pi) * |t - s|)) =
          ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u => Real.log (8 / (η + (2 / Real.pi) * |u|))) s (a := s - a) (b := s)
        simp only [sub_sub_cancel, sub_self] at hcomp
        have hcongr1 : ∫ t in (s - a)..s, Real.log (8 / (η + (2 / Real.pi) * |t - s|)) =
            ∫ t in (s - a)..s, Real.log (8 / (η + (2 / Real.pi) * |s - t|)) :=
          intervalIntegral.integral_congr fun t _ => by rw [abs_sub_comm]
        have hcongr2 : ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * |u|)) =
            ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le ha] at hu; rw [abs_of_nonneg hu.1]
        rw [hcongr1, hcomp, hcongr2]
      have hR : ∫ t in s..(s + a), Real.log (8 / (η + (2 / Real.pi) * |t - s|)) =
          ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u => Real.log (8 / (η + (2 / Real.pi) * |u|))) (-s) (a := s) (b := s + a)
        rw [add_neg_cancel, add_neg_cancel_comm] at hcomp
        have hcongr : ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * |u|)) =
            ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le ha] at hu; rw [abs_of_nonneg hu.1]
        have hstep : ∫ t in s..(s + a), Real.log (8 / (η + (2 / Real.pi) * |t - s|)) =
            ∫ t in s..(s + a), Real.log (8 / (η + (2 / Real.pi) * |t + -s|)) := by simp only [sub_eq_add_neg]
        rw [hstep, hcomp, hcongr]
      rw [hL, hR]; ring
    rw [hsplit]
    have hlog_sub : ∀ u : ℝ, 0 ≤ u →
        Real.log (8 / (η + (2 / Real.pi) * u)) ≤ Real.log (8 / (η + u)) + Real.log (Real.pi / 2) := fun u hu => by
      have hp1 : 0 < η + (2 / Real.pi) * u := by positivity
      have hp2 : 0 < η + u := by linarith
      rw [← Real.log_mul (div_pos (by norm_num) hp2).ne' (by positivity : 0 < Real.pi / 2).ne']
      refine Real.log_le_log (div_pos (by norm_num) hp1) ?_
      rw [show 8 / (η + u) * (Real.pi / 2) = 8 / ((2 / Real.pi) * (η + u)) by field_simp [Real.pi_ne_zero]]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h2p : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
      nlinarith [hη, hu]
    have hc1 : ContinuousOn (fun u => Real.log (8 / (η + (2 / Real.pi) * u))) (uIcc 0 a) := by
      rw [uIcc_of_le ha]
      exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun u hu => (show 0 < η + (2 / Real.pi) * u by have := hu.1; have := Real.pi_pos; positivity).ne').log
        fun u hu => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * u by have := hu.1; have := Real.pi_pos; positivity)).ne'
    have hc2 : ContinuousOn (fun u => Real.log (8 / (η + u)) + Real.log (Real.pi / 2)) (uIcc 0 a) := by
      rw [uIcc_of_le ha]
      exact ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => (show 0 < η + u by linarith [hu.1]).ne').log
        fun u hu => (div_pos (by norm_num) (show 0 < η + u by linarith [hu.1])).ne').add continuousOn_const
    have hint_le : ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u)) ≤
        ∫ u in (0 : ℝ)..a, (Real.log (8 / (η + u)) + Real.log (Real.pi / 2)) :=
      intervalIntegral.integral_mono_on ha hc1.intervalIntegrable hc2.intervalIntegrable
        (fun u hu => hlog_sub u hu.1)
    rw [intervalIntegral.integral_add (by
      exact ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => by
        rw [uIcc_of_le ha] at hu; exact (show 0 < η + u by linarith [hu.1]).ne').log fun u hu => by
          rw [uIcc_of_le ha] at hu; exact (div_pos (by norm_num) (show 0 < η + u by linarith [hu.1])).ne').intervalIntegrable)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hlogpi : Real.log (Real.pi / 2) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2))
      linarith [Real.pi_lt_four]
    have hls := integral_log_shift_le hη ha
    have hlog_nn : 0 ≤ Real.log (8 / (η + a)) :=
      Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith [Real.pi_lt_four])
    calc 2 * ∫ u in (0 : ℝ)..a, Real.log (8 / (η + (2 / Real.pi) * u))
        ≤ 2 * (a * (1 + Real.log (8 / (η + a))) + a * Real.log (Real.pi / 2)) := by linarith
      _ ≤ 2 * (a * (1 + Real.log (8 / (η + a))) + a * 1) := by
          have : a * Real.log (Real.pi / 2) ≤ a * 1 := mul_le_mul_of_nonneg_left hlogpi ha
          linarith
      _ ≤ 4 * a * (1 + Real.log (8 / (η + a))) := by nlinarith [ha, hlog_nn]
  -- Bound the integral of `ℓ / (ℓ + circDist t t_j)^2` over any `[s - π, s + π]` by `8`.
  have hmass_bd : ∫ t in (s - Real.pi)..(s + Real.pi), ℓ / (ℓ + circDist t t_j) ^ 2 ≤ 8 := by
    let g : ℝ → ℝ := fun t => ℓ / (ℓ + circDist t t_j) ^ 2
    have hper_g : Function.Periodic g (2 * Real.pi) := fun t => by
      dsimp only [g]; rw [circDist_add_two_pi_left]
    have hsh := hper_g.intervalIntegral_add_eq (s - Real.pi) (t_j - Real.pi)
    have hsh' : ∫ t in (s - Real.pi)..(s + Real.pi), g t =
        ∫ t in (t_j - Real.pi)..(t_j + Real.pi), g t := by
      rw [show (s - Real.pi) + 2 * Real.pi = s + Real.pi by ring,
          show (t_j - Real.pi) + 2 * Real.pi = t_j + Real.pi by ring] at hsh; exact hsh
    rw [hsh']
    have hc_g : ContinuousOn g (uIcc (t_j - Real.pi) (t_j + Real.pi)) :=
      (continuous_const.div ((continuous_const.add ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm).pow 2)
        fun t => pow_ne_zero 2 (show 0 < ℓ + circDist t t_j by linarith [circDist_nonneg t t_j]).ne').continuousOn
    have hc_maj : ContinuousOn (fun t => ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2)
        (uIcc (t_j - Real.pi) (t_j + Real.pi)) :=
      (continuous_const.div ((continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const).abs)).pow 2)
        fun t => pow_ne_zero 2 (show 0 < ℓ + (2 / Real.pi) * |t - t_j| by have := Real.pi_pos; positivity).ne').continuousOn
    have hle1 : ∫ t in (t_j - Real.pi)..(t_j + Real.pi), g t ≤
        ∫ t in (t_j - Real.pi)..(t_j + Real.pi), ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hc_g.intervalIntegrable hc_maj.intervalIntegrable
        fun t ht => div_le_div_of_nonneg_left hℓ.le (by positivity) (pow_le_pow_left₀ (by positivity) (by
          have h1 : |t - t_j| ≤ (Real.pi / 2) * circDist t t_j :=
            abs_le_pi_div_two_mul_circDist (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have h2 : (2 / Real.pi) * |t - t_j| ≤ circDist t t_j := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
            have h3 : (2 / Real.pi) * ((Real.pi / 2) * circDist t t_j) = circDist t t_j := by
              field_simp [Real.pi_ne_zero]
            linarith
          linarith) 2)
    have hsym : ∫ t in (t_j - Real.pi)..(t_j + Real.pi), ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 =
        2 * ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 := by
      have hc' : Continuous (fun t => ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2) :=
        continuous_const.div ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).pow 2)
          fun t => pow_ne_zero 2 (show 0 < ℓ + (2 / Real.pi) * |t - t_j| by have := Real.pi_pos; positivity).ne'
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc'.intervalIntegrable (t_j - Real.pi) t_j) (hc'.intervalIntegrable t_j (t_j + Real.pi))]
      have hL : ∫ t in (t_j - Real.pi)..t_j, ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 =
          ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 := by
        have := intervalIntegral.integral_comp_sub_left (fun u => ℓ / (ℓ + (2 / Real.pi) * |u|) ^ 2) t_j
          (a := t_j - Real.pi) (b := t_j)
        simp only [sub_self, sub_sub_cancel] at this
        have hc1 : ∫ t in (t_j - Real.pi)..t_j, ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 =
            ∫ t in (t_j - Real.pi)..t_j, ℓ / (ℓ + (2 / Real.pi) * |t_j - t|) ^ 2 :=
          intervalIntegral.integral_congr fun t _ => by rw [abs_sub_comm]
        have hc2 : ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * |u|) ^ 2 =
            ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le Real.pi_pos.le] at hu; rw [abs_of_nonneg hu.1]
        rw [hc1, this, hc2]
      have hR : ∫ t in t_j..(t_j + Real.pi), ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 =
          ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 := by
        have := intervalIntegral.integral_comp_add_right (fun u => ℓ / (ℓ + (2 / Real.pi) * |u|) ^ 2) (-t_j)
          (a := t_j) (b := t_j + Real.pi)
        rw [add_neg_cancel, add_neg_cancel_comm] at this
        have hc2 : ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * |u|) ^ 2 =
            ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le Real.pi_pos.le] at hu; rw [abs_of_nonneg hu.1]
        have hstep : ∫ t in t_j..(t_j + Real.pi), ℓ / (ℓ + (2 / Real.pi) * |t - t_j|) ^ 2 =
            ∫ t in t_j..(t_j + Real.pi), ℓ / (ℓ + (2 / Real.pi) * |t + -t_j|) ^ 2 := by simp only [sub_eq_add_neg]
        rw [hstep, this, hc2]
      rw [hL, hR]; ring
    have hcomp : ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 ≤ 4 := by
      have h1 : ∀ u ∈ Icc (0 : ℝ) Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 ≤
          4 * (ℓ / (ℓ + u) ^ 2) := fun u hu => by
        have h2p : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
        have hden : (ℓ + u) / 2 ≤ ℓ + (2 / Real.pi) * u := by nlinarith [hu.1, hℓ]
        have hsq : (ℓ + u) ^ 2 / 4 ≤ (ℓ + (2 / Real.pi) * u) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith [hu.1, hℓ]) hden 2; linarith
        have hpos_den : 0 < (ℓ + u) ^ 2 / 4 := div_pos (sq_pos_of_pos (by linarith [hu.1])) (by norm_num)
        calc ℓ / (ℓ + (2 / Real.pi) * u) ^ 2 ≤ ℓ / ((ℓ + u) ^ 2 / 4) :=
              div_le_div_of_nonneg_left hℓ.le hpos_den hsq
          _ = 4 * (ℓ / (ℓ + u) ^ 2) := by field_simp [(by linarith [hu.1] : ℓ + u ≠ 0)]
      have hc1 : ContinuousOn (fun u => ℓ / (ℓ + (2 / Real.pi) * u) ^ 2) (uIcc 0 Real.pi) := by
        rw [uIcc_of_le Real.pi_pos.le]
        exact continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
          fun u hu => pow_ne_zero 2 (by positivity [hu.1])
      have hc2 : ContinuousOn (fun u => 4 * (ℓ / (ℓ + u) ^ 2)) (uIcc 0 Real.pi) := by
        rw [uIcc_of_le Real.pi_pos.le]
        exact continuousOn_const.mul (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
          fun u hu => pow_ne_zero 2 (by linarith [hu.1]))
      calc ∫ u in (0 : ℝ)..Real.pi, ℓ / (ℓ + (2 / Real.pi) * u) ^ 2
          ≤ ∫ u in (0 : ℝ)..Real.pi, 4 * (ℓ / (ℓ + u) ^ 2) :=
            intervalIntegral.integral_mono_on Real.pi_pos.le hc1.intervalIntegrable hc2.intervalIntegrable h1
        _ = 4 * ℓ * ∫ u in (0 : ℝ)..Real.pi, 1 / (ℓ + u) ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun u _ => by ring
        _ ≤ 4 * ℓ * (1 / ℓ) := mul_le_mul_of_nonneg_left (integral_inv_shift_sq_le hℓ Real.pi_pos.le) (by positivity)
        _ = 4 := by field_simp [hℓ.ne']
    linarith
  -- Split on `D := circDist t_j s ≤ 2 * ℓ` vs `D > 2 * ℓ`.
  let D : ℝ := circDist t_j s
  have hD_nn : 0 ≤ D := circDist_nonneg t_j s
  have hlog_D_nn : 0 ≤ Real.log (8 / (η + D)) :=
    Real.log_nonneg (by
      rw [one_le_div (by linarith)]
      linarith [show D ≤ 2 by
        calc D = ‖Complex.exp (Complex.I * (t_j : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
          _ ≤ ‖Complex.exp (Complex.I * (t_j : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num])
  let a_cut : ℝ := min Real.pi (if D ≤ 2 * ℓ then 4 * ℓ else D / 2)
  have ha_nn : 0 ≤ a_cut := le_min Real.pi_pos.le (by split_ifs <;> linarith)
  have ha_pi : a_cut ≤ Real.pi := min_le_left _ _
  have hsplit_int : ∫ t in (s - Real.pi)..(s + Real.pi), f t =
      (∫ t in (s - Real.pi)..(s - a_cut), f t) +
      (∫ t in (s - a_cut)..(s + a_cut), f t) +
      (∫ t in (s + a_cut)..(s + Real.pi), f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _)]
  rw [hsplit_int]
  -- Estimate the middle piece `[s - a_cut, s + a_cut]` and outer pieces!
  have hlog_out : ∀ t ∈ Icc (s - Real.pi) (s + Real.pi), a_cut ≤ |t - s| →
      Real.log (8 / (η + circDist t s)) ≤ Real.log (8 / (η + D)) + 2 := fun t ht hts => by
    by_cases hcut : a_cut = Real.pi
    · have hcut' : a_cut = Real.pi := hcut
      have hratio : η + D ≤ 4 * (η + circDist t s) := by
        have h1 : |t - s| ≤ (Real.pi / 2) * circDist t s :=
          abs_le_pi_div_two_mul_circDist (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 : (2 / Real.pi) * Real.pi ≤ circDist t s := by
          have := mul_le_mul_of_nonneg_left (by linarith [hcut', hts] : Real.pi ≤ (Real.pi / 2) * circDist t s)
            (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
          have h3 : (2 / Real.pi) * ((Real.pi / 2) * circDist t s) = circDist t s := by field_simp [Real.pi_ne_zero]
          linarith
        have hD2 : D ≤ 2 := by
          calc D = ‖Complex.exp (Complex.I * (t_j : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
            _ ≤ ‖Complex.exp (Complex.I * (t_j : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num
        have hpi_c : (2 / Real.pi) * Real.pi = 2 := by field_simp [Real.pi_ne_zero]
        linarith [hη, hD2, h2, hpi_c]
      have hp1 : 0 < η + circDist t s := by linarith [circDist_nonneg t s]
      have hp2 : 0 < η + D := by linarith
      calc Real.log (8 / (η + circDist t s))
          ≤ Real.log (4 * (8 / (η + D))) :=
            Real.log_le_log (div_pos (by norm_num) hp1) (by
              rw [show 4 * (8 / (η + D)) = 8 / ((η + D) / 4) by field_simp]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        _ = Real.log 4 + Real.log (8 / (η + D)) := Real.log_mul (by norm_num) (div_pos (by norm_num) hp2).ne'
        _ ≤ Real.log (8 / (η + D)) + 2 := by
            have h4 : Real.log 4 ≤ 2 := by
              have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
              linarith
            linarith
    · have ha_eq : a_cut = if D ≤ 2 * ℓ then 4 * ℓ else D / 2 :=
        (min_eq_right (le_of_not_ge fun h => hcut (min_eq_left h)))
      have hcd_ts : (2 / Real.pi) * a_cut ≤ circDist t s := by
        have h1 : |t - s| ≤ (Real.pi / 2) * circDist t s :=
          abs_le_pi_div_two_mul_circDist (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 := mul_le_mul_of_nonneg_left (hts.trans h1) (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
        have h3 : (2 / Real.pi) * ((Real.pi / 2) * circDist t s) = circDist t s := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hratio : η + D ≤ 4 * (η + circDist t s) := by
        by_cases hle : D ≤ 2 * ℓ
        · rw [ite_eq_left hle] at ha_eq
          have h2p : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
          have h1 : 2 * ℓ ≤ (2 / Real.pi) * (4 * ℓ) := by nlinarith [h2p, hℓ]
          rw [ha_eq] at hcd_ts
          have : 2 * ℓ ≤ circDist t s := by linarith [hcd_ts, h1]
          linarith [circDist_nonneg t s, hη]
        · push Not at hle; rw [ite_eq_right (not_le.mpr hle)] at ha_eq
          have h2p : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
          have h1 : D / 4 ≤ (2 / Real.pi) * (D / 2) := by nlinarith [h2p, hD_nn]
          rw [ha_eq] at hcd_ts
          have : D / 4 ≤ circDist t s := by linarith [hcd_ts, h1]
          linarith [circDist_nonneg t s, hη]
      have hlog_4 : Real.log 4 ≤ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hp1 : 0 < η + circDist t s := by linarith [circDist_nonneg t s]
      have hp2 : 0 < η + D := by linarith
      calc Real.log (8 / (η + circDist t s))
          ≤ Real.log (4 * (8 / (η + D))) :=
            Real.log_le_log (div_pos (by norm_num) hp1) (by
              rw [show 4 * (8 / (η + D)) = 8 / ((η + D) / 4) by field_simp]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        _ = Real.log 4 + Real.log (8 / (η + D)) := Real.log_mul (by norm_num) (div_pos (by norm_num) hp2).ne'
        _ ≤ Real.log (8 / (η + D)) + 2 := by linarith
  have houter : (∫ t in (s - Real.pi)..(s - a_cut), f t) + (∫ t in (s + a_cut)..(s + Real.pi), f t) ≤
      8 * (Real.log (8 / (η + D)) + 2) := by
    have hL : ∫ t in (s - Real.pi)..(s - a_cut), f t ≤
        ∫ t in (s - Real.pi)..(s - a_cut), (Real.log (8 / (η + D)) + 2) * (ℓ / (ℓ + circDist t t_j) ^ 2) := by
      by_cases hcut : a_cut = Real.pi
      · rw [hcut]; simp
      · exact intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_const.div ((continuous_const.add
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
              continuous_const).norm).pow 2) fun t => pow_ne_zero 2 (show 0 < ℓ + circDist t t_j by linarith [circDist_nonneg t t_j]).ne')).intervalIntegrable _ _)
          fun t ht => by
            have hts : a_cut ≤ |t - s| := by
              rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
            have hl := hlog_out t ⟨ht.1, by linarith [ht.2]⟩ hts
            dsimp only [f]
            rw [show (Real.log (8 / (η + D)) + 2) * (ℓ / (ℓ + circDist t t_j) ^ 2) =
              ℓ * (Real.log (8 / (η + D)) + 2) / (ℓ + circDist t t_j) ^ 2 by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hℓ.le) (by positivity)
    have hR : ∫ t in (s + a_cut)..(s + Real.pi), f t ≤
        ∫ t in (s + a_cut)..(s + Real.pi), (Real.log (8 / (η + D)) + 2) * (ℓ / (ℓ + circDist t t_j) ^ 2) := by
      by_cases hcut : a_cut = Real.pi
      · rw [hcut]; simp
      · exact intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_const.div ((continuous_const.add
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
              continuous_const).norm).pow 2) fun t => pow_ne_zero 2 (show 0 < ℓ + circDist t t_j by linarith [circDist_nonneg t t_j]).ne')).intervalIntegrable _ _)
          fun t ht => by
            have hts : a_cut ≤ |t - s| := by
              rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
            have hl := hlog_out t ⟨by linarith [ht.1], ht.2⟩ hts
            dsimp only [f]
            rw [show (Real.log (8 / (η + D)) + 2) * (ℓ / (ℓ + circDist t t_j) ^ 2) =
              ℓ * (Real.log (8 / (η + D)) + 2) / (ℓ + circDist t t_j) ^ 2 by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hℓ.le) (by positivity)
    have hM_nn : ∀ t, 0 ≤ ℓ / (ℓ + circDist t t_j) ^ 2 := fun t => by positivity
    have hcg : Continuous (fun t => ℓ / (ℓ + circDist t t_j) ^ 2) :=
      continuous_const.div ((continuous_const.add ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm).pow 2)
        fun t => pow_ne_zero 2 (show 0 < ℓ + circDist t t_j by linarith [circDist_nonneg t t_j]).ne'
    have hmid_nn : 0 ≤ ∫ t in (s - a_cut)..(s + a_cut), ℓ / (ℓ + circDist t t_j) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hM_nn t
    have hsum_le : (∫ t in (s - Real.pi)..(s - a_cut), ℓ / (ℓ + circDist t t_j) ^ 2) +
        (∫ t in (s + a_cut)..(s + Real.pi), ℓ / (ℓ + circDist t t_j) ^ 2) ≤ 8 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcg.intervalIntegrable (s - Real.pi) (s - a_cut)) (hcg.intervalIntegrable (s - a_cut) (s + a_cut))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcg.intervalIntegrable (s - Real.pi) (s + a_cut)) (hcg.intervalIntegrable (s + a_cut) (s + Real.pi))
      linarith [hmass_bd, hmid_nn]
    rw [intervalIntegral.integral_const_mul] at hL hR
    have hC_nn : 0 ≤ Real.log (8 / (η + D)) + 2 := by linarith
    calc _ ≤ (Real.log (8 / (η + D)) + 2) *
          ((∫ t in (s - Real.pi)..(s - a_cut), ℓ / (ℓ + circDist t t_j) ^ 2) +
           (∫ t in (s + a_cut)..(s + Real.pi), ℓ / (ℓ + circDist t t_j) ^ 2)) := by linarith
      _ ≤ (Real.log (8 / (η + D)) + 2) * 8 := mul_le_mul_of_nonneg_left hsum_le hC_nn
      _ = 8 * (Real.log (8 / (η + D)) + 2) := by ring
  have hmid : ∫ t in (s - a_cut)..(s + a_cut), f t ≤ 16 * (1 + Real.log (8 / (η + D))) + 32 := by
    have hlog_mid_le : Real.log (8 / (η + a_cut)) ≤ Real.log (8 / (η + D)) + 2 := by
      have hratio : η + D ≤ 4 * (η + a_cut) := by
        by_cases hcut : a_cut = Real.pi
        · rw [hcut]; have : D ≤ 2 := by
            calc D = ‖Complex.exp (Complex.I * (t_j : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
              _ ≤ ‖Complex.exp (Complex.I * (t_j : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num
          linarith [Real.two_le_pi, hη]
        · have ha_eq : a_cut = if D ≤ 2 * ℓ then 4 * ℓ else D / 2 :=
            min_eq_right (le_of_not_ge fun h => hcut (min_eq_left h))
          by_cases hle : D ≤ 2 * ℓ
          · rw [ite_eq_left hle] at ha_eq; linarith [hη, hℓ]
          · push Not at hle; rw [ite_eq_right (not_le.mpr hle)] at ha_eq; linarith [hη, hD_nn]
      have hlog4 : Real.log 4 ≤ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      calc Real.log (8 / (η + a_cut)) ≤ Real.log (4 * (8 / (η + D))) :=
            Real.log_le_log (div_pos (by norm_num) (by linarith)) (by
              rw [show 4 * (8 / (η + D)) = 8 / ((η + D) / 4) by field_simp]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        _ = Real.log 4 + Real.log (8 / (η + D)) := Real.log_mul (by norm_num) (div_pos (by norm_num) (by linarith)).ne'
        _ ≤ Real.log (8 / (η + D)) + 2 := by linarith
    by_cases hle : D ≤ 2 * ℓ
    · have ha_le : a_cut ≤ 4 * ℓ := (min_le_right _ _).trans (by rw [ite_eq_left hle])
      have hc_l : Continuous (fun t => Real.log (8 / (η + (2 / Real.pi) * |t - s|))) :=
        (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
          fun t => (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity).ne').log
          fun t => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity)).ne'
      have h1 : ∫ t in (s - a_cut)..(s + a_cut), f t ≤
          ∫ t in (s - a_cut)..(s + a_cut), (1 / ℓ) * Real.log (8 / (η + (2 / Real.pi) * |t - s|)) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
          ((continuous_const.mul hc_l).intervalIntegrable _ _) fun t ht => by
            have hℓd : ℓ / (ℓ + circDist t t_j) ^ 2 ≤ 1 / ℓ := by
              rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [circDist_nonneg t t_j])) hℓ]
              nlinarith [circDist_nonneg t t_j, hℓ]
            have hlg := hlog_le_u t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            dsimp only [f]; rw [show ℓ * Real.log (8 / (η + circDist t s)) / (ℓ + circDist t t_j) ^ 2 =
              (ℓ / (ℓ + circDist t t_j) ^ 2) * Real.log (8 / (η + circDist t s)) by ring]
            exact mul_le_mul hℓd hlg (hlog_bd t) (by positivity)
      rw [intervalIntegral.integral_const_mul] at h1
      have hls := hlog_at_s a_cut ha_nn ha_pi
      calc _ ≤ (1 / ℓ) * (4 * a_cut * (1 + Real.log (8 / (η + a_cut)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hls (by positivity))
        _ ≤ (1 / ℓ) * (4 * (4 * ℓ) * (1 + Real.log (8 / (η + a_cut)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by
              have : 0 ≤ Real.log (8 / (η + a_cut)) := Real.log_nonneg (by
                rw [one_le_div (by linarith)]; linarith [Real.pi_lt_four])
              linarith)) (by positivity)
        _ = 16 * (1 + Real.log (8 / (η + a_cut))) := by field_simp [hℓ.ne']; ring
        _ ≤ 16 * (1 + (Real.log (8 / (η + D)) + 2)) := by linarith
        _ = 16 * (1 + Real.log (8 / (η + D))) + 32 := by ring
    · push Not at hle
      have ha_le : a_cut ≤ D / 2 := (min_le_right _ _).trans (by rw [ite_eq_right (not_le.mpr hle)])
      have hc_l : Continuous (fun t => Real.log (8 / (η + (2 / Real.pi) * |t - s|))) :=
        (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
          fun t => (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity).ne').log
          fun t => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * |t - s| by have := Real.pi_pos; positivity)).ne'
      have h1 : ∫ t in (s - a_cut)..(s + a_cut), f t ≤
          ∫ t in (s - a_cut)..(s + a_cut), (4 * ℓ / D ^ 2) * Real.log (8 / (η + (2 / Real.pi) * |t - s|)) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
          ((continuous_const.mul hc_l).intervalIntegrable _ _) fun t ht => by
            have hts : circDist t s ≤ D / 2 := (circDist_le_abs t s).trans (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            have htri := circDist_triangle t_j t s
            rw [circDist_symm t_j t] at htri
            have hd_ge : D / 2 ≤ circDist t t_j := by linarith
            have hℓd : ℓ / (ℓ + circDist t t_j) ^ 2 ≤ 4 * ℓ / D ^ 2 := by
              have hsq : (D / 2) ^ 2 ≤ (ℓ + circDist t t_j) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
              calc ℓ / (ℓ + circDist t t_j) ^ 2 ≤ ℓ / (D / 2) ^ 2 :=
                    div_le_div_of_nonneg_left hℓ.le (sq_pos_of_pos (by linarith)) hsq
                _ = 4 * ℓ / D ^ 2 := by ring
            have hlg := hlog_le_u t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            dsimp only [f]; rw [show ℓ * Real.log (8 / (η + circDist t s)) / (ℓ + circDist t t_j) ^ 2 =
              (ℓ / (ℓ + circDist t t_j) ^ 2) * Real.log (8 / (η + circDist t s)) by ring]
            exact mul_le_mul hℓd hlg (hlog_bd t) (by positivity)
      rw [intervalIntegral.integral_const_mul] at h1
      have hls := hlog_at_s a_cut ha_nn ha_pi
      have hlog_a_nn : 0 ≤ Real.log (8 / (η + a_cut)) := Real.log_nonneg (by
        rw [one_le_div (by linarith)]; linarith [Real.pi_lt_four])
      calc _ ≤ (4 * ℓ / D ^ 2) * (4 * a_cut * (1 + Real.log (8 / (η + a_cut)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hls (by positivity))
        _ ≤ (4 * ℓ / D ^ 2) * (4 * (D / 2) * (1 + Real.log (8 / (η + a_cut)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity)
        _ = (8 * ℓ / D) * (1 + Real.log (8 / (η + a_cut))) := by
            have hD_pos : 0 < D := by linarith
            field_simp [hD_pos.ne']; ring
        _ ≤ 4 * (1 + Real.log (8 / (η + a_cut))) := by
            have : 8 * ℓ / D ≤ 4 := by rw [div_le_iff₀ (by linarith : 0 < D)]; linarith
            nlinarith [hlog_a_nn]
        _ ≤ 4 * (1 + (Real.log (8 / (η + D)) + 2)) := by linarith
        _ ≤ 16 * (1 + Real.log (8 / (η + D))) + 32 := by linarith [hlog_D_nn]
  linarith [houter, hmid, hlog_D_nn]

/-! ### 4. Retained phase-0 centers, continuation, and Lemma 8.1 bundle -/

/-- Full data and estimates of Section 8.1 (eqs. 8.1–8.5, Lemma 8.1). -/
structure WidthData {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A) (η : ℝ) where
  n_c : ℕ
  t0 : Fin n_c → ℝ
  a0 : Fin n_c → ℝ
  T_val : Fin n_c → ℝ
  ℓ : Fin n_c → ℝ
  conj_perm : Equiv.Perm (Fin n_c)
  ht0_mem : ∀ j, t0 j ∈ Ico (0 : ℝ) (2 * Real.pi)
  ha0_ge : ∀ j, η ≤ a0 j
  ha0_le : ∀ j, a0 j ≤ A.H_max
  ht0_center : ∀ j, IsCenter C w_ext (fun _ => 0) (t0 j) (a0 j)
  ht0_inj : ∀ j k, j ≠ k → Complex.exp (Complex.I * (t0 j : ℂ)) ≠ Complex.exp (Complex.I * (t0 k : ℂ))
  hT_def : ∀ j, T_val j = Real.sqrt (a0 j / η)
  hℓ_def : ∀ j, ℓ j = η * Real.sqrt (T_val j)
  hconj_a : ∀ j, a0 (conj_perm j) = a0 j
  hconj_t0 : ∀ j, Complex.exp (Complex.I * (t0 (conj_perm j) : ℂ)) =
    conj (Complex.exp (Complex.I * (t0 j : ℂ)))
  -- Continuation under any allowed phase `ϕ` with `‖ϕ‖_∞ ≤ √η`
  t_phi : (ℝ → ℝ) → Fin n_c → ℝ
  a_phi : (ℝ → ℝ) → Fin n_c → ℝ
  ht_phi_center : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ j, IsCenter C w_ext ϕ (t_phi ϕ j) (a_phi ϕ j)
  ht_phi_disp : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ j, |t_phi ϕ j - t0 j| ≤ (2 * Real.pi / A.c_65) * Real.sqrt η
  ha_phi_comp : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ j, Real.exp (-1) * a0 j ≤ a_phi ϕ j ∧ a_phi ϕ j ≤ Real.exp 1 * a0 j
  ht_phi_inj : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ j k, j ≠ k → Complex.exp (Complex.I * (t_phi ϕ j : ℂ)) ≠ Complex.exp (Complex.I * (t_phi ϕ k : ℂ))
  ht_phi_lip : ∀ ϕ₁ ϕ₂, IsAllowedPhase P.κ₀ ϕ₁ → (∀ t, |ϕ₁ t| ≤ Real.sqrt η) →
    IsAllowedPhase P.κ₀ ϕ₂ → (∀ t, |ϕ₂ t| ≤ Real.sqrt η) →
    ∀ M, (∀ t, |ϕ₁ t - ϕ₂ t| ≤ M) →
    ∀ j, |t_phi ϕ₁ j - t_phi ϕ₂ j| ≤ (4 / A.c_65) * M
  hconj_phi : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) → (∀ t, ϕ (-t) = -ϕ t) →
    ∀ j, Complex.exp (Complex.I * (t_phi ϕ (conj_perm j) : ℂ)) =
      conj (Complex.exp (Complex.I * (t_phi ϕ j : ℂ)))
  -- Completeness / omitted-center bound
  hcomplete : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ t a, IsCenter C w_ext ϕ t a →
      (∃ j, Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (t_phi ϕ j : ℂ)) ∧
        a ≤ Real.exp 1 * a0 j) ∨ a ≤ Real.exp 1 * η
  -- Uniform Lemma 8.1 constants (independent of `η` and `ϕ`)
  c_sep_T : ℝ
  C_sum0 : ℝ
  C_sum1 : ℝ
  C_sum2 : ℝ
  L_B : ℝ
  C_B : ℝ
  c_D : ℝ
  C_84 : ℝ
  hc_sep_T : 0 < c_sep_T
  hC_sum0 : 0 < C_sum0
  hC_sum1 : 0 < C_sum1
  hC_sum2 : 0 < C_sum2
  hL_B : 0 < L_B
  hC_B : 0 < C_B
  hc_D : 0 < c_D
  hC_84 : 0 < C_84
  hsep_T : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ j k, j ≠ k → c_sep_T * η * T_val j * T_val k ≤ circDist (t_phi ϕ j) (t_phi ϕ k)
  hsum0 : ∑ j : Fin n_c, (ℓ j) ^ 2 ≤ C_sum0 * η
  hsum2 : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ t : ℝ, ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist t (t_phi ϕ j)) ^ 2 ≤ C_sum2
  hsum1 : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    ∀ t : ℝ, ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist t (t_phi ϕ j)) ≤ C_sum1 * η ^ ((3 : ℝ) / 4)
  hB_bounds : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    let B := fun t => η + ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t (t_phi ϕ j)) ^ 2
    (∀ t, η ≤ B t ∧ B t ≤ C_B * η ^ ((3 : ℝ) / 4)) ∧
    (∀ t j, c_D * B t ≤ ℓ j + circDist t (t_phi ϕ j)) ∧
    (∀ t₁ t₂, |B t₁ - B t₂| ≤ L_B * circDist t₁ t₂)
  hlog_int : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
    let M0 := fun t => η⁻¹ + ∑ j : Fin n_c, a0 j / (ℓ j + circDist t (t_phi ϕ j)) ^ 2
    ∀ s : ℝ, ∫ t in (0 : ℝ)..(2 * Real.pi),
      M0 t * Real.log (8 / (η + circDist t s)) ≤ C_84 / η

/-! ### 5. Helper lemmas for constructing `WidthData` -/

/-- `r * log (K / r^2) → 0` as `r → 0⁺`, so `C * √η * log (K / η) ≤ 1` for small `η`. -/
private theorem exists_eta_sqrt_log_bound {C K : ℝ} (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ η_l : ℝ, 0 < η_l ∧ ∀ η : ℝ, 0 < η → η ≤ η_l →
      C * Real.sqrt η * Real.log (K / η) ≤ 1 := by
  have h_log0 : Tendsto (fun r : ℝ => r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun r : ℝ => r * Real.log r) (𝓝 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0; rwa [zero_mul] at this
    exact (by simpa only [neg_zero] using (hc.mono_left nhdsWithin_le_nhds).neg :
      Tendsto (fun r : ℝ => -(r * Real.log r)) (𝓝[>] 0) (𝓝 0)).congr
      fun r => by simp [one_div, Real.log_inv]
  have hsqrt_t : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0 :
          Tendsto Real.sqrt (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
       Filter.mem_of_superset self_mem_nhdsWithin fun b hb => Real.sqrt_pos.mpr hb⟩
  have hsum_t : Tendsto (fun η : ℝ => C * Real.sqrt η * Real.log K +
      2 * C * (Real.sqrt η * Real.log (1 / Real.sqrt η))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => C * Real.sqrt η * Real.log K) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.sqrt_zero] using (((Real.continuous_sqrt.tendsto 0).mono_left
        nhdsWithin_le_nhds).const_mul C).mul_const (Real.log K)
    simpa using h1.add ((h_log0.comp hsqrt_t).const_mul (2 * C))
  obtain ⟨η_l, hη_l, hη_l'⟩ := Metric.mem_nhdsWithin_iff.mp (hsum_t.eventually (gt_mem_nhds one_pos))
  refine ⟨η_l / 2, half_pos hη_l, fun η hη hle => ?_⟩
  have hlt := hη_l' ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hη.le]; linarith, hη⟩
  have heq : K / η = K * (1 / Real.sqrt η) ^ 2 := by
    rw [one_div, inv_pow, Real.sq_sqrt hη.le]; ring
  rw [heq, Real.log_mul (by linarith : K ≠ 0)
    (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hη)) 2).ne', Real.log_pow]
  have h2 : C * Real.sqrt η * (Real.log K + ((2 : ℕ) : ℝ) * Real.log (1 / Real.sqrt η)) =
      C * Real.sqrt η * Real.log K + 2 * C * (Real.sqrt η * Real.log (1 / Real.sqrt η)) := by
    push_cast; ring
  rw [h2]; exact hlt.le

/-- `r^(1/4) * log (K / r) → 0` as `r → 0⁺`, so `C * η * log (K / η) ≤ η^(3/4)` for small `η`. -/
private theorem exists_eta_qtr_log_bound {C K : ℝ} (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ η_l : ℝ, 0 < η_l ∧ ∀ η : ℝ, 0 < η → η ≤ η_l →
      C * η * Real.log (K / η) ≤ η ^ ((3 : ℝ) / 4) := by
  have h_log0 : Tendsto (fun r : ℝ => r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun r : ℝ => r * Real.log r) (𝓝 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0; rwa [zero_mul] at this
    exact (by simpa only [neg_zero] using (hc.mono_left nhdsWithin_le_nhds).neg :
      Tendsto (fun r : ℝ => -(r * Real.log r)) (𝓝[>] 0) (𝓝 0)).congr
      fun r => by simp [one_div, Real.log_inv]
  have hqtr_t : Tendsto (fun η : ℝ => η ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0 :
          Tendsto (fun η : ℝ => η ^ ((1 : ℝ) / 4)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
       Filter.mem_of_superset self_mem_nhdsWithin fun b hb => Real.rpow_pos_of_pos hb _⟩
  have hsum_t : Tendsto (fun η : ℝ => C * (η ^ ((1 : ℝ) / 4)) * Real.log K +
      4 * C * ((η ^ ((1 : ℝ) / 4)) * Real.log (1 / (η ^ ((1 : ℝ) / 4))))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => C * (η ^ ((1 : ℝ) / 4)) * Real.log K) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
      rw [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] at hc
      simpa using ((hc.mono_left nhdsWithin_le_nhds).const_mul C).mul_const (Real.log K)
    simpa using h1.add ((h_log0.comp hqtr_t).const_mul (4 * C))
  obtain ⟨η_l, hη_l, hη_l'⟩ := Metric.mem_nhdsWithin_iff.mp (hsum_t.eventually (gt_mem_nhds one_pos))
  refine ⟨η_l / 2, half_pos hη_l, fun η hη hle => ?_⟩
  have hlt := hη_l' ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hη.le]; linarith, hη⟩
  have h4 : (η ^ ((1 : ℝ) / 4)) ^ 4 = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have heq : K / η = K * (1 / η ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [one_div, inv_pow, h4]; ring
  have hbd : C * (η ^ ((1 : ℝ) / 4)) * Real.log (K / η) ≤ 1 := by
    rw [heq, Real.log_mul (by linarith : K ≠ 0)
      (pow_pos (div_pos one_pos (Real.rpow_pos_of_pos hη _)) 4).ne', Real.log_pow]
    have h2 : C * (η ^ ((1 : ℝ) / 4)) * (Real.log K + ((4 : ℕ) : ℝ) * Real.log (1 / η ^ ((1 : ℝ) / 4))) =
        C * (η ^ ((1 : ℝ) / 4)) * Real.log K +
        4 * C * (η ^ ((1 : ℝ) / 4) * Real.log (1 / η ^ ((1 : ℝ) / 4))) := by push_cast; ring
    rw [h2]; exact hlt.le
  have hmul := mul_le_mul_of_nonneg_right hbd (Real.rpow_pos_of_pos hη ((3 : ℝ) / 4)).le
  rw [one_mul] at hmul
  have hpow : η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) = η := by
    rw [← Real.rpow_add hη]; norm_num
  calc C * η * Real.log (K / η)
      = C * (η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4)) * Real.log (K / η) := by rw [hpow]
    _ = C * η ^ ((1 : ℝ) / 4) * Real.log (K / η) * η ^ ((3 : ℝ) / 4) := by ring
    _ ≤ η ^ ((3 : ℝ) / 4) := hmul

/-- Two crossings of the same cusp orbit against `W_phi` inside `[-P.r_arc_c, P.r_arc_c]` must
coincide, even when expressed in two different charts of `A` covering `e^{it₀}`! -/
private theorem crossing_unique_mod_two_pi {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    {ϕ : ℝ → ℝ} (hϕ : IsAllowedPhase P.κ₀ ϕ)
    {t₀ : ℝ} {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ₀ : ℝ}
    (ht₀ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (hmargin : Icc (θ₀ - P.r_m) (θ₀ + P.r_m) ⊆ Icc (-A.r_arc) A.r_arc)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ T) (hgap : ‖W_phi w_ext ϕ t₀ - ξ₀‖ ≤ P.δ_gap)
    {s₁ s₂ : ℝ} (hs₁ : |s₁| ≤ P.r_arc_c) (hs₂ : |s₂| ≤ P.r_arc_c)
    (h1 : A.F_rc ζ_m θ₀ (angleParam (s₁ : ℂ)) ξ₀ = W_phi w_ext ϕ (t₀ + s₁))
    (h2 : A.F_rc ζ_m θ₀ (angleParam (s₂ : ℂ)) ξ₀ = W_phi w_ext ϕ (t₀ + s₂)) :
    s₁ = s₂ := by
  exact (crossing_exists_unique A P hr₁_lt hR hw_d hw_T hϕ hζ_m ht₀ hmargin hξ₀ hgap).1
    s₁ (abs_le.mp hs₁) s₂ (abs_le.mp hs₂) h1 h2

/-- Transporting a point along `A.F_rc` in chart `(ζ_m, θ₀)` is compatible with shifting the
base point by `s` (for any two charts, using `T_cov.F`). -/
private theorem recenter_motion_shift {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers)
    {θ₀ s₁ s₂ : ℝ} (hθ₀ : θ₀ ∈ Icc (-A.r_arc) A.r_arc)
    (hθ₁ : θ₀ + s₁ ∈ Icc (-A.r_arc) A.r_arc)
    (hs₁ : |s₁| ≤ A.s₂ / 2) (hs₂ : |s₂| ≤ A.s₂ / 2)
    (hs₁₂ : |s₁ + s₂| < 4 * A.s₂)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ E) :
    A.F_rc ζ_m (θ₀ + s₁) (angleParam (s₂ : ℂ)) (A.F_rc ζ_m θ₀ (angleParam (s₁ : ℂ)) ξ₀) =
      A.F_rc ζ_m θ₀ (angleParam ((s₁ + s₂ : ℝ) : ℂ)) ξ₀ := by
  have ht₁_4 : angleParam (p := p) (s₁ : ℂ) ∈ ball (0 : Param p) (4 * A.s₂) :=
    mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
  have ht₂_4 : angleParam (p := p) (s₂ : ℂ) ∈ ball (0 : Param p) (4 * A.s₂) :=
    mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
  have ht₁₂_4 : angleParam (p := p) ((s₁ + s₂ : ℝ) : ℂ) ∈ ball (0 : Param p) (4 * A.s₂) :=
    mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hs₁₂)
  let x₁ := A.F_rc ζ_m θ₀ (angleParam (s₁ : ℂ)) ξ₀
  have hx₁_E : x₁ ∈ E := (bounded_real_image_eq (A.hF_rc ζ_m hζ_m θ₀ hθ₀)
    (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hs₁)
    (star_angleParam_real s₁)).2.1 ▸ ⟨ξ₀, hξ₀, rfl⟩
  rw [A.hF_rc_eq ζ_m hζ_m (θ₀ + s₁) hθ₁ _ ht₂_4 x₁ hx₁_E,
    A.hF_rc_eq ζ_m hζ_m θ₀ hθ₀ _ ht₁₂_4 ξ₀ hξ₀]
  have hg_eq : A.g_inv_rc ζ_m (θ₀ + s₁) x₁ = A.g_inv_rc ζ_m θ₀ ξ₀ := by
    dsimp only [x₁]
    rw [A.hF_rc_eq ζ_m hζ_m θ₀ hθ₀ _ ht₁_4 ξ₀ hξ₀, ← angleParam_add,
      show (θ₀ : ℂ) + (s₁ : ℂ) = ((θ₀ + s₁ : ℝ) : ℂ) by push_cast; ring]
    exact (A.hginv_spec ζ_m hζ_m (θ₀ + s₁) hθ₁).2.1 _ ((A.hginv_spec ζ_m hζ_m θ₀ hθ₀).1 ξ₀ hξ₀).1
  rw [hg_eq, ← angleParam_add, ← angleParam_add]
  congr 2; push_cast; ring

/-- **Dyadic shell sum bound** for any collection of points `t_j` with `T_j ≥ 1`, `ℓ_j = η √T_j`,
`a_j = η T_j^2 ≤ H_max`, and separation `c_sep * η * T_j * T_k ≤ circDist t_j t_k`. -/
private theorem dyadic_shell_estimates {n_c : ℕ} {η H_max c_sep : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1) (hH_max : 0 < H_max) (hc_sep : 0 < c_sep)
    (hη_H : H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) ≤ 1)
    (hη_qlog : H_max ^ ((3 : ℝ) / 4) * (3 + 12 * Real.log (8 / η)) * η ^ ((1 : ℝ) / 4) ≤ 1)
    (t : Fin n_c → ℝ) (a T_v ℓ : Fin n_c → ℝ)
    (ha_ge : ∀ j, η ≤ a j) (ha_le : ∀ j, a j ≤ H_max)
    (hT_def : ∀ j, T_v j = Real.sqrt (a j / η))
    (hℓ_def : ∀ j, ℓ j = η * Real.sqrt (T_v j))
    (hsep : ∀ j k, j ≠ k → c_sep * η * T_v j * T_v k ≤ circDist (t j) (t k)) :
    let C_cnt : ℝ := 2 * Real.pi / c_sep + H_max + 3
    let C_0 : ℝ := 4 * C_cnt
    let C_2 : ℝ := 1 + 8 * (12 * 256 / c_sep ^ 2 + 16 / c_sep ^ 2)
    let C_1 : ℝ := 48 * (H_max ^ ((1 : ℝ) / 4) + 1) +
      16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2)) + 16 / c_sep
    (∑ j : Fin n_c, (ℓ j) ^ 2 ≤ C_0 * η) ∧
    (∀ s : ℝ, ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 ≤ C_2) ∧
    (∀ s : ℝ, ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ≤
      C_1 * (η ^ ((3 : ℝ) / 4) + η * Real.log (2 / η))) ∧
    (∀ k : Fin n_c, η + ∑ j ∈ Finset.univ.erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 ≤
      (1 + 4 * (832 / c_sep ^ 2)) * ℓ k) ∧
    (∀ s : ℝ, ∫ u in (0 : ℝ)..(2 * Real.pi),
      (η⁻¹ + ∑ j : Fin n_c, a j / (ℓ j + circDist u (t j)) ^ 2) * Real.log (8 / (η + circDist u s)) ≤
      (64 + 64 * 16 + 64 * 32 * (4 * (Real.pi / c_sep + H_max + 2) + 16 / c_sep)) / η) := by
  intro C_cnt C_0 C_2 C_1
  have hT_ge1 : ∀ j, 1 ≤ T_v j := fun j => by
    rw [hT_def j, Real.le_sqrt (by norm_num) (div_nonneg (hη.le.trans (ha_ge j)) hη.le)]
    have := (one_le_div hη).mpr (ha_ge j); linarith
  have hT_pos : ∀ j, 0 < T_v j := fun j => lt_of_lt_of_le one_pos (hT_ge1 j)
  have hT_sq : ∀ j, (T_v j) ^ 2 = a j / η := fun j => by
    rw [hT_def j, Real.sq_sqrt (div_nonneg (hη.le.trans (ha_ge j)) hη.le)]
  have hT_hi : ∀ j, T_v j ≤ Real.sqrt (H_max / η) := fun j => by
    rw [hT_def j]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ha_le j) hη.le)
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => by rw [hℓ_def j]; positivity [hT_pos j]
  have hℓ_ge : ∀ j, η ≤ ℓ j := fun j => by
    rw [hℓ_def j]; exact le_mul_of_one_le_right hη.le (Real.one_le_sqrt.mpr (hT_ge1 j))
  have hℓ_sq : ∀ j, (ℓ j) ^ 2 = η ^ 2 * T_v j := fun j => by
    rw [hℓ_def j, mul_pow, Real.sq_sqrt (hT_pos j).le]
  let K_max : ℕ := Nat.clog 2 ⌈Real.sqrt (H_max / η)⌉₊ + 1
  let S_sh : ℕ → Finset (Fin n_c) := fun m =>
    Finset.univ.filter (fun j => (2 : ℝ) ^ m ≤ T_v j ∧ T_v j < (2 : ℝ) ^ (m + 1))
  have hmem_unique : ∀ j : Fin n_c, ∃! m : ℕ, j ∈ S_sh m := fun j => by
    have hlo : 1 ≤ Nat.floor (T_v j) := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have := Nat.lt_floor_add_one (T_v j); rw [h] at this; push_cast at this; linarith [hT_ge1 j])
    let m := Nat.log 2 (Nat.floor (T_v j))
    have hm_lo : (2 : ℝ) ^ m ≤ T_v j := by
      have h1 : 2 ^ m ≤ Nat.floor (T_v j) := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor (T_v j) : ℝ) := Nat.cast_le.mpr h1
      have h3 := Nat.floor_le (hT_pos j).le
      exact_mod_cast h2.trans h3
    have hm_hi : T_v j < (2 : ℝ) ^ (m + 1) := by
      have h1 : Nat.floor (T_v j) < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (Nat.floor (T_v j) : ℝ) + 1 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := Nat.lt_floor_add_one (T_v j)
      exact_mod_cast h3.trans_le h2
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm_lo, hm_hi⟩, fun m' hm' => ?_⟩
    have hm'_I := (Finset.mem_filter.mp hm').2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (2 : ℝ) ^ (m' + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hm'_I.2, hm_lo, h1]
    · have h1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hm'_I.1, hm_hi, h1]
  have hmem_range : ∀ j : Fin n_c, ∀ m : ℕ, j ∈ S_sh m → m ∈ Finset.range (K_max + 1) := by
    intro j m hm
    rw [Finset.mem_range]
    have hlo := (Finset.mem_filter.mp hm).2.1
    have hhi : T_v j ≤ (2 : ℝ) ^ K_max := by
      have h1 : ⌈Real.sqrt (H_max / η)⌉₊ ≤ 2 ^ (Nat.clog 2 ⌈Real.sqrt (H_max / η)⌉₊) :=
        Nat.le_pow_clog (by norm_num) _
      have h2 : Real.sqrt (H_max / η) ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈Real.sqrt (H_max / η)⌉₊) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 : (2 : ℝ) ^ (Nat.clog 2 ⌈Real.sqrt (H_max / η)⌉₊) ≤ (2 : ℝ) ^ K_max :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [K_max]; omega)
      exact (hT_hi j).trans (h2.trans h3)
    have hlt : (2 : ℝ) ^ m < (2 : ℝ) ^ (K_max + 1) :=
      (hlo.trans hhi).trans_lt (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self K_max))
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  have hsum_shells : ∀ (f : Fin n_c → ℝ),
      ∑ j : Fin n_c, f j = ∑ m ∈ Finset.range (K_max + 1), ∑ j ∈ S_sh m, f j := by
    intro f
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_max + 1)) : Set ℕ) S_sh := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hne ?_
      exact (hmem_unique j).unique hj₁ hj₂
    have hunion : (Finset.range (K_max + 1)).biUnion S_sh = Finset.univ := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨m, hm, _⟩ := hmem_unique j
      exact ⟨m, hmem_range j m hm, hm⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hgeom_half : ∀ r : ℕ, ∑ m ∈ Finset.range r, ((2 : ℝ) ^ m)⁻¹ ≤ 2 := fun r => by
    induction r with
    | zero => simp
    | succ k ih =>
      have : ∀ q : ℕ, ∑ m ∈ Finset.range q, ((1 / 2 : ℝ) ^ m) = 2 * (1 - (1 / 2 : ℝ) ^ q) := fun q => by
        induction q with
        | zero => simp
        | succ s ihs => rw [Finset.sum_range_succ, ihs]; ring
      have heq : ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ m)⁻¹ =
          ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun m _ => by rw [one_div, inv_pow]
      rw [heq, this (k + 1)]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
  have hgeom_eighth : ∀ r : ℕ, ∑ m ∈ Finset.range r, (((2 : ℝ) ^ m) ^ 3)⁻¹ ≤ 2 := fun r => by
    calc ∑ m ∈ Finset.range r, (((2 : ℝ) ^ m) ^ 3)⁻¹
        ≤ ∑ m ∈ Finset.range r, ((2 : ℝ) ^ m)⁻¹ := Finset.sum_le_sum fun m _ => by
          have hsq : ((2 : ℝ) ^ m) ≤ ((2 : ℝ) ^ m) ^ 3 := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            have h2 : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ 2 := by nlinarith
            nlinarith
          exact inv_anti₀ (by positivity) hsq
      _ ≤ 2 := hgeom_half r
  have hsep_sh : ∀ m j k, j ∈ S_sh m → k ∈ S_sh m → j ≠ k →
      c_sep * η * ((2 : ℝ) ^ m) ^ 2 ≤ circDist (t j) (t k) := fun m j k hj hk hne => by
    have hj_lo := (Finset.mem_filter.mp hj).2.1
    have hk_lo := (Finset.mem_filter.mp hk).2.1
    calc c_sep * η * ((2 : ℝ) ^ m) ^ 2
        = (c_sep * η) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
      _ ≤ (c_sep * η) * (T_v j * T_v k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hj_lo hk_lo (by positivity) (hT_pos j).le) (by positivity)
      _ = c_sep * η * T_v j * T_v k := by ring
      _ ≤ circDist (t j) (t k) := hsep j k hne
  have hangle_rep : ∀ s : ℝ, ∃ θ : Fin n_c → ℝ,
      (∀ j, |θ j| ≤ Real.pi) ∧
      (∀ j, circDist s (t j) ≤ |θ j| ∧ |θ j| ≤ (Real.pi / 2) * circDist s (t j)) ∧
      (∀ j k, circDist (t j) (t k) ≤ |θ j - θ k|) := fun s => by
    have hex : ∀ j : Fin n_c, ∃ θ : ℝ, |θ| ≤ Real.pi ∧
        Complex.exp (Complex.I * (t j : ℂ)) =
          Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ∧
        circDist s (t j) ≤ |θ| ∧ |θ| ≤ (Real.pi / 2) * circDist s (t j) := fun j => by
      obtain ⟨θ, hθ_eq, hθ_pi, hθ_hi⟩ := exists_angle_rep_of_circDist (t := t j) (s := s)
      refine ⟨θ, hθ_pi, hθ_eq, ?_, ?_⟩
      · have h1 : circDist s (t j) = ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t j : ℂ))‖ := rfl
        rw [h1, hθ_eq, show Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (s : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (s : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ))) by ring,
          norm_mul, norm_exp_I_mul, one_mul, norm_sub_rev]
        simpa [circDist] using circDist_le_abs θ 0
      · rwa [circDist_symm]
    choose θ hθ_pi hθ_eq hθ_lo hθ_hi using hex
    exact ⟨θ, hθ_pi, fun j => ⟨hθ_lo j, hθ_hi j⟩, fun j k => by
      have h1 : circDist (t j) (t k) = circDist (θ j) (θ k) := by
        dsimp only [circDist]; rw [hθ_eq j, hθ_eq k, ← mul_sub, norm_mul, norm_exp_I_mul, one_mul]
      rw [h1]; exact circDist_le_abs (θ j) (θ k)⟩
  -- For `hsum0`, use `card_le_of_circDist_sep` on each shell!
  have hsh_card : ∀ m : ℕ, ((S_sh m).card : ℝ) ≤ C_cnt / (η * ((2 : ℝ) ^ m) ^ 2) := fun m => by
    let δ : ℝ := c_sep * η * ((2 : ℝ) ^ m) ^ 2
    have hδ : 0 < δ := by positivity
    by_cases he : (S_sh m).Nonempty
    · obtain ⟨j₀, hj₀⟩ := he
      have hδ_le : δ ≤ c_sep * H_max := by
        have hlo := (Finset.mem_filter.mp hj₀).2.1
        have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (T_v j₀) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
        rw [hT_sq j₀] at hsq
        have hmul : η * ((2 : ℝ) ^ m) ^ 2 ≤ a j₀ := by
          have h2 : ((2 : ℝ) ^ m) ^ 2 ≤ a j₀ / η := hsq
          have h3 := (le_div_iff₀ hη).mp h2
          linarith
        calc δ = c_sep * (η * ((2 : ℝ) ^ m) ^ 2) := by dsimp only [δ]; ring
          _ ≤ c_sep * a j₀ := mul_le_mul_of_nonneg_left hmul hc_sep.le
          _ ≤ c_sep * H_max := mul_le_mul_of_nonneg_left (ha_le j₀) hc_sep.le
      let rep : Fin n_c → ℝ := fun j => t j - (⌊t j / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
      have hrep_I : ∀ j, rep j ∈ Ico (0 : ℝ) (2 * Real.pi) := fun j => by
        dsimp only [rep]
        have h2p : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        exact ⟨by linarith [(le_div_iff₀ h2p).mp (Int.floor_le (t j / (2 * Real.pi)))],
               by linarith [(div_lt_iff₀ h2p).mp (Int.lt_floor_add_one (t j / (2 * Real.pi)))]⟩
      have hrep_cd : ∀ j k, circDist (rep j) (rep k) = circDist (t j) (t k) := fun j k => by
        have hmod : ∀ r : ℝ, Complex.exp (Complex.I * ((r - (⌊r / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (r : ℂ)) := fun r => by
          rw [show Complex.I * ((r - (⌊r / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            Complex.I * (r : ℂ) + ((-⌊r / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        dsimp only [circDist, rep]; rw [hmod, hmod]
      have hrep_inj : Set.InjOn rep (S_sh m : Set (Fin n_c)) := fun j hj k hk heq => by
        by_contra hne
        have h1 := hsep_sh m j k hj hk hne
        rw [← hrep_cd, heq, circDist_self] at h1; linarith
      have hc_le := card_le_of_circDist_sep (S := (S_sh m).image rep) hδ
        (fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hrep_I j)
        (fun x hx y hy hxy => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          rw [hrep_cd]; exact hsep_sh m j k hj hk (fun he => hxy (by subst he; rfl)))
      rw [Finset.card_image_of_injOn hrep_inj] at hc_le
      have h1 : δ ≤ c_sep * H_max := hδ_le
      have hden_pos : 0 < η * ((2 : ℝ) ^ m) ^ 2 := by positivity
      calc ((S_sh m).card : ℝ) ≤ 2 * Real.pi / δ + 1 := hc_le
        _ = (2 * Real.pi / c_sep + η * ((2 : ℝ) ^ m) ^ 2) / (η * ((2 : ℝ) ^ m) ^ 2) := by
            dsimp only [δ]; field_simp [hc_sep.ne', hden_pos.ne']
        _ ≤ C_cnt / (η * ((2 : ℝ) ^ m) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ hden_pos.le
            dsimp only [C_cnt]; have : η * ((2 : ℝ) ^ m) ^ 2 ≤ H_max := by
              have hlo := (Finset.mem_filter.mp hj₀).2.1
              have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (T_v j₀) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
              rw [hT_sq j₀] at hsq
              nlinarith [hη, ha_le j₀]
            linarith [show η * ((2 : ℝ) ^ m) ^ 2 ≤ H_max from this]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]; simp; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum_shells]
    calc ∑ m ∈ Finset.range (K_max + 1), ∑ j ∈ S_sh m, (ℓ j) ^ 2
        ≤ ∑ m ∈ Finset.range (K_max + 1), ∑ _j ∈ S_sh m, (2 * η ^ 2 * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j hj => by
            rw [hℓ_sq j]; have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
            have hj2 := (Finset.mem_filter.mp hj).2.2
            nlinarith [sq_nonneg η, h2, hj2]
      _ = ∑ m ∈ Finset.range (K_max + 1), ((S_sh m).card : ℝ) * (2 * η ^ 2 * (2 : ℝ) ^ m) := by simp
      _ ≤ ∑ m ∈ Finset.range (K_max + 1), (C_cnt / (η * ((2 : ℝ) ^ m) ^ 2)) * (2 * η ^ 2 * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hsh_card m) (by positivity)
      _ = 2 * C_cnt * η * ∑ m ∈ Finset.range (K_max + 1), ((2 : ℝ) ^ m)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            field_simp [hη.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
      _ ≤ 2 * C_cnt * η * 2 := mul_le_mul_of_nonneg_left (hgeom_half _) (by positivity)
      _ = C_0 * η := by dsimp only [C_0]; ring
  · intro s
    have hex_card : ∀ j k : Fin n_c, j ≠ k →
        circDist s (t j) < (c_sep / 4) * η * T_v j →
        circDist s (t k) < (c_sep / 4) * η * T_v k → False := fun j k hne hj hk => by
      have htri := circDist_triangle (t j) s (t k); rw [circDist_symm (t j) s] at htri
      have hsep_jk := hsep j k hne
      have hsum : T_v j + T_v k ≤ 2 * T_v j * T_v k := by nlinarith [hT_ge1 j, hT_ge1 k]
      have h1 : (c_sep / 4) * η * (T_v j + T_v k) < c_sep * η * T_v j * T_v k := by
        have hpos : 0 < c_sep * η := by positivity
        have h2 : T_v j + T_v k < 4 * (T_v j * T_v k) := by nlinarith [hT_ge1 j, hT_ge1 k, hsum]
        calc (c_sep / 4) * η * (T_v j + T_v k) = (c_sep * η / 4) * (T_v j + T_v k) := by ring
          _ < (c_sep * η / 4) * (4 * (T_v j * T_v k)) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = c_sep * η * T_v j * T_v k := by ring
      linarith [htri, hsep_jk, hj, hk, h1]
    let Exc := Finset.univ.filter (fun j : Fin n_c => circDist s (t j) < (c_sep / 4) * η * T_v j)
    let Non := Finset.univ.filter (fun j : Fin n_c => (c_sep / 4) * η * T_v j ≤ circDist s (t j))
    have hsplit_all : ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 =
        ∑ j ∈ Exc, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 +
        ∑ j ∈ Non, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm.trans (by
        congr 1; congr 1; ext j; simp [Non, not_lt])
    have hExc_le1 : ∑ j ∈ Exc, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 ≤ 1 := by
      have hcard_E : Exc.card ≤ 1 := Finset.card_le_one.mpr fun j hj k hk => by
        by_contra hne
        exact hex_card j k hne (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
      calc ∑ j ∈ Exc, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2
          ≤ ∑ _j ∈ Exc, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [div_le_one (sq_pos_of_pos (show 0 < ℓ j + circDist s (t j) by linarith [hℓ_pos j, circDist_nonneg s (t j)]))]
            exact pow_le_pow_left₀ (hℓ_pos j).le (by linarith [circDist_nonneg s (t j)]) 2
        _ = (Exc.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard_E
    obtain ⟨θ, hθ_pi, hθ_cd, hθ_sep⟩ := hangle_rep s
    have hterm_comp : ∀ j : Fin n_c, ∀ ℓ_lo : ℝ, 0 < ℓ_lo → ℓ_lo ≤ ℓ j →
        (ℓ_lo + circDist s (t j))⁻¹ ^ 2 ≤ 4 * (ℓ_lo + |θ j|)⁻¹ ^ 2 := fun j ℓ_lo hℓ_lo _ => by
      have hhi : |θ j| ≤ 2 * circDist s (t j) :=
        (hθ_cd j).2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (circDist_nonneg s (t j)))
      have hden : ℓ_lo + |θ j| ≤ 2 * (ℓ_lo + circDist s (t j)) := by linarith [hhi, hℓ_lo]
      have hsq : (ℓ_lo + |θ j|) ^ 2 ≤ 4 * (ℓ_lo + circDist s (t j)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hden 2; linarith
      have hden_pos : 0 < ℓ_lo + circDist s (t j) := by linarith [hℓ_lo, circDist_nonneg s (t j)]
      have hden2_pos : 0 < ℓ_lo + |θ j| := by linarith [hℓ_lo, abs_nonneg (θ j)]
      rw [inv_pow, inv_pow, show 4 * ((ℓ_lo + |θ j|) ^ 2)⁻¹ = 4 / (ℓ_lo + |θ j|) ^ 2 by ring,
        inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos hden2_pos)]
      linarith
    have hnonex_sh : ∀ m : ℕ, ∑ j ∈ (S_sh m).filter (fun j => (c_sep / 4) * η * T_v j ≤ circDist s (t j)),
        (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 ≤
        4 * (12 * 256 / c_sep ^ 2) * ((2 : ℝ) ^ m)⁻¹ + 4 * (16 / c_sep ^ 2) * (((2 : ℝ) ^ m) ^ 3)⁻¹ := by
      intro m
      let T_m := (2 : ℝ) ^ m
      have hT_m : 0 < T_m := by positivity
      let δ_m := c_sep * η * T_m ^ 2
      have hδ_m : 0 < δ_m := by positivity
      let c_ex := (c_sep / 4) * η * T_m
      let Sm' := (S_sh m).filter (fun j => (c_sep / 4) * η * T_v j ≤ circDist s (t j))
      let ℓ_m := η * Real.sqrt T_m
      have hℓ_m : 0 < ℓ_m := by positivity
      have hbkt := (bucket_sum_inv_sq_and_inv Sm' θ hδ_m hℓ_m (by positivity : 0 ≤ c_ex)
        (fun j _ => hθ_pi j)
        (fun j hj k hk hne => (hsep_sh m j k (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 hne).trans (hθ_sep j k))
        (fun j hj => by
          have hj' := Finset.mem_filter.mp hj
          have hlo := (Finset.mem_filter.mp hj'.1).2.1
          calc c_ex ≤ (c_sep / 4) * η * T_v j := mul_le_mul_of_nonneg_left hlo (by positivity)
            _ ≤ circDist s (t j) := hj'.2
            _ ≤ |θ j| := (hθ_cd j).1)).1
      calc ∑ j ∈ Sm', (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2
          ≤ ∑ j ∈ Sm', (2 * η ^ 2 * T_m) * (4 * (ℓ_m + |θ j|)⁻¹ ^ 2) := Finset.sum_le_sum fun j hj => by
            have hjI := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have hℓ_hi : (ℓ j) ^ 2 ≤ 2 * η ^ 2 * T_m := by
              rw [hℓ_sq j]; have h2 : (2 : ℝ) ^ (m + 1) = 2 * T_m := by dsimp only [T_m]; ring
              nlinarith [sq_nonneg η, hjI.2]
            have hℓ_lo : ℓ_m ≤ ℓ j := by
              rw [hℓ_def j]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hjI.1) hη.le
            calc (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2
                ≤ (2 * η ^ 2 * T_m) * (ℓ_m + circDist s (t j))⁻¹ ^ 2 := by
                  rw [inv_pow, ← div_eq_mul_inv]
                  exact div_le_div₀ (by positivity) hℓ_hi
                    (sq_pos_of_pos (show 0 < ℓ_m + circDist s (t j) by linarith [hℓ_m, circDist_nonneg s (t j)]))
                    (pow_le_pow_left₀ (by linarith [hℓ_m, circDist_nonneg s (t j)])
                      (by linarith [circDist_nonneg s (t j)]) 2)
              _ ≤ (2 * η ^ 2 * T_m) * (4 * (ℓ_m + |θ j|)⁻¹ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hterm_comp j ℓ_m hℓ_m hℓ_lo) (by positivity)
        _ = 8 * η ^ 2 * T_m * ∑ j ∈ Sm', (ℓ_m + |θ j|)⁻¹ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 8 * η ^ 2 * T_m * (3 / (ℓ_m + c_ex) ^ 2 + 4 / δ_m ^ 2) :=
            mul_le_mul_of_nonneg_left hbkt (by positivity)
        _ ≤ 8 * η ^ 2 * T_m * (3 / c_ex ^ 2 + 4 / δ_m ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2)) le_rfl) (by positivity)
        _ = (384 / c_sep ^ 2) * T_m⁻¹ + (32 / c_sep ^ 2) * (T_m ^ 3)⁻¹ := by
            dsimp only [c_ex, δ_m]; field_simp [hc_sep.ne', hη.ne', hT_m.ne']; ring
        _ ≤ 4 * (12 * 256 / c_sep ^ 2) * T_m⁻¹ + 4 * (16 / c_sep ^ 2) * (T_m ^ 3)⁻¹ := by
            have h1 : 0 ≤ (4 * (12 * 256 / c_sep ^ 2) - 384 / c_sep ^ 2) * T_m⁻¹ := by
              have hnum : 384 / c_sep ^ 2 ≤ 4 * (12 * 256 / c_sep ^ 2) := by
                rw [show 4 * (12 * 256 / c_sep ^ 2) = 12288 / c_sep ^ 2 by ring]
                exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
              exact mul_nonneg (by linarith) (by positivity)
            have h2 : 0 ≤ (4 * (16 / c_sep ^ 2) - 32 / c_sep ^ 2) * (T_m ^ 3)⁻¹ := by
              have hnum : 32 / c_sep ^ 2 ≤ 4 * (16 / c_sep ^ 2) := by
                rw [show 4 * (16 / c_sep ^ 2) = 64 / c_sep ^ 2 by ring]
                exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
              exact mul_nonneg (by linarith) (by positivity)
            linarith
    have hNon_eq : ∑ j ∈ Non, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 =
        ∑ m ∈ Finset.range (K_max + 1),
          ∑ j ∈ (S_sh m).filter (fun j => (c_sep / 4) * η * T_v j ≤ circDist s (t j)),
            (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 := by
      have := hsum_shells (fun j => if (c_sep / 4) * η * T_v j ≤ circDist s (t j)
        then (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 else 0)
      simpa only [Non, Finset.sum_filter] using this
    rw [hsplit_all, hNon_eq]
    have hsum_non : ∑ m ∈ Finset.range (K_max + 1),
          ∑ j ∈ (S_sh m).filter (fun j => (c_sep / 4) * η * T_v j ≤ circDist s (t j)),
            (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ^ 2 ≤
        4 * (12 * 256 / c_sep ^ 2) * 2 + 4 * (16 / c_sep ^ 2) * 2 :=
      (Finset.sum_le_sum fun m _ => hnonex_sh m).trans (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hgeom_half _) (by positivity))
          (mul_le_mul_of_nonneg_left (hgeom_eighth _) (by positivity)))
    dsimp only [C_2]
    linarith [hExc_le1, hsum_non]
  · intro s
    obtain ⟨θ, hθ_pi, hθ_cd, hθ_sep⟩ := hangle_rep s
    rw [hsum_shells]
    have hsh1 : ∀ m : ℕ, (S_sh m).Nonempty →
        ∑ j ∈ S_sh m, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) ≤
          12 * η * Real.sqrt ((2 : ℝ) ^ m) +
          (8 / c_sep) * η * ((2 : ℝ) ^ m)⁻¹ * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η)) := by
      intro m hne
      obtain ⟨j₀, hj₀⟩ := hne
      let T_m := (2 : ℝ) ^ m
      have hT_m : 0 < T_m := by positivity
      have hT_m_ge1 : 1 ≤ T_m := one_le_pow₀ (by norm_num)
      let δ_m := c_sep * η * T_m ^ 2
      have hδ_m : 0 < δ_m := by positivity
      let ℓ_m := η * Real.sqrt T_m
      have hℓ_m : 0 < ℓ_m := by positivity
      have hbkt := (bucket_sum_inv_sq_and_inv (S_sh m) θ hδ_m hℓ_m le_rfl
        (fun j _ => hθ_pi j)
        (fun j hj k hk hne' => (hsep_sh m j k hj hk hne').trans (hθ_sep j k))
        (fun j _ => abs_nonneg _)).2
      have hterm_inv : ∀ j : Fin n_c, (ℓ_m + circDist s (t j))⁻¹ ≤ 2 * (ℓ_m + |θ j|)⁻¹ := fun j => by
        have hhi : |θ j| ≤ 2 * circDist s (t j) :=
          (hθ_cd j).2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (circDist_nonneg s (t j)))
        rw [show 2 * (ℓ_m + |θ j|)⁻¹ = 2 / (ℓ_m + |θ j|) by ring, inv_eq_one_div,
          div_le_div_iff₀ (show 0 < ℓ_m + circDist s (t j) by linarith [hℓ_m, circDist_nonneg s (t j)])
            (show 0 < ℓ_m + |θ j| by linarith [hℓ_m, abs_nonneg (θ j)])]
        linarith
      have hlog_bd : Real.log (Real.pi / δ_m + 2) ≤ Real.log (Real.pi / c_sep + 2) + Real.log (2 / η) := by
        have h1 : Real.pi / δ_m + 2 ≤ (Real.pi / c_sep + 2) * (2 / η) := by
          have hTm2 : 1 ≤ T_m ^ 2 := by nlinarith
          have hdiv : Real.pi / δ_m ≤ Real.pi / c_sep / η := by
            dsimp only [δ_m]; rw [div_div]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by nlinarith [mul_pos hc_sep hη, hTm2])
          have h1_le : 1 ≤ 1 / η := (one_le_div hη).mpr hη_le
          have h2_le : 2 ≤ 2 / η := by rw [le_div_iff₀ hη]; linarith
          calc Real.pi / δ_m + 2 ≤ Real.pi / c_sep / η + 2 / η := by linarith
            _ = (Real.pi / c_sep + 2) * (1 / η) := by ring
            _ ≤ (Real.pi / c_sep + 2) * (2 / η) :=
                mul_le_mul_of_nonneg_left (by rw [show 2 / η = 2 * (1 / η) by ring]; linarith [div_pos one_pos hη])
                  (by positivity)
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) h1
      calc ∑ j ∈ S_sh m, (ℓ j) ^ 2 / (ℓ j + circDist s (t j))
          ≤ ∑ j ∈ S_sh m, (2 * η ^ 2 * T_m) * (2 * (ℓ_m + |θ j|)⁻¹) := Finset.sum_le_sum fun j hj => by
            have hjI := (Finset.mem_filter.mp hj).2
            have hℓ_hi : (ℓ j) ^ 2 ≤ 2 * η ^ 2 * T_m := by
              rw [hℓ_sq j]; have : (2 : ℝ) ^ (m + 1) = 2 * T_m := by dsimp only [T_m]; ring
              nlinarith [sq_nonneg η, hjI.2]
            have hℓ_lo : ℓ_m ≤ ℓ j := by
              rw [hℓ_def j]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hjI.1) hη.le
            calc (ℓ j) ^ 2 / (ℓ j + circDist s (t j))
                ≤ (2 * η ^ 2 * T_m) * (ℓ_m + circDist s (t j))⁻¹ := by
                  rw [← div_eq_mul_inv]
                  exact div_le_div₀ (by positivity) hℓ_hi
                    (show 0 < ℓ_m + circDist s (t j) by linarith [hℓ_m, circDist_nonneg s (t j)])
                    (by linarith [circDist_nonneg s (t j)])
              _ ≤ (2 * η ^ 2 * T_m) * (2 * (ℓ_m + |θ j|)⁻¹) :=
                  mul_le_mul_of_nonneg_left (hterm_inv j) (by positivity)
        _ = 4 * η ^ 2 * T_m * ∑ j ∈ S_sh m, (ℓ_m + |θ j|)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 4 * η ^ 2 * T_m * (3 / ℓ_m + (2 / δ_m) * (1 + Real.log (Real.pi / δ_m + 2))) :=
            mul_le_mul_of_nonneg_left (by simpa [add_zero] using hbkt) (by positivity)
        _ = 12 * η * Real.sqrt T_m + (8 / c_sep) * η * T_m⁻¹ * (1 + Real.log (Real.pi / δ_m + 2)) := by
            dsimp only [ℓ_m, δ_m]
            have hsq : Real.sqrt T_m ^ 2 = T_m := Real.sq_sqrt hT_m.le
            have h1 : 4 * η ^ 2 * T_m * (3 / (η * Real.sqrt T_m)) = 12 * η * Real.sqrt T_m := by
              field_simp [hη.ne', hT_m.ne', (Real.sqrt_pos.mpr hT_m).ne']; nlinarith [hsq]
            have h2 : 4 * η ^ 2 * T_m * ((2 / (c_sep * η * T_m ^ 2)) * (1 + Real.log (Real.pi / (c_sep * η * T_m ^ 2) + 2))) =
                (8 / c_sep) * η * T_m⁻¹ * (1 + Real.log (Real.pi / (c_sep * η * T_m ^ 2) + 2)) := by
              field_simp [hη.ne', hc_sep.ne', hT_m.ne']; ring
            rw [mul_add, h1, h2]
        _ ≤ 12 * η * Real.sqrt T_m + (8 / c_sep) * η * T_m⁻¹ * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η)) := by
            have := add_le_add_right hlog_bd 1
            have hnn : 0 ≤ (8 / c_sep) * η * T_m⁻¹ := by positivity
            nlinarith
    -- Keep only non-empty shells (where `2^m ≤ √(H_max / η)`), then sum geometric series `√2^m` and `2^{-m}`.
    let NE := (Finset.range (K_max + 1)).filter (fun m => (S_sh m).Nonempty)
    have hsum_ne : ∑ m ∈ Finset.range (K_max + 1), ∑ j ∈ S_sh m, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) =
        ∑ m ∈ NE, ∑ j ∈ S_sh m, (ℓ j) ^ 2 / (ℓ j + circDist s (t j)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnm => ?_).symm
      rw [Finset.mem_filter] at hnm; push Not at hnm
      rw [hnm hm]; simp
    rw [hsum_ne]
    by_cases hNE : NE.Nonempty
    · let m_top := NE.max' hNE
      have htop_hi : (2 : ℝ) ^ m_top ≤ Real.sqrt (H_max / η) := by
        obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem NE hNE)).2
        exact (Finset.mem_filter.mp hj₀).2.1.trans (hT_hi j₀)
      have hsqrt_top : η * Real.sqrt ((2 : ℝ) ^ m_top) ≤ H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
        have h1 : Real.sqrt ((2 : ℝ) ^ m_top) ≤ (H_max / η) ^ ((1 : ℝ) / 4) := by
          have h1 : Real.sqrt (Real.sqrt (H_max / η)) = (H_max / η) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hH_max.le hη.le)]; norm_num
          exact (Real.sqrt_le_sqrt htop_hi).trans_eq h1
        calc η * Real.sqrt ((2 : ℝ) ^ m_top) ≤ η * (H_max / η) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left h1 hη.le
          _ = H_max ^ ((1 : ℝ) / 4) * (η * η ^ (-(1 : ℝ) / 4)) := by
              rw [Real.div_rpow hH_max.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le]; ring_nf
          _ = H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
              congr 1
              calc η * η ^ (-(1 : ℝ) / 4) = η ^ (1 : ℝ) * η ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
                _ = η ^ ((1 : ℝ) + -(1 : ℝ) / 4) := (Real.rpow_add hη _ _).symm
                _ = η ^ ((3 : ℝ) / 4) := by norm_num
      have hgeom_sqrt : ∑ m ∈ Finset.range (m_top + 1), Real.sqrt ((2 : ℝ) ^ m) ≤ 4 * Real.sqrt ((2 : ℝ) ^ m_top) := by
        have hrev : ∀ r : ℕ, ∑ m ∈ Finset.range (r + 1), Real.sqrt ((2 : ℝ) ^ m) ≤
            4 * Real.sqrt ((2 : ℝ) ^ r) := fun r => by
          induction r with
          | zero => norm_num
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have hstep : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt ((2 : ℝ) ^ (k + 1)) / Real.sqrt 2 := by
              rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 by ring, Real.sqrt_mul (by positivity)]
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hle_k : 4 * Real.sqrt ((2 : ℝ) ^ k) ≤ 3 * Real.sqrt ((2 : ℝ) ^ (k + 1)) := by
              rw [hstep, show 4 * (Real.sqrt ((2 : ℝ) ^ (k + 1)) / Real.sqrt 2) =
                (4 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ (k + 1)) by ring]
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
            linarith
        exact hrev m_top
      have hNE_sub : NE ⊆ Finset.range (m_top + 1) := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' NE m hm))
      have h1 : ∑ m ∈ NE, (12 * η * Real.sqrt ((2 : ℝ) ^ m) +
            (8 / c_sep) * η * ((2 : ℝ) ^ m)⁻¹ * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η))) ≤
          48 * H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) +
            ((16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2))) * η +
              (16 / c_sep) * (η * Real.log (2 / η))) := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · calc ∑ m ∈ NE, 12 * η * Real.sqrt ((2 : ℝ) ^ m)
              ≤ ∑ m ∈ Finset.range (m_top + 1), 12 * η * Real.sqrt ((2 : ℝ) ^ m) :=
                Finset.sum_le_sum_of_subset_of_nonneg hNE_sub (fun _ _ _ => by positivity)
            _ = 12 * η * ∑ m ∈ Finset.range (m_top + 1), Real.sqrt ((2 : ℝ) ^ m) := by
                rw [Finset.mul_sum]
            _ ≤ 12 * η * (4 * Real.sqrt ((2 : ℝ) ^ m_top)) :=
                mul_le_mul_of_nonneg_left hgeom_sqrt (by positivity)
            _ = 48 * (η * Real.sqrt ((2 : ℝ) ^ m_top)) := by ring
            _ ≤ 48 * H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by linarith
        · have hlog_nn : 0 ≤ 1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η) := by
            have h1 := Real.log_nonneg (show 1 ≤ Real.pi / c_sep + 2 by linarith [div_pos Real.pi_pos hc_sep])
            have h2 := Real.log_nonneg (show 1 ≤ 2 / η by rw [one_le_div hη]; linarith)
            linarith
          calc ∑ m ∈ NE, (8 / c_sep) * η * ((2 : ℝ) ^ m)⁻¹ * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η))
              ≤ ∑ m ∈ Finset.range (K_max + 1), (8 / c_sep) * η * ((2 : ℝ) ^ m)⁻¹ *
                  (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (8 / c_sep) * η * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η)) *
                  ∑ m ∈ Finset.range (K_max + 1), ((2 : ℝ) ^ m)⁻¹ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            _ ≤ (8 / c_sep) * η * (1 + Real.log (Real.pi / c_sep + 2) + Real.log (2 / η)) * 2 :=
                mul_le_mul_of_nonneg_left (hgeom_half _) (by positivity)
            _ = (16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2))) * η +
                (16 / c_sep) * (η * Real.log (2 / η)) := by ring
      have h1' := (Finset.sum_le_sum fun m hm => hsh1 m (Finset.mem_filter.mp hm).2).trans h1
      have hη_le_qtr : η ≤ η ^ ((3 : ℝ) / 4) := by
        calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
          _ ≤ η ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_ge hη hη_le (by norm_num)
      have hlog_nn : 0 ≤ η * Real.log (2 / η) :=
        mul_nonneg hη.le (Real.log_nonneg (by rw [one_le_div hη]; linarith))
      dsimp only [C_1]
      have hpos_q : 0 ≤ η ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hη.le _
      have hlogc_nn : 0 ≤ 16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2)) := by
        have := Real.log_nonneg (show 1 ≤ Real.pi / c_sep + 2 by linarith [div_pos Real.pi_pos hc_sep]); positivity
      have hlog_c_pos : 0 ≤ 16 / c_sep := by positivity
      refine h1'.trans ?_
      calc 48 * H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) +
            (16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2)) * η + 16 / c_sep * (η * Real.log (2 / η)))
          ≤ 48 * H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) +
            (16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2)) * η ^ ((3 : ℝ) / 4) +
              16 / c_sep * (η * Real.log (2 / η))) :=
            add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hη_le_qtr hlogc_nn) le_rfl)
        _ ≤ (48 * (H_max ^ ((1 : ℝ) / 4) + 1) +
            16 / c_sep * (1 + Real.log (Real.pi / c_sep + 2)) + 16 / c_sep) *
            (η ^ ((3 : ℝ) / 4) + η * Real.log (2 / η)) := by
            have hH4 : 0 ≤ H_max ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hH_max.le _
            nlinarith [hpos_q, hlog_nn, hlogc_nn, hlog_c_pos, hH4]
    · have hempty : NE = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (by
        have := Real.log_nonneg (show 1 ≤ Real.pi / c_sep + 2 by linarith [div_pos Real.pi_pos hc_sep])
        have : 0 ≤ H_max ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hH_max.le _
        positivity) (add_nonneg (Real.rpow_nonneg hη.le _)
        (mul_nonneg hη.le (Real.log_nonneg (by rw [one_le_div hη]; linarith))))
  · intro k
    have hgeom_isqrt : ∀ r : ℕ, ∑ m ∈ Finset.range r, (Real.sqrt ((2 : ℝ) ^ m))⁻¹ ≤ 4 := fun r => by
      have hstep : ∀ q : ℕ, ∑ m ∈ Finset.range q, (Real.sqrt ((2 : ℝ) ^ m))⁻¹ ≤
          4 * (1 - (Real.sqrt ((2 : ℝ) ^ q))⁻¹) := fun q => by
        induction q with
        | zero => simp
        | succ s ih =>
          rw [Finset.sum_range_succ]
          have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hrel : (Real.sqrt ((2 : ℝ) ^ (s + 1)))⁻¹ = (Real.sqrt ((2 : ℝ) ^ s))⁻¹ / Real.sqrt 2 := by
            rw [show (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ s * 2 by ring, Real.sqrt_mul (by positivity), mul_inv, div_eq_mul_inv]
          have hpos_s : 0 < (Real.sqrt ((2 : ℝ) ^ s))⁻¹ := by positivity
          have hfin : 4 * (Real.sqrt ((2 : ℝ) ^ (s + 1)))⁻¹ ≤ 3 * (Real.sqrt ((2 : ℝ) ^ s))⁻¹ := by
            rw [hrel]
            have h1 : 4 / Real.sqrt 2 ≤ 3 := by rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
            calc 4 * ((Real.sqrt ((2 : ℝ) ^ s))⁻¹ / Real.sqrt 2)
                = (4 / Real.sqrt 2) * (Real.sqrt ((2 : ℝ) ^ s))⁻¹ := by ring
              _ ≤ 3 * (Real.sqrt ((2 : ℝ) ^ s))⁻¹ := mul_le_mul_of_nonneg_right h1 hpos_s.le
          linarith
      exact (hstep r).trans (by linarith [show 0 ≤ (Real.sqrt ((2 : ℝ) ^ r))⁻¹ by positivity])
    obtain ⟨θ, hθ_pi, hθ_cd, hθ_sep⟩ := hangle_rep (t k)
    have hsh_k : ∀ m : ℕ, ∑ j ∈ (S_sh m).erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 ≤
        η * (832 / c_sep ^ 2) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ := fun m => by
      let T_m := (2 : ℝ) ^ m
      have hT_m : 0 < T_m := by positivity
      have hT_m_ge1 : 1 ≤ T_m := one_le_pow₀ (by norm_num)
      let δ_m := c_sep * η * T_m ^ 2
      have hδ_m : 0 < δ_m := by positivity
      let c_ex := (c_sep / 4) * η * T_m
      let Sm' := (S_sh m).erase k
      let ℓ_m := η * Real.sqrt T_m
      have hℓ_m : 0 < ℓ_m := by positivity
      have hbkt := (bucket_sum_inv_sq_and_inv Sm' θ hδ_m hℓ_m (by positivity : 0 ≤ c_ex)
        (fun j _ => hθ_pi j)
        (fun j hj l hl hne => (hsep_sh m j l (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hl) hne).trans (hθ_sep j l))
        (fun j hj => by
          have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hlo := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.1
          calc c_ex ≤ (c_sep * η) * (T_v k * T_v j) := by
                have h1 : T_m ≤ T_v k * T_v j := by nlinarith [hT_ge1 k, hlo]
                have h2 : (c_sep / 4) * η * T_m ≤ (c_sep * η) * T_m := by
                  have : 0 ≤ c_sep * η * T_m := by positivity
                  linarith
                exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
            _ = c_sep * η * T_v k * T_v j := by ring
            _ ≤ circDist (t k) (t j) := hsep k j hne
            _ ≤ |θ j| := (hθ_cd j).1)).1
      have hterm_comp : ∀ j : Fin n_c, (ℓ_m + circDist (t k) (t j))⁻¹ ^ 2 ≤ 4 * (ℓ_m + |θ j|)⁻¹ ^ 2 := fun j => by
        have hhi : |θ j| ≤ 2 * circDist (t k) (t j) :=
          (hθ_cd j).2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (circDist_nonneg (t k) (t j)))
        have h2 : (ℓ_m + |θ j|) ^ 2 ≤ 4 * (ℓ_m + circDist (t k) (t j)) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith [hℓ_m, abs_nonneg (θ j)])
            (show ℓ_m + |θ j| ≤ 2 * (ℓ_m + circDist (t k) (t j)) by linarith) 2
          linarith
        rw [inv_pow, inv_pow, show 4 * ((ℓ_m + |θ j|) ^ 2)⁻¹ = 4 / (ℓ_m + |θ j|) ^ 2 by ring,
          inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith [hℓ_m, circDist_nonneg (t k) (t j)]))
            (sq_pos_of_pos (by linarith [hℓ_m, abs_nonneg (θ j)]))]
        linarith
      calc ∑ j ∈ Sm', (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2
          ≤ ∑ j ∈ Sm', (4 * η ^ 3 * (T_m * Real.sqrt T_m)) * (4 * (ℓ_m + |θ j|)⁻¹ ^ 2) := Finset.sum_le_sum fun j hj => by
            have hjI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
            have hℓ_hi : ℓ j ≤ 2 * η * Real.sqrt T_m := by
              rw [hℓ_def j]
              have hsq : Real.sqrt (T_v j) ≤ Real.sqrt (2 * T_m) := Real.sqrt_le_sqrt (by
                have h2 : (2 : ℝ) ^ (m + 1) = 2 * T_m := by dsimp only [T_m]; ring
                linarith [hjI.2])
              have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              rw [Real.sqrt_mul (by norm_num)] at hsq
              nlinarith [hη, Real.sqrt_nonneg T_m]
            have hℓ3_hi : (ℓ j) ^ 3 ≤ 4 * η ^ 3 * (T_m * Real.sqrt T_m) := by
              have hℓ2 : (ℓ j) ^ 2 ≤ 2 * η ^ 2 * T_m := by
                rw [hℓ_sq j]; have h2 : (2 : ℝ) ^ (m + 1) = 2 * T_m := by dsimp only [T_m]; ring
                nlinarith [sq_nonneg η, hjI.2]
              have hmul := mul_le_mul hℓ2 hℓ_hi (hℓ_pos j).le (by positivity)
              nlinarith [hℓ_pos j]
            have hℓ_lo : ℓ_m ≤ ℓ j := by
              rw [hℓ_def j]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hjI.1) hη.le
            calc (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2
                ≤ (4 * η ^ 3 * (T_m * Real.sqrt T_m)) * (ℓ_m + circDist (t k) (t j))⁻¹ ^ 2 := by
                  rw [inv_pow, ← div_eq_mul_inv]
                  exact div_le_div₀ (by positivity) hℓ3_hi
                    (sq_pos_of_pos (show 0 < ℓ_m + circDist (t k) (t j) by linarith [hℓ_m, circDist_nonneg (t k) (t j)]))
                    (pow_le_pow_left₀ (by linarith [hℓ_m, circDist_nonneg (t k) (t j)])
                      (by linarith [circDist_nonneg (t k) (t j)]) 2)
              _ ≤ (4 * η ^ 3 * (T_m * Real.sqrt T_m)) * (4 * (ℓ_m + |θ j|)⁻¹ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hterm_comp j) (by positivity)
        _ = 16 * η ^ 3 * (T_m * Real.sqrt T_m) * ∑ j ∈ Sm', (ℓ_m + |θ j|)⁻¹ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 16 * η ^ 3 * (T_m * Real.sqrt T_m) * (3 / c_ex ^ 2 + 4 / δ_m ^ 2) :=
            mul_le_mul_of_nonneg_left (hbkt.trans (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2)) le_rfl)) (by positivity)
        _ = η * (768 / c_sep ^ 2 * (Real.sqrt T_m)⁻¹ + 64 / c_sep ^ 2 * (T_m ^ 2 * Real.sqrt T_m)⁻¹) := by
            dsimp only [c_ex, δ_m]
            have hsq : Real.sqrt T_m ^ 2 = T_m := Real.sq_sqrt hT_m.le
            field_simp [hc_sep.ne', hη.ne', hT_m.ne', (Real.sqrt_pos.mpr hT_m).ne']
            nlinarith [hsq]
        _ ≤ η * (832 / c_sep ^ 2) * (Real.sqrt T_m)⁻¹ := by
            have hTm2 : (T_m ^ 2 * Real.sqrt T_m)⁻¹ ≤ (Real.sqrt T_m)⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr hT_m)
                (le_mul_of_one_le_left (Real.sqrt_nonneg T_m) (by nlinarith [hT_m_ge1]))
            have hnn : 0 ≤ 64 / c_sep ^ 2 := by positivity
            have : η * (768 / c_sep ^ 2 * (Real.sqrt T_m)⁻¹ + 64 / c_sep ^ 2 * (T_m ^ 2 * Real.sqrt T_m)⁻¹) ≤
                η * (768 / c_sep ^ 2 * (Real.sqrt T_m)⁻¹ + 64 / c_sep ^ 2 * (Real.sqrt T_m)⁻¹) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTm2 hnn)) hη.le
            exact this.trans_eq (by ring)
    have hsum_er : ∑ j ∈ Finset.univ.erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 =
        ∑ m ∈ Finset.range (K_max + 1), ∑ j ∈ (S_sh m).erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 := by
      have := hsum_shells (fun j => if j = k then 0 else (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2)
      rw [show ∑ j ∈ Finset.univ.erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 =
        ∑ j : Fin n_c, (if j = k then 0 else (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2) by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]; simp only [↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]]
      rw [this]; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hk : k ∈ S_sh m
      · rw [← Finset.sum_erase_add _ _ hk]; simp only [↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      · rw [Finset.erase_eq_of_notMem hk]
        exact Finset.sum_congr rfl fun j hj => by simp [show j ≠ k from fun h => hk (h ▸ hj)]
    rw [hsum_er]
    have hbd : ∑ m ∈ Finset.range (K_max + 1), ∑ j ∈ (S_sh m).erase k, (ℓ j) ^ 3 / (ℓ j + circDist (t k) (t j)) ^ 2 ≤
        η * (832 / c_sep ^ 2) * 4 := (Finset.sum_le_sum fun m _ => hsh_k m).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hgeom_isqrt _) (by positivity))
    have hmul : η * (4 * (832 / c_sep ^ 2)) ≤ 4 * (832 / c_sep ^ 2) * ℓ k := by
      have : 0 ≤ 4 * (832 / c_sep ^ 2) := by positivity
      calc η * (4 * (832 / c_sep ^ 2)) = 4 * (832 / c_sep ^ 2) * η := by ring
        _ ≤ 4 * (832 / c_sep ^ 2) * ℓ k := mul_le_mul_of_nonneg_left (hℓ_ge k) this
    linarith [hℓ_ge k, hbd, hmul]
  · intro s
    have hcd_cont : ∀ c : ℝ, Continuous (fun u => circDist u c) := fun c =>
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm
    have hlog_cont : Continuous (fun u => Real.log (8 / (η + circDist u s))) :=
      (continuous_const.div (continuous_const.add (hcd_cont s))
        fun u => (show 0 < η + circDist u s by linarith [circDist_nonneg u s]).ne').log
        fun u => (div_pos (by norm_num) (show 0 < η + circDist u s by linarith [circDist_nonneg u s])).ne'
    have hlog_nn : ∀ u, 0 ≤ Real.log (8 / (η + circDist u s)) := fun u =>
      Real.log_nonneg (by
        rw [one_le_div (by linarith [circDist_nonneg u s])]
        have : circDist u s ≤ 2 := by
          calc circDist u s = ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
            _ ≤ ‖Complex.exp (Complex.I * (u : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num
        linarith)
    -- Split integral into constant term `η⁻¹` and finite sum over `j`.
    have hterm_cont : ∀ j : Fin n_c, Continuous (fun u => a j / (ℓ j + circDist u (t j)) ^ 2 *
        Real.log (8 / (η + circDist u s))) := fun j =>
      (continuous_const.div ((continuous_const.add (hcd_cont (t j))).pow 2)
        fun u => pow_ne_zero 2 (show 0 < ℓ j + circDist u (t j) by linarith [hℓ_pos j, circDist_nonneg u (t j)]).ne').mul hlog_cont
    have hsplit_i : ∫ u in (0 : ℝ)..(2 * Real.pi),
        (η⁻¹ + ∑ j : Fin n_c, a j / (ℓ j + circDist u (t j)) ^ 2) * Real.log (8 / (η + circDist u s)) =
        η⁻¹ * (∫ u in (0 : ℝ)..(2 * Real.pi), Real.log (8 / (η + circDist u s))) +
        ∑ j : Fin n_c, (a j / ℓ j) * (∫ u in (0 : ℝ)..(2 * Real.pi),
          ℓ j * Real.log (8 / (η + circDist u s)) / (ℓ j + circDist u (t j)) ^ 2) := by
      have heq_f : (fun u => (η⁻¹ + ∑ j : Fin n_c, a j / (ℓ j + circDist u (t j)) ^ 2) *
          Real.log (8 / (η + circDist u s))) = fun u =>
          η⁻¹ * Real.log (8 / (η + circDist u s)) +
          ∑ j : Fin n_c, a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) := by
        funext u; rw [add_mul, Finset.sum_mul]
      have hconst_cont : Continuous (fun u => η⁻¹ * Real.log (8 / (η + circDist u s))) :=
        continuous_const.mul hlog_cont
      have hsum_cont : Continuous (fun u => ∑ j : Fin n_c, a j / (ℓ j + circDist u (t j)) ^ 2 *
          Real.log (8 / (η + circDist u s))) := by
        have aux : ∀ F : Finset (Fin n_c), Continuous (fun u => ∑ j ∈ F, a j / (ℓ j + circDist u (t j)) ^ 2 *
            Real.log (8 / (η + circDist u s))) := fun F => by
          induction F using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
          | @insert j F' hj ih =>
            have : (fun u => ∑ i ∈ insert j F', a i / (ℓ i + circDist u (t i)) ^ 2 *
                Real.log (8 / (η + circDist u s))) =
              (fun u => a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) +
                ∑ i ∈ F', a i / (ℓ i + circDist u (t i)) ^ 2 * Real.log (8 / (η + circDist u s))) := by
              funext u; exact Finset.sum_insert hj
            rw [this]; exact (hterm_cont j).add ih
        exact aux Finset.univ
      have hint_sum : ∫ u in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin n_c,
            a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) =
          ∑ j : Fin n_c, ∫ u in (0 : ℝ)..(2 * Real.pi),
            a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) := by
        have aux : ∀ F : Finset (Fin n_c), ∫ u in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ F,
              a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) =
            ∑ j ∈ F, ∫ u in (0 : ℝ)..(2 * Real.pi),
              a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) := fun F => by
          induction F using Finset.induction_on with
          | empty => simp
          | @insert j F' hj ih =>
            have he : (fun u => ∑ i ∈ insert j F', a i / (ℓ i + circDist u (t i)) ^ 2 *
                Real.log (8 / (η + circDist u s))) =
              (fun u => a j / (ℓ j + circDist u (t j)) ^ 2 * Real.log (8 / (η + circDist u s)) +
                ∑ i ∈ F', a i / (ℓ i + circDist u (t i)) ^ 2 * Real.log (8 / (η + circDist u s))) := by
              funext u; exact Finset.sum_insert hj
            have hcF : Continuous (fun u => ∑ i ∈ F', a i / (ℓ i + circDist u (t i)) ^ 2 *
                Real.log (8 / (η + circDist u s))) := by
              clear ih he hj
              induction F' using Finset.induction_on with
              | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
              | @insert j' F'' hj' ih' =>
                have : (fun u => ∑ i ∈ insert j' F'', a i / (ℓ i + circDist u (t i)) ^ 2 *
                    Real.log (8 / (η + circDist u s))) =
                  (fun u => a j' / (ℓ j' + circDist u (t j')) ^ 2 * Real.log (8 / (η + circDist u s)) +
                    ∑ i ∈ F'', a i / (ℓ i + circDist u (t i)) ^ 2 * Real.log (8 / (η + circDist u s))) := by
                  funext u; exact Finset.sum_insert hj'
                rw [this]; exact (hterm_cont j').add ih'
            rw [he, intervalIntegral.integral_add ((hterm_cont j).intervalIntegrable _ _)
              (hcF.intervalIntegrable _ _), ih, Finset.sum_insert hj]
        exact aux Finset.univ
      rw [heq_f, intervalIntegral.integral_add (hconst_cont.intervalIntegrable _ _)
        (hsum_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hint_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by field_simp [(hℓ_pos j).ne']
    rw [hsplit_i]
    -- Bound the constant-term integral by `64 / η`.
    have hconst_int : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.log (8 / (η + circDist u s)) ≤ 64 := by
      have hper_l : Function.Periodic (fun u => Real.log (8 / (η + circDist u s))) (2 * Real.pi) := fun u => by
        simp only [circDist_add_two_pi_left]
      have hsh := hper_l.intervalIntegral_add_eq 0 (s - Real.pi)
      rw [zero_add, show (s - Real.pi) + 2 * Real.pi = s + Real.pi by ring] at hsh
      rw [hsh]
      have hle1 : ∫ u in (s - Real.pi)..(s + Real.pi), Real.log (8 / (η + circDist u s)) ≤
          ∫ u in (s - Real.pi)..(s + Real.pi), Real.log (8 / (η + (2 / Real.pi) * |u - s|)) :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hlog_cont.intervalIntegrable _ _)
          (((continuous_const.div (continuous_const.add (continuous_const.mul
            (continuous_id.sub continuous_const).abs))
            fun u => (show 0 < η + (2 / Real.pi) * |u - s| by have := Real.pi_pos; positivity).ne').log
            fun u => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * |u - s| by have := Real.pi_pos; positivity)).ne').intervalIntegrable _ _)
          fun u hu => Real.log_le_log (div_pos (by norm_num) (by linarith [circDist_nonneg u s]))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
              have h1 := abs_le_pi_div_two_mul_circDist (t := u) (s := s)
                (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
              have h3 : (2 / Real.pi) * ((Real.pi / 2) * circDist u s) = circDist u s := by
                field_simp [Real.pi_ne_zero]
              linarith))
      have hsym : ∫ u in (s - Real.pi)..(s + Real.pi), Real.log (8 / (η + (2 / Real.pi) * |u - s|)) =
          2 * ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) := by
        have hc : Continuous (fun u => Real.log (8 / (η + (2 / Real.pi) * |u - s|))) :=
          (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
            fun u => (show 0 < η + (2 / Real.pi) * |u - s| by have := Real.pi_pos; positivity).ne').log
            fun u => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * |u - s| by have := Real.pi_pos; positivity)).ne'
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (s - Real.pi) s)
          (hc.intervalIntegrable s (s + Real.pi))]
        have hL : ∫ u in (s - Real.pi)..s, Real.log (8 / (η + (2 / Real.pi) * |u - s|)) =
            ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) := by
          have := intervalIntegral.integral_comp_sub_left (fun x => Real.log (8 / (η + (2 / Real.pi) * |x|))) s
            (a := s - Real.pi) (b := s)
          simp only [sub_self, sub_sub_cancel] at this
          have hc1 : ∫ u in (s - Real.pi)..s, Real.log (8 / (η + (2 / Real.pi) * |u - s|)) =
              ∫ u in (s - Real.pi)..s, Real.log (8 / (η + (2 / Real.pi) * |s - u|)) :=
            intervalIntegral.integral_congr fun u _ => by rw [abs_sub_comm]
          have hc2 : ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * |x|)) =
              ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) :=
            intervalIntegral.integral_congr fun x hx => by
              rw [uIcc_of_le Real.pi_pos.le] at hx; rw [abs_of_nonneg hx.1]
          rw [hc1, this, hc2]
        have hR : ∫ u in s..(s + Real.pi), Real.log (8 / (η + (2 / Real.pi) * |u - s|)) =
            ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) := by
          have := intervalIntegral.integral_comp_add_right (fun x => Real.log (8 / (η + (2 / Real.pi) * |x|))) (-s)
            (a := s) (b := s + Real.pi)
          rw [add_neg_cancel, add_neg_cancel_comm] at this
          have hc' : ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * |x|)) =
              ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) :=
            intervalIntegral.integral_congr fun x hx => by
              rw [uIcc_of_le Real.pi_pos.le] at hx; rw [abs_of_nonneg hx.1]
          have hst : ∫ u in s..(s + Real.pi), Real.log (8 / (η + (2 / Real.pi) * |u - s|)) =
              ∫ u in s..(s + Real.pi), Real.log (8 / (η + (2 / Real.pi) * |u + -s|)) := by simp only [sub_eq_add_neg]
          rw [hst, this, hc']
        rw [hL, hR]; ring
      have hlog_pi : ∫ x in (0 : ℝ)..Real.pi, Real.log (8 / (η + (2 / Real.pi) * x)) ≤
          Real.pi * (1 + Real.log (8 / (η + Real.pi)) + Real.log (Real.pi / 2)) := by
        have hc1 : ContinuousOn (fun x => Real.log (8 / (η + (2 / Real.pi) * x))) (uIcc 0 Real.pi) := by
          rw [uIcc_of_le Real.pi_pos.le]
          exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            fun x hx => (show 0 < η + (2 / Real.pi) * x by have := hx.1; have := Real.pi_pos; positivity).ne').log
            fun x hx => (div_pos (by norm_num) (show 0 < η + (2 / Real.pi) * x by have := hx.1; have := Real.pi_pos; positivity)).ne'
        have hc2 : ContinuousOn (fun x => Real.log (8 / (η + x)) + Real.log (Real.pi / 2)) (uIcc 0 Real.pi) := by
          rw [uIcc_of_le Real.pi_pos.le]
          exact ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
            fun x hx => (show 0 < η + x by linarith [hx.1]).ne').log
            fun x hx => (div_pos (by norm_num) (show 0 < η + x by linarith [hx.1])).ne').add continuousOn_const
        have hle2 := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le hc1.intervalIntegrable hc2.intervalIntegrable
          fun x hx => by
            have hp1 : 0 < η + (2 / Real.pi) * x := by have := hx.1; have := Real.pi_pos; positivity
            have hp2 : 0 < η + x := by linarith [hx.1]
            rw [← Real.log_mul (div_pos (by norm_num) hp2).ne' (by positivity : 0 < Real.pi / 2).ne']
            refine Real.log_le_log (div_pos (by norm_num) hp1) ?_
            rw [show 8 / (η + x) * (Real.pi / 2) = 8 / ((2 / Real.pi) * (η + x)) by field_simp [Real.pi_ne_zero]]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have h2p : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
            nlinarith [hη, hx.1]
        rw [intervalIntegral.integral_add (by
          exact ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx => by
            rw [uIcc_of_le Real.pi_pos.le] at hx; exact (show 0 < η + x by linarith [hx.1]).ne').log fun x hx => by
              rw [uIcc_of_le Real.pi_pos.le] at hx; exact (div_pos (by norm_num) (show 0 < η + x by linarith [hx.1])).ne').intervalIntegrable)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle2
        linarith [integral_log_shift_le hη Real.pi_pos.le]
      have hl1 : Real.log (8 / (η + Real.pi)) ≤ 2 := by
        have h1 : 8 / (η + Real.pi) ≤ 4 := by rw [div_le_iff₀ (by linarith [Real.two_le_pi])]; linarith [Real.two_le_pi]
        have h4 : Real.log (4 : ℝ) ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        linarith [Real.log_le_log (by positivity) h1, h4]
      have hl2 : Real.log (Real.pi / 2) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)), Real.pi_lt_four]
      nlinarith [hle1, hsym, hlog_pi, Real.pi_lt_four, Real.pi_pos, hl1, hl2]
    -- Apply `single_center_log_integral` to each `j`.
    have hsum_bd : ∑ j : Fin n_c, (a j / ℓ j) * (∫ u in (0 : ℝ)..(2 * Real.pi),
        ℓ j * Real.log (8 / (η + circDist u s)) / (ℓ j + circDist u (t j)) ^ 2) ≤
        64 * ∑ j : Fin n_c, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hℓ_le1 : ℓ j ≤ 1 := by
        rw [hℓ_def j]
        have h1 : Real.sqrt (T_v j) ≤ (H_max / η) ^ ((1 : ℝ) / 4) := by
          have heq : Real.sqrt (Real.sqrt (H_max / η)) = (H_max / η) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hH_max.le hη.le)]; norm_num
          exact (Real.sqrt_le_sqrt (hT_hi j)).trans_eq heq
        calc η * Real.sqrt (T_v j) ≤ η * (H_max / η) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 hη.le
          _ = H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
              rw [Real.div_rpow hH_max.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le]
              have hpow : η * η ^ (-((1 : ℝ) / 4)) = η ^ ((3 : ℝ) / 4) := by
                calc η * η ^ (-((1 : ℝ) / 4)) = η ^ (1 : ℝ) * η ^ (-((1 : ℝ) / 4)) := by rw [Real.rpow_one]
                  _ = η ^ ((1 : ℝ) + -((1 : ℝ) / 4)) := (Real.rpow_add hη _ _).symm
                  _ = η ^ ((3 : ℝ) / 4) := by norm_num
              calc η * (H_max ^ ((1 : ℝ) / 4) * η ^ (-((1 : ℝ) / 4)))
                  = H_max ^ ((1 : ℝ) / 4) * (η * η ^ (-((1 : ℝ) / 4))) := by ring
                _ = H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by rw [hpow]
          _ ≤ 1 := hη_H
      have hsc := single_center_log_integral hη hη_le (hℓ_pos j) hℓ_le1 (t_j := t j) (s := s)
      have haℓ_nn : 0 ≤ a j / ℓ j := div_nonneg (hη.le.trans (ha_ge j)) (hℓ_pos j).le
      calc (a j / ℓ j) * _ ≤ (a j / ℓ j) * (64 * (1 + Real.log (8 / (η + circDist (t j) s)))) :=
            mul_le_mul_of_nonneg_left hsc haℓ_nn
        _ = 64 * ((a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s)))) := by ring
    -- Bound `∑ j, (a j / ℓ j) * (1 + log (8 / (η + circDist (t j) s)))` by dyadic shells + integer bucket!
    obtain ⟨θ, hθ_pi, hθ_cd, hθ_sep⟩ := hangle_rep s
    have hlog_bucket : ∀ m : ℕ, (S_sh m).Nonempty →
        ∑ j ∈ S_sh m, (1 + Real.log (8 / (η + circDist (t j) s))) ≤
          (3 + 12 * Real.log (8 / η)) +
          2 * (4 * (Real.pi / c_sep + H_max + 2) + 16 / c_sep) / (η * ((2 : ℝ) ^ m) ^ 2) := by
      intro m hne
      obtain ⟨j₀, hj₀⟩ := hne
      let T_m := (2 : ℝ) ^ m
      have hT_m : 0 < T_m := by positivity
      let δ_m := c_sep * η * T_m ^ 2
      have hδ_m : 0 < δ_m := by positivity
      have hδ_le : δ_m ≤ c_sep * H_max := by
        have hlo := (Finset.mem_filter.mp hj₀).2.1
        have hsq : T_m ^ 2 ≤ (T_v j₀) ^ 2 := pow_le_pow_left₀ hT_m.le hlo 2
        rw [hT_sq j₀] at hsq
        have hmul : η * T_m ^ 2 ≤ a j₀ := by linarith [(le_div_iff₀ hη).mp hsq]
        calc δ_m = c_sep * (η * T_m ^ 2) := by dsimp only [δ_m]; ring
          _ ≤ c_sep * a j₀ := mul_le_mul_of_nonneg_left hmul hc_sep.le
          _ ≤ c_sep * H_max := mul_le_mul_of_nonneg_left (ha_le j₀) hc_sep.le
      let bkt : Fin n_c → ℤ := fun j => ⌊θ j / δ_m⌋
      have hinj : Set.InjOn bkt (S_sh m : Set (Fin n_c)) := fun j hj k hk heq => by
        by_contra hne'
        have h1 := Int.floor_le (θ j / δ_m); have h2 := Int.lt_floor_add_one (θ j / δ_m)
        have h3 := Int.floor_le (θ k / δ_m); have h4 := Int.lt_floor_add_one (θ k / δ_m)
        change ⌊θ j / δ_m⌋ = ⌊θ k / δ_m⌋ at heq; rw [heq] at h1 h2
        have hlt : |θ j / δ_m - θ k / δ_m| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [← sub_div, abs_div, abs_of_pos hδ_m, div_lt_one hδ_m] at hlt
        linarith [(hsep_sh m j k hj hk hne').trans (hθ_sep j k)]
      have hlo_bkt : ∀ j, (|(bkt j : ℝ)| - 1) * δ_m ≤ |θ j| := fun j => by
        have h1 := Int.floor_le (θ j / δ_m); have h2 := Int.lt_floor_add_one (θ j / δ_m)
        by_cases hnn : 0 ≤ bkt j
        · rw [abs_of_nonneg (show (0 : ℝ) ≤ (bkt j : ℝ) by exact_mod_cast hnn)]
          linarith [(le_div_iff₀ hδ_m).mp h1, le_abs_self (θ j), hδ_m]
        · push Not at hnn
          have h4 : |(bkt j : ℝ)| = -(bkt j : ℝ) := abs_of_neg (show (bkt j : ℝ) < 0 by exact_mod_cast hnn)
          have h3 : θ j < ((bkt j : ℝ) + 1) * δ_m := (div_lt_iff₀ hδ_m).mp h2
          rw [show |(bkt j : ℝ)| - 1 = -((bkt j : ℝ) + 1) by linarith [h4]]
          linarith [neg_le_abs (θ j)]
      let M : ℕ := ⌊Real.pi / δ_m⌋₊
      have hM_le : (M : ℝ) ≤ Real.pi / δ_m := Nat.floor_le (div_nonneg Real.pi_pos.le hδ_m.le)
      have hM_mul_le : (M : ℝ) * δ_m ≤ Real.pi := (le_div_iff₀ hδ_m).mp hM_le
      have hM_pos_log : ∀ r ∈ Finset.Icc 1 M, 0 ≤ Real.log (8 / (η + (r : ℝ) * δ_m / 2)) := fun r hr =>
        Real.log_nonneg (by
          rw [one_le_div (by positivity)]
          have hr_le : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2
          have : (r : ℝ) * δ_m ≤ Real.pi := (mul_le_mul_of_nonneg_right hr_le hδ_m.le).trans hM_mul_le
          linarith [Real.pi_lt_four, hη_le])
      have hM_abs : ∀ j ∈ S_sh m, (bkt j ≥ 2 → (bkt j - 1).toNat ≤ M) ∧ (bkt j ≤ -2 → (-bkt j - 1).toNat ≤ M) := fun j _ => by
        constructor
        · intro h2
          have hlo := hlo_bkt j
          rw [abs_of_nonneg (show (0 : ℝ) ≤ (bkt j : ℝ) by exact_mod_cast (by omega : 0 ≤ bkt j))] at hlo
          have hcast : ((bkt j - 1).toNat : ℝ) = (bkt j : ℝ) - 1 := by
            have : ((bkt j - 1).toNat : ℤ) = bkt j - 1 := Int.toNat_of_nonneg (by omega); exact_mod_cast this
          have hle_pi : ((bkt j - 1).toNat : ℝ) ≤ Real.pi / δ_m := by
            rw [le_div_iff₀ hδ_m, hcast]; linarith [hθ_pi j]
          exact Nat.le_floor hle_pi
        · intro h2
          have hlo := hlo_bkt j
          rw [abs_of_neg (show (bkt j : ℝ) < 0 by exact_mod_cast (by omega : bkt j < 0))] at hlo
          have hcast : ((-bkt j - 1).toNat : ℝ) = -(bkt j : ℝ) - 1 := by
            have : ((-bkt j - 1).toNat : ℤ) = -bkt j - 1 := Int.toNat_of_nonneg (by omega); exact_mod_cast this
          have hle_pi : ((-bkt j - 1).toNat : ℝ) ≤ Real.pi / δ_m := by
            rw [le_div_iff₀ hδ_m, hcast]; linarith [hθ_pi j]
          exact Nat.le_floor hle_pi
      have hterm_log : ∀ j : Fin n_c, 1 + Real.log (8 / (η + circDist (t j) s)) ≤
          3 + Real.log (8 / (η + |θ j| / 2)) := fun j => by
        have hhi : |θ j| / 2 ≤ circDist (t j) s := by
          rw [circDist_symm]
          have := (hθ_cd j).2
          have h2 : |θ j| ≤ 2 * circDist s (t j) :=
            this.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (circDist_nonneg s (t j)))
          linarith
        have hpos1 : (0 : ℝ) < 8 / (η + circDist (t j) s) :=
          div_pos (by norm_num) (by linarith [circDist_nonneg (t j) s])
        have hle1 : (8 : ℝ) / (η + circDist (t j) s) ≤ 8 / (η + |θ j| / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hlog := Real.log_le_log hpos1 hle1
        linarith
      -- Bound `∑_{r=1}^M (3 + log (8 / (η + r * δ_m / 2)))`.
      have hsum_r : ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) ≤
          (4 * (Real.pi / c_sep + H_max + 2) + 16 / c_sep) / (η * T_m ^ 2) := by
        have hlog_piece : ∀ r ∈ Finset.Icc 1 M,
            Real.log (8 / (η + (r : ℝ) * δ_m / 2)) ≤
              1 + (2 / δ_m) * (∫ x in (((r - 1 : ℕ) : ℝ) * δ_m / 2)..((r : ℝ) * δ_m / 2),
                Real.log (8 / (η + x))) := fun r hr => by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          let a_r := ((r - 1 : ℕ) : ℝ) * δ_m / 2
          let b_r := (r : ℝ) * δ_m / 2
          have hlen : b_r - a_r = δ_m / 2 := by
            dsimp only [a_r, b_r]; rw [Nat.cast_sub hr1]; push_cast; ring
          have hab : a_r ≤ b_r := by linarith [hδ_m]
          have hlog_hi : ∀ x ∈ Icc a_r b_r, Real.log (8 / (η + b_r)) ≤ Real.log (8 / (η + x)) :=
            fun x hx => Real.log_le_log (div_pos (by norm_num) (by linarith [show 0 ≤ b_r by positivity]))
              (div_le_div_of_nonneg_left (by norm_num) (by linarith [show 0 ≤ a_r by positivity, hx.1]) (by linarith [hx.2]))
          have hc_x : ContinuousOn (fun x => Real.log (8 / (η + x))) (uIcc a_r b_r) := by
            rw [uIcc_of_le hab]
            exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
              fun x hx => (show 0 < η + x by linarith [show 0 ≤ a_r by positivity, hx.1]).ne').log
              fun x hx => (div_pos (by norm_num) (show 0 < η + x by linarith [show 0 ≤ a_r by positivity, hx.1])).ne'
          have hmono := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hc_x.intervalIntegrable hlog_hi
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono
          have hdiv := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / δ_m)
          have hlhs : (2 / δ_m) * (δ_m / 2 * Real.log (8 / (η + b_r))) = Real.log (8 / (η + b_r)) := by
            field_simp [hδ_m.ne']
          linarith
        have hsum_int : ∑ r ∈ Finset.Icc 1 M,
            ∫ x in (((r - 1 : ℕ) : ℝ) * δ_m / 2)..((r : ℝ) * δ_m / 2), Real.log (8 / (η + x)) =
            ∫ x in (0 : ℝ)..((M : ℝ) * δ_m / 2), Real.log (8 / (η + x)) := by
          have htel : ∀ k : ℕ, ∑ r ∈ Finset.Icc 1 k,
              ∫ x in (((r - 1 : ℕ) : ℝ) * δ_m / 2)..((r : ℝ) * δ_m / 2), Real.log (8 / (η + x)) =
              ∫ x in (0 : ℝ)..((k : ℝ) * δ_m / 2), Real.log (8 / (η + x)) := fun k => by
            induction k with
            | zero => simp
            | succ q ih =>
              have hsp : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
                ext x; simp [Finset.mem_Icc]; omega
              rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
              have hc' : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
                  IntervalIntegrable (fun x => Real.log (8 / (η + x))) volume c d := fun c d hc hd => by
                refine ContinuousOn.intervalIntegrable ?_
                exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
                  fun x hx => (show 0 < η + x by have := (le_min hc hd).trans hx.1; linarith).ne').log
                  fun x hx => (div_pos (by norm_num) (show 0 < η + x by have := (le_min hc hd).trans hx.1; linarith)).ne'
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (hc' 0 ((q : ℝ) * δ_m / 2) le_rfl (by positivity))
                (hc' ((q : ℝ) * δ_m / 2) (((q + 1 : ℕ) : ℝ) * δ_m / 2) (by positivity) (by positivity))
              have hsub : (((q + 1 - 1 : ℕ) : ℝ) * δ_m / 2) = (q : ℝ) * δ_m / 2 := by simp
              rw [hsub]; linarith
          exact htel M
        have htot_int : ∫ x in (0 : ℝ)..((M : ℝ) * δ_m / 2), Real.log (8 / (η + x)) ≤ 8 := by
          have hhi_M : (M : ℝ) * δ_m / 2 ≤ 2 := by linarith [hM_mul_le, Real.pi_lt_four]
          have hc_2 : ContinuousOn (fun x => Real.log (8 / (η + x))) (uIcc 0 2) := by
            rw [uIcc_of_le (by norm_num)]
            exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
              fun x hx => (show 0 < η + x by linarith [hx.1]).ne').log
              fun x hx => (div_pos (by norm_num) (show 0 < η + x by linarith [hx.1])).ne'
          have hnn : ∀ x ∈ Icc ((M : ℝ) * δ_m / 2) 2, 0 ≤ Real.log (8 / (η + x)) := fun x hx =>
            Real.log_nonneg (by rw [one_le_div (show 0 < η + x by linarith [hx.1, show 0 ≤ (M : ℝ) * δ_m / 2 by positivity])]; linarith [hx.2, hη_le])
          have hle_2 : ∫ x in (0 : ℝ)..((M : ℝ) * δ_m / 2), Real.log (8 / (η + x)) ≤
              ∫ x in (0 : ℝ)..2, Real.log (8 / (η + x)) := by
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hc_2.mono (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by norm_num)]; exact ⟨by positivity, hhi_M⟩))).intervalIntegrable
              (hc_2.mono (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by norm_num)]; exact ⟨by positivity, hhi_M⟩))).intervalIntegrable
            have htail : 0 ≤ ∫ x in ((M : ℝ) * δ_m / 2)..2, Real.log (8 / (η + x)) :=
              intervalIntegral.integral_nonneg hhi_M hnn
            linarith
          have hls := integral_log_shift_le hη (by norm_num : (0 : ℝ) ≤ 2)
          have hl2 : Real.log (8 / (η + 2)) ≤ 3 := by
            have h1 : 8 / (η + 2) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith [Real.log_le_log (by positivity) h1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hsum_step : ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) ≤
            ∑ r ∈ Finset.Icc 1 M, (4 + (2 / δ_m) * (∫ x in (((r - 1 : ℕ) : ℝ) * δ_m / 2)..((r : ℝ) * δ_m / 2),
              Real.log (8 / (η + x)))) :=
          Finset.sum_le_sum fun r hr => by have := hlog_piece r hr; linarith
        rw [Finset.sum_add_distrib (f := fun _ => (4 : ℝ))] at hsum_step
        rw [← Finset.mul_sum (s := Finset.Icc 1 M) (a := 2 / δ_m), hsum_int] at hsum_step
        have hM_card : (Finset.Icc 1 M).card = M := by simp
        rw [Finset.sum_const, hM_card, nsmul_eq_mul] at hsum_step
        have hM_mul : (M : ℝ) ≤ (Real.pi / c_sep + H_max + 2) / (η * T_m ^ 2) := by
          have hden : 0 < η * T_m ^ 2 := by positivity
          calc (M : ℝ) ≤ Real.pi / δ_m := hM_le
            _ = (Real.pi / c_sep) / (η * T_m ^ 2) := by dsimp only [δ_m]; field_simp [hc_sep.ne', hden.ne']
            _ ≤ (Real.pi / c_sep + H_max + 2) / (η * T_m ^ 2) :=
                div_le_div_of_nonneg_right (by linarith [hH_max]) hden.le
        have h2d : (2 / δ_m) * 8 = (16 / c_sep) / (η * T_m ^ 2) := by
          dsimp only [δ_m]; field_simp [hc_sep.ne', hη.ne', hT_m.ne']; ring
        have h2d_le : (2 / δ_m) * ∫ x in (0 : ℝ)..((M : ℝ) * δ_m / 2), Real.log (8 / (η + x)) ≤
            (16 / c_sep) / (η * T_m ^ 2) := by
          rw [← h2d]; exact mul_le_mul_of_nonneg_left htot_int (by positivity)
        calc ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2)))
            ≤ (M : ℝ) * 4 + (2 / δ_m) * ∫ x in (0 : ℝ)..((M : ℝ) * δ_m / 2), Real.log (8 / (η + x)) := by
              linarith
          _ ≤ (Real.pi / c_sep + H_max + 2) / (η * T_m ^ 2) * 4 + (16 / c_sep) / (η * T_m ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_right hM_mul (by norm_num)) h2d_le
          _ = (4 * (Real.pi / c_sep + H_max + 2) + 16 / c_sep) / (η * T_m ^ 2) := by ring
      let S0 := (S_sh m).filter (fun j => |bkt j| ≤ 1)
      let Sp := (S_sh m).filter (fun j => 2 ≤ bkt j)
      let Sn := (S_sh m).filter (fun j => bkt j ≤ -2)
      have hcard0 : S0.card ≤ 3 := by
        have himg : S0.image bkt ⊆ ({-1, 0, 1} : Finset ℤ) := fun z hz => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          have h1 := abs_le.mp (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        rw [← Finset.card_image_of_injOn (hinj.mono (fun _ hx => (Finset.mem_filter.mp hx).1))]
        exact (Finset.card_le_card himg).trans (by decide)
      have h0_bd : ∑ j ∈ S0, (1 + Real.log (8 / (η + circDist (t j) s))) ≤ 3 + 12 * Real.log (8 / η) := by
        have hlnn : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [one_le_div hη]; linarith)
        calc ∑ j ∈ S0, (1 + Real.log (8 / (η + circDist (t j) s)))
            ≤ ∑ _j ∈ S0, (1 + Real.log (8 / η)) := Finset.sum_le_sum fun j _ => by
              have hpos1 : (0 : ℝ) < 8 / (η + circDist (t j) s) :=
                div_pos (by norm_num) (by linarith [circDist_nonneg (t j) s])
              have hle1 : (8 : ℝ) / (η + circDist (t j) s) ≤ 8 / η :=
                div_le_div_of_nonneg_left (by norm_num) hη (by linarith [circDist_nonneg (t j) s])
              have hlg := Real.log_le_log hpos1 hle1
              linarith
          _ = (S0.card : ℝ) * (1 + Real.log (8 / η)) := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (1 + Real.log (8 / η)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by linarith)
          _ ≤ 3 + 12 * Real.log (8 / η) := by linarith
      have hsplit_S : ∑ j ∈ S_sh m, (1 + Real.log (8 / (η + circDist (t j) s))) =
          ∑ j ∈ S0, (1 + Real.log (8 / (η + circDist (t j) s))) +
          ∑ j ∈ Sp, (1 + Real.log (8 / (η + circDist (t j) s))) +
          ∑ j ∈ Sn, (1 + Real.log (8 / (η + circDist (t j) s))) := by
        have h1 : S_sh m = S0 ∪ (Sp ∪ Sn) := by
          ext j; simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hj; by_cases h : |bkt j| ≤ 1
            · exact Or.inl ⟨hj, h⟩
            · have h2 : 2 ≤ |bkt j| := by omega
              rcases lt_or_ge (bkt j) 0 with hn | hp
              · rw [abs_of_neg hn] at h2; exact Or.inr (Or.inr ⟨hj, by omega⟩)
              · rw [abs_of_nonneg hp] at h2; exact Or.inr (Or.inl ⟨hj, by omega⟩)
          · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
        have hd1 : Disjoint S0 (Sp ∪ Sn) := Finset.disjoint_left.mpr fun j hj0 hjpn => by
          have h0 := abs_le.mp (Finset.mem_filter.mp hj0).2
          rcases Finset.mem_union.mp hjpn with hp | hn
          · have hp' := (Finset.mem_filter.mp hp).2; omega
          · have hn' := (Finset.mem_filter.mp hn).2; omega
        have hd2 : Disjoint Sp Sn := Finset.disjoint_left.mpr fun j hp hn => by
          have hp' := (Finset.mem_filter.mp hp).2; have hn' := (Finset.mem_filter.mp hn).2; omega
        rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
      have hp_bd : ∑ j ∈ Sp, (1 + Real.log (8 / (η + circDist (t j) s))) ≤
          ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) := by
        let φ : Fin n_c → ℕ := fun j => (bkt j - 1).toNat
        have hφ_inj : Set.InjOn φ (Sp : Set (Fin n_c)) := fun j hj k hk heq => by
          have := (Finset.mem_filter.mp hj).2; have := (Finset.mem_filter.mp hk).2
          exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 (by dsimp only [φ] at heq; omega)
        have hφ_sub : Sp.image φ ⊆ Finset.Icc 1 M := fun r hr => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          have h2 := (Finset.mem_filter.mp hj).2
          have hle := (hM_abs j (Finset.mem_filter.mp hj).1).1 h2
          rw [Finset.mem_Icc]; dsimp only [φ]; omega
        calc ∑ j ∈ Sp, (1 + Real.log (8 / (η + circDist (t j) s)))
            ≤ ∑ j ∈ Sp, (3 + Real.log (8 / (η + (φ j : ℝ) * δ_m / 2))) := Finset.sum_le_sum fun j hj => by
              have h2 := (Finset.mem_filter.mp hj).2
              have hcast : (φ j : ℝ) = (bkt j : ℝ) - 1 := by
                have : (φ j : ℤ) = bkt j - 1 := Int.toNat_of_nonneg (by omega); exact_mod_cast this
              have hlo : (φ j : ℝ) * δ_m ≤ |θ j| := by
                have hb := hlo_bkt j
                rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ bkt j) : (0 : ℝ) ≤ bkt j)] at hb
                rwa [hcast]
              have hlg := Real.log_le_log (by positivity : (0 : ℝ) < 8 / (η + |θ j| / 2))
                (div_le_div_of_nonneg_left (by norm_num) (show 0 < η + (φ j : ℝ) * δ_m / 2 by positivity) (by linarith))
              linarith [hterm_log j, hlg]
          _ = ∑ r ∈ Sp.image φ, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) :=
              (Finset.sum_image (f := fun r : ℕ => 3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) hφ_inj).symm
          _ ≤ ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun r hr _ => by linarith [hM_pos_log r hr]
      have hn_bd : ∑ j ∈ Sn, (1 + Real.log (8 / (η + circDist (t j) s))) ≤
          ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) := by
        let φ : Fin n_c → ℕ := fun j => (-bkt j - 1).toNat
        have hφ_inj : Set.InjOn φ (Sn : Set (Fin n_c)) := fun j hj k hk heq => by
          have := (Finset.mem_filter.mp hj).2; have := (Finset.mem_filter.mp hk).2
          exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 (by dsimp only [φ] at heq; omega)
        have hφ_sub : Sn.image φ ⊆ Finset.Icc 1 M := fun r hr => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          have h2 := (Finset.mem_filter.mp hj).2
          have hle := (hM_abs j (Finset.mem_filter.mp hj).1).2 h2
          rw [Finset.mem_Icc]; dsimp only [φ]; omega
        calc ∑ j ∈ Sn, (1 + Real.log (8 / (η + circDist (t j) s)))
            ≤ ∑ j ∈ Sn, (3 + Real.log (8 / (η + (φ j : ℝ) * δ_m / 2))) := Finset.sum_le_sum fun j hj => by
              have h2 := (Finset.mem_filter.mp hj).2
              have hcast : (φ j : ℝ) = -(bkt j : ℝ) - 1 := by
                have : (φ j : ℤ) = -bkt j - 1 := Int.toNat_of_nonneg (by omega); exact_mod_cast this
              have hlo : (φ j : ℝ) * δ_m ≤ |θ j| := by
                have hb := hlo_bkt j
                rw [abs_of_neg (by exact_mod_cast (by omega : bkt j < 0) : (bkt j : ℝ) < 0)] at hb
                rwa [hcast]
              exact (hterm_log j).trans (by
                have hlg := Real.log_le_log (by positivity : (0 : ℝ) < 8 / (η + |θ j| / 2))
                  (div_le_div_of_nonneg_left (by norm_num) (show 0 < η + (φ j : ℝ) * δ_m / 2 by positivity) (by linarith))
                linarith)
          _ = ∑ r ∈ Sn.image φ, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) :=
              (Finset.sum_image (f := fun r : ℕ => 3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) hφ_inj).symm
          _ ≤ ∑ r ∈ Finset.Icc 1 M, (3 + Real.log (8 / (η + (r : ℝ) * δ_m / 2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun r hr _ => by linarith [hM_pos_log r hr]
      rw [hsplit_S, mul_div_assoc]
      linarith [h0_bd, hp_bd, hn_bd, hsum_r]
    -- Sum `a_j / ℓ_j ≤ 4 * T_m^{3/2}` over nonempty shells!
    have hgeom_isqrt : ∀ r : ℕ, ∑ m ∈ Finset.range r, (Real.sqrt ((2 : ℝ) ^ m))⁻¹ ≤ 4 := fun r => by
      have hstep : ∀ q : ℕ, ∑ m ∈ Finset.range q, (Real.sqrt ((2 : ℝ) ^ m))⁻¹ ≤
          4 * (1 - (Real.sqrt ((2 : ℝ) ^ q))⁻¹) := fun q => by
        induction q with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hrel : (Real.sqrt ((2 : ℝ) ^ (k + 1)))⁻¹ = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ / Real.sqrt 2 := by
            rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 by ring, Real.sqrt_mul (by positivity), mul_inv, div_eq_mul_inv]
          have hfin : 4 * (Real.sqrt ((2 : ℝ) ^ (k + 1)))⁻¹ ≤ 3 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
            rw [hrel]
            have h1 : 4 / Real.sqrt 2 ≤ 3 := by rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
            calc 4 * ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ / Real.sqrt 2)
                = (4 / Real.sqrt 2) * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by ring
              _ ≤ 3 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith
      exact (hstep r).trans (by linarith [show 0 ≤ (Real.sqrt ((2 : ℝ) ^ r))⁻¹ by positivity])
    have haℓ_hi : ∀ m j, j ∈ S_sh m → a j / ℓ j ≤ 4 * (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m) := fun m j hj => by
      have hjI := (Finset.mem_filter.mp hj).2
      have hT_m : 0 < (2 : ℝ) ^ m := by positivity
      have ha_eq : a j = η * (T_v j) ^ 2 := by rw [hT_sq j]; field_simp [hη.ne']
      rw [ha_eq, hℓ_def j]
      have hsimp : η * (T_v j) ^ 2 / (η * Real.sqrt (T_v j)) = T_v j * Real.sqrt (T_v j) := by
        have hsq : Real.sqrt (T_v j) ^ 2 = T_v j := Real.sq_sqrt (hT_pos j).le
        field_simp [hη.ne', (Real.sqrt_pos.mpr (hT_pos j)).ne']; nlinarith [hsq]
      rw [hsimp]
      have h2 : T_v j ≤ 2 * (2 : ℝ) ^ m := by
        have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
        linarith [hjI.2, hpow]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsq_le : Real.sqrt (T_v j) ≤ 2 * Real.sqrt ((2 : ℝ) ^ m) := by
        calc Real.sqrt (T_v j) ≤ Real.sqrt (2 * (2 : ℝ) ^ m) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * Real.sqrt ((2 : ℝ) ^ m) := mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
      exact (mul_le_mul h2 hsq_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    let C_B_log : ℝ := 4 * (Real.pi / c_sep + H_max + 2) + 16 / c_sep
    let NE := (Finset.range (K_max + 1)).filter (fun m => (S_sh m).Nonempty)
    have htot_sum : ∑ j : Fin n_c, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s))) ≤
        (16 + 32 * C_B_log) / η := by
      rw [hsum_shells]
      have hsum_ne : ∑ m ∈ Finset.range (K_max + 1),
            ∑ j ∈ S_sh m, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s))) =
          ∑ m ∈ NE, ∑ j ∈ S_sh m, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s))) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnm => ?_).symm
        rw [Finset.mem_filter] at hnm; push Not at hnm
        rw [hnm hm]; simp
      rw [hsum_ne]
      by_cases hNE : NE.Nonempty
      · let m_top := NE.max' hNE
        have htop_hi : (2 : ℝ) ^ m_top ≤ Real.sqrt (H_max / η) := by
          obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem NE hNE)).2
          exact (Finset.mem_filter.mp hj₀).2.1.trans (hT_hi j₀)
        have hgeom_32 : ∑ m ∈ Finset.range (m_top + 1), (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m) ≤
            4 * ((2 : ℝ) ^ m_top * Real.sqrt ((2 : ℝ) ^ m_top)) := by
          induction m_top with
          | zero => norm_num
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have hrel : (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) =
                (2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1)) / (2 * Real.sqrt 2) := by
              rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 by ring, Real.sqrt_mul (by positivity)]
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hfac : 4 / (2 * Real.sqrt 2) ≤ 3 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have : 4 * ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)) ≤
                3 * ((2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) := by
              rw [hrel]
              calc 4 * ((2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1)) / (2 * Real.sqrt 2))
                  = (4 / (2 * Real.sqrt 2)) * ((2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) := by ring
                _ ≤ 3 * ((2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) :=
                    mul_le_mul_of_nonneg_right hfac (by positivity)
            linarith
        have htop_32 : (2 : ℝ) ^ m_top * Real.sqrt ((2 : ℝ) ^ m_top) ≤ (H_max / η) ^ ((3 : ℝ) / 4) := by
          have h1 : (2 : ℝ) ^ m_top * Real.sqrt ((2 : ℝ) ^ m_top) = ((2 : ℝ) ^ m_top) ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow]
            calc (2 : ℝ) ^ m_top * ((2 : ℝ) ^ m_top) ^ ((1 : ℝ) / 2)
                = ((2 : ℝ) ^ m_top) ^ (1 : ℝ) * ((2 : ℝ) ^ m_top) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = ((2 : ℝ) ^ m_top) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
              _ = ((2 : ℝ) ^ m_top) ^ ((3 : ℝ) / 2) := by norm_num
          rw [h1]
          calc ((2 : ℝ) ^ m_top) ^ ((3 : ℝ) / 2) ≤ (Real.sqrt (H_max / η)) ^ ((3 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) htop_hi (by norm_num)
            _ = (H_max / η) ^ ((3 : ℝ) / 4) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
        have hNE_sub : NE ⊆ Finset.range (m_top + 1) := fun m hm =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' NE m hm))
        have hlnn : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [one_le_div hη]; linarith)
        calc ∑ m ∈ NE, ∑ j ∈ S_sh m, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s)))
            ≤ ∑ m ∈ NE, (4 * (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) *
                ((3 + 12 * Real.log (8 / η)) + 2 * C_B_log / (η * ((2 : ℝ) ^ m) ^ 2)) :=
              Finset.sum_le_sum fun m hm => by
                have h1 : ∑ j ∈ S_sh m, (a j / ℓ j) * (1 + Real.log (8 / (η + circDist (t j) s))) ≤
                    (4 * (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) *
                    ∑ j ∈ S_sh m, (1 + Real.log (8 / (η + circDist (t j) s))) := by
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj =>
                    mul_le_mul_of_nonneg_right (haℓ_hi m j hj) (by
                      have : 0 ≤ Real.log (8 / (η + circDist (t j) s)) := Real.log_nonneg (by
                        rw [one_le_div (by linarith [circDist_nonneg (t j) s])]
                        have : circDist (t j) s ≤ 2 := by
                          calc circDist (t j) s = ‖Complex.exp (Complex.I * (t j : ℂ)) - Complex.exp (Complex.I * (s : ℂ))‖ := rfl
                            _ ≤ ‖Complex.exp (Complex.I * (t j : ℂ))‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_sub_le _ _
                            _ = 2 := by rw [norm_exp_I_mul, norm_exp_I_mul]; norm_num
                        linarith)
                      linarith)
                exact h1.trans (mul_le_mul_of_nonneg_left (hlog_bucket m (Finset.mem_filter.mp hm).2) (by positivity))
          _ = (∑ m ∈ NE, 4 * ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) * (3 + 12 * Real.log (8 / η))) +
              (∑ m ∈ NE, (4 * 2 * C_B_log / η) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
              have hTm : 0 < (2 : ℝ) ^ m := by positivity
              have hsq : Real.sqrt ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt hTm.le
              have hsimp : (4 * (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) * (2 * C_B_log / (η * ((2 : ℝ) ^ m) ^ 2)) =
                  (4 * 2 * C_B_log / η) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ := by
                have hrt := (Real.sqrt_pos.mpr hTm).ne'
                field_simp [hη.ne', hTm.ne', hrt]; rw [hsq]
              rw [mul_add, hsimp]; ring
          _ ≤ 4 * (4 * (H_max / η) ^ ((3 : ℝ) / 4)) * (3 + 12 * Real.log (8 / η)) +
              (4 * 2 * C_B_log / η) * 4 := by
              refine add_le_add ?_ ?_
              · calc ∑ m ∈ NE, 4 * ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) * (3 + 12 * Real.log (8 / η))
                    ≤ ∑ m ∈ Finset.range (m_top + 1), 4 * ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m)) *
                        (3 + 12 * Real.log (8 / η)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hNE_sub fun _ _ _ => by positivity
                  _ = 4 * (3 + 12 * Real.log (8 / η)) *
                        ∑ m ∈ Finset.range (m_top + 1), (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 4 * (3 + 12 * Real.log (8 / η)) * (4 * (H_max / η) ^ ((3 : ℝ) / 4)) :=
                      mul_le_mul_of_nonneg_left (hgeom_32.trans (by linarith [htop_32])) (by positivity)
                  _ = 4 * (4 * (H_max / η) ^ ((3 : ℝ) / 4)) * (3 + 12 * Real.log (8 / η)) := by ring
              · calc ∑ m ∈ NE, (4 * 2 * C_B_log / η) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹
                    ≤ ∑ m ∈ Finset.range (K_max + 1), (4 * 2 * C_B_log / η) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
                  _ = (4 * 2 * C_B_log / η) * ∑ m ∈ Finset.range (K_max + 1), (Real.sqrt ((2 : ℝ) ^ m))⁻¹ := by
                      rw [← Finset.mul_sum]
                  _ ≤ (4 * 2 * C_B_log / η) * 4 :=
                      mul_le_mul_of_nonneg_left (hgeom_isqrt _) (by positivity)
          _ ≤ (16 + 32 * C_B_log) / η := by
              have hterm1 : 4 * (4 * (H_max / η) ^ ((3 : ℝ) / 4)) * (3 + 12 * Real.log (8 / η)) ≤ 16 / η := by
                have hpow : (H_max / η) ^ ((3 : ℝ) / 4) = H_max ^ ((3 : ℝ) / 4) * η ^ ((1 : ℝ) / 4) / η := by
                  rw [Real.div_rpow hH_max.le hη.le, div_eq_div_iff (Real.rpow_pos_of_pos hη _).ne' hη.ne']
                  have hprod : η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) = η := by
                    calc η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4)
                        = η ^ ((1 : ℝ) / 4 + (3 : ℝ) / 4) := (Real.rpow_add hη _ _).symm
                      _ = η ^ (1 : ℝ) := by norm_num
                      _ = η := Real.rpow_one η
                  calc H_max ^ ((3 : ℝ) / 4) * η
                      = H_max ^ ((3 : ℝ) / 4) * (η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4)) := by rw [hprod]
                    _ = H_max ^ ((3 : ℝ) / 4) * η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by ring
                rw [hpow]
                have h1 := mul_le_mul_of_nonneg_right hη_qlog (by positivity : (0 : ℝ) ≤ 16 / η)
                calc 4 * (4 * (H_max ^ ((3 : ℝ) / 4) * η ^ ((1 : ℝ) / 4) / η)) * (3 + 12 * Real.log (8 / η))
                    = H_max ^ ((3 : ℝ) / 4) * (3 + 12 * Real.log (8 / η)) * η ^ ((1 : ℝ) / 4) * (16 / η) := by ring
                  _ ≤ 1 * (16 / η) := h1
                  _ = 16 / η := one_mul _
              have h2 : (4 * 2 * C_B_log / η) * 4 = 32 * C_B_log / η := by ring
              have hadd : 16 / η + 32 * C_B_log / η = (16 + 32 * C_B_log) / η := by ring
              linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNE]; simp; positivity
    have hfin : η⁻¹ * 64 + 64 * ((16 + 32 * C_B_log) / η) =
        (64 + 64 * 16 + 64 * 32 * C_B_log) / η := by field_simp [hη.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hconst_int (by positivity : 0 ≤ η⁻¹), hsum_bd,
      mul_le_mul_of_nonneg_left htot_sum (by norm_num : (0 : ℝ) ≤ 64), hfin]

/-! ### 6. Chart-independence and conjugation symmetry of cusp transport -/

/-- Two continuous curves of primitive cusps over `e^{i(t₀ + s)}` starting at the same cusp `ξ`
with heights bounded below by `h_min > 0` must coincide everywhere on `[0, s₀]` (or `[s₀, 0]`),
by the horoball separation `2 √(h₁ h₂) ≤ ‖ξ₁ - ξ₂‖` in `A.hhoroball` and IVT. -/
private theorem cusp_curves_eq_of_eq_zero {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {t₀ s₀ h_min : ℝ} (hh_min : 0 < h_min)
    {γ₁ γ₂ : ℝ → ℂ}
    (hc₁ : ContinuousOn γ₁ (uIcc 0 s₀)) (hc₂ : ContinuousOn γ₂ (uIcc 0 s₀))
    (h0 : γ₁ 0 = γ₂ 0)
    (hcusp : ∀ s ∈ uIcc 0 s₀,
      ∃ h₁ h₂ : ℝ, h_min ≤ h₁ ∧ h_min ≤ h₂ ∧
        IsPrimitiveCusp (C.π (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ))) 0) (γ₁ s) h₁ ∧
        IsPrimitiveCusp (C.π (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ))) 0) (γ₂ s) h₂) :
    γ₁ s₀ = γ₂ s₀ := by
  by_contra hne
  have hpos : 0 < ‖γ₁ s₀ - γ₂ s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgap : ∀ s ∈ uIcc 0 s₀, γ₁ s = γ₂ s ∨ 2 * h_min ≤ ‖γ₁ s - γ₂ s‖ := fun s hs => by
    by_cases he : γ₁ s = γ₂ s
    · exact Or.inl he
    · obtain ⟨h₁, h₂, h1m, h2m, H₁, H₂⟩ := hcusp s hs
      have hsep := ((A.hhoroball _ (exp_I_mul_mem_T (t₀ + s))).2.2.1 _ _ _ _ H₁ H₂ he).2
      have hsq : h_min ≤ Real.sqrt (h₁ * h₂) := by
        rw [Real.le_sqrt hh_min.le (mul_nonneg (hh_min.le.trans h1m) (hh_min.le.trans h2m))]; nlinarith
      exact Or.inr (by linarith)
  have hval_ge : 2 * h_min ≤ ‖γ₁ s₀ - γ₂ s₀‖ := (hgap s₀ right_mem_uIcc).resolve_left hne
  have hcont_n : ContinuousOn (fun s => ‖γ₁ s - γ₂ s‖) (uIcc 0 s₀) := (hc₁.sub hc₂).norm
  have hivt : h_min ∈ (fun s => ‖γ₁ s - γ₂ s‖) '' uIcc 0 s₀ := by
    have hmem : h_min ∈ uIcc ‖γ₁ 0 - γ₂ 0‖ ‖γ₁ s₀ - γ₂ s₀‖ := by
      rw [h0, sub_self, norm_zero, uIcc_of_le (norm_nonneg _)]; exact ⟨hh_min.le, by linarith⟩
    exact intermediate_value_uIcc hcont_n hmem
  obtain ⟨s, hs, hs_eq⟩ := hivt
  rcases hgap s hs with he | hge
  · dsimp only at hs_eq; rw [he, sub_self, norm_zero] at hs_eq; linarith
  · linarith

/-- Transporting a primitive cusp along `A.F_rc` is independent of which atlas chart covers `e^{it₀}`. -/
private theorem cusp_transport_chart_indep {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ A.centers) (hζ₂ : ζ₂ ∈ A.centers)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc (-A.r_arc) A.r_arc) (hθ₂ : θ₂ ∈ Icc (-A.r_arc) A.r_arc)
    {t₀ s₀ h₀ : ℝ} (hs₀ : |s₀| ≤ A.s₂ / 2)
    (heq₁ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ₁ * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (heq₂ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ₂ * Complex.exp (Complex.I * (θ₂ : ℂ)))
    {ξ : ℂ} (H₀ : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t₀ : ℂ))) 0) ξ h₀) :
    A.F_rc ζ₁ θ₁ (angleParam (s₀ : ℂ)) ξ = A.F_rc ζ₂ θ₂ (angleParam (s₀ : ℂ)) ξ := by
  have hξ_E : ξ ∈ E := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1)
  let C_tr : ℝ := (1 + 4 * A.H_max ^ 2) / A.s₂
  let K_tr : ℝ := max (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) (max (2 * A.H_max) 3)
  let L_tr : ℝ := C_tr * (A.s₂ / 2) * Real.log (K_tr / h₀)
  let h_min : ℝ := h₀ * Real.exp (-max L_tr 0)
  have hh_min : 0 < h_min := mul_pos H₀.2.1 (Real.exp_pos _)
  have hcont_c : ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc,
      ContinuousOn (fun s : ℝ => A.F_rc ζ_m θ (angleParam (s : ℂ)) ξ) (uIcc 0 s₀) := by
    intro ζ_m hζ_m θ hθ
    refine ((A.hF_rc ζ_m hζ_m θ hθ).diff ξ hξ_E).continuousOn.comp
      (angleParam_diff.continuous.comp Complex.continuous_ofReal).continuousOn fun s hs => ?_
    have habs : |s| ≤ |s₀| := by
      rcases le_total 0 s₀ with h | h
      · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    exact mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
  have htr_one : ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc,
      Complex.exp (Complex.I * (t₀ : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ : ℂ)) →
      ∀ s ∈ uIcc 0 s₀, ∃ h : ℝ, h_min ≤ h ∧
        IsPrimitiveCusp (C.π (Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ))) 0)
          (A.F_rc ζ_m θ (angleParam (s : ℂ)) ξ) h := by
    intro ζ_m hζ_m θ hθ heq s hs
    have habs : |s| ≤ A.s₂ / 2 := by
      have : |s| ≤ |s₀| := by
        rcases le_total 0 s₀ with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      linarith
    obtain ⟨_, h, hcusp, hlog⟩ := transport_cusp C hp hsep hc (A.hF_rc ζ_m hζ_m θ hθ) A.hH_max
      (exp_I_mul_mem_T t₀) (by rw [heq]; exact A.hG_rc ζ_m hζ_m θ hθ)
      (A.hh_bij_rc ζ_m hζ_m θ hθ) (by rw [heq]; exact A.hh_comm_rc ζ_m hζ_m θ hθ)
      (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1) H₀ habs
    rw [show Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((t₀ + s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at hcusp
    have hlog_le : |Real.log (h / h₀)| ≤ max L_tr 0 := by
      have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h₀) ≤ K_tr / h₀ := by
        rw [show A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h₀) =
          (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / h₀ by ring]
        exact div_le_div_of_nonneg_right (le_max_left _ _) H₀.2.1.le
      have hh0_le : h₀ ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t₀)).2.1 ξ h₀ H₀
      have hlog_pos : 0 ≤ Real.log (K_tr / h₀) := Real.log_nonneg (by
        have hK2 : 2 * A.H_max ≤ K_tr := (le_max_left (2 * A.H_max) 3).trans (le_max_right _ _)
        rw [one_le_div H₀.2.1]; linarith [hh0_le, A.hH_max, hK2])
      calc |Real.log (h / h₀)| ≤ C_tr * |s| * Real.log (K_tr / h₀) :=
            hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by
              have := A.hK₂; have := H₀.2.1; positivity) harg) (by have := A.hH_max; have := A.hs₂; positivity))
        _ ≤ L_tr := by
            dsimp only [L_tr]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (by have := A.hH_max; have := A.hs₂; positivity)) hlog_pos
        _ ≤ max L_tr 0 := le_max_left _ _
    have hlo : h_min ≤ h := by
      have h1 := Real.exp_le_exp.mpr (show -max L_tr 0 ≤ Real.log (h / h₀) by linarith [(abs_le.mp hlog_le).1])
      rw [Real.exp_log (div_pos hcusp.2.1 H₀.2.1), le_div_iff₀ H₀.2.1] at h1
      dsimp only [h_min]; linarith
    exact ⟨h, hlo, hcusp⟩
  refine cusp_curves_eq_of_eq_zero A (t₀ := t₀) hh_min (hcont_c ζ₁ hζ₁ θ₁ hθ₁) (hcont_c ζ₂ hζ₂ θ₂ hθ₂) ?_ ?_
  · rw [Complex.ofReal_zero, angleParam_zero, (A.hF_rc ζ₁ hζ₁ θ₁ hθ₁).base ξ hξ_E,
      (A.hF_rc ζ₂ hζ₂ θ₂ hθ₂).base ξ hξ_E]
  · intro s hs
    obtain ⟨h₁, h1m, H₁⟩ := htr_one ζ₁ hζ₁ θ₁ hθ₁ heq₁ s hs
    obtain ⟨h₂, h2m, H₂⟩ := htr_one ζ₂ hζ₂ θ₂ hθ₂ heq₂ s hs
    exact ⟨h₁, h₂, h1m, h2m, H₁, H₂⟩

/-- Conjugation symmetry of cusp transport: transporting `conj ξ` by `-s₀` from `e^{-it₀}` yields
the conjugate of transporting `ξ` by `s₀` from `e^{it₀}`. -/
private theorem cusp_transport_conj {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ A.centers) (hζ₂ : ζ₂ ∈ A.centers)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc (-A.r_arc) A.r_arc) (hθ₂ : θ₂ ∈ Icc (-A.r_arc) A.r_arc)
    {t₀ s₀ h₀ : ℝ} (hs₀ : |s₀| ≤ A.s₂ / 2)
    (heq₁ : Complex.exp (Complex.I * (t₀ : ℂ)) = ζ₁ * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (heq₂ : Complex.exp (Complex.I * ((-t₀ : ℝ) : ℂ)) = ζ₂ * Complex.exp (Complex.I * (θ₂ : ℂ)))
    {ξ : ℂ} (H₀ : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t₀ : ℂ))) 0) ξ h₀) :
    A.F_rc ζ₂ θ₂ (angleParam ((-s₀ : ℝ) : ℂ)) (conj ξ) =
      conj (A.F_rc ζ₁ θ₁ (angleParam (s₀ : ℂ)) ξ) := by
  have hξ_E : ξ ∈ E := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₀.1)
  have hcξ_E : conj ξ ∈ E := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (by simp [H₀.1]))
  have he_neg : ∀ r : ℝ, Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (r : ℂ))) :=
    fun r => by rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have H₀_c : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * ((-t₀ : ℝ) : ℂ))) 0) (conj ξ) h₀ := by
    rw [he_neg t₀]; exact isPrimitiveCusp_conj C (exp_I_mul_mem_T t₀) H₀
  let C_tr : ℝ := (1 + 4 * A.H_max ^ 2) / A.s₂
  let K_tr : ℝ := max (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) (max (2 * A.H_max) 3)
  let L_tr : ℝ := C_tr * (A.s₂ / 2) * Real.log (K_tr / h₀)
  let h_min : ℝ := h₀ * Real.exp (-max L_tr 0)
  have hh_min : 0 < h_min := mul_pos H₀.2.1 (Real.exp_pos _)
  have hlog_bd : ∀ {h : ℝ} {s : ℝ}, 0 < h → |s| ≤ A.s₂ / 2 →
      |Real.log (h / h₀)| ≤ C_tr * |s| * Real.log (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h₀)) →
      h_min ≤ h := fun {h s} hh habs hlog => by
    have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h₀) ≤ K_tr / h₀ := by
      rw [show A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * h₀) =
        (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / h₀ by ring]
      exact div_le_div_of_nonneg_right (le_max_left _ _) H₀.2.1.le
    have hh0_le : h₀ ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t₀)).2.1 ξ h₀ H₀
    have hlog_pos : 0 ≤ Real.log (K_tr / h₀) := Real.log_nonneg (by
      have hK2 : 2 * A.H_max ≤ K_tr := (le_max_left (2 * A.H_max) 3).trans (le_max_right _ _)
      rw [one_le_div H₀.2.1]; linarith [hh0_le, A.hH_max, hK2])
    have hle : |Real.log (h / h₀)| ≤ max L_tr 0 := calc
      |Real.log (h / h₀)| ≤ C_tr * |s| * Real.log (K_tr / h₀) :=
        hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by have := A.hK₂; have := H₀.2.1; positivity) harg)
          (by have := A.hH_max; have := A.hs₂; positivity))
      _ ≤ L_tr := by
          dsimp only [L_tr]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left habs (by have := A.hH_max; have := A.hs₂; positivity)) hlog_pos
      _ ≤ max L_tr 0 := le_max_left _ _
    have h1 := Real.exp_le_exp.mpr (show -max L_tr 0 ≤ Real.log (h / h₀) by linarith [(abs_le.mp hle).1])
    rw [Real.exp_log (div_pos hh H₀.2.1), le_div_iff₀ H₀.2.1] at h1
    dsimp only [h_min]; linarith
  have hc₁ : ContinuousOn (fun s : ℝ => A.F_rc ζ₂ θ₂ (angleParam ((-s : ℝ) : ℂ)) (conj ξ)) (uIcc 0 s₀) := by
    refine ((A.hF_rc ζ₂ hζ₂ θ₂ hθ₂).diff (conj ξ) hcξ_E).continuousOn.comp
      (angleParam_diff.continuous.comp (Complex.continuous_ofReal.comp continuous_neg)).continuousOn fun s hs => ?_
    have habs : |s| ≤ |s₀| := by
      rcases le_total 0 s₀ with h | h
      · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    exact mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs, abs_neg]; linarith [A.hs₂])
  have hc₂ : ContinuousOn (fun s : ℝ => conj (A.F_rc ζ₁ θ₁ (angleParam (s : ℂ)) ξ)) (uIcc 0 s₀) := by
    refine Complex.continuous_conj.continuousOn.comp
      (((A.hF_rc ζ₁ hζ₁ θ₁ hθ₁).diff ξ hξ_E).continuousOn.comp
        (angleParam_diff.continuous.comp Complex.continuous_ofReal).continuousOn fun s hs => ?_) (mapsTo_univ _ _)
    have habs : |s| ≤ |s₀| := by
      rcases le_total 0 s₀ with h | h
      · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    exact mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂])
  have heq := cusp_curves_eq_of_eq_zero A (t₀ := -t₀) (s₀ := -s₀) hh_min
    (γ₁ := fun s => A.F_rc ζ₂ θ₂ (angleParam (s : ℂ)) (conj ξ))
    (γ₂ := fun s => conj (A.F_rc ζ₁ θ₁ (angleParam ((-s : ℝ) : ℂ)) ξ))
    (by
      refine ((A.hF_rc ζ₂ hζ₂ θ₂ hθ₂).diff (conj ξ) hcξ_E).continuousOn.comp
        (angleParam_diff.continuous.comp Complex.continuous_ofReal).continuousOn fun s hs => ?_
      have habs : |s| ≤ |s₀| := by
        rcases le_total 0 (-s₀) with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1]; linarith [hs.2, neg_le_abs s₀]
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2]; linarith [hs.1, le_abs_self s₀]
      exact mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [A.hs₂]))
    (by
      refine Complex.continuous_conj.continuousOn.comp
        (((A.hF_rc ζ₁ hζ₁ θ₁ hθ₁).diff ξ hξ_E).continuousOn.comp
          (angleParam_diff.continuous.comp (Complex.continuous_ofReal.comp continuous_neg)).continuousOn fun s hs => ?_)
        (mapsTo_univ _ _)
      have habs : |s| ≤ |s₀| := by
        rcases le_total 0 (-s₀) with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1]; linarith [hs.2, neg_le_abs s₀]
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2]; linarith [hs.1, le_abs_self s₀]
      exact mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs, abs_neg]; linarith [A.hs₂]))
    (by simp [Complex.ofReal_zero, angleParam_zero, (A.hF_rc ζ₁ hζ₁ θ₁ hθ₁).base ξ hξ_E,
          (A.hF_rc ζ₂ hζ₂ θ₂ hθ₂).base (conj ξ) hcξ_E])
    (fun s hs => by
      have habs : |s| ≤ A.s₂ / 2 := by
        rcases le_total 0 (-s₀) with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1]; linarith [hs.2, neg_le_abs s₀]
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2]; linarith [hs.1, le_abs_self s₀]
      obtain ⟨_, h₁, H₁, hl₁⟩ := transport_cusp C hp hsep hc (A.hF_rc ζ₂ hζ₂ θ₂ hθ₂) A.hH_max
        (exp_I_mul_mem_T (-t₀)) (by rw [heq₂]; exact A.hG_rc ζ₂ hζ₂ θ₂ hθ₂)
        (A.hh_bij_rc ζ₂ hζ₂ θ₂ hθ₂) (by rw [heq₂]; exact A.hh_comm_rc ζ₂ hζ₂ θ₂ hθ₂)
        (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1) H₀_c habs
      rw [show Complex.exp (Complex.I * ((-t₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
        Complex.exp (Complex.I * ((-t₀ + s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at H₁
      obtain ⟨_, h₂, H₂, hl₂⟩ := transport_cusp C hp hsep hc (A.hF_rc ζ₁ hζ₁ θ₁ hθ₁) A.hH_max
        (exp_I_mul_mem_T t₀) (by rw [heq₁]; exact A.hG_rc ζ₁ hζ₁ θ₁ hθ₁)
        (A.hh_bij_rc ζ₁ hζ₁ θ₁ hθ₁) (by rw [heq₁]; exact A.hh_comm_rc ζ₁ hζ₁ θ₁ hθ₁)
        (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1) H₀ (by rwa [abs_neg])
      rw [show Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((t₀ - s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at H₂
      have H₂_c := isPrimitiveCusp_conj C (exp_I_mul_mem_T (t₀ - s)) H₂
      rw [← he_neg (t₀ - s), show -(t₀ - s) = -t₀ + s by ring] at H₂_c
      exact ⟨h₁, h₂, hlog_bd H₁.2.1 habs hl₁, hlog_bd H₂.2.1 (by rwa [abs_neg]) hl₂, H₁, H₂_c⟩)
  simpa only [neg_neg] using heq

/-! ### 7. Existence of `WidthData` for all small `η > 0` -/

/-- **Section 8.1 (Lemma 8.1)**: for all sufficiently small `η > 0`, there is a complete
`WidthData A P η` bundle with uniform constants independent of `η` and the phase `ϕ`. -/
theorem exists_widthData {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    (hw_sym : ∀ ζ ∈ T, w_ext (conj ζ) = conj (w_ext ζ)) :
    ∃ (η₀ c_sep_T C_sum0 C_sum1 C_sum2 L_B C_B c_D C_84 : ℝ),
      0 < η₀ ∧ 0 < c_sep_T ∧ 0 < C_sum0 ∧ 0 < C_sum1 ∧ 0 < C_sum2 ∧
      0 < L_B ∧ 0 < C_B ∧ 0 < c_D ∧ 0 < C_84 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ W : WidthData A P η,
          W.c_sep_T = c_sep_T ∧ W.C_sum0 = C_sum0 ∧ W.C_sum1 = C_sum1 ∧
          W.C_sum2 = C_sum2 ∧ W.L_B = L_B ∧ W.C_B = C_B ∧ W.c_D = c_D ∧ W.C_84 = C_84 := by
  classical
  obtain ⟨c_67, hc_67, hsep67⟩ := center_separation A P hr₁_lt hR hw_d hw_T
  let C_tr : ℝ := (1 + 4 * A.H_max ^ 2) / A.s₂
  have hC_tr : 0 < C_tr := by have := A.hH_max; have := A.hs₂; positivity
  let K_tr : ℝ := max (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) (max (2 * A.H_max) 3)
  have hK_tr_ge1 : 1 ≤ K_tr := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hK_tr_geH : 2 * A.H_max ≤ K_tr := (le_max_left _ _).trans (le_max_right _ _)
  let c_sep_T : ℝ := c_67 * Real.exp (-1)
  have hc_sep_T : 0 < c_sep_T := by positivity
  let C_cnt : ℝ := 2 * Real.pi / c_sep_T + A.H_max + 3
  let C_sum0 : ℝ := 4 * C_cnt
  let C_sum2 : ℝ := 1 + 8 * (12 * 256 / c_sep_T ^ 2 + 16 / c_sep_T ^ 2)
  let C_sum1 : ℝ := 2 * (48 * (A.H_max ^ ((1 : ℝ) / 4) + 1) +
    16 / c_sep_T * (1 + Real.log (Real.pi / c_sep_T + 2)) + 16 / c_sep_T)
  let C_B : ℝ := 1 + C_sum1
  let L_B : ℝ := 4 * C_sum2
  let C_k : ℝ := 2 + 4 * (832 / c_sep_T ^ 2)
  let c_D : ℝ := (max C_k L_B)⁻¹
  let C_84 : ℝ := 64 + 64 * 16 + 64 * 32 * (4 * (Real.pi / c_sep_T + A.H_max + 2) + 16 / c_sep_T)
  have hC_sum0 : 0 < C_sum0 := by dsimp only [C_sum0, C_cnt]; have := A.hH_max; positivity
  have hC_sum2 : 0 < C_sum2 := by dsimp only [C_sum2]; positivity
  have hC_sum1 : 0 < C_sum1 := by
    dsimp only [C_sum1]
    have := Real.log_nonneg (show 1 ≤ Real.pi / c_sep_T + 2 by linarith [div_pos Real.pi_pos hc_sep_T])
    have := A.hH_max; positivity
  have hC_B : 0 < C_B := by linarith
  have hL_B : 0 < L_B := by positivity
  have hc_D : 0 < c_D := inv_pos.mpr (lt_of_lt_of_le hL_B (le_max_right _ _))
  have hC_84 : 0 < C_84 := by dsimp only [C_84]; have := A.hH_max; positivity
  -- Thresholds on `η` (all independent of `η` and `ϕ`).
  obtain ⟨η_l1, hη_l1, hη_l1'⟩ := exists_eta_sqrt_log_bound (C := C_tr * (2 * Real.pi / A.c_65))
    (hC := by have := A.hc_65; positivity) (K := Real.exp 1 * K_tr) (by nlinarith [Real.add_one_le_exp (1 : ℝ), hK_tr_ge1])
  obtain ⟨η_l2, hη_l2, hη_l2'⟩ := exists_eta_qtr_log_bound (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨η_l3, hη_l3, hη_l3'⟩ := exists_eta_qtr_log_bound (C := 24 * (A.H_max ^ ((3 : ℝ) / 4) + 1)) (K := 8)
    (by have := A.hH_max; positivity) (by norm_num)
  let r_lim : ℝ := min P.δ_gap ((A.c_65 / (2 * Real.pi)) * (P.r_arc_c / 4))
  have hr_lim : 0 < r_lim := lt_min P.hδ_gap (by have := A.hc_65; have := P.hr_arc_c; positivity)
  let η_H34 : ℝ := (6 * (A.H_max ^ ((3 : ℝ) / 4) + 1))⁻¹ ^ 4
  let η₀ : ℝ := min 1 (min η_l1 (min η_l2 (min η_l3 (min η_H34 (min (r_lim ^ 2)
    (min ((A.H_max + 1)⁻¹ ^ 2) (min ((P.r_arc_c / 4) ^ 2)
      ((min (A.s₂ / 2) (P.r_arc_c / 4) / (2 * Real.pi / A.c_65 + 1)) ^ 2))))))))
  have hη₀ : 0 < η₀ := by
    have := A.hc_65; have := A.hs₂; have := P.hr_arc_c; have := A.hH_max
    refine lt_min one_pos (lt_min hη_l1 (lt_min hη_l2 (lt_min hη_l3 (lt_min (by positivity)
      (lt_min (sq_pos_of_pos hr_lim)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))))
  refine ⟨η₀, c_sep_T, C_sum0, C_sum1, C_sum2, L_B, C_B, c_D, C_84,
    hη₀, hc_sep_T, hC_sum0, hC_sum1, hC_sum2, hL_B, hC_B, hc_D, hC_84, ?_⟩
  intro η hη hη_le
  have hη1 : η ≤ 1 := hη_le.trans (min_le_left _ _)
  have hη_sq_lim : Real.sqrt η ≤ r_lim := by
    have h1 : η ≤ r_lim ^ 2 := hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hr_lim.le] at this
  have hη_step : (2 * Real.pi / A.c_65) * Real.sqrt η ≤ min (A.s₂ / 2) (P.r_arc_c / 4) := by
    have h1 : η ≤ (min (A.s₂ / 2) (P.r_arc_c / 4) / (2 * Real.pi / A.c_65 + 1)) ^ 2 :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have := A.hs₂; have := P.hr_arc_c; have := A.hc_65; positivity)] at hsq
    have hpos_d : 0 < 2 * Real.pi / A.c_65 + 1 := by have := A.hc_65; positivity
    have h2 := (le_div_iff₀ hpos_d).mp hsq
    nlinarith [Real.sqrt_nonneg η]
  have hη_H : A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) ≤ 1 := by
    have h1 : η ≤ (A.H_max + 1)⁻¹ ^ 2 :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))))
    have h2 : η ^ ((1 : ℝ) / 2) ≤ (A.H_max + 1)⁻¹ := by
      have := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by have := A.hH_max; positivity), Real.sqrt_eq_rpow] at this; exact this
    have h3 : η ^ ((3 : ℝ) / 4) ≤ η ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
    have h4 : A.H_max ^ ((1 : ℝ) / 4) ≤ A.H_max + 1 := by
      have hge : A.H_max ^ ((1 : ℝ) / 4) ≤ max A.H_max 1 := by
        by_cases h : A.H_max ≤ 1
        · exact (Real.rpow_le_one A.hH_max.le h (by norm_num)).trans (le_max_right _ _)
        · push Not at h
          exact (Real.rpow_le_self_of_one_le h.le (by norm_num)).trans (le_max_left _ _)
      exact hge.trans (max_le (by linarith) (by linarith [A.hH_max]))
    calc A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4)
        ≤ (A.H_max + 1) * (A.H_max + 1)⁻¹ := mul_le_mul h4 (h3.trans h2) (Real.rpow_nonneg hη.le _) (by have := A.hH_max; positivity)
      _ = 1 := mul_inv_cancel₀ (by have := A.hH_max; linarith)
  have hη_log2 : η * Real.log (2 / η) ≤ η ^ ((3 : ℝ) / 4) := by
    have := hη_l2' η hη (hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hη_qlog : A.H_max ^ ((3 : ℝ) / 4) * (3 + 12 * Real.log (8 / η)) * η ^ ((1 : ℝ) / 4) ≤ 1 := by
    have h3 := hη_l3' η hη (hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
    have h4 : η ≤ η_H34 := hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hq_le : η ^ ((1 : ℝ) / 4) ≤ (6 * (A.H_max ^ ((3 : ℝ) / 4) + 1))⁻¹ := by
      have hp := Real.rpow_le_rpow hη.le h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      dsimp only [η_H34] at hp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := A.hH_max; positivity)] at hp
      simpa using hp
    have hterm1 : A.H_max ^ ((3 : ℝ) / 4) * 3 * η ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      calc A.H_max ^ ((3 : ℝ) / 4) * 3 * η ^ ((1 : ℝ) / 4)
          ≤ (3 * (A.H_max ^ ((3 : ℝ) / 4) + 1)) * (6 * (A.H_max ^ ((3 : ℝ) / 4) + 1))⁻¹ :=
            mul_le_mul (by linarith) hq_le (Real.rpow_nonneg hη.le _) (by have := A.hH_max; positivity)
        _ = 1 / 2 := by
            have hne : A.H_max ^ ((3 : ℝ) / 4) + 1 ≠ 0 := by have := A.hH_max; positivity
            rw [mul_inv, show 3 * (A.H_max ^ ((3 : ℝ) / 4) + 1) * (6⁻¹ * (A.H_max ^ ((3 : ℝ) / 4) + 1)⁻¹) =
              (3 * 6⁻¹) * ((A.H_max ^ ((3 : ℝ) / 4) + 1) * (A.H_max ^ ((3 : ℝ) / 4) + 1)⁻¹) by ring,
              mul_inv_cancel₀ hne]; norm_num
    have hterm2 : A.H_max ^ ((3 : ℝ) / 4) * (12 * Real.log (8 / η)) * η ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      have hpow : η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) = η := by rw [← Real.rpow_add hη]; norm_num
      have hlog_nn : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [one_le_div hη]; linarith)
      have hpos34 := Real.rpow_pos_of_pos hη ((3 : ℝ) / 4)
      have hle_mul : 24 * (A.H_max ^ ((3 : ℝ) / 4) + 1) * Real.log (8 / η) * η ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) ≤
          1 * η ^ ((3 : ℝ) / 4) := by
        rw [mul_assoc, mul_assoc, hpow]; linarith [h3]
      have hdiv := le_of_mul_le_mul_right hle_mul hpos34
      nlinarith [hlog_nn, Real.rpow_nonneg hη.le ((1 : ℝ) / 4), Real.rpow_nonneg A.hH_max.le ((3 : ℝ) / 4)]
    linarith
  -- 1. Collect all retained phase-0 centers in `[0, 2π)` with `a ≥ η` into a finite set!
  let S_ret : Set ℝ := {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ∃ a, IsCenter C w_ext (fun _ => 0) t a ∧ η ≤ a}
  have hS_ret_fin : S_ret.Finite := by
    let K_top : ℕ := Nat.clog 2 ⌈A.H_max / η⌉₊ + 1
    have hsub : S_ret ⊆ ⋃ m ∈ Finset.range (K_top + 1),
        {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ∃ a, IsCenter C w_ext (fun _ => 0) t a ∧
          (2 : ℝ) ^ m * η ≤ a ∧ a < 2 * ((2 : ℝ) ^ m * η)} := by
      intro t ⟨htI, a, ha, hge⟩
      have ha_le : a ≤ A.H_max := (A.hhoroball _ (exp_I_mul_mem_T t)).2.1 _ a ha
      have hlo : 1 ≤ Nat.floor (a / η) := Nat.one_le_iff_ne_zero.mpr (by
        intro h; have := Nat.lt_floor_add_one (a / η); rw [h] at this; push_cast at this
        have := (one_le_div hη).mpr hge; linarith)
      let m := Nat.log 2 (Nat.floor (a / η))
      have hm_lo : (2 : ℝ) ^ m * η ≤ a := by
        have h1 : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor (a / η) : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
        have h2 := Nat.floor_le (div_nonneg (hη.le.trans hge) hη.le)
        exact (le_div_iff₀ hη).mp (by exact_mod_cast h1.trans h2)
      have hm_hi : a < 2 * ((2 : ℝ) ^ m * η) := by
        have h1 : (Nat.floor (a / η) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
          have hn : Nat.floor (a / η) + 1 ≤ 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          have hr : ((Nat.floor (a / η) + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hn
          simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hr
        have h2 := (div_lt_iff₀ hη).mp ((Nat.lt_floor_add_one (a / η)).trans_le h1)
        linarith [show (2 : ℝ) ^ (m + 1) * η = 2 * ((2 : ℝ) ^ m * η) by ring]
      have hm_r : m ∈ Finset.range (K_top + 1) := by
        rw [Finset.mem_range]
        have h1 : a / η ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈A.H_max / η⌉₊) :=
          (div_le_div_of_nonneg_right ha_le hη.le).trans ((Nat.le_ceil _).trans (by
            exact_mod_cast Nat.le_pow_clog (by norm_num) _))
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈A.H_max / η⌉₊) :=
          ((le_div_iff₀ hη).mpr hm_lo).trans h1
        have h3 : (2 : ℝ) ^ m < (2 : ℝ) ^ (K_top + 1) :=
          h2.trans_lt (pow_lt_pow_right₀ (by norm_num) (by dsimp only [K_top]; omega))
        exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3
      exact mem_iUnion₂.mpr ⟨m, hm_r, htI, a, ha, hm_lo, hm_hi⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => ?_).subset hsub
    exact (center_shell_finite_and_card hc_67 A.hH_max (by positivity)
      (fun t _ a ha => (A.hhoroball _ (exp_I_mul_mem_T t)).2.1 _ a ha)
      (fun hex ha hb => hsep67 (zero_isAllowedPhase P.hκ₀.le) hex ha hb)).1
  let F_ret : Finset ℝ := hS_ret_fin.toFinset
  let n_c := F_ret.card
  let e_ret : Fin n_c ≃ F_ret := (Fintype.equivFinOfCardEq (Fintype.card_coe F_ret)).symm
  let t0 : Fin n_c → ℝ := fun j => (e_ret j).val
  have ht0_spec : ∀ j, t0 j ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ ∃ a, IsCenter C w_ext (fun _ => 0) (t0 j) a ∧ η ≤ a :=
    fun j => hS_ret_fin.mem_toFinset.mp (e_ret j).2
  let a0 : Fin n_c → ℝ := fun j => (ht0_spec j).2.choose
  have ha0_center : ∀ j, IsCenter C w_ext (fun _ => 0) (t0 j) (a0 j) := fun j => (ht0_spec j).2.choose_spec.1
  have ha0_ge : ∀ j, η ≤ a0 j := fun j => (ht0_spec j).2.choose_spec.2
  have ha0_le : ∀ j, a0 j ≤ A.H_max := fun j => (A.hhoroball _ (exp_I_mul_mem_T (t0 j))).2.1 _ _ (ha0_center j)
  let T_val : Fin n_c → ℝ := fun j => Real.sqrt (a0 j / η)
  let ℓ : Fin n_c → ℝ := fun j => η * Real.sqrt (T_val j)
  have ht0_inj : ∀ j k, j ≠ k → Complex.exp (Complex.I * (t0 j : ℂ)) ≠ Complex.exp (Complex.I * (t0 k : ℂ)) := by
    intro j k hne hexp
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : t0 j - t0 k = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show Complex.I * (t0 j : ℂ) =
        Complex.I * (t0 k : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
          rw [hm]; push_cast; ring)
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him; linarith
    have habs : |t0 j - t0 k| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [(ht0_spec j).1.1, (ht0_spec k).1.2],
                  by linarith [(ht0_spec k).1.1, (ht0_spec j).1.2]⟩
    rw [hdiff, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at habs
    have hn1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hm0 : m = 0 := by
      have hlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hn1).1
      have hhi : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hn1).2
      omega
    subst hm0; simp at hdiff
    exact hne (e_ret.injective (Subtype.ext (by linarith)))
  -- Conjugation involution `conj_perm` on `Fin n_c`.
  have hmod_neg : ∀ j : Fin n_c, ∃! k : Fin n_c,
      Complex.exp (Complex.I * (t0 k : ℂ)) = conj (Complex.exp (Complex.I * (t0 j : ℂ))) := fun j => by
    let r : ℝ := (-t0 j) - (⌊(-t0 j) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have h2p : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hr_I : r ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [(le_div_iff₀ h2p).mp (Int.floor_le ((-t0 j) / (2 * Real.pi)))],
       by linarith [(div_lt_iff₀ h2p).mp (Int.lt_floor_add_one ((-t0 j) / (2 * Real.pi)))]⟩
    have hr_exp : Complex.exp (Complex.I * (r : ℂ)) = conj (Complex.exp (Complex.I * (t0 j : ℂ))) := by
      dsimp only [r]
      rw [show Complex.I * (((-t0 j) - (⌊(-t0 j) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * ((-t0 j : ℝ) : ℂ) + ((-⌊(-t0 j) / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I]
    have hr_cen : IsCenter C w_ext (fun _ => 0) r (a0 j) := by
      have hneg := isCenter_neg_of_odd hw_sym (fun _ => by simp) (ha0_center j)
      unfold IsCenter at hneg ⊢
      have heq_e : Complex.exp (Complex.I * (r : ℂ)) = Complex.exp (Complex.I * ((-t0 j : ℝ) : ℂ)) := by
        rw [hr_exp, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      simpa only [W_phi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, heq_e] using hneg
    have hr_in : r ∈ F_ret := hS_ret_fin.mem_toFinset.mpr ⟨hr_I, a0 j, hr_cen, ha0_ge j⟩
    let k := e_ret.symm ⟨r, hr_in⟩
    refine ⟨k, ?_, fun k' hk' => ?_⟩
    · change Complex.exp (Complex.I * (t0 k : ℂ)) = conj (Complex.exp (Complex.I * (t0 j : ℂ)))
      have : t0 k = r := by dsimp only [t0, k]; simp
      rw [this]; exact hr_exp
    · by_contra hne
      have heq_k : Complex.exp (Complex.I * (t0 k' : ℂ)) = Complex.exp (Complex.I * (t0 k : ℂ)) := by
        rw [hk', show t0 k = r by dsimp only [t0, k]; simp, hr_exp]
      exact ht0_inj k' k hne heq_k
  let conj_f : Fin n_c → Fin n_c := fun j => (hmod_neg j).choose
  have hconj_t0 : ∀ j, Complex.exp (Complex.I * (t0 (conj_f j) : ℂ)) = conj (Complex.exp (Complex.I * (t0 j : ℂ))) :=
    fun j => (hmod_neg j).choose_spec.1
  have hconj_inv : Function.Involutive conj_f := fun j => by
    have h1 := hconj_t0 (conj_f j); rw [hconj_t0 j, Complex.conj_conj] at h1
    by_contra hne; exact ht0_inj _ _ hne h1
  let conj_perm : Equiv.Perm (Fin n_c) := hconj_inv.toPerm conj_f
  have hconj_a : ∀ j, a0 (conj_perm j) = a0 j := fun j => by
    have hc1 := ha0_center (conj_perm j)
    have hc2 := isCenter_neg_of_odd hw_sym (fun _ => by simp) (ha0_center j)
    have he : Complex.exp (Complex.I * (t0 (conj_perm j) : ℂ)) = Complex.exp (Complex.I * ((-t0 j : ℝ) : ℂ)) := by
      rw [show conj_perm j = conj_f j from rfl, hconj_t0 j, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    unfold IsCenter at hc1 hc2
    rw [he] at hc1
    have hW : W_phi w_ext (fun _ => 0) (t0 (conj_perm j)) = W_phi w_ext (fun _ => 0) (-t0 j) := by
      simp [W_phi, he]
    rw [hW] at hc1
    exact IsPrimitiveCusp.unique_height hc1 hc2
  -- Continuation of each retained center under allowed `ϕ` with `‖ϕ‖_∞ ≤ √η`.
  have hcont_ex : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
      ∀ j : Fin n_c, ∃ s : ℝ, |s| ≤ (2 * Real.pi / A.c_65) * Real.sqrt η ∧
        ∃ a : ℝ, IsCenter C w_ext ϕ (t0 j + s) a ∧
          Real.exp (-1) * a0 j ≤ a ∧ a ≤ Real.exp 1 * a0 j ∧
          (∀ ζ_m ∈ A.centers, ∀ θ₀ ∈ Icc (-A.r_arc) A.r_arc,
            Complex.exp (Complex.I * (t0 j : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) →
            A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) =
              W_phi w_ext ϕ (t0 j + s)) := by
    intro ϕ hϕ hϕ_bd j
    obtain ⟨ζ_m, hζ_m, θ₀, hζ_eq, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T (t0 j))
    have hθ₀_Icc : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
    have hgap_bd : ‖W_phi w_ext ϕ (t0 j) - w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))‖ ≤ Real.sqrt η := by
      have := norm_W_phi_sub_w_ext hw_T ϕ (t0 j); exact this.trans (hϕ_bd (t0 j))
    have hcr := crossing_exists_unique A P hr₁_lt hR hw_d hw_T hϕ hζ_m hζ_eq.symm hmarg
      (hw_T _ (exp_I_mul_mem_T (t0 j))) (hgap_bd.trans (hη_sq_lim.trans (min_le_left _ _)))
    obtain ⟨s, hs_Icc, hcross, hs_bd⟩ := hcr.2.2 (hgap_bd.trans (hη_sq_lim.trans ((min_le_right _ _).trans (by
      have := A.hc_65; have := P.hr_arc_c; gcongr; linarith))))
    have hs_disp : |s| ≤ (2 * Real.pi / A.c_65) * Real.sqrt η :=
      hs_bd.trans (mul_le_mul_of_nonneg_left hgap_bd (by have := A.hc_65; positivity))
    have hs_s2 : |s| ≤ A.s₂ / 2 := hs_disp.trans (hη_step.trans (min_le_left _ _))
    have H₀ : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t0 j : ℂ))) 0)
        (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) (a0 j) := by
      have := ha0_center j; unfold IsCenter at this
      simpa only [W_phi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using this
    obtain ⟨_, a, hcusp, hlog⟩ := transport_cusp C hp hsep hc (A.hF_rc ζ_m hζ_m θ₀ hθ₀_Icc) A.hH_max
      (exp_I_mul_mem_T (t0 j)) (by rw [← hζ_eq]; exact A.hG_rc ζ_m hζ_m θ₀ hθ₀_Icc)
      (A.hh_bij_rc ζ_m hζ_m θ₀ hθ₀_Icc) (by rw [← hζ_eq]; exact A.hh_comm_rc ζ_m hζ_m θ₀ hθ₀_Icc)
      (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1) H₀ hs_s2
    rw [show Complex.exp (Complex.I * (t0 j : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((t0 j + s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at hcusp
    dsimp only at hcross; rw [hcross] at hcusp
    have hlog_le1 : |Real.log (a / a0 j)| ≤ 1 := by
      have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a0 j) ≤ (Real.exp 1 * K_tr) / η := by
        calc A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a0 j)
            = (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / a0 j := by ring
          _ ≤ K_tr / a0 j := div_le_div_of_nonneg_right (le_max_left _ _) (hη.le.trans (ha0_ge j))
          _ ≤ K_tr / η := div_le_div_of_nonneg_left (by linarith) hη (ha0_ge j)
          _ ≤ (Real.exp 1 * K_tr) / η := div_le_div_of_nonneg_right (by nlinarith [Real.add_one_le_exp (1 : ℝ), hK_tr_ge1]) hη.le
      have hlog_pos : 0 ≤ Real.log ((Real.exp 1 * K_tr) / η) :=
        Real.log_nonneg (by rw [one_le_div hη]; nlinarith [Real.add_one_le_exp (1 : ℝ), hK_tr_ge1])
      have h1 := hη_l1' η hη (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc |Real.log (a / a0 j)| ≤ C_tr * |s| * Real.log ((Real.exp 1 * K_tr) / η) :=
            hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by
              have := A.hK₂; have := hη.trans_le (ha0_ge j); positivity) harg) (by positivity))
        _ ≤ (C_tr * (2 * Real.pi / A.c_65)) * Real.sqrt η * Real.log ((Real.exp 1 * K_tr) / η) := by
            have := mul_le_mul_of_nonneg_left hs_disp hC_tr.le
            have := mul_le_mul_of_nonneg_right this hlog_pos; linarith
        _ ≤ 1 := h1
    have ha_lo : Real.exp (-1) * a0 j ≤ a := by
      have := Real.exp_le_exp.mpr (show -1 ≤ Real.log (a / a0 j) by linarith [(abs_le.mp hlog_le1).1])
      rw [Real.exp_log (div_pos hcusp.2.1 (hη.trans_le (ha0_ge j))), le_div_iff₀ (hη.trans_le (ha0_ge j))] at this
      exact this
    have ha_hi : a ≤ Real.exp 1 * a0 j := by
      have := Real.exp_le_exp.mpr (show Real.log (a / a0 j) ≤ 1 by linarith [(abs_le.mp hlog_le1).2])
      rw [Real.exp_log (div_pos hcusp.2.1 (hη.trans_le (ha0_ge j))), div_le_iff₀ (hη.trans_le (ha0_ge j))] at this
      exact this
    refine ⟨s, hs_disp, a, hcusp, ha_lo, ha_hi, fun ζ_m' hζ_m' θ₀' hθ₀' heq' => ?_⟩
    rw [cusp_transport_chart_indep A hζ_m' hζ_m hθ₀' hθ₀_Icc hs_s2 heq' hζ_eq.symm H₀]
    exact hcross
  let s_phi : (ℝ → ℝ) → Fin n_c → ℝ := fun ϕ j =>
    if h : IsAllowedPhase P.κ₀ ϕ ∧ ∀ t, |ϕ t| ≤ Real.sqrt η then (hcont_ex ϕ h.1 h.2 j).choose else 0
  let t_phi : (ℝ → ℝ) → Fin n_c → ℝ := fun ϕ j => t0 j + s_phi ϕ j
  let a_phi : (ℝ → ℝ) → Fin n_c → ℝ := fun ϕ j =>
    if h : IsAllowedPhase P.κ₀ ϕ ∧ ∀ t, |ϕ t| ≤ Real.sqrt η then (hcont_ex ϕ h.1 h.2 j).choose_spec.2.choose else a0 j
  have hs_phi_spec : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) → ∀ j,
      |s_phi ϕ j| ≤ (2 * Real.pi / A.c_65) * Real.sqrt η ∧
      IsCenter C w_ext ϕ (t_phi ϕ j) (a_phi ϕ j) ∧
      Real.exp (-1) * a0 j ≤ a_phi ϕ j ∧ a_phi ϕ j ≤ Real.exp 1 * a0 j ∧
      (∀ ζ_m ∈ A.centers, ∀ θ₀ ∈ Icc (-A.r_arc) A.r_arc,
        Complex.exp (Complex.I * (t0 j : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) →
        A.F_rc ζ_m θ₀ (angleParam (s_phi ϕ j : ℂ)) (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) =
          W_phi w_ext ϕ (t0 j + s_phi ϕ j)) := fun ϕ hϕ hbd j => by
    have hp' : IsAllowedPhase P.κ₀ ϕ ∧ ∀ t, |ϕ t| ≤ Real.sqrt η := ⟨hϕ, hbd⟩
    dsimp only [s_phi, t_phi, a_phi]
    rw [dite_eq_left hp', dite_eq_left hp']
    exact ⟨(hcont_ex ϕ hϕ hbd j).choose_spec.1, (hcont_ex ϕ hϕ hbd j).choose_spec.2.choose_spec⟩
  -- Uniqueness of `e^{i t_phi ϕ j}` by backward crossing to phase `0` in `[-P.r_arc_c, P.r_arc_c]`.
  have hη_r_arc : Real.sqrt η ≤ P.r_arc_c / 4 := by
    have h1 : η ≤ (P.r_arc_c / 4) ^ 2 :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by linarith [P.hr_arc_c])] at this
  have hrecenter_back : ∀ {ϕ₁ ϕ₂ : ℝ → ℝ}, IsAllowedPhase P.κ₀ ϕ₁ →
      ∀ {t a s : ℝ}, IsCenter C w_ext ϕ₂ t a → |s| ≤ P.r_arc_c → |s| ≤ A.s₂ / 2 →
      ∀ {ζ_m : ℂ}, ζ_m ∈ A.centers → ∀ {θ₀ : ℝ},
        Icc (θ₀ - P.r_m) (θ₀ + P.r_m) ⊆ Icc (-A.r_arc) A.r_arc →
        Complex.exp (Complex.I * (t : ℂ)) = ζ_m * Complex.exp (Complex.I * (θ₀ : ℂ)) →
        A.F_rc ζ_m θ₀ (angleParam (s : ℂ)) (W_phi w_ext ϕ₂ t) = W_phi w_ext ϕ₁ (t + s) →
        A.F_rc ζ_m (θ₀ + s) (angleParam ((-s : ℝ) : ℂ)) (W_phi w_ext ϕ₁ (t + s)) = W_phi w_ext ϕ₂ t := by
    intro ϕ₁ ϕ₂ _ t a s hcen hs_r hs_s ζ_m hζ_m θ₀ hmarg heq hf
    have hθ₀ : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
    have hθ₁ : θ₀ + s ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_arc_le_rm, (abs_le.mp hs_r).1],
      by linarith [P.hr_arc_le_rm, (abs_le.mp hs_r).2]⟩
    have hW_E : W_phi w_ext ϕ₂ t ∈ E := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hcen.1)
    rw [← hf, recenter_motion_shift A hζ_m hθ₀ hθ₁ hs_s (by rwa [abs_neg]) (by simp [A.hs₂]) hW_E]
    simp [angleParam_zero, (A.hF_rc ζ_m hζ_m θ₀ hθ₀).base _ hW_E]
  have ht_phi_inj : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
      ∀ j k, j ≠ k → Complex.exp (Complex.I * (t_phi ϕ j : ℂ)) ≠ Complex.exp (Complex.I * (t_phi ϕ k : ℂ)) := by
    intro ϕ hϕ hbd j k hne hexp_eq
    have hcen_j := (hs_phi_spec ϕ hϕ hbd j).2.1
    have hcen_k := (hs_phi_spec ϕ hϕ hbd k).2.1
    have hsj := (hs_phi_spec ϕ hϕ hbd j).1
    have hsk := (hs_phi_spec ϕ hϕ hbd k).1
    let t := t_phi ϕ j
    have hW_eq : W_phi w_ext ϕ (t_phi ϕ k) = W_phi w_ext ϕ t := by
      have he_per : ϕ (t_phi ϕ k) = ϕ t := by
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have hdiff : t = t_phi ϕ k + (m : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im (show Complex.I * (t : ℂ) =
            Complex.I * (t_phi ϕ k : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
              rw [hm]; push_cast; ring)
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him; linarith
        rw [hdiff]; exact (hϕ.1.int_mul m (t_phi ϕ k)).symm
      dsimp only [W_phi]; rw [hexp_eq, he_per]
    obtain ⟨ζ_m, hζ_m, θ_t, hζ_t, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T t)
    have hθ_t_Icc : θ_t ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
    have hgap0 : ‖W_phi w_ext (fun _ => 0) t - W_phi w_ext ϕ t‖ ≤ P.δ_gap := by
      rw [show W_phi w_ext (fun _ => 0) t = w_ext (Complex.exp (Complex.I * (t : ℂ))) by simp [W_phi],
        norm_sub_rev]
      exact (norm_W_phi_sub_w_ext hw_T ϕ t).trans ((hbd t).trans (hη_sq_lim.trans (min_le_left _ _)))
    have hstep_rc : ∀ i : Fin n_c, Complex.exp (Complex.I * (t_phi ϕ i : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) →
        A.F_rc ζ_m θ_t (angleParam ((-s_phi ϕ i : ℝ) : ℂ)) (W_phi w_ext ϕ t) =
          W_phi w_ext (fun _ => 0) (t + (-s_phi ϕ i)) := fun i hei => by
      have hsi := (hs_phi_spec ϕ hϕ hbd i).1
      have hsi_r : |s_phi ϕ i| ≤ P.r_arc_c := by linarith [hsi, hη_step.trans (min_le_right _ _), P.hr_arc_c]
      have hsi_s : |s_phi ϕ i| ≤ A.s₂ / 2 := hsi.trans (hη_step.trans (min_le_left _ _))
      have hθ₀_i : θ_t - s_phi ϕ i ∈ Icc (-A.r_arc) A.r_arc :=
        hmarg ⟨by linarith [P.hr_arc_le_rm, (abs_le.mp hsi_r).2], by linarith [P.hr_arc_le_rm, (abs_le.mp hsi_r).1]⟩
      have hθ₀_eq : Complex.exp (Complex.I * (t0 i : ℂ)) = ζ_m * Complex.exp (Complex.I * ((θ_t - s_phi ϕ i : ℝ) : ℂ)) := by
        have h1 : Complex.exp (Complex.I * (t0 i : ℂ)) * Complex.exp (Complex.I * (s_phi ϕ i : ℂ)) =
            ζ_m * Complex.exp (Complex.I * (θ_t : ℂ)) := by
          rw [← Complex.exp_add, show Complex.I * (t0 i : ℂ) + Complex.I * (s_phi ϕ i : ℂ) =
            Complex.I * (t_phi ϕ i : ℂ) by dsimp only [t_phi]; push_cast; ring, hei, hζ_t]
        calc Complex.exp (Complex.I * (t0 i : ℂ))
            = (Complex.exp (Complex.I * (t0 i : ℂ)) * Complex.exp (Complex.I * (s_phi ϕ i : ℂ))) *
                Complex.exp (-(Complex.I * (s_phi ϕ i : ℂ))) := by rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          _ = ζ_m * Complex.exp (Complex.I * ((θ_t - s_phi ϕ i : ℝ) : ℂ)) := by
              rw [h1, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hf := (hs_phi_spec ϕ hϕ hbd i).2.2.2.2 ζ_m hζ_m (θ_t - s_phi ϕ i) hθ₀_i hθ₀_eq
      have hWi : W_phi w_ext ϕ (t0 i + s_phi ϕ i) = W_phi w_ext ϕ t := by
        have hper : ϕ (t_phi ϕ i) = ϕ t := by
          obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hei
          have hdiff : t_phi ϕ i = t + (m : ℝ) * (2 * Real.pi) := by
            have him := congrArg Complex.im (show Complex.I * (t_phi ϕ i : ℂ) =
              Complex.I * (t : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
                rw [hm]; push_cast; ring)
            simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_im, one_mul, zero_add, mul_zero, mul_one, add_zero] at him; linarith
          rw [hdiff]; exact hϕ.1.int_mul m t
        change W_phi w_ext ϕ (t_phi ϕ i) = W_phi w_ext ϕ t
        dsimp only [W_phi]; rw [hei, hper]
      have hW_i_E : w_ext (Complex.exp (Complex.I * (t0 i : ℂ))) ∈ E :=
        sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (by simpa [T] using hw_T _ (exp_I_mul_mem_T (t0 i))))
      have hback : A.F_rc ζ_m θ_t (angleParam ((-s_phi ϕ i : ℝ) : ℂ)) (W_phi w_ext ϕ (t0 i + s_phi ϕ i)) =
          w_ext (Complex.exp (Complex.I * (t0 i : ℂ))) := by
        have hrc := recenter_motion_shift A hζ_m hθ₀_i (by simpa [sub_add_cancel] using hθ_t_Icc)
          hsi_s (by rwa [abs_neg]) (by simp [A.hs₂]) hW_i_E
        rw [show θ_t - s_phi ϕ i + s_phi ϕ i = θ_t by ring] at hrc
        rw [← hf, hrc]
        simp [angleParam_zero, (A.hF_rc ζ_m hζ_m (θ_t - s_phi ϕ i) hθ₀_i).base _ hW_i_E]
      have hex_eq : Complex.exp (Complex.I * ((t + -s_phi ϕ i : ℝ) : ℂ)) = Complex.exp (Complex.I * (t0 i : ℂ)) := by
        rw [show Complex.I * ((t + -s_phi ϕ i : ℝ) : ℂ) = Complex.I * (t : ℂ) + -(Complex.I * (s_phi ϕ i : ℂ)) by push_cast; ring,
          Complex.exp_add, ← hei, show Complex.I * (t_phi ϕ i : ℂ) = Complex.I * (t0 i : ℂ) + Complex.I * (s_phi ϕ i : ℂ) by
            dsimp only [t_phi]; push_cast; ring, Complex.exp_add, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have hW0_eq : W_phi w_ext (fun _ => 0) (t + -s_phi ϕ i) = w_ext (Complex.exp (Complex.I * (t0 i : ℂ))) := by
        dsimp only [W_phi]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; rw [hex_eq]
      rw [hW0_eq]; rwa [show t0 i + s_phi ϕ i = t_phi ϕ i from rfl, hWi] at hback
    have huniq := crossing_unique_mod_two_pi A P hr₁_lt hR hw_d hw_T (zero_isAllowedPhase P.hκ₀.le)
      hζ_m hζ_t.symm hmarg (mem_sphere_zero_iff_norm.mpr hcen_j.1) hgap0
      (by rw [abs_neg]; linarith [hsj, hη_step.trans (min_le_right _ _), P.hr_arc_c])
      (by rw [abs_neg]; linarith [hsk, hη_step.trans (min_le_right _ _), P.hr_arc_c])
      (hstep_rc j rfl) (hstep_rc k hexp_eq.symm)
    have hseq : s_phi ϕ j = s_phi ϕ k := by linarith
    apply hne; by_contra hne'
    have h0eq : Complex.exp (Complex.I * (t0 j : ℂ)) = Complex.exp (Complex.I * (t0 k : ℂ)) := by
      have h1 : Complex.exp (Complex.I * (t0 j : ℂ)) * Complex.exp (Complex.I * (s_phi ϕ j : ℂ)) =
          Complex.exp (Complex.I * (t0 k : ℂ)) * Complex.exp (Complex.I * (s_phi ϕ j : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hseq]
        have h1' : Complex.I * (t0 j : ℂ) + Complex.I * (s_phi ϕ k : ℂ) =
            Complex.I * ((t0 j + s_phi ϕ k : ℝ) : ℂ) := by push_cast; ring
        have h2' : Complex.I * (t0 k : ℂ) + Complex.I * (s_phi ϕ k : ℂ) =
            Complex.I * ((t0 k + s_phi ϕ k : ℝ) : ℂ) := by push_cast; ring
        rw [h1', h2']
        have hjk : Complex.exp (Complex.I * ((t0 j + s_phi ϕ j : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((t0 k + s_phi ϕ k : ℝ) : ℂ)) := hexp_eq
        rw [hseq] at hjk; exact hjk
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
    exact ht0_inj j k hne' h0eq
  have ht_phi_sep : ∀ ϕ, IsAllowedPhase P.κ₀ ϕ → (∀ t, |ϕ t| ≤ Real.sqrt η) →
      ∀ j k, j ≠ k → c_sep_T * η * T_val j * T_val k ≤ circDist (t_phi ϕ j) (t_phi ϕ k) := by
    intro ϕ hϕ hbd j k hne
    have h1 := hsep67 hϕ (ht_phi_inj ϕ hϕ hbd j k hne)
      (hs_phi_spec ϕ hϕ hbd j).2.1 (hs_phi_spec ϕ hϕ hbd k).2.1
    have hj_lo := (hs_phi_spec ϕ hϕ hbd j).2.2.1
    have hk_lo := (hs_phi_spec ϕ hϕ hbd k).2.2.1
    have hprod : Real.exp (-1) * Real.sqrt (a0 j * a0 k) ≤ Real.sqrt (a_phi ϕ j * a_phi ϕ k) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-1)).le, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hmul : (Real.exp (-1) * a0 j) * (Real.exp (-1) * a0 k) ≤ a_phi ϕ j * a_phi ϕ k :=
        mul_le_mul hj_lo hk_lo (mul_nonneg (Real.exp_pos (-1)).le (hη.le.trans (ha0_ge k)))
          ((mul_nonneg (Real.exp_pos (-1)).le (hη.le.trans (ha0_ge j))).trans hj_lo)
      linarith
    have hTmul : η * T_val j * T_val k = Real.sqrt (a0 j * a0 k) := by
      dsimp only [T_val]
      rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (hη.le.trans (ha0_ge j)) hη.le),
        show a0 j / η * (a0 k / η) = (a0 j * a0 k) / η ^ 2 by ring,
        Real.sqrt_div (mul_nonneg (hη.le.trans (ha0_ge j)) (hη.le.trans (ha0_ge k))),
        Real.sqrt_sq hη.le]
      field_simp [hη.ne']
    dsimp only [c_sep_T]
    calc c_67 * Real.exp (-1) * η * T_val j * T_val k
        = c_67 * (Real.exp (-1) * Real.sqrt (a0 j * a0 k)) := by rw [← hTmul]; ring
      _ ≤ c_67 * Real.sqrt (a_phi ϕ j * a_phi ϕ k) := mul_le_mul_of_nonneg_left hprod hc_67.le
      _ ≤ circDist (t_phi ϕ j) (t_phi ϕ k) := h1
  have hsh := fun ϕ hϕ hbd => dyadic_shell_estimates hη hη1 A.hH_max hc_sep_T hη_H hη_qlog
    (t_phi ϕ) a0 T_val ℓ ha0_ge ha0_le (fun _ => rfl) (fun _ => rfl) (ht_phi_sep ϕ hϕ hbd)
  refine ⟨{
    n_c := n_c
    t0 := t0
    a0 := a0
    T_val := T_val
    ℓ := ℓ
    conj_perm := conj_perm
    ht0_mem := fun j => (ht0_spec j).1
    ha0_ge := ha0_ge
    ha0_le := ha0_le
    ht0_center := ha0_center
    ht0_inj := ht0_inj
    hT_def := fun _ => rfl
    hℓ_def := fun _ => rfl
    hconj_a := hconj_a
    hconj_t0 := hconj_t0
    t_phi := t_phi
    a_phi := a_phi
    ht_phi_center := fun ϕ hϕ hbd j => (hs_phi_spec ϕ hϕ hbd j).2.1
    ht_phi_disp := fun ϕ hϕ hbd j => by
      have := (hs_phi_spec ϕ hϕ hbd j).1; dsimp only [t_phi]; simpa using this
    ha_phi_comp := fun ϕ hϕ hbd j => ⟨(hs_phi_spec ϕ hϕ hbd j).2.2.1, (hs_phi_spec ϕ hϕ hbd j).2.2.2.1⟩
    ht_phi_inj := ht_phi_inj
    ht_phi_lip := fun ϕ₁ ϕ₂ hϕ₁ hbd₁ hϕ₂ hbd₂ M hM j => by
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      obtain ⟨ζ_m, hζ_m, θ₀, hζ_eq, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T (t0 j))
      have hθ₀_Icc : θ₀ ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
      let ξ₀ := w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))
      have hξ₀_T : ξ₀ ∈ T := hw_T _ (exp_I_mul_mem_T (t0 j))
      have hgap₂ : ‖W_phi w_ext ϕ₂ (t0 j) - ξ₀‖ ≤ P.δ_gap :=
        (norm_W_phi_sub_w_ext hw_T ϕ₂ (t0 j)).trans ((hbd₂ (t0 j)).trans (hη_sq_lim.trans (min_le_left _ _)))
      have hcr₂ := (crossing_exists_unique A P hr₁_lt hR hw_d hw_T hϕ₂ hζ_m hζ_eq.symm hmarg hξ₀_T hgap₂).2.1
      let s₁ := s_phi ϕ₁ j
      let s₂ := s_phi ϕ₂ j
      have hs₁_I : s₁ ∈ Icc (-P.r_arc_c) P.r_arc_c := abs_le.mp (by linarith [(hs_phi_spec ϕ₁ hϕ₁ hbd₁ j).1, hη_step.trans (min_le_right _ _), P.hr_arc_c])
      have hs₂_I : s₂ ∈ Icc (-P.r_arc_c) P.r_arc_c := abs_le.mp (by linarith [(hs_phi_spec ϕ₂ hϕ₂ hbd₂ j).1, hη_step.trans (min_le_right _ _), P.hr_arc_c])
      let g₂ : ℝ → ℝ := fun τ => (-Complex.I * Complex.log (W_phi w_ext ϕ₂ (t0 j + τ) /
        A.F_rc ζ_m θ₀ (angleParam (τ : ℂ)) ξ₀)).re
      have hg₂_s₂ : g₂ s₂ = 0 := by
        have hcross₂ := (hs_phi_spec ϕ₂ hϕ₂ hbd₂ j).2.2.2.2 ζ_m hζ_m θ₀ hθ₀_Icc hζ_eq.symm
        dsimp only [g₂]; rw [show A.F_rc ζ_m θ₀ (angleParam (s₂ : ℂ)) ξ₀ = W_phi w_ext ϕ₂ (t0 j + s₂) from hcross₂,
          div_self (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (W_phi_mem_T hw_T ϕ₂ _)]; norm_num)),
          Complex.log_one, mul_zero, Complex.zero_re]
      have hg₂_s₁ : g₂ s₁ = ϕ₁ (t0 j + s₁) - ϕ₂ (t0 j + s₁) := by
        have hcross₁ := (hs_phi_spec ϕ₁ hϕ₁ hbd₁ j).2.2.2.2 ζ_m hζ_m θ₀ hθ₀_Icc hζ_eq.symm
        dsimp only [g₂]
        rw [show A.F_rc ζ_m θ₀ (angleParam (s₁ : ℂ)) ξ₀ = W_phi w_ext ϕ₁ (t0 j + s₁) from hcross₁]
        have hw_ne : w_ext (Complex.exp (Complex.I * ((t0 j + s₁ : ℝ) : ℂ))) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (hw_T _ (exp_I_mul_mem_T _))]; norm_num)
        have hdiv : W_phi w_ext ϕ₂ (t0 j + s₁) / W_phi w_ext ϕ₁ (t0 j + s₁) =
            Complex.exp (Complex.I * ((ϕ₁ (t0 j + s₁) - ϕ₂ (t0 j + s₁) : ℝ) : ℂ)) := by
          dsimp only [W_phi]; field_simp [hw_ne, Complex.exp_ne_zero]
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hdiff_lt : |ϕ₁ (t0 j + s₁) - ϕ₂ (t0 j + s₁)| < Real.pi := by
          have h1 := hbd₁ (t0 j + s₁); have h2 := hbd₂ (t0 j + s₁)
          have h3 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη1
          have := abs_sub (ϕ₁ (t0 j + s₁)) (ϕ₂ (t0 j + s₁))
          linarith [Real.pi_gt_three]
        rw [hdiv, show Complex.I * ((ϕ₁ (t0 j + s₁) - ϕ₂ (t0 j + s₁) : ℝ) : ℂ) =
          ((ϕ₁ (t0 j + s₁) - ϕ₂ (t0 j + s₁) : ℝ) : ℂ) * Complex.I by ring,
          Complex.log_exp (by simp; linarith [(abs_lt.mp hdiff_lt).1])
            (by simp; linarith [(abs_lt.mp hdiff_lt).2])]
        simp [mul_assoc, Complex.I_mul_I]
      have hmvt : (A.c_65 / 4) * |s₂ - s₁| ≤ |g₂ s₂ - g₂ s₁| := by
        rcases le_total s₁ s₂ with hle | hge
        · by_cases he : s₁ = s₂
          · rw [he]; simp
          · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g₂ (deriv g₂) (lt_of_le_of_ne hle he)
              (fun x hx => (hcr₂ x ⟨hs₁_I.1.trans hx.1, hx.2.trans hs₂_I.2⟩).2.1.continuousAt.continuousWithinAt)
              (fun x hx => (hcr₂ x ⟨hs₁_I.1.trans hx.1.le, hx.2.le.trans hs₂_I.2⟩).2.1.hasDerivAt)
            have hder_lo := (hcr₂ c ⟨hs₁_I.1.trans hc.1.le, hc.2.le.trans hs₂_I.2⟩).2.2.1
            have hsub : g₂ s₂ - g₂ s₁ = deriv g₂ c * (s₂ - s₁) := by
              field_simp [(sub_pos.mpr (lt_of_le_of_ne hle he)).ne'] at hce; linarith
            rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hle he)),
              abs_of_pos (lt_of_lt_of_le (by linarith [A.hc_65]) hder_lo)]
            exact mul_le_mul_of_nonneg_right hder_lo (sub_pos.mpr (lt_of_le_of_ne hle he)).le
        · by_cases he : s₂ = s₁
          · rw [he]; simp
          · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g₂ (deriv g₂) (lt_of_le_of_ne hge he)
              (fun x hx => (hcr₂ x ⟨hs₂_I.1.trans hx.1, hx.2.trans hs₁_I.2⟩).2.1.continuousAt.continuousWithinAt)
              (fun x hx => (hcr₂ x ⟨hs₂_I.1.trans hx.1.le, hx.2.le.trans hs₁_I.2⟩).2.1.hasDerivAt)
            have hder_lo := (hcr₂ c ⟨hs₂_I.1.trans hc.1.le, hc.2.le.trans hs₁_I.2⟩).2.2.1
            have hsub : g₂ s₁ - g₂ s₂ = deriv g₂ c * (s₁ - s₂) := by
              field_simp [(sub_pos.mpr (lt_of_le_of_ne hge he)).ne'] at hce; linarith
            rw [abs_sub_comm (g₂ s₂), abs_sub_comm s₂, hsub, abs_mul,
              abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hge he)),
              abs_of_pos (lt_of_lt_of_le (by linarith [A.hc_65]) hder_lo)]
            exact mul_le_mul_of_nonneg_right hder_lo (sub_pos.mpr (lt_of_le_of_ne hge he)).le
      have hdiff_s : |t_phi ϕ₁ j - t_phi ϕ₂ j| = |s₂ - s₁| := by
        dsimp only [t_phi]; rw [show t0 j + s₁ - (t0 j + s₂) = -(s₂ - s₁) by ring, abs_neg]
      rw [hg₂_s₂, hg₂_s₁, zero_sub, abs_neg] at hmvt
      rw [hdiff_s]
      have h1 := hmvt.trans (hM (t0 j + s₁))
      rw [show (4 / A.c_65) * M = M / (A.c_65 / 4) by ring, le_div_iff₀ (by linarith [A.hc_65])]
      linarith
    hconj_phi := fun ϕ hϕ hbd hodd j => by
      let k := conj_perm j
      have htk_eq : Complex.exp (Complex.I * (t0 k : ℂ)) = Complex.exp (Complex.I * ((-t0 j : ℝ) : ℂ)) := by
        have hk_f : k = conj_f j := rfl
        rw [hk_f, hconj_t0 j, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      obtain ⟨ζ₁, hζ₁, θ₁, hζ₁_eq, hmarg₁⟩ := P.hmargin _ (exp_I_mul_mem_T (t0 j))
      obtain ⟨ζ₂, hζ₂, θ₂, hζ₂_eq, hmarg₂⟩ := P.hmargin _ (exp_I_mul_mem_T (t0 k))
      have hθ₁ : θ₁ ∈ Icc (-A.r_arc) A.r_arc := hmarg₁ ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
      have hθ₂ : θ₂ ∈ Icc (-A.r_arc) A.r_arc := hmarg₂ ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
      have H₀ : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t0 j : ℂ))) 0)
          (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) (a0 j) := by
        have := ha0_center j; unfold IsCenter at this
        simpa only [W_phi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using this
      have hcj := cusp_transport_conj A hζ₁ hζ₂ hθ₁ hθ₂
        ((hs_phi_spec ϕ hϕ hbd j).1.trans (hη_step.trans (min_le_left _ _)))
        hζ₁_eq.symm (by rw [← htk_eq]; exact hζ₂_eq.symm) H₀
      have hW_conj : conj (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) = w_ext (Complex.exp (Complex.I * (t0 k : ℂ))) := by
        rw [← hw_sym _ (exp_I_mul_mem_T (t0 j)), ← Complex.exp_conj,
          show conj (Complex.I * (t0 j : ℂ)) = Complex.I * ((-t0 j : ℝ) : ℂ) by simp [Complex.conj_I], ← htk_eq]
      have hper_k : W_phi w_ext ϕ (t0 k + (-s_phi ϕ j)) = conj (W_phi w_ext ϕ (t0 j + s_phi ϕ j)) := by
        have he_k : Complex.exp (Complex.I * ((t0 k + -s_phi ϕ j : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((-(t0 j + s_phi ϕ j) : ℝ) : ℂ)) := by
          rw [show Complex.I * ((t0 k + -s_phi ϕ j : ℝ) : ℂ) = Complex.I * (t0 k : ℂ) + Complex.I * ((-s_phi ϕ j : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add, htk_eq, ← Complex.exp_add]; congr 1; push_cast; ring
        have hϕ_eq : ϕ (t0 k + -s_phi ϕ j) = ϕ (-(t0 j + s_phi ϕ j)) := by
          obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he_k
          have hdiff : t0 k + -s_phi ϕ j = -(t0 j + s_phi ϕ j) + (m : ℝ) * (2 * Real.pi) := by
            have him := congrArg Complex.im (show Complex.I * ((t0 k + -s_phi ϕ j : ℝ) : ℂ) =
              Complex.I * ((-(t0 j + s_phi ϕ j) : ℝ) : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
                rw [hm]; push_cast; ring)
            simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him; linarith
          rw [hdiff]; exact hϕ.1.int_mul m _
        rw [← W_phi_neg_of_odd hw_sym hodd (t0 j + s_phi ϕ j)]
        dsimp only [W_phi]; rw [he_k, hϕ_eq]
      have hcross_neg : A.F_rc ζ₂ θ₂ (angleParam ((-s_phi ϕ j : ℝ) : ℂ))
          (w_ext (Complex.exp (Complex.I * (t0 k : ℂ)))) = W_phi w_ext ϕ (t0 k + (-s_phi ϕ j)) := by
        rw [← hW_conj, hcj, (hs_phi_spec ϕ hϕ hbd j).2.2.2.2 ζ₁ hζ₁ θ₁ hθ₁ hζ₁_eq.symm, hper_k]
      have hcross_k := (hs_phi_spec ϕ hϕ hbd k).2.2.2.2 ζ₂ hζ₂ θ₂ hθ₂ hζ₂_eq.symm
      have hgap_k : ‖W_phi w_ext ϕ (t0 k) - w_ext (Complex.exp (Complex.I * (t0 k : ℂ)))‖ ≤ P.δ_gap :=
        (norm_W_phi_sub_w_ext hw_T ϕ (t0 k)).trans ((hbd (t0 k)).trans (hη_sq_lim.trans (min_le_left _ _)))
      have hs_eq : s_phi ϕ k = -s_phi ϕ j :=
        crossing_unique_mod_two_pi A P hr₁_lt hR hw_d hw_T hϕ hζ₂ hζ₂_eq.symm hmarg₂
          (hw_T _ (exp_I_mul_mem_T (t0 k))) hgap_k
          (by linarith [(hs_phi_spec ϕ hϕ hbd k).1, hη_step.trans (min_le_right _ _), P.hr_arc_c])
          (by rw [abs_neg]; linarith [(hs_phi_spec ϕ hϕ hbd j).1, hη_step.trans (min_le_right _ _), P.hr_arc_c])
          hcross_k hcross_neg
      dsimp only [t_phi]; rw [hs_eq]
      have hk_f : k = conj_f j := rfl
      rw [show Complex.I * ((t0 k + -s_phi ϕ j : ℝ) : ℂ) = Complex.I * (t0 k : ℂ) + Complex.I * ((-s_phi ϕ j : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, hk_f, hconj_t0 j, show Complex.I * ((t0 j + s_phi ϕ j : ℝ) : ℂ) =
          Complex.I * (t0 j : ℂ) + Complex.I * (s_phi ϕ j : ℂ) by push_cast; ring, Complex.exp_add, map_mul]
      congr 1; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    hcomplete := fun ϕ hϕ hbd t a hcen => by
      by_cases ha_sm : a ≤ Real.exp 1 * η
      · exact Or.inr ha_sm
      · push Not at ha_sm
        have ha_gt : η < a := lt_of_le_of_lt (by nlinarith [Real.add_one_le_exp (1 : ℝ), hη]) ha_sm
        obtain ⟨ζ_m, hζ_m, θ_t, hζ_t, hmarg⟩ := P.hmargin _ (exp_I_mul_mem_T t)
        have hθ_t : θ_t ∈ Icc (-A.r_arc) A.r_arc := hmarg ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
        have hgap0 : ‖W_phi w_ext (fun _ => 0) t - W_phi w_ext ϕ t‖ ≤ Real.sqrt η := by
          rw [show W_phi w_ext (fun _ => 0) t = w_ext (Complex.exp (Complex.I * (t : ℂ))) by simp [W_phi],
            norm_sub_rev]
          exact (norm_W_phi_sub_w_ext hw_T ϕ t).trans (hbd t)
        have hcr0 := crossing_exists_unique A P hr₁_lt hR hw_d hw_T (zero_isAllowedPhase P.hκ₀.le)
          hζ_m hζ_t.symm hmarg (mem_sphere_zero_iff_norm.mpr hcen.1)
          (hgap0.trans (hη_sq_lim.trans (min_le_left _ _)))
        obtain ⟨s, hs_I, hcross0, hs_bd⟩ := hcr0.2.2 (hgap0.trans (hη_sq_lim.trans ((min_le_right _ _).trans (by
          have := A.hc_65; have := P.hr_arc_c; gcongr; linarith))))
        have hs_disp : |s| ≤ (2 * Real.pi / A.c_65) * Real.sqrt η :=
          hs_bd.trans (mul_le_mul_of_nonneg_left hgap0 (by have := A.hc_65; positivity))
        have hs_s2 : |s| ≤ A.s₂ / 2 := hs_disp.trans (hη_step.trans (min_le_left _ _))
        have hs_r : |s| ≤ P.r_arc_c := by linarith [hs_disp, hη_step.trans (min_le_right _ _), P.hr_arc_c]
        obtain ⟨_, a', hcusp0, hlog0⟩ := transport_cusp C hp hsep hc (A.hF_rc ζ_m hζ_m θ_t hθ_t) A.hH_max
          (exp_I_mul_mem_T t) (by rw [← hζ_t]; exact A.hG_rc ζ_m hζ_m θ_t hθ_t)
          (A.hh_bij_rc ζ_m hζ_m θ_t hθ_t) (by rw [← hζ_t]; exact A.hh_comm_rc ζ_m hζ_m θ_t hθ_t)
          (fun ζ' hζ' => (A.hhoroball ζ' hζ').2.1) hcen hs_s2
        rw [show Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
          Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring] at hcusp0
        dsimp only at hcross0; rw [hcross0] at hcusp0
        have hlog_le1 : |Real.log (a' / a)| ≤ 1 := by
          have harg : A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a) ≤ (Real.exp 1 * K_tr) / η := by
            calc A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / (2 * a)
                = (A.K₂ * Real.sqrt (1 + 4 * A.H_max ^ 2) / 2) / a := by ring
              _ ≤ K_tr / a := div_le_div_of_nonneg_right (le_max_left _ _) (hη.trans ha_gt).le
              _ ≤ K_tr / η := div_le_div_of_nonneg_left (by linarith) hη ha_gt.le
              _ ≤ (Real.exp 1 * K_tr) / η := div_le_div_of_nonneg_right (by nlinarith [Real.add_one_le_exp (1 : ℝ), hK_tr_ge1]) hη.le
          have hlog_pos : 0 ≤ Real.log ((Real.exp 1 * K_tr) / η) :=
            Real.log_nonneg (by rw [one_le_div hη]; nlinarith [Real.add_one_le_exp (1 : ℝ), hK_tr_ge1])
          calc |Real.log (a' / a)| ≤ C_tr * |s| * Real.log ((Real.exp 1 * K_tr) / η) :=
                hlog0.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by
                  have := A.hK₂; have := hη.trans ha_gt; positivity) harg) (by positivity))
            _ ≤ (C_tr * (2 * Real.pi / A.c_65)) * Real.sqrt η * Real.log ((Real.exp 1 * K_tr) / η) := by
                have := mul_le_mul_of_nonneg_left hs_disp hC_tr.le
                have := mul_le_mul_of_nonneg_right this hlog_pos; linarith
            _ ≤ 1 := hη_l1' η hη (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        have ha_le_ea' : a ≤ Real.exp 1 * a' := by
          have := Real.exp_le_exp.mpr (show -1 ≤ Real.log (a' / a) by linarith [(abs_le.mp hlog_le1).1])
          rw [Real.exp_log (div_pos hcusp0.2.1 (hη.trans ha_gt)), le_div_iff₀ (hη.trans ha_gt)] at this
          have := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
          exact this
        by_cases ha'_lt : a' < η
        · exact Or.inr (ha_le_ea'.trans (by nlinarith [Real.exp_pos 1]))
        · push Not at ha'_lt
          let r : ℝ := (t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
          have h2p : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
          have hr_I : r ∈ Ico (0 : ℝ) (2 * Real.pi) :=
            ⟨by linarith [(le_div_iff₀ h2p).mp (Int.floor_le ((t + s) / (2 * Real.pi)))],
             by linarith [(div_lt_iff₀ h2p).mp (Int.lt_floor_add_one ((t + s) / (2 * Real.pi)))]⟩
          have hr_exp : Complex.exp (Complex.I * (r : ℂ)) = Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) := by
            dsimp only [r]
            rw [show Complex.I * (((t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
              Complex.I * ((t + s : ℝ) : ℂ) + ((-⌊(t + s) / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          have hr_cen : IsCenter C w_ext (fun _ => 0) r a' := by
            unfold IsCenter; simpa [W_phi, hr_exp] using hcusp0
          have hr_in : r ∈ F_ret := hS_ret_fin.mem_toFinset.mpr ⟨hr_I, a', hr_cen, ha'_lt⟩
          let j := e_ret.symm ⟨r, hr_in⟩
          have ht0_j : t0 j = r := by dsimp only [t0, j]; simp
          have ha0_j : a0 j = a' := by
            have h1 := ha0_center j; rw [ht0_j] at h1
            exact IsPrimitiveCusp.unique_height h1 hr_cen
          have hθ_j_Icc : θ_t + s ∈ Icc (-A.r_arc) A.r_arc :=
            hmarg ⟨by linarith [P.hr_arc_le_rm, (abs_le.mp hs_r).1], by linarith [P.hr_arc_le_rm, (abs_le.mp hs_r).2]⟩
          have hθ_j_eq : Complex.exp (Complex.I * (t0 j : ℂ)) = ζ_m * Complex.exp (Complex.I * ((θ_t + s : ℝ) : ℂ)) := by
            rw [ht0_j, hr_exp, show Complex.I * ((t + s : ℝ) : ℂ) = Complex.I * (t : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
              Complex.exp_add, ← hζ_t, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          have hback := hrecenter_back (zero_isAllowedPhase P.hκ₀.le) hcen hs_r hs_s2 hζ_m hmarg hζ_t.symm hcross0
          have hW_r : W_phi w_ext (fun _ => 0) (t + s) = w_ext (Complex.exp (Complex.I * (t0 j : ℂ))) := by
            simp [W_phi, ht0_j, hr_exp]
          have hW_t : W_phi w_ext ϕ t = W_phi w_ext ϕ (t0 j + (-s)) := by
            have he_t : Complex.exp (Complex.I * ((t0 j + -s : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
              rw [ht0_j, show Complex.I * ((r + -s : ℝ) : ℂ) = Complex.I * (r : ℂ) + -(Complex.I * (s : ℂ)) by push_cast; ring,
                Complex.exp_add, hr_exp, show Complex.I * ((t + s : ℝ) : ℂ) = Complex.I * (t : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
                Complex.exp_add, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
            have hϕ_t : ϕ (t0 j + -s) = ϕ t := by
              obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he_t
              have hdiff : t0 j + -s = t + (m : ℝ) * (2 * Real.pi) := by
                have him := congrArg Complex.im (show Complex.I * ((t0 j + -s : ℝ) : ℂ) =
                  Complex.I * (t : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
                    rw [show Complex.I * ((t0 j + -s : ℝ) : ℂ) = Complex.I * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
                      exact hm]; push_cast; ring)
                simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
                  Complex.add_im, zero_mul, one_mul, zero_add, mul_zero, mul_one, add_zero] at him; linarith
              rw [hdiff]; exact hϕ.1.int_mul m t
            dsimp only [W_phi]; rw [he_t, hϕ_t]
          have hcross_back : A.F_rc ζ_m (θ_t + s) (angleParam ((-s : ℝ) : ℂ))
              (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) = W_phi w_ext ϕ (t0 j + (-s)) := by
            rw [← hW_r, hback, hW_t]
          have hcross_j := (hs_phi_spec ϕ hϕ hbd j).2.2.2.2 ζ_m hζ_m (θ_t + s) hθ_j_Icc hθ_j_eq
          have hgap_j : ‖W_phi w_ext ϕ (t0 j) - w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))‖ ≤ P.δ_gap :=
            (norm_W_phi_sub_w_ext hw_T ϕ (t0 j)).trans ((hbd (t0 j)).trans (hη_sq_lim.trans (min_le_left _ _)))
          have hs_eq : s_phi ϕ j = -s := by
            obtain ⟨ζ_j, hζ_j, θ_j, hζ_j_eq, hmarg_j⟩ := P.hmargin _ (exp_I_mul_mem_T (t0 j))
            have hθ_j_I : θ_j ∈ Icc (-A.r_arc) A.r_arc := hmarg_j ⟨by linarith [P.hr_m], by linarith [P.hr_m]⟩
            have hcross_j' := (hs_phi_spec ϕ hϕ hbd j).2.2.2.2 ζ_j hζ_j θ_j hθ_j_I hζ_j_eq.symm
            have hcross_back' : A.F_rc ζ_j θ_j (angleParam ((-s : ℝ) : ℂ))
                (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) = W_phi w_ext ϕ (t0 j + (-s)) := by
              have H₀_j : IsPrimitiveCusp (C.π (Complex.exp (Complex.I * (t0 j : ℂ))) 0)
                  (w_ext (Complex.exp (Complex.I * (t0 j : ℂ)))) (a0 j) := by
                have := ha0_center j; unfold IsCenter at this
                simpa only [W_phi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using this
              rw [cusp_transport_chart_indep A hζ_j hζ_m hθ_j_I hθ_j_Icc (by rwa [abs_neg]) hζ_j_eq.symm hθ_j_eq H₀_j]
              exact hcross_back
            exact crossing_unique_mod_two_pi A P hr₁_lt hR hw_d hw_T hϕ hζ_j hζ_j_eq.symm hmarg_j
              (hw_T _ (exp_I_mul_mem_T (t0 j))) hgap_j
              (by linarith [(hs_phi_spec ϕ hϕ hbd j).1, hη_step.trans (min_le_right _ _), P.hr_arc_c])
              (by rw [abs_neg]; exact hs_r) hcross_j' hcross_back'
          refine Or.inl ⟨j, ?_, by rwa [ha0_j]⟩
          dsimp only [t_phi]; rw [hs_eq, ht0_j]
          rw [show Complex.I * ((r + -s : ℝ) : ℂ) = Complex.I * (r : ℂ) + -(Complex.I * (s : ℂ)) by push_cast; ring,
            Complex.exp_add, hr_exp, show Complex.I * ((t + s : ℝ) : ℂ) = Complex.I * (t : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
            Complex.exp_add, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    c_sep_T := c_sep_T
    C_sum0 := C_sum0
    C_sum1 := C_sum1
    C_sum2 := C_sum2
    L_B := L_B
    C_B := C_B
    c_D := c_D
    C_84 := C_84
    hc_sep_T := hc_sep_T
    hC_sum0 := hC_sum0
    hC_sum1 := hC_sum1
    hC_sum2 := hC_sum2
    hL_B := hL_B
    hC_B := hC_B
    hc_D := hc_D
    hC_84 := hC_84
    hsep_T := ht_phi_sep
    hsum0 := (hsh (fun _ => 0) (zero_isAllowedPhase P.hκ₀.le) (fun _ => by simp [Real.sqrt_nonneg])).1
    hsum2 := fun ϕ hϕ hbd t => (hsh ϕ hϕ hbd).2.1 t
    hsum1 := fun ϕ hϕ hbd t => ((hsh ϕ hϕ hbd).2.2.1 t).trans (by
      have := hη_log2; dsimp only [C_sum1]
      have hnn : 0 ≤ 48 * (A.H_max ^ ((1 : ℝ) / 4) + 1) +
        16 / c_sep_T * (1 + Real.log (Real.pi / c_sep_T + 2)) + 16 / c_sep_T := by
        have := Real.log_nonneg (show 1 ≤ Real.pi / c_sep_T + 2 by linarith [div_pos Real.pi_pos hc_sep_T])
        have := A.hH_max; positivity
      nlinarith)
    hB_bounds := fun ϕ hϕ hbd => by
      have hs := hsh ϕ hϕ hbd
      have hB_eq : ∀ t, η + ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t (t_phi ϕ j)) ^ 2 ≤
          C_B * η ^ ((3 : ℝ) / 4) := fun t => by
        have hℓ_le_q : ∀ j, ℓ j ≤ A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := fun j => by
          change η * Real.sqrt (T_val j) ≤ _
          have h1 : Real.sqrt (T_val j) ≤ (A.H_max / η) ^ ((1 : ℝ) / 4) := by
            have hT_hi : T_val j ≤ Real.sqrt (A.H_max / η) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ha0_le j) hη.le)
            have h1 : Real.sqrt (Real.sqrt (A.H_max / η)) = (A.H_max / η) ^ ((1 : ℝ) / 4) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg A.hH_max.le hη.le)]; norm_num
            exact (Real.sqrt_le_sqrt hT_hi).trans_eq h1
          calc η * Real.sqrt (T_val j) ≤ η * (A.H_max / η) ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left h1 hη.le
            _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
                rw [Real.div_rpow A.hH_max.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le]
                have hpow : η * η ^ (-((1 : ℝ) / 4)) = η ^ ((3 : ℝ) / 4) := by
                  calc η * η ^ (-((1 : ℝ) / 4)) = η ^ (1 : ℝ) * η ^ (-((1 : ℝ) / 4)) := by rw [Real.rpow_one]
                    _ = η ^ ((1 : ℝ) + -((1 : ℝ) / 4)) := (Real.rpow_add hη _ _).symm
                    _ = η ^ ((3 : ℝ) / 4) := by norm_num
                calc η * (A.H_max ^ ((1 : ℝ) / 4) * η ^ (-((1 : ℝ) / 4)))
                    = A.H_max ^ ((1 : ℝ) / 4) * (η * η ^ (-((1 : ℝ) / 4))) := by ring
                  _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by rw [hpow]
        have hℓ_le_1 : ∀ j, ℓ j ≤ 1 := fun j => (hℓ_le_q j).trans hη_H
        have hsum_le : ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t (t_phi ϕ j)) ^ 2 ≤
            ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist t (t_phi ϕ j)) :=
          Finset.sum_le_sum fun j _ => by
            have hℓp : 0 < ℓ j := by
              change 0 < η * Real.sqrt (T_val j)
              exact mul_pos hη (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (hη.trans_le (ha0_ge j)) hη)))
            have hd_pos : 0 < ℓ j + circDist t (t_phi ϕ j) := by linarith [circDist_nonneg t (t_phi ϕ j)]
            rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
            have h1 : ℓ j ≤ ℓ j + circDist t (t_phi ϕ j) := by linarith [circDist_nonneg t (t_phi ϕ j)]
            calc (ℓ j) ^ 3 * (ℓ j + circDist t (t_phi ϕ j))
                = ((ℓ j) ^ 2 * (ℓ j + circDist t (t_phi ϕ j))) * ℓ j := by ring
              _ ≤ ((ℓ j) ^ 2 * (ℓ j + circDist t (t_phi ϕ j))) * (ℓ j + circDist t (t_phi ϕ j)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) hd_pos.le)
              _ = (ℓ j) ^ 2 * (ℓ j + circDist t (t_phi ϕ j)) ^ 2 := by ring
        have hη_q : η ≤ η ^ ((3 : ℝ) / 4) := by
          conv_lhs => rw [show η = η ^ (1 : ℝ) by simp]
          exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
        have h1 := hs.2.2.1 t
        dsimp only [C_B, C_sum1] at *
        have hnn : 0 ≤ 48 * (A.H_max ^ ((1 : ℝ) / 4) + 1) +
          16 / c_sep_T * (1 + Real.log (Real.pi / c_sep_T + 2)) + 16 / c_sep_T := by
          have := Real.log_nonneg (show 1 ≤ Real.pi / c_sep_T + 2 by linarith [div_pos Real.pi_pos hc_sep_T])
          have := A.hH_max; positivity
        nlinarith [hη_log2]
      have hlip : ∀ t₁ t₂, |(η + ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t₁ (t_phi ϕ j)) ^ 2) -
          (η + ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t₂ (t_phi ϕ j)) ^ 2)| ≤ L_B * circDist t₁ t₂ := by
        intro t₁ t₂
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc |∑ j : Fin n_c, ((ℓ j) ^ 3 / (ℓ j + circDist t₁ (t_phi ϕ j)) ^ 2 -
                (ℓ j) ^ 3 / (ℓ j + circDist t₂ (t_phi ϕ j)) ^ 2)|
            ≤ ∑ j : Fin n_c, |(ℓ j) ^ 3 / (ℓ j + circDist t₁ (t_phi ϕ j)) ^ 2 -
                (ℓ j) ^ 3 / (ℓ j + circDist t₂ (t_phi ϕ j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n_c, 2 * circDist t₁ t₂ *
                ((ℓ j) ^ 2 / (ℓ j + circDist t₁ (t_phi ϕ j)) ^ 2 +
                 (ℓ j) ^ 2 / (ℓ j + circDist t₂ (t_phi ϕ j)) ^ 2) := Finset.sum_le_sum fun j _ => by
              have hℓp : 0 < ℓ j := mul_pos hη (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (hη.trans_le (ha0_ge j)) hη)))
              let d₁ := ℓ j + circDist t₁ (t_phi ϕ j)
              let d₂ := ℓ j + circDist t₂ (t_phi ϕ j)
              have hd₁ : 0 < d₁ := by linarith [circDist_nonneg t₁ (t_phi ϕ j)]
              have hd₂ : 0 < d₂ := by linarith [circDist_nonneg t₂ (t_phi ϕ j)]
              have h1 : (ℓ j) ^ 3 / d₁ ^ 2 - (ℓ j) ^ 3 / d₂ ^ 2 = (ℓ j) ^ 3 * (d₁⁻¹ ^ 2 - d₂⁻¹ ^ 2) := by
                simp only [div_eq_mul_inv, inv_pow]; ring
              rw [h1, abs_mul, abs_of_pos (pow_pos hℓp 3)]
              have habs := abs_inv_sq_sub_inv_sq_le hd₁ hd₂
              have hdiff : |d₂ - d₁| ≤ circDist t₁ t₂ := by
                dsimp only [d₁, d₂]; rw [show ℓ j + circDist t₂ (t_phi ϕ j) - (ℓ j + circDist t₁ (t_phi ϕ j)) =
                  -(circDist t₁ (t_phi ϕ j) - circDist t₂ (t_phi ϕ j)) by ring, abs_neg]
                exact circDist_lipschitz (t_phi ϕ j) t₁ t₂
              have hℓ3 : (ℓ j) ^ 3 * (d₁⁻¹ ^ 3 + d₂⁻¹ ^ 3) ≤ (ℓ j) ^ 2 / d₁ ^ 2 + (ℓ j) ^ 2 / d₂ ^ 2 := by
                have hc_aux : ∀ d : ℝ, 0 < d → ℓ j ≤ d → (ℓ j) ^ 3 * d⁻¹ ^ 3 ≤ (ℓ j) ^ 2 / d ^ 2 := fun d hd hle => by
                  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hd 3) (pow_pos hd 2)]
                  calc (ℓ j) ^ 3 * d ^ 2 = ((ℓ j) ^ 2 * d ^ 2) * ℓ j := by ring
                    _ ≤ ((ℓ j) ^ 2 * d ^ 2) * d := mul_le_mul_of_nonneg_left hle (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                    _ = (ℓ j) ^ 2 * d ^ 3 := by ring
                have hc1 := hc_aux d₁ hd₁ (by linarith [circDist_nonneg t₁ (t_phi ϕ j)])
                have hc2 := hc_aux d₂ hd₂ (by linarith [circDist_nonneg t₂ (t_phi ϕ j)])
                rw [mul_add]; exact add_le_add hc1 hc2
              calc (ℓ j) ^ 3 * |d₁⁻¹ ^ 2 - d₂⁻¹ ^ 2|
                  ≤ (ℓ j) ^ 3 * (2 * |d₂ - d₁| * (d₁⁻¹ ^ 3 + d₂⁻¹ ^ 3)) :=
                    mul_le_mul_of_nonneg_left habs (by positivity)
                _ ≤ (ℓ j) ^ 3 * (2 * circDist t₁ t₂ * (d₁⁻¹ ^ 3 + d₂⁻¹ ^ 3)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity)) (by positivity)
                _ = 2 * circDist t₁ t₂ * ((ℓ j) ^ 3 * (d₁⁻¹ ^ 3 + d₂⁻¹ ^ 3)) := by ring
                _ ≤ 2 * circDist t₁ t₂ * ((ℓ j) ^ 2 / d₁ ^ 2 + (ℓ j) ^ 2 / d₂ ^ 2) :=
                    mul_le_mul_of_nonneg_left hℓ3 (by positivity [circDist_nonneg t₁ t₂])
          _ = 2 * circDist t₁ t₂ * (∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist t₁ (t_phi ϕ j)) ^ 2 +
                ∑ j : Fin n_c, (ℓ j) ^ 2 / (ℓ j + circDist t₂ (t_phi ϕ j)) ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ 2 * circDist t₁ t₂ * (C_sum2 + C_sum2) :=
              mul_le_mul_of_nonneg_left (add_le_add (hs.2.1 t₁) (hs.2.1 t₂)) (by positivity [circDist_nonneg t₁ t₂])
          _ = L_B * circDist t₁ t₂ := by dsimp only [L_B]; ring
      refine ⟨fun t => ⟨by
          have : 0 ≤ ∑ j : Fin n_c, (ℓ j) ^ 3 / (ℓ j + circDist t (t_phi ϕ j)) ^ 2 :=
            Finset.sum_nonneg fun j _ => by positivity
          linarith, hB_eq t⟩,
        fun t j => by
          have hBk : η + ∑ i : Fin n_c, (ℓ i) ^ 3 / (ℓ i + circDist (t_phi ϕ j) (t_phi ϕ i)) ^ 2 ≤ C_k * ℓ j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hself : (ℓ j) ^ 3 / (ℓ j + circDist (t_phi ϕ j) (t_phi ϕ j)) ^ 2 = ℓ j := by
              have hℓp : 0 < ℓ j := mul_pos hη (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (hη.trans_le (ha0_ge j)) hη)))
              rw [circDist_self, add_zero]; field_simp [hℓp.ne']
            rw [hself]; dsimp only [C_k]; linarith [hs.2.2.2.1 j]
          have h1 := (abs_le.mp (hlip t (t_phi ϕ j))).2
          have hM : 0 < max C_k L_B := lt_of_lt_of_le hL_B (le_max_right _ _)
          dsimp only [c_D]; rw [inv_mul_le_iff₀ hM]
          have h2 : C_k * ℓ j + L_B * circDist t (t_phi ϕ j) ≤ max C_k L_B * (ℓ j + circDist t (t_phi ϕ j)) := by
            nlinarith [le_max_left C_k L_B, le_max_right C_k L_B, circDist_nonneg t (t_phi ϕ j),
              show 0 ≤ ℓ j by positivity [mul_pos hη (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (hη.trans_le (ha0_ge j)) hη)))]]
          linarith,
        hlip⟩
    hlog_int := fun ϕ hϕ hbd s => (hsh ϕ hϕ hbd).2.2.2.2 s
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Boundary12
