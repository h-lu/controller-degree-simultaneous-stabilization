module

public import Boundary12.InverseBranch
public import Boundary12.SlowSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 7.2 (eq. 7.2): local `c / ε` controller degree lower bound for
perturbations of unrestricted degree around a critical separated family. -/

@[expose] public section
noncomputable section
open Metric Set Filter MeasureTheory DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs ControllerArea
open scoped ComplexConjugate ENNReal Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e : ℝ}

private theorem hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => (f w, g w)) (f', g') z := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  exact (hf.prodMk hg).congr_fderiv (ContinuousLinearMap.ext fun c => by apply Prod.ext <;> simp)

private theorem hasDerivAt_pi_param {f : ℂ → Param p} {f' : Param p} {z : ℂ}
    (h : ∀ k : Fin (1 + 2 * p), HasDerivAt (fun w => f w k) (f' k) z) :
    HasDerivAt f f' z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f (ContinuousLinearMap.pi fun k => ContinuousLinearMap.toSpanSingleton ℂ (f' k)) z :=
    hasFDerivAt_pi.mpr fun k => (h k).hasFDerivAt
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun c => by ext k; simp)

/-! ### 1. Algebraic and measure-theoretic helpers for §7.2 -/

/-- Exact projective determinant identity & scale invariance for `controllerSpeed`. -/
private theorem controllerSpeed_affine_lower {u_pair : PairR} {w_fn c_fn : ℂ → ℂ × ℂ}
    {f : ℂ → ℂ} {z : ℂ} {B_num B_den : ℝ}
    (hB_den : 0 < B_den)
    (hw_d : DifferentiableAt ℂ w_fn z) (hc_d : DifferentiableAt ℂ c_fn z)
    (hf_d : DifferentiableAt ℂ f z)
    (hprod_ne : product (w_fn z) (values u_pair z) ≠ 0)
    (hwc : product (w_fn z) (c_fn z) = 1)
    (hev : (fun z' => (product (w_fn z') (values u_pair z'))⁻¹ • values u_pair z') =ᶠ[𝓝 z]
      fun z' => c_fn z' + f z' • (-(w_fn z').2, (w_fn z').1))
    (hf_large : 2 * B_num ≤ ‖deriv f z‖)
    (hrem_bd : ‖det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
        (deriv c_fn z + f z • (-(deriv w_fn z).2, (deriv w_fn z).1))‖ ≤ B_num)
    (hden_bd : ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1‖ ^ 2 +
        ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2‖ ^ 2 ≤ B_den) :
    ‖deriv f z‖ / (2 * B_den) ≤ controllerSpeed u_pair z := by
  let α : ℂ → ℂ := fun z' => (product (w_fn z') (values u_pair z'))⁻¹
  let u_n : ℂ → ℂ × ℂ := fun z' => α z' • values u_pair z'
  have hα_ne : α z ≠ 0 := inv_ne_zero hprod_ne
  have hval_d : DifferentiableAt ℂ (values u_pair) z := (values_diff u_pair).differentiableAt
  have hα_d : DifferentiableAt ℂ α z :=
    ((hw_d.fst.mul hval_d.fst).add (hw_d.snd.mul hval_d.snd)).inv hprod_ne
  have hun_d : HasDerivAt u_n (deriv α z • values u_pair z + α z • deriv (values u_pair) z) z :=
    (hα_d.hasDerivAt.smul hval_d.hasDerivAt).congr_deriv (add_comm _ _)
  have hval_der : deriv (values u_pair) z =
      (atC (Polynomial.derivative u_pair.1) z, atC (Polynomial.derivative u_pair.2) z) := by
    have h1 : HasDerivAt (fun z' => atC u_pair.1 z') (atC (Polynomial.derivative u_pair.1) z) z := by
      simpa [atC, Polynomial.derivative_map, Polynomial.eval_map] using
        (u_pair.1.map (algebraMap ℝ ℂ)).hasDerivAt z
    have h2 : HasDerivAt (fun z' => atC u_pair.2 z') (atC (Polynomial.derivative u_pair.2) z) z := by
      simpa [atC, Polynomial.derivative_map, Polynomial.eval_map] using
        (u_pair.2.map (algebraMap ℝ ℂ)).hasDerivAt z
    exact (hasDerivAt_prodMk h1 h2).deriv
  have hrhs_d : HasDerivAt (fun z' => c_fn z' + f z' • (-(w_fn z').2, (w_fn z').1))
      (deriv c_fn z + (deriv f z • (-(w_fn z).2, (w_fn z).1) +
        f z • (-(deriv w_fn z).2, (deriv w_fn z).1))) z := by
    have hw1_d : HasDerivAt (fun z' => (w_fn z').1) (deriv w_fn z).1 z := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp z hw_d.hasDerivAt.hasFDerivAt).hasDerivAt
    have hw2_d : HasDerivAt (fun z' => -(w_fn z').2) (-(deriv w_fn z).2) z := by
      simpa [Function.comp_def] using
        ((-(ContinuousLinearMap.snd ℂ ℂ ℂ)).hasFDerivAt.comp z hw_d.hasDerivAt.hasFDerivAt).hasDerivAt
    have hb_d : HasDerivAt (fun z' => (-(w_fn z').2, (w_fn z').1))
        (-(deriv w_fn z).2, (deriv w_fn z).1) z := hasDerivAt_prodMk hw2_d hw1_d
    exact hc_d.hasDerivAt.add ((hf_d.hasDerivAt.smul hb_d).congr_deriv (add_comm _ _))
  have hder_eq := (hun_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
  have hval_eq : u_n z = c_fn z + f z • (-(w_fn z).2, (w_fn z).1) := hev.self_of_nhds
  have hspd_eq : controllerSpeed u_pair z =
      ‖det (u_n z) (deriv α z • values u_pair z + α z • deriv (values u_pair) z)‖ /
      (‖(u_n z).1‖ ^ 2 + ‖(u_n z).2‖ ^ 2) := by
    have hdet_s : det (u_n z) (deriv α z • values u_pair z + α z • deriv (values u_pair) z) =
        α z ^ 2 * det (values u_pair z) (deriv (values u_pair) z) := by
      unfold det u_n; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hden_s : ‖(u_n z).1‖ ^ 2 + ‖(u_n z).2‖ ^ 2 =
        ‖α z‖ ^ 2 * (‖(values u_pair z).1‖ ^ 2 + ‖(values u_pair z).2‖ ^ 2) := by
      unfold u_n; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul]; ring
    rw [hdet_s, norm_mul, norm_pow, hden_s, mul_div_mul_left _ _ (pow_pos (norm_pos_iff.mpr hα_ne) 2).ne']
    rw [controllerSpeed, hval_der]; rfl
  rw [hspd_eq, hder_eq, hval_eq]
  have hdet_split : det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
      (deriv c_fn z + (deriv f z • (-(w_fn z).2, (w_fn z).1) +
        f z • (-(deriv w_fn z).2, (deriv w_fn z).1))) =
      deriv f z + det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
        (deriv c_fn z + f z • (-(deriv w_fn z).2, (deriv w_fn z).1)) := by
    unfold product at hwc; unfold det
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination deriv f z * hwc
  rw [hdet_split]
  have hnum_lb : ‖deriv f z‖ / 2 ≤
      ‖deriv f z + det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
        (deriv c_fn z + f z • (-(deriv w_fn z).2, (deriv w_fn z).1))‖ := by
    have htri := norm_sub_norm_le (deriv f z)
      (-(det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
        (deriv c_fn z + f z • (-(deriv w_fn z).2, (deriv w_fn z).1))))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hden_pos : 0 < ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1‖ ^ 2 +
      ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2‖ ^ 2 := by
    have hne : c_fn z + f z • (-(w_fn z).2, (w_fn z).1) ≠ 0 := by
      rw [← hval_eq]; intro h0
      have h1 : product (w_fn z) (u_n z) = 1 := by
        dsimp only [u_n, α]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, product] at hprod_ne ⊢
        field_simp [hprod_ne]
      rw [h0, product] at h1; simp at h1
    by_contra hle; push Not at hle
    have h1 : ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1‖ = 0 := by
      nlinarith [norm_nonneg (c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1,
        norm_nonneg (c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2]
    have h2 : ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2‖ = 0 := by
      nlinarith [norm_nonneg (c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1,
        norm_nonneg (c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2]
    exact hne (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  calc ‖deriv f z‖ / (2 * B_den) = (‖deriv f z‖ / 2) / B_den := by ring
    _ ≤ ‖deriv f z + det (c_fn z + f z • (-(w_fn z).2, (w_fn z).1))
          (deriv c_fn z + f z • (-(deriv w_fn z).2, (deriv w_fn z).1))‖ /
        (‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).1‖ ^ 2 +
          ‖(c_fn z + f z • (-(w_fn z).2, (w_fn z).1)).2‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum_lb hden_pos hden_bd

/-- Finite-basis expansion of `fderiv ℂ L (t, y) (dt, dy)` on `Param p × ℂ`. -/
private theorem fderiv_param_prod_expand {L : Param p × ℂ → ℂ} {t : Param p} {y : ℂ}
    (hL : DifferentiableAt ℂ L (t, y)) (dt : Param p) (dy : ℂ) :
    fderiv ℂ L (t, y) (dt, dy) =
      (∑ k : Fin (1 + 2 * p), dt k * deriv (fun s : ℂ => L (t + (Pi.single k s : Param p), y)) 0) +
      dy * deriv (fun y' : ℂ => L (t, y')) y := by
  have hdt : dt = ∑ k : Fin (1 + 2 * p), dt k • (Pi.single k (1 : ℂ) : Param p) := by
    ext j; simp [Pi.single_apply]
  have hpair : (dt, dy) =
      (∑ k : Fin (1 + 2 * p), dt k • ((Pi.single k (1 : ℂ) : Param p), (0 : ℂ))) +
      dy • ((0 : Param p), (1 : ℂ)) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using hdt
    · simp [Prod.snd_sum]
  conv_lhs => rw [hpair]
  rw [map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]; congr 1
    have hlin : HasDerivAt (fun s : ℂ => (t + (Pi.single k s : Param p), y))
        ((Pi.single k (1 : ℂ) : Param p), (0 : ℂ)) (0 : ℂ) := by
      have h1 : HasDerivAt (fun s : ℂ => t + (Pi.single k s : Param p)) (Pi.single k (1 : ℂ) : Param p) 0 :=
        hasDerivAt_pi_param fun j => by
          simp only [Pi.add_apply, Pi.single_apply]; split_ifs
          · exact ((hasDerivAt_const (0 : ℂ) (t j)).add (hasDerivAt_id (0 : ℂ))).congr_deriv (zero_add _)
          · simpa using hasDerivAt_const (0 : ℂ) (t j)
      exact hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) y)
    have hLd : HasFDerivAt L (fderiv ℂ L (t, y)) (t + (Pi.single k (0 : ℂ) : Param p), y) := by
      rw [show (Pi.single k (0 : ℂ) : Param p) = 0 from Pi.single_zero k, add_zero]
      exact hL.hasFDerivAt
    simpa [Function.comp_def] using ((hLd.comp (0 : ℂ) hlin.hasFDerivAt).hasDerivAt).deriv.symm
  · rw [map_smul, smul_eq_mul]; congr 1
    have hlin : HasDerivAt (fun y' : ℂ => (t, y')) ((0 : Param p), (1 : ℂ)) y :=
      hasDerivAt_prodMk (hasDerivAt_const y t) (hasDerivAt_id y)
    simpa [Function.comp_def] using ((hL.hasFDerivAt.comp y hlin.hasFDerivAt).hasDerivAt).deriv.symm

/-- Reindex good angles from `Ico 0 (2π)` / `Ioc 0 (2π)` (each with bad set of measure `≤ π/2`)
to a set `S ⊆ Ioo (-π) π` of measure `≥ π` (no measurability assumptions on `bad₁, bad₂`). -/
private theorem good_angles_to_Ioo {bad₁ bad₂ : Set ℝ}
    (hb₁ : volume bad₁ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)))
    (hb₂ : volume bad₂ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi))) :
    ∃ S : Set ℝ, S ⊆ Ioo (-Real.pi) Real.pi ∧ ENNReal.ofReal Real.pi ≤ volume S ∧
      ∀ t ∈ S,
        let t' := if 0 < t then t else t + 2 * Real.pi
        t' ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ t' ∉ bad₁ ∧
        t' ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ t' ∉ bad₂ ∧
        Complex.exp ((t : ℂ) * Complex.I) = Complex.exp (Complex.I * (t' : ℂ)) := by
  let B : Set ℝ := bad₁ ∪ bad₂ ∪ {Real.pi}
  let G : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi) \ B
  have hB_le : volume B ≤ ENNReal.ofReal Real.pi := by
    calc volume B ≤ volume (bad₁ ∪ bad₂) + volume ({Real.pi} : Set ℝ) := measure_union_le _ _
      _ ≤ volume bad₁ + volume bad₂ + 0 := add_le_add (measure_union_le _ _) (by simp)
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) +
          ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) := by rw [add_zero]; exact add_le_add hb₁ hb₂
      _ = ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hG_ge : ENNReal.ofReal Real.pi ≤ volume G := by
    classical
  have hcov : Ioo (0 : ℝ) (2 * Real.pi) ⊆ G ∪ B := fun x hx =>
      if h : x ∈ B then Or.inr h else Or.inl ⟨hx, h⟩
    have hsum : ENNReal.ofReal (2 * Real.pi) ≤ volume G + ENNReal.ofReal Real.pi := by
      calc ENNReal.ofReal (2 * Real.pi) = volume (Ioo (0 : ℝ) (2 * Real.pi)) := by
            rw [Real.volume_Ioo]; congr 1; ring
        _ ≤ volume G + volume B := (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ volume G + ENNReal.ofReal Real.pi := add_le_add le_rfl hB_le
    rw [show ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi by
      rw [← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]; congr 1; ring] at hsum
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum
  let G₁ : Set ℝ := G ∩ Ioo (0 : ℝ) Real.pi
  let G₂ : Set ℝ := G ∩ Ioo Real.pi (2 * Real.pi)
  let G₂' : Set ℝ := (· + 2 * Real.pi) ⁻¹' G₂
  let S : Set ℝ := G₁ ∪ G₂'
  have hG_eq : G = G₁ ∪ G₂ := by
    ext x; constructor
    · intro hx
      have hne : x ≠ Real.pi := fun he => hx.2 (Or.inr he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hx.1.1, hlt⟩
      · exact Or.inr ⟨hx, hgt, hx.1.2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hG₂'_sub : G₂' ⊆ Ioo (-Real.pi) 0 := fun x hx =>
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hS_vol : volume S = volume G₁ + volume G₂ := by
    have h1 : S ∩ Ioo (0 : ℝ) Real.pi = G₁ := by
      ext x; constructor
      · rintro ⟨h1 | h2, hp⟩
        · exact h1
        · exact absurd (hG₂'_sub h2).2 (not_lt.mpr hp.1.le)
      · intro hx; exact ⟨Or.inl hx, hx.2⟩
    have h2 : S \ Ioo (0 : ℝ) Real.pi = G₂' := by
      ext x; constructor
      · rintro ⟨h1 | h2, hp⟩
        · exact absurd h1.2 hp
        · exact h2
      · intro hx; exact ⟨Or.inr hx, fun hp => absurd (hG₂'_sub hx).2 (not_lt.mpr hp.1.le)⟩
    have hadd := measure_inter_add_sdiff (μ := volume) S (t := Ioo (0 : ℝ) Real.pi) measurableSet_Ioo
    rw [h1, h2, measure_preimage_add_right volume (2 * Real.pi) G₂] at hadd
    exact hadd.symm
  have hG_vol : volume G ≤ volume G₁ + volume G₂ := hG_eq ▸ measure_union_le G₁ G₂
  refine ⟨S, ?_, hG_ge.trans (hG_vol.trans_eq hS_vol.symm), ?_⟩
  · rintro x (hx | hx)
    · exact ⟨by linarith [hx.2.1, Real.pi_pos], hx.2.2⟩
    · exact ⟨(hG₂'_sub hx).1, by linarith [(hG₂'_sub hx).2, Real.pi_pos]⟩
  · rintro t (ht | ht)
    · have hpos : 0 < t := ht.2.1
      simp only [hpos, ↓reduceIte]
      exact ⟨⟨ht.1.1.1.le, ht.1.1.2⟩, fun h => ht.1.2 (Or.inl (Or.inl h)),
        ⟨ht.1.1.1, ht.1.1.2.le⟩, fun h => ht.1.2 (Or.inl (Or.inr h)), by ring_nf⟩
    · have hneg : ¬ 0 < t := not_lt.mpr (hG₂'_sub ht).2.le
      simp only [hneg, ↓reduceIte]
      refine ⟨⟨ht.1.1.1.le, ht.1.1.2⟩, fun h => ht.1.2 (Or.inl (Or.inl h)),
        ⟨ht.1.1.1, ht.1.1.2.le⟩, fun h => ht.1.2 (Or.inl (Or.inr h)), ?_⟩
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact derivative of `tzOfE ζ · (E ·)` along the curve `z' ↦ (z', E z')`. -/
private theorem hasDerivAt_tzOfE {ζ z : ℂ} {E : ℂ → Fin p → ℂ × ℂ} {R : ℝ}
    (hζ : ζ ≠ 0) (harg : z / ζ ∈ Complex.slitPlane)
    (hE : DifferentiableOn ℂ E (ball 0 R)) (hz : z ∈ ball 0 R) :
    HasDerivAt (fun z' => tzOfE ζ z' (E z'))
      (fun k =>
        if hk : k.val = 0 then -Complex.I / z
        else
          let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
          if (k.val - 1) % 2 = 0 then (deriv (fun z' => E z' i) z).1
          else (deriv (fun z' => E z' i) z).2) z := by
  have hd_E : DifferentiableAt ℂ E z := hE.differentiableAt (isOpen_ball.mem_nhds hz)
  refine hasDerivAt_pi_param fun k => ?_
  unfold tzOfE
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    have h1 : HasDerivAt (fun z' : ℂ => z' / ζ) (1 / ζ) z := (hasDerivAt_id z).div_const ζ
    have h2 := (h1.clog harg).const_mul (-Complex.I)
    have hne_z : z ≠ 0 := fun h0 => by
      rw [h0, zero_div] at harg; simp [Complex.mem_slitPlane_iff] at harg
    exact h2.congr_deriv (by field_simp [hζ, hne_z])
  · simp only [hk, ↓reduceDIte]
    let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
    have hEi : DifferentiableAt ℂ (fun z' => E z' i) z := (differentiableAt_pi.mp hd_E) i
    split_ifs
    · exact hEi.hasDerivAt.fst
    · exact hEi.hasDerivAt.snd

/-- Helper: `tzOfE ζ z 0 = angleParam (angleOf ζ z)`. -/
private theorem tzOfE_zero_eq_angleParam (ζ z : ℂ) :
    tzOfE ζ z (0 : Fin p → ℂ × ℂ) = angleParam (angleOf ζ z) := by
  ext k; unfold tzOfE angleParam angleOf
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceDIte, ↓reduceIte]; split_ifs <;> simp

/-- Helper: for `z = (1 - d) * ζ` with `ζ ∈ T` and `0 < d ≤ 1/2`, `‖Complex.log (z / ζ)‖ ≤ 2 * d`. -/
private theorem norm_log_radial_le {ζ : ℂ} {d : ℝ} (hζ : ζ ∈ T) (hd : 0 < d) (hd_half : d ≤ 1 / 2) :
    let z : ℂ := ((1 - d : ℝ) : ℂ) * ζ
    z / ζ ∈ Complex.slitPlane ∧ ‖Complex.log (z / ζ)‖ ≤ 2 * d := by
  intro z
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; norm_num)
  have hdiv : z / ζ = ((1 - d : ℝ) : ℂ) := mul_div_cancel_right₀ _ hζ_ne
  rw [hdiv]
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)), ?_⟩
  rw [← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))]
  have h1 : 1 - (1 - d)⁻¹ ≤ Real.log (1 - d) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have h2 : (1 - d)⁻¹ - 1 ≤ 2 * d := by
    rw [sub_le_iff_le_add, inv_le_comm₀ (by linarith) (by linarith)]
    rw [show (2 * d + 1)⁻¹ = 1 / (2 * d + 1) from (one_div _).symm]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Build uniform outer radii `R_j > 1` on a tail `j ≥ j₀` for the perturbation sequence. -/
private theorem exists_tail_perturb_radii {W : ℕ → Fin p → Row} {U : ℕ → PairR} {ε : ℕ → ℝ}
    {c₀ : PairR} {i₀ : Fin p}
    (hv : ProperRows e V) (hs : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1)
    (hW_adm : ∀ j, Ambient e (W j)) (hW_work : ∀ j, Works e (W j) (U j))
    (hε_t : Tendsto ε atTop (𝓝 0))
    (hE_bd : ∀ j z, ‖z‖ ≤ 1 → ∀ i, ‖W j i z - rows V i z‖ ≤ ε j) :
    let E_seq : ℕ → ℂ → Fin p → ℂ × ℂ := fun j z i => W j i z - rows V i z
    let f_j : ℕ → ℂ → ℂ := fun j z => det (cCol V c₀ i₀ z (E_seq j z)) (divideColumn (W j i₀) (U j) z)
    ∃ (j₀ : ℕ) (r_av : ℝ), r_av < 1 ∧
      ∀ j : ℕ, j₀ ≤ j → ∃ R_j : ℝ, 1 < R_j ∧
        DifferentiableOn ℂ (E_seq j) (ball 0 R_j) ∧
        (∀ z ∈ ball (0 : ℂ) R_j, E_seq j (conj z) = fun i => (conj (E_seq j z i).1, conj (E_seq j z i).2)) ∧
        DifferentiableOn ℂ (f_j j) (ball 0 R_j) ∧
        (∀ z ∈ ball (0 : ℂ) R_j, f_j j (conj z) = conj (f_j j z)) ∧
        (∀ z, r_av < ‖z‖ → ‖z‖ < R_j → f_j j z ∉ punctureSet V c₀ i₀ z (E_seq j z)) ∧
        (∀ z ∈ ball (0 : ℂ) R_j, (1 / 4 : ℝ) ≤ ‖product (W j i₀ z) (values c₀ z)‖) ∧
        (∀ z ∈ ball (0 : ℂ) R_j, product (W j i₀ z) (values (U j) z) ≠ 0) := by
  intro E_seq f_j
  -- Uniform bounds on `values c₀` and `rows V` on `E`.
  obtain ⟨M_c0, hM_c0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (values_cont c₀).continuousOn
  have hM_c0_nn : 0 ≤ M_c0 := (norm_nonneg _).trans (hM_c0 0 (mem_closedBall_self zero_le_one))
  have hV_bd_ex : ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ i, ∀ z ∈ E, ‖rows V i z‖ ≤ M_V := by
    have h := fun i : Fin p => (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (values_cont (V i)).continuousOn
    choose M hM using h
    let M_V : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => max 0 (M i))
    exact ⟨M_V, (le_max_left 0 (M i₀)).trans (Finset.le_sup' (fun i => max 0 (M i)) (Finset.mem_univ i₀)),
      fun i z hz => (hM i z hz).trans ((le_max_right _ _).trans (Finset.le_sup' (fun i => max 0 (M i)) (Finset.mem_univ i)))⟩
  obtain ⟨M_V, hM_V_nn, hM_V⟩ := hV_bd_ex
  -- Uniform separation of `det (rows V i₀ z) (rows V k z)` near `T`.
  have hdet_near : ∃ (r_av δ_det : ℝ), 0 < r_av ∧ r_av < 1 ∧ 0 < δ_det ∧
      ∀ k : Fin p, k ≠ i₀ → ∀ z : ℂ, r_av ≤ ‖z‖ → ‖z‖ ≤ 1 →
        δ_det ≤ ‖det (rows V i₀ z) (rows V k z)‖ := by
    have heach : ∀ k : {k : Fin p // k ≠ i₀}, ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧
        ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → δ ≤ ‖det (rows V i₀ z) (rows V k.1 z)‖ := fun k => by
      have hcont : Continuous (fun z : ℂ => ‖det (rows V i₀ z) (rows V k.1 z)‖) := by
        have h1 := values_cont (V i₀); have h2 := values_cont (V k.1)
        exact ((h1.fst.mul h2.snd).sub (h1.snd.mul h2.fst)).norm
      obtain ⟨ζ_min, hζ_min, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
        ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ hcont.continuousOn
      have hpos : 0 < ‖det (rows V i₀ ζ_min) (rows V k.1 ζ_min)‖ :=
        norm_pos_iff.mpr (hs i₀ k.1 k.2.symm ζ_min (mem_sphere_zero_iff_norm.mp hζ_min))
      let δ_half : ℝ := ‖det (rows V i₀ ζ_min) (rows V k.1 ζ_min)‖ / 2
      have hsub_open : sphere (0 : ℂ) 1 ⊆ {z : ℂ | δ_half < ‖det (rows V i₀ z) (rows V k.1 z)‖} := by
        intro ζ hζ
        have hm : ‖det (rows V i₀ ζ_min) (rows V k.1 ζ_min)‖ ≤ ‖det (rows V i₀ ζ) (rows V k.1 ζ)‖ := hmin hζ
        change δ_half < _; dsimp only [δ_half]; linarith only [hm, hpos]
      obtain ⟨t, ht, ht_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
        (isOpen_lt (continuous_const (y := δ_half)) hcont) hsub_open
      refine ⟨max (1 / 2 : ℝ) (1 - t / 2), δ_half,
        lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith only [ht]), half_pos hpos, fun z h1 h2 => ?_⟩
      have hzp : 0 < ‖z‖ := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) h1
      let ζ := ((‖z‖ : ℂ)⁻¹) * z
      have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
        dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzp.le,
          inv_mul_cancel₀ hzp.ne'])
      have hdist : dist z ζ < t := by
        rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
          dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hzp.ne'],
          norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        linarith [(le_max_right _ _).trans h1]
      exact (ht_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hdist⟩)).le
    by_cases hne : (Finset.univ : Finset {k : Fin p // k ≠ i₀}).Nonempty
    · let r_fn : {k : Fin p // k ≠ i₀} → ℝ := fun k => (heach k).choose
      let δ_fn : {k : Fin p // k ≠ i₀} → ℝ := fun k => (heach k).choose_spec.choose
      let r_av : ℝ := Finset.univ.sup' hne r_fn
      let δ_det : ℝ := Finset.univ.inf' hne δ_fn
      refine ⟨r_av, δ_det, ?_, ?_, ?_, fun k hk z h1 h2 => ?_⟩
      · obtain ⟨k, hk⟩ := hne
        exact (heach k).choose_spec.choose_spec.1.trans_le (Finset.le_sup' r_fn hk)
      · exact (Finset.sup'_lt_iff hne).mpr fun k _ => (heach k).choose_spec.choose_spec.2.1
      · exact (Finset.lt_inf'_iff hne).mpr fun k _ => (heach k).choose_spec.choose_spec.2.2.1
      · have hr_le : r_fn ⟨k, hk⟩ ≤ r_av := Finset.le_sup' r_fn (Finset.mem_univ _)
        have hδ_le : δ_det ≤ δ_fn ⟨k, hk⟩ := Finset.inf'_le δ_fn (Finset.mem_univ _)
        exact hδ_le.trans ((heach ⟨k, hk⟩).choose_spec.choose_spec.2.2.2 z (hr_le.trans h1) h2)
    · exact ⟨1 / 2, 1, by norm_num, by norm_num, one_pos, fun k hk => (hne ⟨⟨k, hk⟩, Finset.mem_univ _⟩).elim⟩
  obtain ⟨r_av, δ_det, hr_av_pos, hr_av_lt, hδ_det, hdet_lb⟩ := hdet_near
  -- Choose `j₀` so `ε j` is small enough on `E` for both `product (W j i₀) c₀` and `det`.
  let τ_small : ℝ := min (1 / (4 * (M_c0 + 1))) (min 1 (δ_det / (8 * (M_V + 1))))
  have hτ_pos : 0 < τ_small := lt_min (by positivity) (lt_min one_pos (by positivity))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hε_t.eventually (gt_mem_nhds hτ_pos))
  let r_av' : ℝ := (r_av + 1) / 2
  refine ⟨j₀, r_av', by dsimp only [r_av']; linarith, fun j hj => ?_⟩
  have hε_sm : ε j < τ_small := hj₀ j hj
  -- Holomorphic symmetric neighborhood `O_all ⊇ E` for `W j`.
  have hU_each : ∀ i : Fin p, ∃ O : Set ℂ, IsOpen O ∧ E ⊆ O ∧ DifferentiableOn ℂ (W j i) O ∧
      (∀ z ∈ O, W j i (conj z) = (conj (W j i z).1, conj (W j i z).2)) := fun i => by
    obtain ⟨_, D_p, N_p, Q_p, O, hO_open, hE_sub, hrep⟩ := hW_adm j i
    let O' := O ∩ (conj ⁻¹' O)
    have hO'_open : IsOpen O' := hO_open.inter (hO_open.preimage Complex.continuous_conj)
    have hE_sub' : E ⊆ O' := fun z hz => ⟨hE_sub (mem_closedBall_zero_iff.mp hz), hE_sub (by simpa [E] using mem_closedBall_zero_iff.mp hz)⟩
    refine ⟨O', hO'_open, hE_sub', fun z hz => ?_, fun z hz => ?_⟩
    · have hq : atC Q_p z ≠ 0 := (hrep z hz.1).1
      have heq_w : W j i =ᶠ[𝓝 z] fun w => (atC D_p w / atC Q_p w, atC N_p w / atC Q_p w) := by
        filter_upwards [hO_open.mem_nhds hz.1] with w hw; exact (hrep w hw).2.2
      have hd1 : DifferentiableAt ℂ (fun w => atC D_p w / atC Q_p w) z :=
        (atC_diff D_p).differentiableAt.div (atC_diff Q_p).differentiableAt hq
      have hd2 : DifferentiableAt ℂ (fun w => atC N_p w / atC Q_p w) z :=
        (atC_diff N_p).differentiableAt.div (atC_diff Q_p).differentiableAt hq
      exact ((hd1.prodMk hd2).congr_of_eventuallyEq heq_w).differentiableWithinAt
    · rw [(hrep (conj z) hz.2).2.2, (hrep z hz.1).2.2]; simp
  choose O hO_open hE_sub hWd hWsym using hU_each
  let O_all := ⋂ i : Fin p, O i
  have hO_all : IsOpen O_all := isOpen_iInter_of_finite hO_open
  have hE_all : E ⊆ O_all := subset_iInter hE_sub
  have hε_nn : 0 ≤ ε j := (norm_nonneg (E_seq j 0 i₀)).trans (hE_bd j 0 (by simp) i₀)
  -- On `E`, `1/2 ≤ ‖product (W j i₀) c₀‖`, `W j i₀ · U j ≠ 0`, and `δ_det / 2 ≤ ‖det (W j i₀) (W j k)‖`.
  have hprod_c0_E : ∀ z ∈ E, (1 / 2 : ℝ) ≤ ‖product (W j i₀ z) (values c₀ z)‖ := fun z hz => by
    have heq : product (W j i₀ z) (values c₀ z) - 1 = product (E_seq j z i₀) (values c₀ z) := by
      have h1 := hc z
      simp only [rows, E_seq, product, Prod.fst_sub, Prod.snd_sub] at *; linear_combination h1
    have hbd : ‖product (E_seq j z i₀) (values c₀ z)‖ ≤ 2 * ε j * M_c0 := by
      have h1 := hE_bd j z (mem_closedBall_zero_iff.mp hz) i₀
      have h2 := hM_c0 z hz
      calc ‖(E_seq j z i₀).1 * (values c₀ z).1 + (E_seq j z i₀).2 * (values c₀ z).2‖
          ≤ ‖(E_seq j z i₀).1‖ * ‖(values c₀ z).1‖ + ‖(E_seq j z i₀).2‖ * ‖(values c₀ z).2‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ε j * M_c0 + ε j * M_c0 :=
            add_le_add (mul_le_mul ((norm_fst_le _).trans h1) ((norm_fst_le _).trans h2) (norm_nonneg _) hε_nn)
              (mul_le_mul ((norm_snd_le _).trans h1) ((norm_snd_le _).trans h2) (norm_nonneg _) hε_nn)
        _ = 2 * ε j * M_c0 := by ring
    have hsm : 2 * ε j * M_c0 ≤ 1 / 2 := by
      have h1 : ε j < 1 / (4 * (M_c0 + 1)) := hε_sm.trans_le (min_le_left _ _)
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 4 * (M_c0 + 1) by positivity)
      rw [one_div_mul_cancel (by positivity)] at h2
      nlinarith [norm_nonneg (E_seq j z i₀)]
    have htri := norm_sub_norm_le 1 (-(product (W j i₀ z) (values c₀ z) - 1))
    rw [sub_neg_eq_add, add_sub_cancel, norm_one, norm_neg, heq] at htri
    linarith
  have hdet_ann_E : ∀ k : Fin p, k ≠ i₀ → ∀ z : ℂ, r_av ≤ ‖z‖ → ‖z‖ ≤ 1 →
      δ_det / 2 ≤ ‖det (W j i₀ z) (W j k z)‖ := fun k hk z h1 h2 => by
    have hlb := hdet_lb k hk z h1 h2
    have hdiff_eq : det (W j i₀ z) (W j k z) - det (rows V i₀ z) (rows V k z) =
        det (E_seq j z i₀) (rows V k z) + det (rows V i₀ z) (E_seq j z k) +
        det (E_seq j z i₀) (E_seq j z k) := by
      unfold det E_seq; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hε_le1 : ε j ≤ 1 := (hε_sm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hdet_le : ∀ a b : ℂ × ℂ, ‖det a b‖ ≤ 2 * ‖a‖ * ‖b‖ := fun a b => by
      calc ‖a.1 * b.2 - a.2 * b.1‖ ≤ ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ :=
            add_le_add (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖a‖ * ‖b‖ := by ring
    have hsum_bd : ‖det (W j i₀ z) (W j k z) - det (rows V i₀ z) (rows V k z)‖ ≤ 4 * (M_V + 1) * ε j := by
      rw [hdiff_eq]
      have hE0 : ‖E_seq j z i₀‖ ≤ ε j := hE_bd j z h2 i₀
      have hEk : ‖E_seq j z k‖ ≤ ε j := hE_bd j z h2 k
      have hVk : ‖rows V k z‖ ≤ M_V := hM_V k z (mem_closedBall_zero_iff.mpr h2)
      have hV0 : ‖rows V i₀ z‖ ≤ M_V := hM_V i₀ z (mem_closedBall_zero_iff.mpr h2)
      have hd1 : ‖det (E_seq j z i₀) (rows V k z)‖ ≤ 2 * ε j * M_V :=
        (hdet_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hE0 (by norm_num)) hVk (norm_nonneg _) (by positivity))
      have hd2 : ‖det (rows V i₀ z) (E_seq j z k)‖ ≤ 2 * M_V * ε j :=
        (hdet_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hV0 (by norm_num)) hEk (norm_nonneg _) (by positivity))
      have hd3 : ‖det (E_seq j z i₀) (E_seq j z k)‖ ≤ 2 * ε j * ε j :=
        (hdet_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hE0 (by norm_num)) hEk (norm_nonneg _) (by positivity))
      calc ‖det (E_seq j z i₀) (rows V k z) + det (rows V i₀ z) (E_seq j z k) + det (E_seq j z i₀) (E_seq j z k)‖
          ≤ ‖det (E_seq j z i₀) (rows V k z)‖ + ‖det (rows V i₀ z) (E_seq j z k)‖ + ‖det (E_seq j z i₀) (E_seq j z k)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 2 * ε j * M_V + 2 * M_V * ε j + 2 * ε j * ε j := by linarith only [hd1, hd2, hd3]
        _ ≤ 4 * (M_V + 1) * ε j := by nlinarith only [hε_nn, hε_le1, hM_V_nn]
    have hε_d : ε j < δ_det / (8 * (M_V + 1)) := hε_sm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_lt_mul_of_pos_left hε_d (show 0 < 8 * (M_V + 1) by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    have htri := norm_sub_norm_le (det (rows V i₀ z) (rows V k z)) (-(det (W j i₀ z) (W j k z) - det (rows V i₀ z) (rows V k z)))
    rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri
    linarith
  -- Finite open cover of compact `E` yields a single `R_j > 1`.
  have hO_fin : ∀ z ∈ E, ∃ δ > 0, ball z δ ⊆
      O_all ∩ {w | (1 / 4 : ℝ) < ‖product (W j i₀ w) (values c₀ w)‖} ∩
      {w | ∀ k : Fin p, product (W j k w) (values (U j) w) ≠ 0} ∩
      {w | ∀ k : Fin p, k ≠ i₀ → r_av' < ‖w‖ → det (W j i₀ w) (W j k w) ≠ 0} := fun z hz => by
    have hzO : z ∈ O_all := hE_all hz
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ O_all := hO_all.mem_nhds hzO
    have h2 : ∀ᶠ w in 𝓝 z, (1 / 4 : ℝ) < ‖product (W j i₀ w) (values c₀ w)‖ :=
      ((product_cont.continuousAt.comp
        (((hWd i₀).continuousOn.continuousAt ((hO_open i₀).mem_nhds (mem_iInter.mp hzO i₀))).prodMk
          (values_cont c₀).continuousAt)).norm).eventually
        (lt_mem_nhds (show (1 / 4 : ℝ) < ‖product (W j i₀ z) (values c₀ z)‖ by linarith only [hprod_c0_E z hz]))
    have h3 : ∀ᶠ w in 𝓝 z, ∀ k : Fin p, product (W j k w) (values (U j) w) ≠ 0 :=
      Filter.eventually_all.mpr fun k =>
        (product_cont.continuousAt.comp
          (((hWd k).continuousOn.continuousAt ((hO_open k).mem_nhds (mem_iInter.mp hzO k))).prodMk
            (values_cont (U j)).continuousAt)).eventually (isOpen_ne.mem_nhds ((hW_work j).2 k z (mem_closedBall_zero_iff.mp hz)))
    have h4 : ∀ᶠ w in 𝓝 z, ∀ k : Fin p, k ≠ i₀ → r_av' < ‖w‖ → det (W j i₀ w) (W j k w) ≠ 0 :=
      Filter.eventually_all.mpr fun k => by
        by_cases hk : k = i₀
        · exact Eventually.of_forall fun _ h => (h hk).elim
        · by_cases hr : r_av ≤ ‖z‖
          · have hne : det (W j i₀ z) (W j k z) ≠ 0 :=
              norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ_det) (hdet_ann_E k hk z hr (mem_closedBall_zero_iff.mp hz)))
            have hc1 : ContinuousAt (fun w => det (W j i₀ w) (W j k w)) z :=
              (((hWd i₀).continuousOn.continuousAt ((hO_open i₀).mem_nhds (mem_iInter.mp hzO i₀))).fst.mul
                ((hWd k).continuousOn.continuousAt ((hO_open k).mem_nhds (mem_iInter.mp hzO k))).snd).sub
              (((hWd i₀).continuousOn.continuousAt ((hO_open i₀).mem_nhds (mem_iInter.mp hzO i₀))).snd.mul
                ((hWd k).continuousOn.continuousAt ((hO_open k).mem_nhds (mem_iInter.mp hzO k))).fst)
            filter_upwards [hc1.eventually (isOpen_ne.mem_nhds hne)] with w hw _ _; exact hw
          · push Not at hr
            have hlt' : ‖z‖ < r_av' := by dsimp only [r_av']; linarith
            filter_upwards [(continuous_norm.continuousAt (x := z)).eventually (gt_mem_nhds hlt')] with w hw _ hgt
            linarith
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (((h1.and h2).and h3).and h4)
    exact ⟨δ, hδ, fun w hw => by
      obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := hδ_sub hw
      exact ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩⟩
  choose δ_z hδ_z hδ_sub using fun z : E => hO_fin z.1 z.2
  let Ω_j : Set ℂ := ⋃ z : E, ball z.1 (δ_z z)
  have hΩ_open : IsOpen Ω_j := isOpen_iUnion fun _ => isOpen_ball
  have hE_Ω : E ⊆ Ω_j := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_z ⟨z, hz⟩)⟩
  obtain ⟨η, hη, hη_sub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hΩ_open hE_Ω
  let R_j : ℝ := 1 + η / 2
  have hball_Ω : ball (0 : ℂ) R_j ⊆ Ω_j := fun z hz => by
    have hzn : ‖z‖ < 1 + η / 2 := mem_ball_zero_iff.mp hz
    by_cases h1 : ‖z‖ ≤ 1
    · exact hE_Ω (mem_closedBall_zero_iff.mpr h1)
    · push Not at h1
      have hzp : 0 < ‖z‖ := by linarith
      let ζ := ((‖z‖ : ℂ)⁻¹) * z
      have hζ_T : ζ ∈ E := mem_closedBall_zero_iff.mpr (by
        dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzp.le,
          inv_mul_cancel₀ hzp.ne'])
      have hdist : dist z ζ < η := by
        rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
          dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hzp.ne'],
          norm_mul, show ‖ζ‖ = 1 by dsimp only [ζ]; rw [norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hzp.le, inv_mul_cancel₀ hzp.ne'], mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      exact hη_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hdist⟩)
  have hprop : ∀ z ∈ ball (0 : ℂ) R_j,
      z ∈ O_all ∧ (1 / 4 : ℝ) < ‖product (W j i₀ z) (values c₀ z)‖ ∧
      (∀ k : Fin p, product (W j k z) (values (U j) z) ≠ 0) ∧
      (∀ k : Fin p, k ≠ i₀ → r_av' < ‖z‖ → det (W j i₀ z) (W j k z) ≠ 0) := fun z hz => by
    obtain ⟨z₀, hz₀⟩ := mem_iUnion.mp (hball_Ω hz)
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hδ_sub z₀ hz₀
    exact ⟨h1, h2, h3, h4⟩
  have hE_diff : DifferentiableOn ℂ (E_seq j) (ball 0 R_j) :=
    differentiableOn_pi.mpr fun i =>
      ((hWd i).mono fun z hz => mem_iInter.mp (hprop z hz).1 i).sub
        ((values_diff (V i)).differentiableOn.mono (subset_univ _))
  have hvRow_eq : ∀ z i, vRow V z (E_seq j z) i = W j i z := fun z i => by
    apply Prod.ext <;> simp [vRow, E_seq, rows]
  have hE_sym : ∀ z ∈ ball (0 : ℂ) R_j,
      E_seq j (conj z) = fun i => (conj (E_seq j z i).1, conj (E_seq j z i).2) := fun z hz => by
    funext i
    have hw := hWsym i z (mem_iInter.mp (hprop z hz).1 i)
    simp [E_seq, rows, values, hw]
  have hcCol_diff : DifferentiableOn ℂ (fun z => cCol V c₀ i₀ z (E_seq j z)) (ball 0 R_j) := fun z hz => by
    have hW0 := ((hWd i₀).mono fun w hw => mem_iInter.mp (hprop w hw).1 i₀).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcd := (values_diff c₀) z
    have hne : product (W j i₀ z) (values c₀ z) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) (hprop z hz).2.1)
    have hpd : DifferentiableAt ℂ (fun w => (product (W j i₀ w) (values c₀ w))⁻¹) z :=
      ((hW0.fst.mul hcd.fst).add (hW0.snd.mul hcd.snd)).inv hne
    have hsm : DifferentiableAt ℂ (fun w => (product (W j i₀ w) (values c₀ w))⁻¹ • values c₀ w) z := hpd.smul hcd
    exact (hsm.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [cCol, hvRow_eq])).differentiableWithinAt
  have hu_diff : DifferentiableOn ℂ (divideColumn (W j i₀) (U j)) (ball 0 R_j) := fun z hz => by
    have hW0 := ((hWd i₀).mono fun w hw => mem_iInter.mp (hprop w hw).1 i₀).differentiableAt (isOpen_ball.mem_nhds hz)
    have hud := (values_diff (U j)) z
    have hne : product (W j i₀ z) (values (U j) z) ≠ 0 := (hprop z hz).2.2.1 i₀
    have hpd : DifferentiableAt ℂ (fun w => (product (W j i₀ w) (values (U j) w))⁻¹) z :=
      ((hW0.fst.mul hud.fst).add (hW0.snd.mul hud.snd)).inv hne
    exact (hpd.smul hud).differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ (f_j j) (ball 0 R_j) :=
    (hcCol_diff.fst.mul hu_diff.snd).sub (hcCol_diff.snd.mul hu_diff.fst)
  have hf_sym : ∀ z ∈ ball (0 : ℂ) R_j, f_j j (conj z) = conj (f_j j z) := fun z hz => by
    have hw := hWsym i₀ z (mem_iInter.mp (hprop z hz).1 i₀)
    dsimp only [f_j]
    simp [cCol, divideColumn, hvRow_eq, det, product, values, hw, map_sub, map_add, map_mul, map_inv₀]
  have hf_av : ∀ z, r_av' < ‖z‖ → ‖z‖ < R_j → f_j j z ∉ punctureSet V c₀ i₀ z (E_seq j z) := by
    intro z h1 h2 ⟨⟨k, hk⟩, _, hfk⟩
    have hz_b : z ∈ ball (0 : ℂ) R_j := mem_ball_zero_iff.mpr h2
    have hdet_ne : det (vRow V z (E_seq j z) i₀) (vRow V z (E_seq j z) k) ≠ 0 := by
      rw [hvRow_eq, hvRow_eq]; exact (hprop z hz_b).2.2.2 k hk h1
    have hc_ne : product (vRow V z (E_seq j z) i₀) (values c₀ z) ≠ 0 := by
      rw [hvRow_eq]; exact norm_pos_iff.mp (lt_trans (by norm_num) (hprop z hz_b).2.1)
    have hrecon : divideColumn (W j i₀) (U j) z =
        cCol V c₀ i₀ z (E_seq j z) + f_j j z • bDir V i₀ z (E_seq j z) := by
      have hu1 : product (vRow V z (E_seq j z) i₀) (divideColumn (W j i₀) (U j) z) = 1 := by
        rw [hvRow_eq]; unfold divideColumn product
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hne := (hprop z hz_b).2.2.1 i₀; unfold product at hne; field_simp [hne]
      exact coord_recon (product_cCol_self hc_ne) hu1
    have hzero : product (vRow V z (E_seq j z) k) (divideColumn (W j i₀) (U j) z) = 0 := by
      rw [hrecon]; exact (product_affine_eq_zero_iff hdet_ne).mpr hfk.symm
    rw [hvRow_eq] at hzero
    unfold divideColumn product at hzero
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hzero
    have hne_u := (hprop z hz_b).2.2.1 i₀
    have h0' : product (W j k z) (values (U j) z) = 0 := by
      have : (product (W j i₀ z) (values (U j) z))⁻¹ * product (W j k z) (values (U j) z) = 0 := by
        unfold product; linear_combination hzero
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hne_u)
    exact (hprop z hz_b).2.2.1 k h0'
  exact ⟨R_j, by dsimp only [R_j]; linarith, hE_diff, hE_sym, hf_diff, hf_sym, hf_av,
    fun z hz => (hprop z hz).2.1.le, fun z hz => (hprop z hz).2.2.1 i₀⟩

/-! ### 2. Pointwise speed lower bound and main theorem of §7.2 (eq. 7.2) -/

/-- Pointwise Step 2 of §7.2: at a single good angle `t'` and index `j`, deduce
`c_spd / d ≤ controllerSpeed u_pair z`. Factored out to keep the local context small. -/
private theorem pointwise_speed_lower {c₀ : PairR} {i₀ : Fin p} {u_row : Row}
    {hp : 3 ≤ p} {hs : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u_row} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R_e : ℝ}
    (A : CuspAtlas hp hs hc C T_cov w_ext r₁ R_e)
    (hwe_T : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖w_ext ζ‖ = 1)
    {B_63 κ r_t r_y d_71 C_71 M_71 r_t_half δ_w M_w : ℝ}
    (hκ : 0 < κ) (hr_t_le : r_t ≤ min (A.s₂ / 2) C.s₀)
    (h71 : ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc,
      ∀ d : ℝ, 0 < d → d ≤ d_71 →
        let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
        ∀ x x' : ℂ, x ∈ U →
          A.c_66 * d ≤ 1 - ‖x‖ → 1 - ‖x‖ ≤ A.C_66 * d → ‖x - w_ext ζ‖ ≤ A.C_66 * d →
          sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x} ≤ B_63 →
          ‖x' - x‖ ≤ κ * d →
          x' ∈ U ∧
          let y₀ := C.π ζ 0 x'
          ‖y₀‖ ≤ M_71 ∧ (∀ s ∈ punctureSet V c₀ i₀ ζ 0, 36 * r_y ≤ ‖y₀ - s‖) ∧
          ∃ L : Param p × ℂ → ℂ,
            ContinuousOn L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) ∧
            DifferentiableOn ℂ L (ball (0 : Param p) r_t ×ˢ ball y₀ r_y) ∧
            L (0, y₀) = x' ∧
            (∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ r_y,
              L (t, y) ∈ C.G (paramZ ζ t) (paramE t) ∧
              C.π (paramZ ζ t) (paramE t) (L (t, y)) = y) ∧
            (∀ t ∈ ball (0 : Param p) r_t,
              A.h_rc ζ_m θ t y₀ ∈ ball y₀ r_y ∧
              L (t, A.h_rc ζ_m θ t y₀) = A.F_rc ζ_m θ t x') ∧
            (∀ t ∈ ball (0 : Param p) r_t, ∀ y ∈ ball y₀ (r_y / 2), ‖t‖ ≤ 2 * d →
              ‖deriv (fun s : ℂ => L (t + (Pi.single 0 s : Param p), y)) 0 -
                angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ ≤ C_71 * Real.sqrt d ∧
              (∀ k : Fin (1 + 2 * p), k.val ≠ 0 →
                ‖deriv (fun s : ℂ => L (t + (Pi.single k s : Param p), y)) 0‖ ≤ C_71) ∧
              ‖deriv (fun y' : ℂ => L (t, y')) y‖ ≤ C_71 * d))
    (hunif_half : ∀ ζ_m ∈ A.centers, ∀ θ ∈ Icc (-A.r_arc) A.r_arc, ∀ y₀ : ℂ,
      ‖y₀‖ ≤ M_71 → (∀ s ∈ punctureSet V c₀ i₀ (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) 0, 36 * r_y ≤ ‖y₀ - s‖) →
      ∀ t ∈ ball (0 : Param p) r_t_half, ‖A.h_rc ζ_m θ t y₀ - y₀‖ < r_y / 2)
    (hw_der_lip : ∀ ζ ∈ T, ∀ z : ℂ, ‖z - ζ‖ ≤ δ_w → ‖deriv w_ext z - deriv w_ext ζ‖ ≤ M_w * ‖z - ζ‖)
    {C_53 B A_const M_c0 M_dc0 M_V0 M_dV0 : ℝ}
    (hC_53 : 0 < C_53) (hC_71 : 0 < C_71) (hM_71 : 0 < M_71) (hr_y : 0 < r_y)
    (hA_ge1 : 1 ≤ A_const)
    (hA_err1 : C_53 * (1 + B) + A.K₂ / (2 * A.s₂) ≤ A_const * κ / Real.exp (2 * A.K₂ / (κ * A.s₂)))
    (hA_err2 : 4 * (C_53 * (1 + B) + (2 * (p : ℝ)) * C_71) / A.c_65 ≤ A_const)
    (hM_c0 : ∀ x ∈ closedBall (0 : ℂ) 1, ‖values c₀ x‖ ≤ M_c0)
    (hM_dc0 : ∀ x ∈ closedBall (0 : ℂ) 1, ‖deriv (values c₀) x‖ ≤ M_dc0)
    (hM_V0 : ∀ x ∈ closedBall (0 : ℂ) 1, ‖values (V i₀) x‖ ≤ M_V0)
    (hM_dV0 : ∀ x ∈ closedBall (0 : ℂ) 1, ‖deriv (values (V i₀)) x‖ ≤ M_dV0)
    {W_j : Fin p → Row} {u_pair : PairR} {ε_j R_j R_j' : ℝ}
    {E_j : ℂ → Fin p → ℂ × ℂ} {f_j w_j H_j : ℂ → ℂ}
    (hε_pos : 0 < ε_j) (hR_gt : 1 < R_j) (hRj'_gt : 1 < R_j')
    (hE_eq : ∀ z i, E_j z i = W_j i z - rows V i z)
    (hf_eq : ∀ z, f_j z = det (cCol V c₀ i₀ z (E_j z)) (divideColumn (W_j i₀) u_pair z))
    (hE_d : DifferentiableOn ℂ E_j (ball 0 R_j))
    (hE_bd : ∀ z, ‖z‖ ≤ 1 → ∀ i, ‖E_j z i‖ ≤ ε_j)
    (hf_d : DifferentiableOn ℂ f_j (ball 0 R_j))
    (hc0_lb : ∀ z ∈ ball (0 : ℂ) R_j, (1 / 4 : ℝ) ≤ ‖product (W_j i₀ z) (values c₀ z)‖)
    (hu0_ne : ∀ z ∈ ball (0 : ℂ) R_j, product (W_j i₀ z) (values u_pair z) ≠ 0)
    (hwj_d : DifferentiableOn ℂ w_j {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R_j'})
    (hwj_proj : ∀ z, r₁ < ‖z‖ → ‖z‖ < R_j' → w_j z ∈ C.G z (E_j z) ∧ C.π z (E_j z) (w_j z) = f_j z)
    (h53 : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 →
      ‖w_j z - w_ext z‖ + (1 - ‖z‖) * ‖deriv w_j z - deriv w_ext z‖ ≤ C_53 * ε_j * (1 + ‖H_j z‖))
    {d t' : ℝ} (hd_pos : 0 < d) (hd_q : d ≤ 1 / 4) (hd_r1 : r₁ < 1 - d)
    (hd_rt : d ≤ r_t / 4) (hd_rt_half : d ≤ r_t_half / 4) (hd_δw : d ≤ δ_w) (hd_71 : d ≤ d_71)
    (hεd_le : ε_j / d ≤ 1 / A_const) (hε_le_d : ε_j ≤ d)
    (hH_le : ‖H_j (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ)))‖ ≤ B)
    (hB_nn : 0 ≤ B)
    (hd_sq : Real.sqrt d ≤ A.c_65 / (16 * (C_71 + max M_w 0 + 2 * (A.K₂ / (2 * A.s₂)) + 1)))
    (hd_num :
      let B_f := M_71 + r_y
      let B_c := 4 * max M_c0 0
      let B_w := max M_V0 0 + 1
      let B_dw := max M_dV0 0 + 1
      let B_dc := 4 * max M_dc0 0 + 32 * max M_c0 0 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0)
      let B_num := 2 * (B_c + B_f * B_w) * (B_dc + B_f * B_dw)
      d ≤ A.c_65 / (4 * C_71 * (B_num + 1)))
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ_Icc : θ ∈ Icc (-A.r_arc) A.r_arc)
    (hζ_eq' : ζ_m * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (t' : ℂ)))
    {x : ℂ} (hxU : x ∈ U)
    (hfx : A.F_rc ζ_m θ (angleParam (angleOf (ζ_m * Complex.exp (Complex.I * (θ : ℂ)))
      (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ))))) x =
      w_ext (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ))))
    (h1mx_lo : A.c_66 * d ≤ 1 - ‖x‖) (h1mx_hi : 1 - ‖x‖ ≤ A.C_66 * d)
    (hxW : ‖x - w_ext (ζ_m * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ A.C_66 * d)
    (hsup_le : sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) 0) ξ h ∧
      y = horoHeight ξ h x} ≤ B_63) :
    let B_f := M_71 + r_y
    let B_c := 4 * max M_c0 0
    let B_w := max M_V0 0 + 1
    let B_den := 2 * (B_c + B_f * B_w) ^ 2 + 1
    let c_spd := A.c_65 / (4 * C_71 * B_den)
    c_spd / d ≤ controllerSpeed u_pair (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ))) := by
  intro B_f B_c B_w B_den c_spd
  let B_dw : ℝ := max M_dV0 0 + 1
  let B_dc : ℝ := 4 * max M_dc0 0 + 32 * max M_c0 0 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0)
  let B_num : ℝ := 2 * (B_c + B_f * B_w) * (B_dc + B_f * B_dw)
  let C_lip : ℝ := A.K₂ / (2 * A.s₂)
  let C_err : ℝ := C_53 * (1 + B) + C_lip
  let ζ : ℂ := Complex.exp (Complex.I * (t' : ℂ))
  let z : ℂ := ((1 - d : ℝ) : ℂ) * ζ
  have hc65 := A.hc_65
  have hs2 := A.hs₂
  have hK2 := A.hK₂
  have hA_pos : 0 < A_const := lt_of_lt_of_le one_pos hA_ge1
  have hClip_pos : 0 < C_lip := by positivity
  have hB_f_nn : 0 ≤ B_f := by positivity
  have hB_c_nn : 0 ≤ B_c := by positivity
  have hB_w_nn : 0 ≤ B_w := by positivity
  have hB_dw_nn : 0 ≤ B_dw := by positivity
  have hB_dc_nn : 0 ≤ B_dc := by positivity
  have hB_den : 0 < B_den := by positivity
  have hB_num_nn : 0 ≤ B_num := by positivity
  have hζ_T : ζ ∈ T := exp_I_mul_mem_T t'
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have hzn : ‖z‖ = 1 - d := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd_q]), hζ_n, mul_one]
  have hd_half : d ≤ 1 / 2 := by linarith only [hd_q]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; linarith only [hd_q])
  have hz_ann : r₁ < ‖z‖ ∧ ‖z‖ < 1 := ⟨by rw [hzn]; exact hd_r1, by rw [hzn]; linarith only [hd_pos]⟩
  have hz_bR : z ∈ ball (0 : ℂ) R_j := mem_ball_zero_iff.mpr (by linarith only [hz_ann.2, hR_gt])
  have hzE : z ∈ E := mem_closedBall_zero_iff.mpr hz_ann.2.le
  let t_lam : Param p := tzOfE ζ z (E_j z)
  have ⟨harg_slit, hlog_le⟩ := norm_log_radial_le hζ_T hd_pos hd_half
  have ht_lam_norm : ‖t_lam‖ ≤ 2 * d := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k; unfold t_lam tzOfE
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hlog_le
    · simp only [hk, ↓reduceDIte]
      have hEb := hE_bd z hz_ann.2.le ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
      split_ifs
      · exact ((norm_fst_le _).trans hEb).trans (by linarith only [hε_le_d, hd_pos])
      · exact ((norm_snd_le _).trans hEb).trans (by linarith only [hε_le_d, hd_pos])
  have hrt_s2 : r_t ≤ A.s₂ / 2 := hr_t_le.trans (min_le_left _ _)
  have ht_lam_rt : t_lam ∈ ball (0 : Param p) r_t := mem_ball_zero_iff.mpr (by linarith only [ht_lam_norm, hd_rt, hd_pos])
  have ht_lam_s2 : t_lam ∈ ball (0 : Param p) (4 * A.s₂) :=
    ball_subset_ball (by linarith only [hrt_s2, hs2]) ht_lam_rt
  have ht_lam_2s2 : t_lam ∈ ball (0 : Param p) (2 * A.s₂) :=
    ball_subset_ball (by linarith only [hrt_s2, hs2]) ht_lam_rt
  have hwj_G : w_j z ∈ C.G z (E_j z) := (hwj_proj z hz_ann.1 (hz_ann.2.trans hRj'_gt)).1
  have hwj_eq : C.π z (E_j z) (w_j z) = f_j z := (hwj_proj z hz_ann.1 (hz_ann.2.trans hRj'_gt)).2
  have hG_eq : C.G z (E_j z) = A.F_rc ζ_m θ t_lam '' U := by
    have := A.hG_rc ζ_m hζ_m θ hθ_Icc t_lam ht_lam_s2
    rwa [hζ_eq', paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE] at this
  obtain ⟨x', hx'_U, hx'_eq⟩ := hG_eq ▸ hwj_G
  -- Bound `‖w_j z - w_ext z‖` and `‖deriv w_j z - deriv w_ext z‖` from eq. (5.3).
  have h53_z := h53 z hz_ann.1 hz_ann.2
  rw [hzn, show 1 - (1 - d) = d by ring] at h53_z
  have hH_mul : C_53 * ε_j * (1 + ‖H_j z‖) ≤ C_53 * (1 + B) * ε_j := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hH_le) (mul_nonneg hC_53.le hε_pos.le)
    linarith only [h1]
  have hwj_w_bd : ‖w_j z - w_ext z‖ ≤ C_53 * (1 + B) * ε_j := by
    linarith only [h53_z, hH_mul, mul_nonneg hd_pos.le (norm_nonneg (deriv w_j z - deriv w_ext z))]
  have hdwj_w_bd : ‖deriv w_j z - deriv w_ext z‖ ≤ C_53 * (1 + B) / A_const := by
    have h1 : d * ‖deriv w_j z - deriv w_ext z‖ ≤ C_53 * (1 + B) * ε_j := by
      linarith only [h53_z, hH_mul, norm_nonneg (w_j z - w_ext z)]
    have h2 : ‖deriv w_j z - deriv w_ext z‖ ≤ C_53 * (1 + B) * (ε_j / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]; linarith only [h1]
    exact h2.trans (by
      rw [show C_53 * (1 + B) / A_const = C_53 * (1 + B) * (1 / A_const) by ring]
      exact mul_le_mul_of_nonneg_left hεd_le (by positivity))
  -- Bound `‖x' - x‖ ≤ κ * d` via `Bounded.lipschitz` and `chord_inv_le_of_small`.
  have hF_diff_xx' : ‖A.F_rc ζ_m θ t_lam x' - A.F_rc ζ_m θ t_lam x‖ ≤ (C_err / A_const) * d := by
    let t_0 : Param p := angleParam (angleOf ζ z)
    have ht_0_2s2 : t_0 ∈ ball (0 : Param p) (2 * A.s₂) := mem_ball_zero_iff.mpr (by
      dsimp only [t_0]; rw [norm_angleParam]; dsimp only [angleOf]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      linarith only [hlog_le, hd_rt, hrt_s2, hs2])
    have hsub_n : ‖t_lam - t_0‖ ≤ ε_j := by
      rw [pi_norm_le_iff_of_nonneg hε_pos.le]; intro k
      have hk_eq : t_lam k - t_0 k = tzOfE ζ z (E_j z) k - tzOfE ζ z 0 k := by
        simp only [t_lam, t_0, ← tzOfE_zero_eq_angleParam]
      rw [Pi.sub_apply, hk_eq]; unfold tzOfE
      by_cases hk : k.val = 0
      · simp [hk, hε_pos.le]
      · simp only [hk, ↓reduceDIte, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
        have hEb := hE_bd z hz_ann.2.le ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
        split_ifs <;> simp only [sub_zero]
        · exact (norm_fst_le _).trans hEb
        · exact (norm_snd_le _).trans hEb
    have hlip := (A.hF_rc ζ_m hζ_m θ hθ_Icc).lipschitz (ball_subset_closedBall hxU)
      (by simpa only [show 4 * A.s₂ / 2 = 2 * A.s₂ by ring] using ht_lam_2s2)
      (by simpa only [show 4 * A.s₂ / 2 = 2 * A.s₂ by ring] using ht_0_2s2)
      (by rw [dist_eq_norm, norm_sub_rev]; linarith only [hsub_n, hε_le_d, hd_rt, hrt_s2, hs2])
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (A.F_rc ζ_m θ t_0 x), norm_sub_rev t_0] at hlip
    have hfx_lip : ‖A.F_rc ζ_m θ t_lam x - w_ext z‖ ≤ C_lip * ε_j := by
      have hfx' : A.F_rc ζ_m θ t_0 x = w_ext z := by simpa only [t_0, hζ_eq'] using hfx
      rw [← hfx']
      calc ‖A.F_rc ζ_m θ t_lam x - A.F_rc ζ_m θ t_0 x‖
          ≤ A.K₂ / (4 * A.s₂ / 2) * ‖t_lam - t_0‖ := hlip
        _ = C_lip * ‖t_lam - t_0‖ := by dsimp only [C_lip]; ring
        _ ≤ C_lip * ε_j := mul_le_mul_of_nonneg_left hsub_n hClip_pos.le
    have htri := norm_add_le (w_j z - w_ext z) (w_ext z - A.F_rc ζ_m θ t_lam x)
    rw [sub_add_sub_cancel, norm_sub_rev (w_ext z)] at htri
    have hε_bound : ε_j ≤ d / A_const := by
      have h1 := (div_le_iff₀ hd_pos).mp hεd_le
      have h2 : (1 / A_const) * d = d / A_const := by ring
      linarith only [h1, h2]
    rw [hx'_eq]
    calc ‖w_j z - A.F_rc ζ_m θ t_lam x‖
        ≤ C_53 * (1 + B) * ε_j + C_lip * ε_j := by linarith only [htri, hwj_w_bd, hfx_lip]
      _ = C_err * ε_j := by dsimp only [C_err]; ring
      _ ≤ C_err * (d / A_const) := mul_le_mul_of_nonneg_left hε_bound (by positivity)
      _ = (C_err / A_const) * d := by ring
  have hxx'_le : ‖x' - x‖ ≤ κ * d :=
    chord_inv_le_of_small (A.hF_rc ζ_m hζ_m θ hθ_Icc) ht_lam_2s2 ht_lam_norm (by norm_num) hκ hd_pos
      (ball_subset_closedBall hxU) (ball_subset_closedBall hx'_U) hF_diff_xx' (by
        have hmul := (le_div_iff₀ (Real.exp_pos (2 * A.K₂ / (κ * A.s₂)))).mp hA_err1
        rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]
        linarith only [hmul])
  -- Apply Lemma 7.1 at `x'`, keeping `y₀` in the recentered basepoint form.
  obtain ⟨_, hy₀_bd, hy₀_sep, L, hL_cont, hL_diff, _, hL_G, hL_h, hL_der⟩ :=
    h71 ζ_m hζ_m θ hθ_Icc d hd_pos hd_71 x x' hxU h1mx_lo h1mx_hi hxW hsup_le hxx'_le
  let y₀ : ℂ := C.π (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) 0 x'
  have hy_half_mem : A.h_rc ζ_m θ t_lam y₀ ∈ ball y₀ (r_y / 2) := by
    rw [mem_ball, dist_eq_norm]
    exact hunif_half ζ_m hζ_m θ hθ_Icc y₀ hy₀_bd hy₀_sep t_lam
      (mem_ball_zero_iff.mpr (by linarith only [ht_lam_norm, hd_rt_half, hd_pos]))
  have hL_der' := hL_der t_lam ht_lam_rt (A.h_rc ζ_m θ t_lam y₀) hy_half_mem ht_lam_norm
  have hf_eq_h : f_j z = A.h_rc ζ_m θ t_lam y₀ := by
    rw [← hwj_eq, ← hx'_eq]
    have hcomm := A.hh_comm_rc ζ_m hζ_m θ hθ_Icc t_lam ht_lam_s2 x' hx'_U
    rw [hζ_eq', paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE] at hcomm
    simpa only [y₀, hζ_eq'] using hcomm
  have hL_at_z : L (t_lam, f_j z) = w_j z := by
    rw [hf_eq_h, (hL_h t_lam ht_lam_rt).2, hx'_eq]
  -- Local uniqueness: `w_j z' = L (tzOfE ζ z' (E_j z'), f_j z')` near `z`, then differentiate.
  have hγ_d : DifferentiableAt ℂ (fun z' => tzOfE ζ z' (E_j z')) z :=
    tzOfE_diff_at isOpen_ball hz_bR hζ_ne harg_slit hE_d
  have hf_at_d : DifferentiableAt ℂ f_j z := hf_d.differentiableAt (isOpen_ball.mem_nhds hz_bR)
  have hwj_at : DifferentiableAt ℂ w_j z :=
    hwj_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz_ann.1, hz_ann.2.trans hRj'_gt⟩)
  have hL_ev : w_j =ᶠ[𝓝 z] fun z' => L (tzOfE ζ z' (E_j z'), f_j z') := by
    let Φ : Param p × ℂ → Param p × ℂ := fun q => (q.1, C.π (paramZ ζ q.1) (paramE q.1) q.2)
    have hdom_mem : (t_lam, w_j z) ∈ motionDomain C.s₀ (C.F ζ) := by
      refine ⟨ball_subset_ball (hr_t_le.trans (min_le_right _ _)) ht_lam_rt, ?_⟩
      rw [← C.hG_eq ζ hζ_T t_lam (ball_subset_ball ((hr_t_le.trans (min_le_right _ _)).trans (by linarith only [C.hs₀])) ht_lam_rt),
        paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE]
      exact hwj_G
    have hΦ_open : IsOpen (motionDomain C.s₀ (C.F ζ)) := by
      simpa only [show 4 * C.s₀ / 4 = C.s₀ by ring] using (C.hF ζ hζ_T).isOpen_motionDomain
    let Df := (ContinuousLinearMap.fst ℂ (Param p) ℂ).prod
      (fderiv ℂ (fun q : Param p × ℂ => C.π (paramZ ζ q.1) (paramE q.1) q.2) (t_lam, w_j z))
    have hst : HasStrictFDerivAt Φ Df (t_lam, w_j z) :=
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := Param p) (F := ℂ)).prodMk
        (hasStrictFDerivAt_of_diffOn hΦ_open hdom_mem (C.hπ_diff ζ hζ_T))
    have hDf_01 : Df (0, 1) = (0, deriv (C.π z (E_j z)) (w_j z)) := by
      have h1 : HasFDerivAt (fun w : ℂ => Φ (t_lam, w))
          (Df.comp ((0 : ℂ →L[ℂ] Param p).prod (ContinuousLinearMap.id ℂ ℂ))) (w_j z) :=
        HasFDerivAt.comp (g := Φ) (f := fun w : ℂ => (t_lam, w)) (w_j z) hst.hasFDerivAt
          ((hasFDerivAt_const t_lam (w_j z)).prodMk (hasFDerivAt_id (w_j z)))
      have h2 : HasDerivAt (fun w : ℂ => Φ (t_lam, w)) (Df (0, 1)) (w_j z) := by
        simpa [Function.comp_def] using h1.hasDerivAt
      have h3 : HasDerivAt (fun w : ℂ => Φ (t_lam, w)) (0, deriv (C.π z (E_j z)) (w_j z)) (w_j z) := by
        have hπd : DifferentiableAt ℂ (fun w : ℂ => C.π (paramZ ζ t_lam) (paramE t_lam) w) (w_j z) :=
          ((C.hπ_diff ζ hζ_T).differentiableAt (hΦ_open.mem_nhds hdom_mem)).comp (w_j z)
            ((differentiableAt_const t_lam).prodMk differentiableAt_id)
        have heq_fn : (fun w : ℂ => C.π (paramZ ζ t_lam) (paramE t_lam) w) = C.π z (E_j z) := by
          funext w; rw [paramZ_tzOfE hζ_ne hz_ne, paramE_tzOfE]
        have hπd' : HasDerivAt (fun w : ℂ => C.π (paramZ ζ t_lam) (paramE t_lam) w)
            (deriv (C.π z (E_j z)) (w_j z)) (w_j z) :=
          hπd.hasDerivAt.congr_deriv (congrArg (fun g => deriv g (w_j z)) heq_fn)
        exact hasDerivAt_prodMk (hasDerivAt_const (w_j z) t_lam) hπd'
      exact h2.unique h3
    have hb_ne : (Df (0, 1)).2 ≠ 0 := by
      rw [hDf_01]
      have hl : |Real.log ‖z‖| < C.s₀ := by
        rw [hzn]
        have h1 : Real.log (1 - d) ≤ 0 := Real.log_nonpos (by linarith only [hd_q]) (by linarith only [hd_pos])
        have h2 : 1 - (1 - d)⁻¹ ≤ Real.log (1 - d) := Real.one_sub_inv_le_log_of_pos (by linarith only [hd_q])
        have h3 : (1 - d)⁻¹ - 1 ≤ 2 * d := by
          rw [sub_le_iff_le_add, inv_le_comm₀ (by linarith only [hd_q]) (by linarith only [hd_pos]),
            show (2 * d + 1)⁻¹ = 1 / (2 * d + 1) from (one_div _).symm,
            div_le_iff₀ (by linarith only [hd_pos])]
          nlinarith only [hd_pos, hd_half]
        have h4 : 2 * d < C.s₀ := by linarith only [hd_rt, hd_pos, hr_t_le.trans (min_le_right _ _)]
        rw [abs_of_nonpos h1]; linarith only [h2, h3, h4]
      have hEb : ∀ i, ‖E_j z i‖ < C.s₀ := fun i =>
        (hE_bd z hz_ann.2.le i).trans_lt (by linarith only [hε_le_d, hd_rt, hd_pos, hr_t_le.trans (min_le_right _ _)])
      exact C.hπ_deriv z (E_j z) hz_ne hl hEb (w_j z) hwj_G
    let b := (Df (0, 1)).2
    let e_inv : (Param p × ℂ) ≃L[ℂ] (Param p × ℂ) := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => (v.1, (Df (v.1, 0)).2 + b * v.2)
        invFun := fun v => (v.1, (v.2 - (Df (v.1, 0)).2) / b)
        map_add' := fun u v => Prod.ext rfl (by
          change (Df (u.1 + v.1, 0)).2 + b * (u.2 + v.2) = _
          rw [show (u.1 + v.1, (0 : ℂ)) = (u.1, 0) + (v.1, 0) by simp, map_add]; dsimp; ring)
        map_smul' := fun c v => Prod.ext rfl (by
          change (Df (c • v.1, 0)).2 + b * (c * v.2) = _
          rw [show (c • v.1, (0 : ℂ)) = c • (v.1, 0) by simp, map_smul]; dsimp [smul_eq_mul]; ring)
        left_inv := fun v => Prod.ext rfl (by
          change ((Df (v.1, 0)).2 + b * v.2 - (Df (v.1, 0)).2) / b = v.2
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb_ne])
        right_inv := fun v => Prod.ext rfl (by
          change (Df (v.1, 0)).2 + b * ((v.2 - (Df (v.1, 0)).2) / b) = v.2
          rw [mul_div_cancel₀ _ hb_ne, add_sub_cancel]) }
    have he_eq : (e_inv : Param p × ℂ →L[ℂ] Param p × ℂ) = Df := by
      apply ContinuousLinearMap.ext; intro v
      have hv : v = (v.1, 0) + v.2 • ((0 : Param p), (1 : ℂ)) := by apply Prod.ext <;> simp
      apply Prod.ext
      · change v.1 = (Df v).1; rfl
      · change (Df (v.1, 0)).2 + b * v.2 = (Df v).2
        conv_rhs => rw [hv]
        rw [map_add, map_smul]; dsimp [b, smul_eq_mul]; ring
    have hstrict : HasStrictFDerivAt Φ (e_inv : Param p × ℂ →L[ℂ] Param p × ℂ) (t_lam, w_j z) := by
      rwa [he_eq]
    have hev_inj : ∀ᶠ p' in 𝓝 (t_lam, w_j z), hstrict.localInverse Φ e_inv (t_lam, w_j z) (Φ p') = p' :=
      hstrict.eventually_left_inverse
    have hpair1 : ContinuousAt (fun z' => (tzOfE ζ z' (E_j z'), w_j z')) z := hγ_d.continuousAt.prodMk hwj_at.continuousAt
    have hpair2_mem : (t_lam, f_j z) ∈ ball (0 : Param p) r_t ×ˢ ball y₀ r_y :=
      ⟨ht_lam_rt, hf_eq_h ▸ (hL_h t_lam ht_lam_rt).1⟩
    have hpair2_c : ContinuousAt (fun z' => (tzOfE ζ z' (E_j z'), f_j z')) z := hγ_d.continuousAt.prodMk hf_at_d.continuousAt
    have hL_comp_c : ContinuousAt (fun z' => (tzOfE ζ z' (E_j z'), L (tzOfE ζ z' (E_j z'), f_j z'))) z :=
      hγ_d.continuousAt.prodMk
        (ContinuousAt.comp (g := L) (f := fun z' => (tzOfE ζ z' (E_j z'), f_j z'))
          (hL_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hpair2_mem)) hpair2_c)
    have h1 := hpair1.eventually hev_inj
    have hev_inj2 : ∀ᶠ p' in 𝓝 (t_lam, L (t_lam, f_j z)),
        hstrict.localInverse Φ e_inv (t_lam, w_j z) (Φ p') = p' := by rwa [hL_at_z]
    have h2 := hL_comp_c.eventually hev_inj2
    have h3 : ∀ᶠ z' in 𝓝 z, (tzOfE ζ z' (E_j z'), f_j z') ∈ ball (0 : Param p) r_t ×ˢ ball y₀ r_y :=
      hpair2_c.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds hpair2_mem)
    have h4 : ∀ᶠ z' in 𝓝 z, z' ≠ 0 ∧ r₁ < ‖z'‖ ∧ ‖z'‖ < R_j' := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne,
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz_ann.1, hz_ann.2.trans hRj'_gt⟩]
        with z' hne hmem; exact ⟨hne, hmem.1, hmem.2⟩
    filter_upwards [h1, h2, h3, h4] with z' hz1 hz2 hz3 ⟨hz'ne, hz'1, hz'2⟩
    have hΦ_eq : Φ (tzOfE ζ z' (E_j z'), w_j z') = Φ (tzOfE ζ z' (E_j z'), L (tzOfE ζ z' (E_j z'), f_j z')) := by
      refine Prod.ext rfl ?_
      dsimp only [Φ]
      rw [paramZ_tzOfE hζ_ne hz'ne, paramE_tzOfE, (hwj_proj z' hz'1 hz'2).2]
      have hLG := (hL_G _ hz3.1 _ hz3.2).2
      rw [hζ_eq', paramZ_tzOfE hζ_ne hz'ne, paramE_tzOfE] at hLG
      exact hLG.symm
    rw [hΦ_eq] at hz1
    exact congrArg Prod.snd (hz1.symm.trans hz2)
  -- Differentiate `w_j = L (tzOfE ζ · (E_j ·), f_j ·)` at `z` and bound `‖deriv f_j z‖`.
  have hL_at_mem : (t_lam, f_j z) ∈ ball (0 : Param p) r_t ×ˢ ball y₀ r_y :=
    ⟨ht_lam_rt, hf_eq_h ▸ (hL_h t_lam ht_lam_rt).1⟩
  have hL_at_d : DifferentiableAt ℂ L (t_lam, f_j z) :=
    hL_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds hL_at_mem)
  have hγ_hd := hasDerivAt_tzOfE hζ_ne harg_slit hE_d hz_bR
  have hcomp_d : HasDerivAt (fun z' => L (tzOfE ζ z' (E_j z'), f_j z'))
      (fderiv ℂ L (t_lam, f_j z)
        ((fun k => if hk : k.val = 0 then -Complex.I / z
          else
            let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
            if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
            else (deriv (fun z' => E_j z' i) z).2),
         deriv f_j z)) z :=
    ((hL_at_d.hasFDerivAt.comp z (hasDerivAt_prodMk hγ_hd hf_at_d.hasDerivAt).hasFDerivAt).hasDerivAt).congr_deriv
      (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul])
  have hder_chain := (hwj_at.hasDerivAt.congr_of_eventuallyEq hL_ev.symm).unique hcomp_d
  rw [fderiv_param_prod_expand hL_at_d] at hder_chain
  have hdE_bd : ∀ i : Fin p, ‖deriv (fun z' => E_j z' i) z‖ ≤ 1 / A_const := fun i => by
    have hsub_D : closedBall z d ⊆ E := fun w hw => mem_closedBall_zero_iff.mpr (by
      have h1 : ‖w - z‖ ≤ d := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri
      linarith only [htri, h1, hzn])
    have hcb := cauchy_deriv_bound (g := fun w => (E_j w i).1) (M := ε_j) hd_pos hε_pos.le
      (fun w hw => (differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsub_D hw)).trans_lt hR_gt)))) i).fst.continuousAt.continuousWithinAt)
      (fun w hw => (differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsub_D (ball_subset_closedBall hw))).trans_lt hR_gt)))) i).fst.differentiableWithinAt)
      (fun w hw => (norm_fst_le _).trans (hE_bd w (mem_closedBall_zero_iff.mp (hsub_D (sphere_subset_closedBall hw))) i))
    have hcb2 := cauchy_deriv_bound (g := fun w => (E_j w i).2) (M := ε_j) hd_pos hε_pos.le
      (fun w hw => (differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsub_D hw)).trans_lt hR_gt)))) i).snd.continuousAt.continuousWithinAt)
      (fun w hw => (differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsub_D (ball_subset_closedBall hw))).trans_lt hR_gt)))) i).snd.differentiableWithinAt)
      (fun w hw => (norm_snd_le _).trans (hE_bd w (mem_closedBall_zero_iff.mp (hsub_D (sphere_subset_closedBall hw))) i))
    have hEi_d := differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds hz_bR)) i
    have hdeq : deriv (fun z' => E_j z' i) z = (deriv (fun z' => (E_j z' i).1) z, deriv (fun z' => (E_j z' i).2) z) :=
      (hasDerivAt_prodMk hEi_d.fst.hasDerivAt hEi_d.snd.hasDerivAt).deriv
    rw [hdeq, Prod.norm_def]
    exact max_le (hcb.trans hεd_le) (hcb2.trans hεd_le)
  have hang_bd : ‖angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ ≤ C_lip := by
    have hξ_E : w_ext ζ ∈ E := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (hwe_T ζ hζ_n))
    have hcb := cauchy_deriv_bound (M := C_lip * A.s₂) hs2 (mul_nonneg hClip_pos.le hs2.le)
      (g := fun τ : ℂ => A.F_rc ζ_m θ (angleParam τ) (w_ext ζ) - w_ext ζ)
      (fun τ hτ => by
        have hm : angleParam (p := p) τ ∈ ball (0 : Param p) (4 * A.s₂) :=
          mem_ball_zero_iff.mpr (by rw [norm_angleParam]; linarith only [mem_closedBall_zero_iff.mp hτ, hs2])
        exact ((((A.hF_rc ζ_m hζ_m θ hθ_Icc).diff _ hξ_E).differentiableAt (isOpen_ball.mem_nhds hm) |>.comp τ
          angleParam_diff.differentiableAt).sub (differentiableAt_const _)).continuousAt.continuousWithinAt)
      (fun τ hτ => by
        have hm : angleParam (p := p) τ ∈ ball (0 : Param p) (4 * A.s₂) :=
          mem_ball_zero_iff.mpr (by rw [norm_angleParam]; linarith only [mem_ball_zero_iff.mp hτ, hs2])
        exact ((((A.hF_rc ζ_m hζ_m θ hθ_Icc).diff _ hξ_E).differentiableAt (isOpen_ball.mem_nhds hm) |>.comp τ
          angleParam_diff.differentiableAt).sub (differentiableAt_const _)).differentiableWithinAt)
      (fun τ hτ => by
        have hτn : ‖τ‖ = A.s₂ := by simpa [mem_sphere_zero_iff_norm] using hτ
        have hm : angleParam (p := p) τ ∈ ball (0 : Param p) (4 * A.s₂ / 2) :=
          mem_ball_zero_iff.mpr (by rw [norm_angleParam, hτn]; linarith only [hs2])
        have hlip := (A.hF_rc ζ_m hζ_m θ hθ_Icc).lipschitz hξ_E hm (mem_ball_self (by linarith only [hs2]))
          (by rw [dist_zero_left, norm_angleParam, hτn]; linarith only [hs2])
        rw [(A.hF_rc ζ_m hζ_m θ hθ_Icc).base _ hξ_E, dist_zero_left, norm_angleParam, hτn, dist_eq_norm, norm_sub_rev] at hlip
        exact hlip.trans_eq (by dsimp only [C_lip]; ring))
    have hdeq : deriv (fun τ : ℂ => A.F_rc ζ_m θ (angleParam τ) (w_ext ζ) - w_ext ζ) 0 =
        angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) := by
      rw [deriv_sub_const]; unfold angleDeriv; congr 1; funext τ; rw [zero_add]
    rw [hdeq] at hcb; exact hcb.trans_eq (by field_simp [hs2.ne'])
  have hlead_lb : A.c_65 ≤ ‖deriv w_ext ζ - (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ := by
    have h65 := A.h65 ζ_m hζ_m θ hθ_Icc
    dsimp only at h65; rw [hζ_eq'] at h65
    have hwn : ‖w_ext ζ‖ = 1 := hwe_T ζ hζ_n
    have hw_ne : w_ext ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; norm_num)
    have hfac : deriv w_ext ζ - (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) =
        (w_ext ζ / ζ) * (ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) / w_ext ζ) := by
      field_simp [hζ_ne, hw_ne]; ring
    rw [hfac, norm_mul, norm_div, hwn, hζ_n, div_one, one_mul]
    exact h65.2.1.trans (Complex.re_le_norm _)
  have hsum_split :
      (∑ k : Fin (1 + 2 * p),
        (if hk : k.val = 0 then -Complex.I / z
         else
           let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
           if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
           else (deriv (fun z' => E_j z' i) z).2) *
        deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0) =
      (-Complex.I / z) * deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 +
      ∑ k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)),
        (let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
         if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
         else (deriv (fun z' => E_j z' i) z).2) *
        deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (1 + 2 * p)))]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k hk => ?_)
    have hne0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
    simp [hne0]
  rw [hsum_split] at hder_chain
  have hrest_bd : ‖∑ k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)),
      (let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
       if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
       else (deriv (fun z' => E_j z' i) z).2) *
      deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0‖ ≤
      (2 * (p : ℝ)) * C_71 / A_const := by
    calc ‖_‖ ≤ ∑ k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)),
          ‖(let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
            if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
            else (deriv (fun z' => E_j z' i) z).2) *
           deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)), (1 / A_const) * C_71 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hne0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          rw [norm_mul]
          have h1 : ‖(let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
              if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
              else (deriv (fun z' => E_j z' i) z).2)‖ ≤ 1 / A_const := by
            let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
            dsimp only; split_ifs
            · exact (norm_fst_le _).trans (hdE_bd i)
            · exact (norm_snd_le _).trans (hdE_bd i)
          have h2 := hf_eq_h.symm ▸ hL_der'.2.1 k hne0
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Finset.univ.erase (0 : Fin (1 + 2 * p))).card : ℝ) * ((1 / A_const) * C_71) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (p : ℝ)) * C_71 / A_const := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            show 1 + 2 * p - 1 = 2 * p by omega]
          push_cast; ring
  have hsq_ge : d ≤ Real.sqrt d := by
    have := Real.sqrt_le_sqrt (show d ^ 2 ≤ d by nlinarith only [hd_pos, hd_half])
    rwa [Real.sqrt_sq hd_pos.le] at this
  have hz_inv_diff : ‖(-Complex.I / z) - (-Complex.I / ζ)‖ ≤ 2 * d := by
    have : (-Complex.I / z) - (-Complex.I / ζ) = -Complex.I * (ζ - z) / (z * ζ) := by field_simp [hz_ne, hζ_ne]; ring
    rw [this, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, hζ_n, mul_one, hzn,
      show ζ - z = (d : ℂ) * ζ by dsimp only [z]; push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le, hζ_n, mul_one]
    rw [div_le_iff₀ (by linarith only [hd_q])]; nlinarith only [hd_pos, hd_half]
  have hd0_bd : ‖(-Complex.I / z) * deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
      (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ ≤ (2 * C_71 + 2 * C_lip) * Real.sqrt d := by
    have h1 : ‖deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
        angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)‖ ≤ C_71 * Real.sqrt d := by
      have h := hL_der'.1; rw [← hf_eq_h, hζ_eq'] at h; exact h
    have hz_inv_n : ‖-Complex.I / z‖ ≤ 2 := by
      rw [norm_div, norm_neg, Complex.norm_I, hzn, div_le_iff₀ (by linarith only [hd_q])]; linarith only [hd_half]
    have heq_sp : (-Complex.I / z) * deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
        (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) =
        (-Complex.I / z) * (deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
          angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)) +
        ((-Complex.I / z) - (-Complex.I / ζ)) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ) := by ring
    rw [heq_sp]
    have ht1 := (norm_mul_le (-Complex.I / z) (deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
      angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ))).trans (mul_le_mul hz_inv_n h1 (norm_nonneg _) (by norm_num))
    have ht2 := (norm_mul_le ((-Complex.I / z) - (-Complex.I / ζ)) (angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ))).trans
      (mul_le_mul hz_inv_diff hang_bd (norm_nonneg _) (by positivity))
    have htri := norm_add_le ((-Complex.I / z) * (deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
      angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ))) (((-Complex.I / z) - (-Complex.I / ζ)) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ))
    nlinarith only [htri, ht1, ht2, hsq_ge, hClip_pos]
  have hw_lip_z : ‖deriv w_ext z - deriv w_ext ζ‖ ≤ M_w * d := by
    have hzd : ‖z - ζ‖ = d := by
      rw [show z - ζ = -((d : ℂ) * ζ) by dsimp only [z]; push_cast; ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hζ_n, mul_one]
    have := hw_der_lip ζ hζ_T z (by rw [hzd]; exact hd_δw)
    rwa [hzd] at this
  have hM_w_nn : 0 ≤ M_w := by
    by_contra hlt; push Not at hlt
    linarith only [hw_lip_z, norm_nonneg (deriv w_ext z - deriv w_ext ζ), mul_neg_of_neg_of_pos hlt hd_pos]
  have hprod_lb : A.c_65 / 2 ≤ ‖deriv f_j z‖ * ‖deriv (fun y' : ℂ => L (t_lam, y')) (f_j z)‖ := by
    have hval_eq : deriv f_j z * deriv (fun y' : ℂ => L (t_lam, y')) (f_j z) =
        (deriv w_ext ζ - (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)) +
        (deriv w_j z - deriv w_ext z) + (deriv w_ext z - deriv w_ext ζ) -
        ((-Complex.I / z) * deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
          (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)) -
        ∑ k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)),
          (let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
           if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
           else (deriv (fun z' => E_j z' i) z).2) *
          deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0 := by
      linear_combination -hder_chain
    have hA_err : C_53 * (1 + B) / A_const + (2 * (p : ℝ)) * C_71 / A_const ≤ A.c_65 / 4 := by
      have hmul := (div_le_iff₀ hc65).mp hA_err2
      rw [← add_div, div_le_div_iff₀ hA_pos (by norm_num)]; linarith only [hmul]
    have hsq_err : (2 * C_71 + M_w + 2 * C_lip) * Real.sqrt d ≤ A.c_65 / 4 := by
      have h1 : 2 * C_71 + M_w + 2 * C_lip ≤ 4 * (C_71 + max M_w 0 + 2 * C_lip + 1) := by
        linarith only [hC_71, hClip_pos, le_max_left M_w 0, le_max_right M_w 0]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg d)
      have h3 := mul_le_mul_of_nonneg_left hd_sq (show 0 ≤ 4 * (C_71 + max M_w 0 + 2 * C_lip + 1) by positivity)
      have h4 : 4 * (C_71 + max M_w 0 + 2 * C_lip + 1) *
          (A.c_65 / (16 * (C_71 + max M_w 0 + 2 * C_lip + 1))) = A.c_65 / 4 := by field_simp; ring
      linarith only [h2, h3, h4]
    rw [← norm_mul, hval_eq]
    set a := deriv w_ext ζ - (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)
    set b1 := deriv w_j z - deriv w_ext z
    set b2 := deriv w_ext z - deriv w_ext ζ
    set b3 := (-Complex.I / z) * deriv (fun s : ℂ => L (t_lam + (Pi.single 0 s : Param p), f_j z)) 0 -
      (-Complex.I / ζ) * angleDeriv (A.F_rc ζ_m θ) 0 (w_ext ζ)
    set b4 := ∑ k ∈ Finset.univ.erase (0 : Fin (1 + 2 * p)),
      (let i : Fin p := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
       if (k.val - 1) % 2 = 0 then (deriv (fun z' => E_j z' i) z).1
       else (deriv (fun z' => E_j z' i) z).2) *
      deriv (fun s : ℂ => L (t_lam + (Pi.single k s : Param p), f_j z)) 0
    have htri : ‖a‖ ≤ ‖a + b1 + b2 - b3 - b4‖ + (‖b1‖ + ‖b2‖ + ‖b3‖ + ‖b4‖) := by
      have h1 : ‖a‖ ≤ ‖a + b1 + b2 - b3 - b4‖ + ‖b4 + b3 - b2 - b1‖ := by
        simpa only [show (a + b1 + b2 - b3 - b4) + (b4 + b3 - b2 - b1) = a by ring] using
          norm_add_le (a + b1 + b2 - b3 - b4) (b4 + b3 - b2 - b1)
      have h2 : ‖b4 + b3 - b2 - b1‖ ≤ ‖b4‖ + ‖b3‖ + ‖b2‖ + ‖b1‖ :=
        (norm_sub_le (b4 + b3 - b2) b1).trans
          (add_le_add ((norm_sub_le (b4 + b3) b2).trans (add_le_add (norm_add_le b4 b3) le_rfl)) le_rfl)
      linarith only [h1, h2]
    have hb2_sq : M_w * d ≤ M_w * Real.sqrt d := mul_le_mul_of_nonneg_left hsq_ge hM_w_nn
    linarith only [htri, hlead_lb, hdwj_w_bd, hw_lip_z, hb2_sq, hd0_bd, hrest_bd, hA_err, hsq_err]
  have hdf_lb : A.c_65 / (2 * C_71) / d ≤ ‖deriv f_j z‖ := by
    have hdy_bd := hf_eq_h.symm ▸ hL_der'.2.2
    have h1 : A.c_65 / 2 ≤ ‖deriv f_j z‖ * (C_71 * d) :=
      hprod_lb.trans (mul_le_mul_of_nonneg_left hdy_bd (norm_nonneg _))
    rw [div_div, div_le_iff₀ (by positivity)]; linarith only [h1]
  -- Apply `controllerSpeed_affine_lower` with the uniform bounds `B_num`, `B_den`.
  let w_fn : ℂ → ℂ × ℂ := W_j i₀
  let c_fn : ℂ → ℂ × ℂ := fun z' => cCol V c₀ i₀ z' (E_j z')
  have hvRow : ∀ z', vRow V z' (E_j z') i₀ = w_fn z' := fun z' => by
    apply Prod.ext <;> simp [vRow, w_fn, hE_eq, rows]
  have hE0_d : DifferentiableAt ℂ (fun z' => E_j z' i₀) z :=
    differentiableAt_pi.mp (hE_d.differentiableAt (isOpen_ball.mem_nhds hz_bR)) i₀
  have hwd_at : DifferentiableAt ℂ w_fn z :=
    (hE0_d.add (values_diff (V i₀) z)).congr_of_eventuallyEq
      (Eventually.of_forall fun z' => by apply Prod.ext <;> simp [w_fn, hE_eq, rows])
  have hc_ne_z : product (w_fn z) (values c₀ z) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hc0_lb z hz_bR))
  have hcd_at : DifferentiableAt ℂ c_fn z := by
    have hcd0 := values_diff c₀ z
    have hpd : DifferentiableAt ℂ (fun z' => (product (w_fn z') (values c₀ z'))⁻¹) z :=
      ((hwd_at.fst.mul hcd0.fst).add (hwd_at.snd.mul hcd0.snd)).inv hc_ne_z
    exact (hpd.smul hcd0).congr_of_eventuallyEq (Eventually.of_forall fun z' => by simp [c_fn, cCol, hvRow])
  have hwc_z : product (w_fn z) (c_fn z) = 1 := by
    simpa only [c_fn, hvRow] using product_cCol_self (V := V) (c₀ := c₀) (i₀ := i₀) (z := z) (E := E_j z) (by rwa [hvRow])
  have hev_aff : (fun z' => (product (w_fn z') (values u_pair z'))⁻¹ • values u_pair z') =ᶠ[𝓝 z]
      fun z' => c_fn z' + f_j z' • (-(w_fn z').2, (w_fn z').1) := by
    filter_upwards [isOpen_ball.mem_nhds hz_bR] with z' hz'
    have hcn : product (vRow V z' (E_j z') i₀) (values c₀ z') ≠ 0 := by
      rw [hvRow]; exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hc0_lb z' hz'))
    have hne := hu0_ne z' hz'
    have hun : product (vRow V z' (E_j z') i₀) (divideColumn w_fn u_pair z') = 1 := by
      rw [hvRow]; dsimp only [w_fn] at hne ⊢
      unfold divideColumn
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, product] at hne ⊢
      field_simp [hne]
    have hrecon := coord_recon (product_cCol_self hcn) hun
    rw [← hf_eq z'] at hrecon
    simpa only [divideColumn, c_fn, bDir, hvRow] using hrecon
  have hf_n : ‖f_j z‖ ≤ B_f := by
    rw [hf_eq_h]
    have h1 : ‖A.h_rc ζ_m θ t_lam y₀ - y₀‖ < r_y := by
      have := mem_ball.mp hy_half_mem; rw [dist_eq_norm] at this; linarith only [this, hr_y]
    have htri := norm_add_le (A.h_rc ζ_m θ t_lam y₀ - y₀) y₀; rw [sub_add_cancel] at htri
    dsimp only [B_f]; linarith only [htri, h1, hy₀_bd]
  have hc_n : ‖c_fn z‖ ≤ B_c := by
    dsimp only [c_fn, cCol]; rw [hvRow, norm_smul, norm_inv]
    calc ‖product (w_fn z) (values c₀ z)‖⁻¹ * ‖values c₀ z‖
        ≤ (1 / 4 : ℝ)⁻¹ * max M_c0 0 :=
          mul_le_mul (inv_anti₀ (by norm_num) (hc0_lb z hz_bR))
            ((hM_c0 z hzE).trans (le_max_left _ _)) (norm_nonneg _) (by norm_num)
      _ = B_c := by dsimp only [B_c]; norm_num
  have hw_n : ‖w_fn z‖ ≤ B_w := by
    have : w_fn z = values (V i₀) z + E_j z i₀ := by apply Prod.ext <;> simp [w_fn, hE_eq, rows]
    rw [this]; calc ‖_ + _‖ ≤ ‖values (V i₀) z‖ + ‖E_j z i₀‖ := norm_add_le _ _
      _ ≤ max M_V0 0 + 1 := add_le_add ((hM_V0 z hzE).trans (le_max_left _ _))
          ((hE_bd z hz_ann.2.le i₀).trans (by linarith only [hε_le_d, hd_q]))
  have hdw_n : ‖deriv w_fn z‖ ≤ B_dw := by
    have heq : w_fn = values (V i₀) + fun z' => E_j z' i₀ := by
      funext z'; apply Prod.ext <;> simp [w_fn, hE_eq, rows]
    have h1 : deriv w_fn z = deriv (values (V i₀)) z + deriv (fun z' => E_j z' i₀) z := by
      rw [heq]; exact (HasDerivAt.add (values_diff (V i₀) z).hasDerivAt hE0_d.hasDerivAt).deriv
    rw [h1]
    calc ‖_ + _‖ ≤ ‖deriv (values (V i₀)) z‖ + ‖deriv (fun z' => E_j z' i₀) z‖ := norm_add_le _ _
      _ ≤ max M_dV0 0 + 1 := add_le_add ((hM_dV0 z hzE).trans (le_max_left _ _))
          ((hdE_bd i₀).trans ((div_le_one hA_pos).mpr hA_ge1))
  have hdc_n : ‖deriv c_fn z‖ ≤ B_dc := by
    let pr : ℂ → ℂ := fun z' => product (w_fn z') (values c₀ z')
    have hcd0 := values_diff c₀ z
    have hpr_d : HasDerivAt pr
        ((deriv w_fn z).1 * (values c₀ z).1 + (w_fn z).1 * (deriv (values c₀) z).1 +
         ((deriv w_fn z).2 * (values c₀ z).2 + (w_fn z).2 * (deriv (values c₀) z).2)) z := by
      have hw1 : HasDerivAt (fun z' => (w_fn z').1) (deriv w_fn z).1 z := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp z hwd_at.hasDerivAt.hasFDerivAt).hasDerivAt
      have hw2 : HasDerivAt (fun z' => (w_fn z').2) (deriv w_fn z).2 z := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp z hwd_at.hasDerivAt.hasFDerivAt).hasDerivAt
      have hc1 : HasDerivAt (fun z' => (values c₀ z').1) (deriv (values c₀) z).1 z := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp z hcd0.hasDerivAt.hasFDerivAt).hasDerivAt
      have hc2 : HasDerivAt (fun z' => (values c₀ z').2) (deriv (values c₀) z).2 z := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp z hcd0.hasDerivAt.hasFDerivAt).hasDerivAt
      exact (hw1.mul hc1).add (hw2.mul hc2)
    have hc_der : deriv c_fn z =
        (pr z)⁻¹ • deriv (values c₀) z + (-(deriv pr z) / (pr z) ^ 2) • values c₀ z := by
      have heq_c : c_fn = pr⁻¹ • values c₀ := by
        funext z'; simp [c_fn, cCol, hvRow, pr]
      rw [heq_c, ((hpr_d.inv hc_ne_z).smul hcd0.hasDerivAt).deriv, hpr_d.deriv]; rfl
    have hpr_lb : (1 / 4 : ℝ) ≤ ‖pr z‖ := hc0_lb z hz_bR
    have hdpr_bd : ‖deriv pr z‖ ≤ 2 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0) := by
      rw [hpr_d.deriv]
      have h1 : ‖(deriv w_fn z).1 * (values c₀ z).1‖ ≤ B_dw * max M_c0 0 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_fst_le _).trans hdw_n) ((norm_fst_le _).trans ((hM_c0 z hzE).trans (le_max_left M_c0 0))) (norm_nonneg _) hB_dw_nn)
      have h2 : ‖(w_fn z).1 * (deriv (values c₀) z).1‖ ≤ B_w * max M_dc0 0 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_fst_le _).trans hw_n) ((norm_fst_le _).trans ((hM_dc0 z hzE).trans (le_max_left M_dc0 0))) (norm_nonneg _) hB_w_nn)
      have h3 : ‖(deriv w_fn z).2 * (values c₀ z).2‖ ≤ B_dw * max M_c0 0 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_snd_le _).trans hdw_n) ((norm_snd_le _).trans ((hM_c0 z hzE).trans (le_max_left M_c0 0))) (norm_nonneg _) hB_dw_nn)
      have h4 : ‖(w_fn z).2 * (deriv (values c₀) z).2‖ ≤ B_w * max M_dc0 0 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_snd_le _).trans hw_n) ((norm_snd_le _).trans ((hM_dc0 z hzE).trans (le_max_left M_dc0 0))) (norm_nonneg _) hB_w_nn)
      have htri : ‖(deriv w_fn z).1 * (values c₀ z).1 + (w_fn z).1 * (deriv (values c₀) z).1 +
          ((deriv w_fn z).2 * (values c₀ z).2 + (w_fn z).2 * (deriv (values c₀) z).2)‖ ≤
          ‖(deriv w_fn z).1 * (values c₀ z).1‖ + ‖(w_fn z).1 * (deriv (values c₀) z).1‖ +
          (‖(deriv w_fn z).2 * (values c₀ z).2‖ + ‖(w_fn z).2 * (deriv (values c₀) z).2‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      dsimp only [B_dw, B_w] at h1 h2 h3 h4
      linarith only [htri, h1, h2, h3, h4]
    rw [hc_der]
    have ht1 : ‖(pr z)⁻¹ • deriv (values c₀) z‖ ≤ 4 * max M_dc0 0 := by
      rw [norm_smul, norm_inv]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hpr_lb) ((hM_dc0 z hzE).trans (le_max_left M_dc0 0)) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have ht2 : ‖(-(deriv pr z) / (pr z) ^ 2) • values c₀ z‖ ≤
        32 * max M_c0 0 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0) := by
      rw [norm_smul, norm_div, norm_neg, norm_pow]
      have hinv : 1 / ‖pr z‖ ^ 2 ≤ 16 := by
        have hsq : (1 / 16 : ℝ) ≤ ‖pr z‖ ^ 2 := by nlinarith only [hpr_lb]
        rw [div_le_iff₀ (by linarith only [hsq])]; linarith only [hsq]
      calc ‖deriv pr z‖ / ‖pr z‖ ^ 2 * ‖values c₀ z‖
          = (1 / ‖pr z‖ ^ 2) * ‖deriv pr z‖ * ‖values c₀ z‖ := by ring
        _ ≤ 16 * (2 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0)) * max M_c0 0 :=
            mul_le_mul (mul_le_mul hinv hdpr_bd (norm_nonneg _) (by norm_num))
              ((hM_c0 z hzE).trans (le_max_left M_c0 0)) (norm_nonneg _) (by positivity)
        _ = 32 * max M_c0 0 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0) := by ring
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hu_n : ‖c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1)‖ ≤ B_c + B_f * B_w := by
    have hb_n : ‖(-(w_fn z).2, (w_fn z).1)‖ ≤ B_w := by
      rw [Prod.norm_def, norm_neg]; exact max_le ((norm_snd_le _).trans hw_n) ((norm_fst_le _).trans hw_n)
    calc ‖_ + _‖ ≤ ‖c_fn z‖ + ‖f_j z‖ * ‖(-(w_fn z).2, (w_fn z).1)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul _ _).le)
      _ ≤ B_c + B_f * B_w := add_le_add hc_n (mul_le_mul hf_n hb_n (norm_nonneg _) hB_f_nn)
  have hdv_n : ‖deriv c_fn z + f_j z • (-(deriv w_fn z).2, (deriv w_fn z).1)‖ ≤ B_dc + B_f * B_dw := by
    have hb_n : ‖(-(deriv w_fn z).2, (deriv w_fn z).1)‖ ≤ B_dw := by
      rw [Prod.norm_def, norm_neg]; exact max_le ((norm_snd_le _).trans hdw_n) ((norm_fst_le _).trans hdw_n)
    calc ‖_ + _‖ ≤ ‖deriv c_fn z‖ + ‖f_j z‖ * ‖(-(deriv w_fn z).2, (deriv w_fn z).1)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul _ _).le)
      _ ≤ B_dc + B_f * B_dw := add_le_add hdc_n (mul_le_mul hf_n hb_n (norm_nonneg _) hB_f_nn)
  have hrem_bd : ‖det (c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1))
      (deriv c_fn z + f_j z • (-(deriv w_fn z).2, (deriv w_fn z).1))‖ ≤ B_num := by
    have hdet_le : ∀ a b : ℂ × ℂ, ‖det a b‖ ≤ 2 * ‖a‖ * ‖b‖ := fun a b => by
      calc ‖a.1 * b.2 - a.2 * b.1‖ ≤ ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ :=
            add_le_add (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖a‖ * ‖b‖ := by ring
    exact (hdet_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu_n (by norm_num)) hdv_n (norm_nonneg _) (by positivity))
  have hden_bd : ‖(c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1)).1‖ ^ 2 +
      ‖(c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1)).2‖ ^ 2 ≤ B_den := by
    have h1 := (norm_fst_le _).trans hu_n
    have h2 := (norm_snd_le _).trans hu_n
    dsimp only [B_den]
    nlinarith only [h1, h2, norm_nonneg (c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1)).1,
      norm_nonneg (c_fn z + f_j z • (-(w_fn z).2, (w_fn z).1)).2]
  have hf_large : 2 * B_num ≤ ‖deriv f_j z‖ := by
    have h1 := (le_div_iff₀ (show 0 < 4 * C_71 * (B_num + 1) by positivity)).mp hd_num
    have h2 : 2 * B_num ≤ A.c_65 / (2 * C_71) / d := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith only [h1, hC_71, hB_num_nn, hd_pos]
    exact h2.trans hdf_lb
  have hspd := controllerSpeed_affine_lower hB_den hwd_at hcd_at hf_at_d
    (hu0_ne z hz_bR) hwc_z hev_aff hf_large hrem_bd hden_bd
  calc c_spd / d = (A.c_65 / (2 * C_71) / d) / (2 * B_den) := by dsimp only [c_spd]; ring
    _ ≤ ‖deriv f_j z‖ / (2 * B_den) := div_le_div_of_nonneg_right hdf_lb (by positivity)
    _ ≤ controllerSpeed u_pair z := hspd

/-- **Section 7.2 (eq. 7.2)**: for any critical separated proper family `V` (`p ≥ 3`),
there is `c > 0` such that every admissible perturbation `W` and stabilizing controller `u`
satisfies `c ≤ maxDist factorDist (rows V) W * (1 + max deg u.1 deg u.2)`. -/
theorem critical_degree_lower [NeZero p] (hp : 3 ≤ p) (he : (e : ℂ) ∈ E)
    (hv : ProperRows e V) (hd : DistinctPlants V) (hs : Separated V)
    (hcrit : Critical e V) :
    ∃ c : ℝ, 0 < c ∧ ∀ W, Ambient e W → ∀ u : PairR, Works e W u →
      c ≤ maxDist factorDist (rows V) W * (1 + (max u.1.natDegree u.2.natDegree : ℕ) : ℝ) := by
  by_contra hneg
  let i₀ : Fin p := ⟨0, by omega⟩
  obtain ⟨W, U_seq, ε, g, hW_spec, hε_t, hg_norm, hg_lim, hno_fast⟩ :=
    hcrit.slow_sequence hp hv hd hs i₀ hneg
  obtain ⟨c₀, hc⟩ := bezout (hv i₀).1
  obtain ⟨C⟩ := exists_cover_family hp hs hc hg_norm
  obtain ⟨T_cov⟩ := C.exists_transport hp hs hc
  let E_seq : ℕ → ℂ → Fin p → ℂ × ℂ := fun j z i => W j i z - rows V i z
  let u_j : ℕ → Row := fun j => divideColumn (W j i₀) (U_seq j)
  let f_j : ℕ → ℂ → ℂ := fun j z => det (cCol V c₀ i₀ z (E_seq j z)) (u_j j z)
  have hE_bd : ∀ j z, ‖z‖ ≤ 1 → ∀ i, ‖W j i z - rows V i z‖ ≤ ε j := fun j z hz i => by
    have h1 := length_le_factor (ambient_rows hv i).cont ((hW_spec j).1 i).cont (mem_closedBall_zero_iff.mpr hz)
    have h2 := dist_le_max factorDist (rows V) (W j) i
    have hlen : ‖W j i z - rows V i z‖ ≤ length₂ (W j i z - rows V i z) := by
      rw [Prod.norm_def]; exact max_le (first_le_length _) (second_le_length _)
    exact hlen.trans (h1.trans (h2.trans_eq (hW_spec j).2.2.1.symm))
  obtain ⟨j₀, r_av, hr_av_lt, hR_tail⟩ :=
    exists_tail_perturb_radii hv hs hc (fun j => (hW_spec j).1) (fun j => (hW_spec j).2.1) hε_t hE_bd
  -- Shift sequences by `j₀` so `PerturbLift.perturbed_lift_estimate` receives `∀ j`.
  let W' := fun j => W (j + j₀)
  let U' := fun j => U_seq (j + j₀)
  let ε' := fun j => ε (j + j₀)
  let E' := fun j => E_seq (j + j₀)
  let f' := fun j => f_j (j + j₀)
  choose R_seq hR_gt hE_d hE_sym hf_d hf_sym hf_av hc0_lb hu0_ne using fun j => hR_tail (j + j₀) (Nat.le_add_left j₀ j)
  have hε'_t : Tendsto ε' atTop (𝓝 0) := hε_t.comp (tendsto_add_atTop_nat j₀)
  have hE'_bd : ∀ j z, ‖z‖ ≤ 1 → ∀ i, ‖E' j z i‖ ≤ ε' j := fun j z hz i => hE_bd (j + j₀) z hz i
  have hf'_lim : TendstoLocallyUniformlyOn f' (fun z => det (values c₀ z) (g z)) atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    -- `cCol → values c₀` uniformly on `E`, and `u_j → g` uniformly on `K`.
    have hu_unif : TendstoUniformlyOn (fun j => u_j (j + j₀)) g atTop K :=
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ =>
        (tendsto_add_atTop_nat j₀).eventually
          (Metric.tendstoUniformlyOn_iff.mp
            ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hg_lim K hK_sub hK_comp) δ hδ)
    obtain ⟨M_c0, hM_c0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (values_cont c₀).continuousOn
    have hM_c0_nn : 0 ≤ M_c0 := (norm_nonneg _).trans (hM_c0 0 (mem_closedBall_self zero_le_one))
    obtain ⟨M_g, hM_g⟩ := hK_comp.exists_bound_of_continuousOn (hg_norm.diff.continuousOn.mono hK_sub)
    have hc_unif : TendstoUniformlyOn (fun j z => cCol V c₀ i₀ z (E' j z)) (values c₀) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      have hε_ev := hε'_t.eventually (gt_mem_nhds (by positivity : 0 < δ / (16 * (M_c0 + 1) ^ 2)))
      filter_upwards [hε_ev] with j hj z hz
      have hzE : z ∈ E := ball_subset_closedBall (hK_sub hz)
      have hvRow : vRow V z (E' j z) i₀ = W' j i₀ z := by apply Prod.ext <;> simp [vRow, E', E_seq, W', rows]
      have hden_lb : (1 / 4 : ℝ) ≤ ‖product (W' j i₀ z) (values c₀ z)‖ :=
        hc0_lb j z (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hK_sub hz)).trans_le (by linarith only [hR_gt j])))
      have hdiff_p : ‖product (W' j i₀ z) (values c₀ z) - 1‖ ≤ 2 * ε' j * M_c0 := by
        have heq : product (W' j i₀ z) (values c₀ z) - 1 = product (E' j z i₀) (values c₀ z) := by
          have h1 := hc z
          simp only [rows, E', E_seq, W', product, Prod.fst_sub, Prod.snd_sub] at *; linear_combination h1
        rw [heq]
        have h1 := hE'_bd j z (mem_closedBall_zero_iff.mp hzE) i₀
        have h2 := hM_c0 z hzE
        unfold product
        calc ‖(E' j z i₀).1 * (values c₀ z).1 + (E' j z i₀).2 * (values c₀ z).2‖
            ≤ ‖(E' j z i₀).1‖ * ‖(values c₀ z).1‖ + ‖(E' j z i₀).2‖ * ‖(values c₀ z).2‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ ε' j * M_c0 + ε' j * M_c0 :=
              add_le_add (mul_le_mul ((norm_fst_le _).trans h1) ((norm_fst_le _).trans h2) (norm_nonneg _) (hW_spec _).2.2.2.le)
                (mul_le_mul ((norm_snd_le _).trans h1) ((norm_snd_le _).trans h2) (norm_nonneg _) (hW_spec _).2.2.2.le)
          _ = 2 * ε' j * M_c0 := by ring
      have hne_p : product (W' j i₀ z) (values c₀ z) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_lb)
      rw [dist_eq_norm, show values c₀ z - cCol V c₀ i₀ z (E' j z) =
        ((product (W' j i₀ z) (values c₀ z) - 1) / product (W' j i₀ z) (values c₀ z)) • values c₀ z by
          simp only [cCol, hvRow]
          apply Prod.ext <;> simp [smul_eq_mul] <;> field_simp [hne_p]]
      rw [norm_smul, norm_div]
      calc ‖product (W' j i₀ z) (values c₀ z) - 1‖ / ‖product (W' j i₀ z) (values c₀ z)‖ * ‖values c₀ z‖
          ≤ (2 * ε' j * M_c0) / (1 / 4) * M_c0 := by
            have hε_nn : 0 ≤ ε' j := (hW_spec (j + j₀)).2.2.2.le
            exact mul_le_mul (div_le_div₀ (by positivity) hdiff_p (by norm_num) hden_lb) (hM_c0 z hzE)
              (norm_nonneg _) (by positivity)
        _ = 8 * M_c0 ^ 2 * ε' j := by ring
        _ < δ := by
            have h1 := mul_lt_mul_of_pos_right hj (show 0 < 16 * (M_c0 + 1) ^ 2 by positivity)
            rw [div_mul_cancel₀ _ (by positivity)] at h1
            have hε_nn : 0 ≤ ε' j := (hW_spec (j + j₀)).2.2.2.le
            nlinarith only [h1, hM_c0_nn, hε_nn]
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    let M_b : ℝ := max M_c0 0 + max M_g 0 + 1
    have hM_b : 0 < M_b := by positivity
    have h1 := (Metric.tendstoUniformlyOn_iff.mp hc_unif (δ / (8 * M_b)) (by positivity))
    have h2 := (Metric.tendstoUniformlyOn_iff.mp hu_unif (min 1 (δ / (8 * M_b))) (lt_min one_pos (by positivity)))
    filter_upwards [h1, h2] with j hj1 hj2 z hz
    have hc_d : ‖cCol V c₀ i₀ z (E' j z) - values c₀ z‖ < δ / (8 * M_b) := by
      have := hj1 z hz; rwa [dist_comm, dist_eq_norm] at this
    have hu_d : ‖u_j (j + j₀) z - g z‖ < min 1 (δ / (8 * M_b)) := by
      have := hj2 z hz; rwa [dist_comm, dist_eq_norm] at this
    have hdet_eq : f' j z - det (values c₀ z) (g z) =
        det (cCol V c₀ i₀ z (E' j z) - values c₀ z) (u_j (j + j₀) z) +
        det (values c₀ z) (u_j (j + j₀) z - g z) := by
      dsimp only [f', f_j, E', W']; unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hu_bd : ‖u_j (j + j₀) z‖ ≤ M_b := by
      have htri := norm_add_le (u_j (j + j₀) z - g z) (g z); rw [sub_add_cancel] at htri
      linarith only [htri, hu_d.le.trans (min_le_left _ _), hM_g z hz, le_max_left M_g 0, le_max_left M_c0 0, le_max_right M_c0 0]
    have hdet_le : ∀ a b : ℂ × ℂ, ‖det a b‖ ≤ 2 * ‖a‖ * ‖b‖ := fun a b => by
      calc ‖a.1 * b.2 - a.2 * b.1‖ ≤ ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ :=
            add_le_add (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖a‖ * ‖b‖ := by ring
    rw [dist_comm, dist_eq_norm, hdet_eq]
    have hsum1 := (hdet_le (cCol V c₀ i₀ z (E' j z) - values c₀ z) (u_j (j + j₀) z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_d.le (by norm_num)) (norm_nonneg _))
    have hsum2 := (hdet_le (values c₀ z) (u_j (j + j₀) z - g z)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hM_c0 z (ball_subset_closedBall (hK_sub hz))) (by norm_num))
        (hu_d.le.trans (min_le_right _ _)) (norm_nonneg _) (by linarith only [hM_c0_nn, le_max_left M_c0 0]))
    have htri := norm_add_le (det (cCol V c₀ i₀ z (E' j z) - values c₀ z) (u_j (j + j₀) z))
      (det (values c₀ z) (u_j (j + j₀) z - g z))
    calc ‖_ + _‖ ≤ 2 * (δ / (8 * M_b)) * ‖u_j (j + j₀) z‖ + 2 * M_c0 * (δ / (8 * M_b)) :=
          htri.trans (add_le_add hsum1 hsum2)
      _ ≤ 2 * (δ / (8 * M_b)) * M_b + 2 * M_b * (δ / (8 * M_b)) :=
          add_le_add (mul_le_mul_of_nonneg_left hu_bd (by positivity))
            (mul_le_mul_of_nonneg_right (by linarith only [le_max_left M_c0 0, le_max_right M_g 0]) (by positivity))
      _ = δ / 2 := by field_simp [hM_b.ne']; ring
      _ < δ := half_lt_self hδ
  -- Call `perturbed_lift_estimate` (Prop. 5.3), `exists_cuspAtlas`, `exists_crossingParams`, `cor_6_3`, `local_inverse_branch`.
  obtain ⟨r₁, C_53, w_ext, hr₁_gt, hr₁_lt, hC_53, hwe_eq, ⟨R_e, hR_e_gt, hwe_d, hwe_sym, hwe_T⟩, h53_ev⟩ :=
    perturbed_lift_estimate hp hcrit hs hc hg_norm C T_cov hR_gt (fun j => (hW_spec (j + j₀)).2.2.2)
      hε'_t hE_d hE'_bd (fun j z hz => hE_sym j z (mem_ball_zero_iff.mpr hz))
      hf_d (fun j z hz => hf_sym j z (mem_ball_zero_iff.mpr hz)) hf'_lim ⟨r_av, hr_av_lt, Eventually.of_forall hf_av⟩
  obtain ⟨A⟩ := exists_cuspAtlas C T_cov hp hs hc hr₁_gt.le hr₁_lt hR_e_gt hwe_d hwe_eq
    (fun ζ hζ => mem_sphere_zero_iff_norm.mpr (hwe_T ζ (mem_sphere_zero_iff_norm.mp hζ)))
  obtain ⟨P⟩ := exists_crossingParams A
  obtain ⟨d_63, B_63, M_63, hd_63, hB_63, hM_63, hcor63⟩ :=
    cor_6_3 A P hr₁_lt hR_e_gt hwe_d (fun ζ hζ => mem_sphere_zero_iff_norm.mpr (hwe_T ζ (mem_sphere_zero_iff_norm.mp hζ)))
  obtain ⟨κ, r_t, r_y, d_71, C_71, M_71, hκ, hκ_le, hr_t, hr_t_le, hr_y, hd_71, hd_71_le, hC_71, hM_71, h71⟩ :=
    local_inverse_branch A (fun ζ hζ => mem_sphere_zero_iff_norm.mpr (hwe_T ζ (mem_sphere_zero_iff_norm.mp hζ))) hB_63 (by norm_num : (0 : ℝ) < 2)
  obtain ⟨r_t_half, hr_t_half, _, hunif_half⟩ :=
    h_rc_unif_at_zero A hM_71.le (by positivity : 0 < 36 * r_y) (half_pos hr_y)
  obtain ⟨δ_w, M_w, hδ_w, hM_w, hw_der_lip⟩ : ∃ (δ_w M_w : ℝ), 0 < δ_w ∧ 0 < M_w ∧
      ∀ ζ ∈ T, ∀ z : ℂ, ‖z - ζ‖ ≤ δ_w → ‖deriv w_ext z - deriv w_ext ζ‖ ≤ M_w * ‖z - ζ‖ := by
    let ρ : ℝ := min (1 - r₁) (R_e - 1) / 4
    have hρ : 0 < ρ := by positivity
    let K_ann : Set ℂ := {z : ℂ | 1 - 2 * ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 2 * ρ}
    have hK_comp : IsCompact K_ann :=
      (isCompact_closedBall (0 : ℂ) (1 + 2 * ρ)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hK_sub : K_ann ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R_e} := fun z hz => by
      have hρ1 : 2 * ρ ≤ (1 - r₁) / 2 := by dsimp only [ρ]; linarith only [min_le_left (1 - r₁) (R_e - 1)]
      have hρ2 : 2 * ρ ≤ (R_e - 1) / 2 := by dsimp only [ρ]; linarith only [min_le_right (1 - r₁) (R_e - 1)]
      exact ⟨by linarith only [hz.1, hρ1, hr₁_lt], by linarith only [hz.2, hρ2, hR_e_gt]⟩
    have hopen_ann : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R_e} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hdw_d : DifferentiableOn ℂ (deriv w_ext) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R_e} := hwe_d.deriv hopen_ann
    obtain ⟨M_dw, hM_dw⟩ := hK_comp.exists_bound_of_continuousOn (hdw_d.continuousOn.mono hK_sub)
    let M_dw' : ℝ := max M_dw 1
    let M_w : ℝ := M_dw' / ρ
    refine ⟨ρ, M_w, hρ, by positivity, fun ζ hζ z hdz => ?_⟩
    have hball_K : ∀ w ∈ closedBall ζ ρ, closedBall w ρ ⊆ K_ann := fun w hw u hu => by
      have h1 : ‖w - ζ‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖u - w‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hu
      have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have h3 : ‖u - ζ‖ ≤ 2 * ρ := by
        have := norm_add_le (u - w) (w - ζ); rw [sub_add_sub_cancel] at this; linarith only [this, h1, h2]
      have hhi : ‖u‖ ≤ ‖u - ζ‖ + ‖ζ‖ := by simpa using norm_add_le (u - ζ) ζ
      have hlo : ‖ζ‖ ≤ ‖u‖ + ‖ζ - u‖ := by simpa using norm_add_le u (ζ - u)
      exact ⟨by linarith only [hlo, norm_sub_rev ζ u, h3, hζn], by linarith only [hhi, h3, hζn]⟩
    have hdd_bd : ∀ w ∈ closedBall ζ ρ, ‖deriv (deriv w_ext) w‖ ≤ M_w := fun w hw =>
      cauchy_deriv_bound (M := M_dw') hρ (by positivity)
        (hdw_d.continuousOn.mono fun u hu => hK_sub (hball_K w hw hu))
        (hdw_d.mono fun u hu => hK_sub (hball_K w hw (ball_subset_closedBall hu)))
        (fun u hu => (hM_dw u (hball_K w hw (sphere_subset_closedBall hu))).trans (le_max_left _ _))
    exact (convex_closedBall ζ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv w_ext) (f' := deriv (deriv w_ext)) (C := M_w)
      (fun w hw => (hdw_d.differentiableAt (hopen_ann.mem_nhds
        (hK_sub (hball_K w hw (mem_closedBall_self hρ.le))))).hasDerivAt.hasDerivWithinAt)
      hdd_bd (mem_closedBall_self hρ.le) (by simpa [mem_closedBall, dist_eq_norm] using hdz)
  -- Fix `B = 32` (so `√(2 / B) = 1 / 4`), then pick large `A_const`, then large `j`.
  let B : ℝ := 32
  let C_lip : ℝ := A.K₂ / (2 * A.s₂)
  let C_err : ℝ := C_53 * (1 + B) + C_lip
  let A_const : ℝ := max 1 (max (C_err * Real.exp (2 * A.K₂ / (κ * A.s₂)) / κ + 1)
    (4 * (C_53 * (1 + B) + (2 * (p : ℝ)) * C_71) / A.c_65 + 1))
  have hA_ge1 : 1 ≤ A_const := le_max_left _ _
  have hA_pos : 0 < A_const := lt_of_lt_of_le one_pos hA_ge1
  -- Uniform bounds on `rows V`, `deriv (rows V)`, `values c₀`, `deriv (values c₀)` on `E`.
  obtain ⟨M_c0, hM_c0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (values_cont c₀).continuousOn
  obtain ⟨M_dc0, hM_dc0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (((values_diff c₀).differentiableOn.deriv isOpen_univ).continuousOn.mono (subset_univ _))
  obtain ⟨M_V0, hM_V0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (values_cont (V i₀)).continuousOn
  obtain ⟨M_dV0, hM_dV0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (((values_diff (V i₀)).differentiableOn.deriv isOpen_univ).continuousOn.mono (subset_univ _))
  let B_f : ℝ := M_71 + r_y
  let B_c : ℝ := 4 * max M_c0 0
  let B_w : ℝ := max M_V0 0 + 1
  let B_dw : ℝ := max M_dV0 0 + 1
  let B_dc : ℝ := 4 * max M_dc0 0 + 32 * max M_c0 0 * ((max M_dV0 0 + 1) * max M_c0 0 + (max M_V0 0 + 1) * max M_dc0 0)
  let B_den : ℝ := 2 * (B_c + B_f * B_w) ^ 2 + 1
  let B_num : ℝ := 2 * (B_c + B_f * B_w) * (B_dc + B_f * B_dw)
  have hB_den : 0 < B_den := by positivity
  have hc65 := A.hc_65
  have hClip_pos : 0 < C_lip := by have := A.hK₂; have := A.hs₂; positivity
  have hB_f_nn : 0 ≤ B_f := by linarith
  have hB_c_nn : 0 ≤ B_c := by positivity
  have hB_w_nn : 0 ≤ B_w := by positivity
  have hB_dw_nn : 0 ≤ B_dw := by positivity
  have hB_dc_nn : 0 ≤ B_dc := by positivity
  have hB_num_nn : 0 ≤ B_num := by positivity
  let c_spd : ℝ := A.c_65 / (4 * C_71 * B_den)
  have hc_spd : 0 < c_spd := by positivity
  let d_max : ℝ := min (min d_63 d_71) (min (min δ_w (1 / 4)) (min (min (1 - r₁) (min (r_t / 4) (r_t_half / 4)))
    (min ((A.c_65 / (16 * (C_71 + max M_w 0 + 2 * C_lip + 1))) ^ 2) (A.c_65 / (4 * C_71 * (B_num + 1))))))
  have hd_max : 0 < d_max := lt_min (lt_min hd_63 hd_71) (lt_min (lt_min hδ_w (by norm_num))
    (lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by positivity) (by positivity))))
  have hno_ev : ∀ᶠ j in atTop, ¬ FastOnAnnulus (controllerSpeed (U' j)) (A_const * ε' j) c_spd :=
    (tendsto_add_atTop_nat j₀).eventually (hno_fast A_const c_spd hA_pos hc_spd)
  have hε_ev := hε'_t.eventually (gt_mem_nhds (by positivity : 0 < d_max / (2 * A_const)))
  obtain ⟨j, hj53, hjno, hjε⟩ := (h53_ev.and (hno_ev.and hε_ev)).exists
  apply hjno
  obtain ⟨R_j', hRj'_gt, hRj'_le, w_j, H_j, hwj_d, hwj_proj, _, hHj_d, hHj_0, hHj_re, h53⟩ := hj53
  have hd_le_max : 2 * A_const * ε' j < d_max := by
    have := mul_lt_mul_of_pos_left hjε (by positivity : 0 < 2 * A_const)
    rwa [show 2 * A_const * (d_max / (2 * A_const)) = d_max by field_simp [hA_pos.ne']] at this
  intro d hd_mem
  have hd_pos : 0 < d := (mul_pos hA_pos (hW_spec (j + j₀)).2.2.2).trans hd_mem.1
  have hd_lt_max : d < d_max := by linarith only [hd_mem.2, hd_le_max]
  have hd_q : d ≤ 1 / 4 := hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεd_le : ε' j / d ≤ 1 / A_const := by
    rw [div_le_div_iff₀ hd_pos hA_pos]; linarith only [hd_mem.1]
  have hε_le_d : ε' j ≤ d := by
    have hεp : 0 < ε' j := (hW_spec (j + j₀)).2.2.2
    have h1 : ε' j ≤ A_const * ε' j := le_mul_of_one_le_left hεp.le hA_ge1
    linarith only [h1, hd_mem.1]
  -- Step 1: intersect good angles from `cor_6_3` and `weak_half_bound_of_re_pos`.
  obtain ⟨bad₁, _, hbad₁_vol, hgood₁⟩ := hcor63 d hd_pos (hd_lt_max.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  let bad₂ : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
    B < ‖H_j (((1 - d : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖}
  have hbad₂_vol : volume bad₂ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * Real.pi)) := by
    have hw := weak_half_bound_of_re_pos (s := 1 - d) (B := B) hHj_d hHj_re hHj_0
      (by linarith only [hd_q]) (by linarith only [hd_pos]) (by norm_num : (0 : ℝ) < B)
    have hsq : Real.sqrt (2 / B) = 1 / 4 := by
      dsimp only [B]; rw [show (2 : ℝ) / 32 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at hw
    have hfin : volume bad₂ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono (show bad₂ ⊆ Ioc 0 (2 * Real.pi) from fun _ hx => hx.1)).trans_eq
          (by rw [Real.volume_Ioc, sub_zero]))
    have hreal : volume.real bad₂ ≤ (1 / 4 : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hw
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨S, hS_sub, hS_vol, hS_good⟩ := good_angles_to_Ioo hbad₁_vol hbad₂_vol
  refine ⟨S, hS_sub, hS_vol, fun t ht => ?_⟩
  let t' := if 0 < t then t else t + 2 * Real.pi
  obtain ⟨ht'_Ico, hnb₁, _, hnb₂, hexp_eq⟩ := hS_good t ht
  have hz_eq : Complex.polarCoord.symm (1 - d, t) = ((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ)) := by
    rw [Complex.polarCoord_symm_apply]; dsimp only
    rw [show ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I = Complex.exp ((t : ℂ) * Complex.I) by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin], hexp_eq]
  rw [hz_eq]
  have hH_le : ‖H_j (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t' : ℂ)))‖ ≤ B := by
    by_contra hgt; push Not at hgt
    have ht'_Ioc : t' ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
      by_cases h : 0 < t
      · simp only [t', h, ↓reduceIte]
        exact ⟨h, by linarith only [(hS_sub ht).2, Real.pi_pos]⟩
      · simp only [t', h, ↓reduceIte]
        exact ⟨by linarith only [(hS_sub ht).1, Real.pi_pos], by linarith only [not_lt.mp h, Real.pi_pos]⟩
    refine hnb₂ ⟨ht'_Ioc, ?_⟩
    rwa [show (t' : ℂ) * Complex.I = Complex.I * (t' : ℂ) by ring]
  obtain ⟨ζ_m, hζ_m, θ, hθ, hζ_eq, x, hxU, hfx, h1mx_lo, h1mx_hi, hxW, hsup_le, _, _⟩ := hgood₁ t' ht'_Ico hnb₁
  have hA_err1 : C_53 * (1 + B) + A.K₂ / (2 * A.s₂) ≤ A_const * κ / Real.exp (2 * A.K₂ / (κ * A.s₂)) := by
    have hge : C_err * Real.exp (2 * A.K₂ / (κ * A.s₂)) / κ ≤ A_const :=
      (le_add_of_nonneg_right zero_le_one).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hmul := (div_le_iff₀ hκ).mp hge
    rw [le_div_iff₀ (Real.exp_pos (2 * A.K₂ / (κ * A.s₂)))]
    linarith only [hmul]
  have hA_err2 : 4 * (C_53 * (1 + B) + (2 * (p : ℝ)) * C_71) / A.c_65 ≤ A_const :=
    (le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact pointwise_speed_lower A hwe_T hκ hr_t_le h71 hunif_half hw_der_lip
    hC_53 hC_71 hM_71 hr_y hA_ge1 hA_err1 hA_err2
    hM_c0 hM_dc0 hM_V0 hM_dV0 (hW_spec (j + j₀)).2.2.2 (hR_gt j) hRj'_gt
    (fun _ _ => rfl) (fun _ => rfl) (hE_d j) (hE'_bd j) (hf_d j) (hc0_lb j) (hu0_ne j)
    hwj_d hwj_proj h53 hd_pos hd_q
    (by
      have h1 : d < 1 - r₁ := hd_lt_max.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      linarith only [h1])
    (hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (hd_lt_max.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    hεd_le hε_le_d hH_le (by norm_num [B])
    (by
      have h1 : d ≤ (A.c_65 / (16 * (C_71 + max M_w 0 + 2 * C_lip + 1))) ^ 2 :=
        hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2)
    (hd_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    hζ_m hθ hζ_eq hxU (by simpa only [hζ_eq] using hfx) h1mx_lo h1mx_hi (by simpa only [hζ_eq] using hxW)
    (by simpa only [hζ_eq] using hsup_le)

end Boundary12
