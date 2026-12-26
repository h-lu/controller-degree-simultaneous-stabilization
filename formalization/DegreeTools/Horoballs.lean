module

public import DegreeTools.CoverOverlap
public import DegreeTools.HalfPlane
public import DegreeTools.DiskIndex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Horoballs, cusp heights, Shimizu's lemma, and Lemma 6.1 (eqs. 6.1–6.3) for
universal disk covers of finitely punctured planes. Uses an elementary,
homology-free argument based on Riemann removable singularities, Schwarz's
lemma, and Shimizu's iteration. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskBounds DiskIndex Fiber
open scoped ComplexConjugate Topology

namespace Horoballs

/-! ### 1. Upper half-plane, Cayley maps, `SL2R`, disk Möbius maps, and `horoHeight` -/

/-- The open upper half-plane `H = {v ∈ ℂ : Im v > 0}`. -/
def UHP : Set ℂ := {v : ℂ | 0 < v.im}

theorem isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im

theorem convex_UHP : Convex ℝ UHP := by
  intro u hu v hv a b ha hb hab
  change 0 < (a • u + b • v).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  change 0 < u.im at hu; change 0 < v.im at hv
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simpa using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hu)
      (mul_nonneg hb hv.le)

theorem I_mem_UHP : Complex.I ∈ UHP := by simp [UHP]

/-- Cayley map `U → H` sending `0 ↦ i` and `ξ ↦ ∞`. -/
def cayleyToH (ξ x : ℂ) : ℂ := Complex.I * ((ξ + x) / (ξ - x))

/-- Inverse Cayley map `H → U` sending `i ↦ 0` and `∞ ↦ ξ`. -/
def cayleyToU (ξ v : ℂ) : ℂ := ξ * ((v - Complex.I) / (v + Complex.I))

theorem sub_ne_zero_of_norm_eq_one_mem_U {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (hx : x ∈ U) : ξ - x ≠ 0 := by
  intro h; have h1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  rw [← sub_eq_zero.mp h, hξ] at h1; exact lt_irrefl _ h1

theorem add_I_ne_zero_of_mem_UHP {v : ℂ} (hv : v ∈ UHP) : v + Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; change 0 < v.im at hv; linarith

theorem cayleyToH_im {ξ x : ℂ} (hξ : ‖ξ‖ = 1) :
    (cayleyToH ξ x).im = (1 - ‖x‖ ^ 2) / ‖ξ - x‖ ^ 2 := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hmul : ξ * conj ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; simp
  have heq : (ξ + x) / (ξ - x) = Excitation.toHalf (conj ξ * x) := by
    unfold Excitation.toHalf
    have h1 : ξ + x = ξ * (1 + conj ξ * x) := by rw [mul_add, mul_one, ← mul_assoc, hmul, one_mul]
    have h2 : ξ - x = ξ * (1 - conj ξ * x) := by rw [mul_sub, mul_one, ← mul_assoc, hmul, one_mul]
    rw [h1, h2, mul_div_mul_left _ _ hξ_ne]
  have hnorm : ‖ξ - x‖ = ‖1 - conj ξ * x‖ := by
    rw [show ξ - x = ξ * (1 - conj ξ * x) by rw [mul_sub, mul_one, ← mul_assoc, hmul, one_mul],
      norm_mul, hξ, one_mul]
  rw [cayleyToH, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    heq, Excitation.toHalf_re, norm_mul, Complex.norm_conj, hξ, one_mul, hnorm]

theorem cayleyToH_mem_UHP {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (hx : x ∈ U) : cayleyToH ξ x ∈ UHP := by
  change 0 < (cayleyToH ξ x).im
  rw [cayleyToH_im hξ]
  have h1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h2 : 0 < ‖ξ - x‖ := norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_mem_U hξ hx)
  exact div_pos (by nlinarith [norm_nonneg x]) (pow_pos h2 2)

theorem cayleyToH_zero {ξ : ℂ} (hξ : ‖ξ‖ = 1) : cayleyToH ξ 0 = Complex.I := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  simp [cayleyToH, div_self hξ_ne]

theorem cayleyToU_I (ξ : ℂ) : cayleyToU ξ Complex.I = 0 := by simp [cayleyToU]

theorem norm_cayleyToU_lt_one {ξ v : ℂ} (hξ : ‖ξ‖ = 1) (hv : v ∈ UHP) :
    ‖cayleyToU ξ v‖ < 1 := by
  rw [cayleyToU, norm_mul, hξ, one_mul, norm_div,
    div_lt_one (norm_pos_iff.mpr (add_I_ne_zero_of_mem_UHP hv))]
  have hsq : ‖v - Complex.I‖ ^ 2 < ‖v + Complex.I‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero]
    change 0 < v.im at hv; nlinarith
  nlinarith [norm_nonneg (v - Complex.I), norm_nonneg (v + Complex.I)]

theorem cayleyToU_mem_U {ξ v : ℂ} (hξ : ‖ξ‖ = 1) (hv : v ∈ UHP) : cayleyToU ξ v ∈ U :=
  mem_ball_zero_iff.mpr (norm_cayleyToU_lt_one hξ hv)

theorem cayleyToH_cayleyToU {ξ v : ℂ} (hξ : ‖ξ‖ = 1) (hv : v ∈ UHP) :
    cayleyToH ξ (cayleyToU ξ v) = v := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hden : v + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP hv
  unfold cayleyToH cayleyToU
  have hnum : ξ + ξ * ((v - Complex.I) / (v + Complex.I)) = ξ * (2 * v) / (v + Complex.I) := by
    field_simp [hden]; ring
  have hdenom : ξ - ξ * ((v - Complex.I) / (v + Complex.I)) = ξ * (2 * Complex.I) / (v + Complex.I) := by
    field_simp [hden]; ring
  rw [hnum, hdenom]
  field_simp [hξ_ne, hden, Complex.I_ne_zero]

theorem cayleyToU_cayleyToH {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (hx : x ∈ U) :
    cayleyToU ξ (cayleyToH ξ x) = x := by
  have hden : ξ - x ≠ 0 := sub_ne_zero_of_norm_eq_one_mem_U hξ hx
  unfold cayleyToU cayleyToH
  have hnum : Complex.I * ((ξ + x) / (ξ - x)) - Complex.I = (2 * Complex.I * x) / (ξ - x) := by
    field_simp [hden]; ring
  have hdenom : Complex.I * ((ξ + x) / (ξ - x)) + Complex.I = (2 * Complex.I * ξ) / (ξ - x) := by
    field_simp [hden]; ring
  rw [hnum, hdenom]
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  field_simp [hden, hξ_ne, Complex.I_ne_zero]

theorem cayleyToH_diffOn {ξ : ℂ} (hξ : ‖ξ‖ = 1) : DifferentiableOn ℂ (cayleyToH ξ) U :=
  (differentiableOn_const Complex.I).mul
    (((differentiableOn_const ξ).add differentiableOn_id).div
      ((differentiableOn_const ξ).sub differentiableOn_id)
      (fun _ hx => sub_ne_zero_of_norm_eq_one_mem_U hξ hx))

theorem cayleyToU_diffOn (ξ : ℂ) : DifferentiableOn ℂ (cayleyToU ξ) UHP :=
  (differentiableOn_const ξ).mul
    ((differentiableOn_id.sub (differentiableOn_const Complex.I)).div
      (differentiableOn_id.add (differentiableOn_const Complex.I))
      (fun _ hv => add_I_ne_zero_of_mem_UHP hv))

theorem cayleyToU_real_norm (u : ℝ) : ‖cayleyToU 1 (u : ℂ)‖ = 1 := by
  have hden : (u : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [cayleyToU, one_mul, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖(u : ℂ) - Complex.I‖ ^ 2 = ‖(u : ℂ) + Complex.I‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg ((u : ℂ) - Complex.I), norm_nonneg ((u : ℂ) + Complex.I)]

theorem cayleyToU_real_ne_one (u : ℝ) : cayleyToU 1 (u : ℂ) ≠ 1 := by
  have hden : (u : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  intro h; rw [cayleyToU, one_mul, div_eq_one_iff_eq hden] at h
  have := congrArg Complex.im h; simp at this; linarith

/-- Real `2 × 2` matrices of determinant `1`. -/
@[ext]
structure SL2R where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a * d - b * c = 1

namespace SL2R

def one : SL2R := ⟨1, 0, 0, 1, by norm_num⟩

def neg (M : SL2R) : SL2R := ⟨-M.a, -M.b, -M.c, -M.d, by linear_combination M.det⟩

def trans (t : ℝ) : SL2R := ⟨1, t, 0, 1, by ring⟩

def mul (M N : SL2R) : SL2R :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d,
   by linear_combination (M.a * M.d - M.b * M.c) * N.det + M.det⟩

def inv (M : SL2R) : SL2R := ⟨M.d, -M.b, -M.c, M.a, by linear_combination M.det⟩

def act (M : SL2R) (v : ℂ) : ℂ := ((M.a : ℂ) * v + M.b) / ((M.c : ℂ) * v + M.d)

theorem denom_ne_zero (M : SL2R) {v : ℂ} (hv : v ∈ UHP) : (M.c : ℂ) * v + M.d ≠ 0 := by
  intro h
  have him : M.c * v.im = 0 := by
    have := congrArg Complex.im h; simpa using this
  have hre : M.c * v.re + M.d = 0 := by
    have := congrArg Complex.re h; simpa using this
  have hc : M.c = 0 := (mul_eq_zero.mp him).resolve_right (show 0 < v.im from hv).ne'
  rw [hc, zero_mul, zero_add] at hre
  have := M.det; rw [hc, hre] at this; norm_num at this

theorem act_im (M : SL2R) {v : ℂ} (_hv : v ∈ UHP) :
    (M.act v).im = v.im / ‖(M.c : ℂ) * v + M.d‖ ^ 2 := by
  rw [act, Complex.div_im, Complex.sq_norm]
  have hnum : ((M.a : ℂ) * v + M.b).im * ((M.c : ℂ) * v + M.d).re -
      ((M.a : ℂ) * v + M.b).re * ((M.c : ℂ) * v + M.d).im = v.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    linear_combination v.im * M.det
  linear_combination hnum / Complex.normSq ((M.c : ℂ) * v + M.d)

theorem act_mem_UHP (M : SL2R) {v : ℂ} (hv : v ∈ UHP) : M.act v ∈ UHP := by
  change 0 < (M.act v).im; rw [M.act_im hv]
  exact div_pos hv (pow_pos (norm_pos_iff.mpr (M.denom_ne_zero hv)) 2)

theorem act_one (v : ℂ) : one.act v = v := by simp [act, one]

theorem act_neg (M : SL2R) (v : ℂ) : M.neg.act v = M.act v := by
  simp only [act, neg, Complex.ofReal_neg]
  rw [show -↑M.a * v + -↑M.b = -(↑M.a * v + ↑M.b) by ring,
      show -↑M.c * v + -↑M.d = -(↑M.c * v + ↑M.d) by ring, neg_div_neg_eq]

theorem act_trans (t : ℝ) (v : ℂ) : (trans t).act v = v + t := by simp [act, trans]

theorem act_mul (M N : SL2R) {v : ℂ} (hv : v ∈ UHP) :
    (M.mul N).act v = M.act (N.act v) := by
  have hN : (N.c : ℂ) * v + N.d ≠ 0 := N.denom_ne_zero hv
  have hM : (M.c : ℂ) * N.act v + M.d ≠ 0 := M.denom_ne_zero (N.act_mem_UHP hv)
  unfold act mul
  push_cast
  field_simp [hN, hM]
  ring

theorem act_inv_left (M : SL2R) {v : ℂ} (hv : v ∈ UHP) : M.inv.act (M.act v) = v := by
  rw [← M.inv.act_mul M hv]
  have heq : M.inv.mul M = one := by
    ext <;> dsimp [mul, inv, one]
    · linear_combination M.det
    · ring
    · ring
    · linear_combination M.det
  rw [heq, act_one]

theorem act_inv_right (M : SL2R) {v : ℂ} (hv : v ∈ UHP) : M.act (M.inv.act v) = v := by
  rw [← M.act_mul M.inv hv]
  have heq : M.mul M.inv = one := by
    ext <;> dsimp [mul, inv, one]
    · linear_combination M.det
    · ring
    · ring
    · linear_combination M.det
  rw [heq, act_one]

theorem act_diffOn (M : SL2R) : DifferentiableOn ℂ M.act UHP :=
  ((differentiableOn_const (M.a : ℂ)).mul differentiableOn_id |>.add (differentiableOn_const (M.b : ℂ))).div
    ((differentiableOn_const (M.c : ℂ)).mul differentiableOn_id |>.add (differentiableOn_const (M.d : ℂ)))
    (fun _ hv => M.denom_ne_zero hv)

end SL2R

/-- Standard disk automorphism `x ↦ (ω x + a) / (1 + conj a * ω * x)`. -/
def diskMobius (a ω x : ℂ) : ℂ := (ω * x + a) / (1 + conj a * ω * x)

theorem diskMobius_denom_ne_zero {a ω x : ℂ} (ha : ‖a‖ < 1) (hω : ‖ω‖ = 1) (hx : x ∈ closedBall 0 1) :
    1 + conj a * ω * x ≠ 0 := by
  intro h
  have h1 : ‖conj a * ω * x‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, hω, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp hx)).trans_lt ha
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

theorem diskMobius_mem_U {a ω x : ℂ} (ha : ‖a‖ < 1) (hω : ‖ω‖ = 1) (hx : x ∈ U) :
    diskMobius a ω x ∈ U := by
  rw [mem_ball_zero_iff, diskMobius, norm_div,
    div_lt_one (norm_pos_iff.mpr (diskMobius_denom_ne_zero ha hω (ball_subset_closedBall hx)))]
  have hsq : ‖ω * x + a‖ ^ 2 < ‖1 + conj a * ω * x‖ ^ 2 := by
    have hdiff : ‖1 + conj a * ω * x‖ ^ 2 - ‖ω * x + a‖ ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖ω * x‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have h1 : ‖ω * x‖ < 1 := by rw [norm_mul, hω, one_mul]; exact mem_ball_zero_iff.mp hx
    have hpa : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hpx : 0 < 1 - ‖ω * x‖ ^ 2 := by nlinarith [norm_nonneg (ω * x)]
    linarith [mul_pos hpa hpx]
  nlinarith [norm_nonneg (ω * x + a), norm_nonneg (1 + conj a * ω * x)]

theorem diskMobius_diffOn {a ω : ℂ} (ha : ‖a‖ < 1) (hω : ‖ω‖ = 1) :
    DifferentiableOn ℂ (diskMobius a ω) U :=
  (((differentiableOn_const ω).mul differentiableOn_id).add (differentiableOn_const a)).div
    ((differentiableOn_const 1).add (((differentiableOn_const (conj a * ω)).mul differentiableOn_id)))
    (fun _ hx => diskMobius_denom_ne_zero ha hω (ball_subset_closedBall hx))

/-- Every biholomorphism of the unit disk `U` is a `diskMobius`. -/
theorem biholo_U_eq_diskMobius {γ γ_inv : ℂ → ℂ}
    (hγ : DifferentiableOn ℂ γ U) (hγ_m : MapsTo γ U U)
    (hi : DifferentiableOn ℂ γ_inv U) (hi_m : MapsTo γ_inv U U)
    (hli : ∀ x ∈ U, γ_inv (γ x) = x) (_hri : ∀ x ∈ U, γ (γ_inv x) = x) :
    ∃ a ω : ℂ, ‖a‖ < 1 ∧ ‖ω‖ = 1 ∧ ∀ x ∈ U, γ x = diskMobius a ω x := by
  have h0 : (0 : ℂ) ∈ U := mem_ball_self one_pos
  let a := γ 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hγ_m h0)
  let φ := diskMobius (-a) 1
  let ψ := diskMobius a 1
  have hφ_m : MapsTo φ U U := fun _ hx => diskMobius_mem_U (by simpa using ha) norm_one hx
  have hψ_m : MapsTo ψ U U := fun _ hx => diskMobius_mem_U ha norm_one hx
  have hφψ : ∀ x ∈ U, ψ (φ x) = x := fun x hx => by
    have hd1 : 1 - conj a * x ≠ 0 := by
      have := diskMobius_denom_ne_zero (a := -a) (by simpa using ha) norm_one (ball_subset_closedBall hx)
      simpa [sub_eq_add_neg] using this
    have hd2 : 1 + conj a * ((x - a) / (1 - conj a * x)) ≠ 0 := by
      have := diskMobius_denom_ne_zero ha norm_one (ball_subset_closedBall (hφ_m hx))
      simpa [φ, diskMobius, sub_eq_add_neg] using this
    have hden_pos : 1 - a * conj a ≠ 0 := by
      have hsq : (1 - a * conj a).re = 1 - ‖a‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      intro h; rw [h, Complex.zero_re] at hsq; nlinarith [norm_nonneg a]
    have hφx : φ x = (x - a) / (1 - conj a * x) := by dsimp only [φ, diskMobius]; simp [sub_eq_add_neg]
    dsimp only [ψ, diskMobius]; rw [hφx]; simp only [mul_one, one_mul]
    have h1n : (x - a) / (1 - conj a * x) + a = x * (1 - a * conj a) / (1 - conj a * x) := by
      have : (x - a) / (1 - conj a * x) + a = ((x - a) + a * (1 - conj a * x)) / (1 - conj a * x) := by
        rw [add_div, mul_div_cancel_right₀ _ hd1]
      rw [this]; congr 1; ring
    have h1d : 1 + conj a * ((x - a) / (1 - conj a * x)) = (1 - a * conj a) / (1 - conj a * x) := by
      have : 1 + conj a * ((x - a) / (1 - conj a * x)) = ((1 - conj a * x) + conj a * (x - a)) / (1 - conj a * x) := by
        rw [add_div, div_self hd1, mul_div_assoc]
      rw [this]; congr 1; ring
    rw [h1n, h1d, div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ _ hden_pos]
  have hψφ : ∀ x ∈ U, φ (ψ x) = x := fun x hx => by
    have hd1 : 1 + conj a * x ≠ 0 := by
      have := diskMobius_denom_ne_zero ha norm_one (ball_subset_closedBall hx)
      simpa using this
    have hden_pos : 1 - a * conj a ≠ 0 := by
      have hsq : (1 - a * conj a).re = 1 - ‖a‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      intro h; rw [h, Complex.zero_re] at hsq; nlinarith [norm_nonneg a]
    have hψx : ψ x = (x + a) / (1 + conj a * x) := by dsimp only [ψ, diskMobius]; simp
    dsimp only [φ, diskMobius]; rw [hψx, map_neg, mul_one, one_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [show (x + a) / (1 + conj a * x) - a = x * (1 - a * conj a) / (1 + conj a * x) by
          rw [div_sub' hd1]; congr 1; ring,
        show 1 - conj a * ((x + a) / (1 + conj a * x)) = (1 - a * conj a) / (1 + conj a * x) by
          field_simp [hd1]; ring,
        div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ _ hden_pos]
  let g := fun x => φ (γ x)
  let g_inv := fun x => γ_inv (ψ x)
  have hg_d : DifferentiableOn ℂ g U := (diskMobius_diffOn (by simpa using ha) norm_one).comp hγ hγ_m
  have hgi_d : DifferentiableOn ℂ g_inv U := hi.comp (diskMobius_diffOn ha norm_one) hψ_m
  have hg_m : MapsTo g U U := hφ_m.comp hγ_m
  have hgi_m : MapsTo g_inv U U := hi_m.comp hψ_m
  have hg0 : g 0 = 0 := by dsimp only [g, φ, diskMobius]; simp [a]
  have hgi0 : g_inv 0 = 0 := by
    have hψ0 : ψ 0 = a := by dsimp only [ψ, diskMobius]; simp
    dsimp only [g_inv]; rw [hψ0]; change γ_inv (γ 0) = 0; exact hli 0 h0
  have hd_g_le : ‖deriv g 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hg_d
      (by rw [hg0]; exact fun _ hx => ball_subset_closedBall (hg_m hx)) one_pos
  have hd_gi_le : ‖deriv g_inv 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hgi_d
      (by rw [hgi0]; exact fun _ hx => ball_subset_closedBall (hgi_m hx)) one_pos
  have hprod : deriv g_inv 0 * deriv g 0 = 1 := by
    have h1 : HasDerivAt g_inv (deriv g_inv 0) (g 0) := by
      rw [hg0]; exact (hgi_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 := h1.comp 0 (hg_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hev : g_inv ∘ g =ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      dsimp only [Function.comp_def, g_inv, g]
      rw [hφψ _ (hγ_m hx), hli x hx]; rfl
    exact (h2.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id 0)
  have hω : ‖deriv g 0‖ = 1 := by
    have hm : ‖deriv g_inv 0‖ * ‖deriv g 0‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    nlinarith [norm_nonneg (deriv g 0), norm_nonneg (deriv g_inv 0)]
  have hlin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_d
    (by rw [hg0]; exact fun _ hx => ball_subset_closedBall (hg_m hx)) h0
    (by simp [dslope_same, hω])
  refine ⟨a, deriv g 0, ha, hω, fun x hx => ?_⟩
  have hgx : g x = deriv g 0 * x := by
    have := hlin hx; simp only [dslope_same, hg0, sub_zero, smul_eq_mul, zero_add] at this; rw [this, mul_comm]
  have hγx : γ x = ψ (g x) := (hφψ (γ x) (hγ_m hx)).symm
  rw [hγx, hgx]
  dsimp only [ψ, diskMobius]; simp [mul_assoc]

/-- Explicit conjugation of any `diskMobius` to an element of `SL2R` via `cayleyToH ξ`. -/
theorem diskMobius_conj_SL2R {ξ a ω : ℂ} (hξ : ‖ξ‖ = 1) (ha : ‖a‖ < 1) (hω : ‖ω‖ = 1) :
    ∃ M : SL2R, ∀ v ∈ UHP, cayleyToH ξ (diskMobius a ω (cayleyToU ξ v)) = M.act v := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  let lam : ℂ := Complex.exp ((Complex.arg ω / 2 : ℝ) * Complex.I)
  have hlam_norm : ‖lam‖ = 1 := by
    dsimp only [lam]
    rw [show ((Complex.arg ω / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((Complex.arg ω / 2 : ℝ) : ℂ) by ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hlam_sq : lam * lam = ω := by
    dsimp only [lam]; rw [← Complex.exp_add]
    have h1 : ((Complex.arg ω / 2 : ℝ) : ℂ) * Complex.I + ((Complex.arg ω / 2 : ℝ) : ℂ) * Complex.I =
        (Complex.arg ω : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have := Complex.norm_mul_exp_arg_mul_I ω
    rwa [hω, Complex.ofReal_one, one_mul] at this
  have hlam_mul_conj : lam * conj lam = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; simp
  let μ : ℂ := conj ξ * a
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])
  have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg a])
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let p : ℂ := lam / s
  let q : ℂ := μ * conj lam / s
  have hdet : (p + q).re * (p - q).re - (p - q).im * (-(p + q).im) = 1 := by
    have hnorm : ‖p‖ ^ 2 - ‖q‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        hlam_norm, norm_mul, Complex.norm_conj, hlam_norm, mul_one,
        show ‖μ‖ = ‖a‖ by dsimp only [μ]; rw [norm_mul, Complex.norm_conj, hξ, one_mul],
        div_pow, div_pow, hs_sq]
      have hne : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
      field_simp [hne]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at hnorm ⊢
    linarith
  let M : SL2R := ⟨(p + q).re, (p - q).im, -(p + q).im, (p - q).re, hdet⟩
  refine ⟨M, fun v hv => ?_⟩
  have hden_v : v + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP hv
  have hden_M : (M.c : ℂ) * v + M.d ≠ 0 := M.denom_ne_zero hv
  have hU_mem : cayleyToU ξ v ∈ U := cayleyToU_mem_U hξ hv
  have hmob_mem : diskMobius a ω (cayleyToU ξ v) ∈ U := diskMobius_mem_U ha hω hU_mem
  have hξ_conj : ξ * conj ξ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; simp
  have h1 : (M.a : ℂ) * v + M.b - Complex.I * ((M.c : ℂ) * v + M.d) =
      p * (v - Complex.I) + q * (v + Complex.I) := by
    apply Complex.ext <;> simp [M] <;> ring
  have h2 : (M.a : ℂ) * v + M.b + Complex.I * ((M.c : ℂ) * v + M.d) =
      conj p * (v + Complex.I) + conj q * (v - Complex.I) := by
    apply Complex.ext <;> simp [M] <;> ring
  have hratio : (M.act v - Complex.I) / (M.act v + Complex.I) =
      conj ξ * diskMobius a ω (cayleyToU ξ v) := by
    have hM_plus : M.act v + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP (M.act_mem_UHP hv)
    have hden_mob : 1 + conj a * ω * cayleyToU ξ v ≠ 0 :=
      diskMobius_denom_ne_zero ha hω (ball_subset_closedBall hU_mem)
    have hnum_M : M.act v - Complex.I = (p * (v - Complex.I) + q * (v + Complex.I)) / ((M.c : ℂ) * v + M.d) := by
      rw [SL2R.act, show ((M.a : ℂ) * v + M.b) / ((M.c : ℂ) * v + M.d) - Complex.I =
        ((M.a : ℂ) * v + M.b - Complex.I * ((M.c : ℂ) * v + M.d)) / ((M.c : ℂ) * v + M.d) by
          rw [sub_div, mul_div_cancel_right₀ _ hden_M], h1]
    have hden_M' : M.act v + Complex.I = (conj p * (v + Complex.I) + conj q * (v - Complex.I)) / ((M.c : ℂ) * v + M.d) := by
      rw [SL2R.act, eq_div_iff hden_M, add_mul, div_mul_cancel₀ _ hden_M, h2]
    rw [hnum_M, hden_M', div_div_div_cancel_right₀ hden_M]
    have hp_val : p * (s : ℂ) * lam = ω := by dsimp only [p]; field_simp [hs_ne]; rw [sq, hlam_sq]
    have hq_val : q * (s : ℂ) * lam = μ := by
      dsimp only [q]; field_simp [hs_ne]; rw [mul_assoc, mul_comm (conj lam) lam, hlam_mul_conj, mul_one]
    have hcp_val : conj p * (s : ℂ) * lam = 1 := by
      dsimp only [p]; simp only [map_div₀, Complex.conj_ofReal]; field_simp [hs_ne]
      rw [mul_comm (conj lam) lam, hlam_mul_conj]
    have hcq_val : conj q * (s : ℂ) * lam = conj μ * ω := by
      dsimp only [q]; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      field_simp [hs_ne]; rw [sq, hlam_sq]
    have hden_pq : conj p * (v + Complex.I) + conj q * (v - Complex.I) ≠ 0 := by
      intro h0; have : M.act v + Complex.I = 0 := by rw [hden_M', h0, zero_div]
      exact hM_plus this
    have hsl_ne : (s : ℂ) * lam ≠ 0 := mul_ne_zero hs_ne (norm_ne_zero_iff.mp (by rw [hlam_norm]; exact one_ne_zero))
    have hscaled : (p * (v - Complex.I) + q * (v + Complex.I)) /
        (conj p * (v + Complex.I) + conj q * (v - Complex.I)) =
        (ω * ((v - Complex.I) / (v + Complex.I)) + μ) /
        (1 + conj μ * ω * ((v - Complex.I) / (v + Complex.I))) := by
      have hnum_s : (p * (v - Complex.I) + q * (v + Complex.I)) * ((s : ℂ) * lam) / (v + Complex.I) =
          ω * ((v - Complex.I) / (v + Complex.I)) + μ := by
        calc _ = (p * (s : ℂ) * lam) * ((v - Complex.I) / (v + Complex.I)) +
                 (q * (s : ℂ) * lam) * ((v + Complex.I) / (v + Complex.I)) := by ring
          _ = ω * ((v - Complex.I) / (v + Complex.I)) + μ := by rw [hp_val, hq_val, div_self hden_v, mul_one]
      have hden_s : (conj p * (v + Complex.I) + conj q * (v - Complex.I)) * ((s : ℂ) * lam) / (v + Complex.I) =
          1 + conj μ * ω * ((v - Complex.I) / (v + Complex.I)) := by
        calc _ = (conj p * (s : ℂ) * lam) * ((v + Complex.I) / (v + Complex.I)) +
                 (conj q * (s : ℂ) * lam) * ((v - Complex.I) / (v + Complex.I)) := by ring
          _ = 1 + conj μ * ω * ((v - Complex.I) / (v + Complex.I)) := by rw [hcp_val, hcq_val, div_self hden_v, mul_one]
      rw [← hnum_s, ← hden_s, div_div_div_cancel_right₀ hden_v, mul_div_mul_right _ _ hsl_ne]
    rw [hscaled]
    let w := (v - Complex.I) / (v + Complex.I)
    change (ω * w + μ) / (1 + conj μ * ω * w) = conj ξ * diskMobius a ω (ξ * w)
    have hconj_μ : conj μ = ξ * conj a := by dsimp only [μ]; rw [map_mul, Complex.conj_conj]
    rw [hconj_μ]; dsimp only [diskMobius, μ]
    rw [show 1 + ξ * conj a * ω * w = 1 + conj a * ω * (ξ * w) by ring]
    have hcx : conj ξ * ξ = 1 := by rw [mul_comm, hξ_conj]
    have hnum_eq : ω * w + conj ξ * a = conj ξ * (ω * (ξ * w) + a) := by
      calc ω * w + conj ξ * a
          = (conj ξ * ξ) * (ω * w) + conj ξ * a := by rw [hcx, one_mul]
        _ = conj ξ * (ω * (ξ * w) + a) := by ring
    rw [hnum_eq, mul_div_assoc]
  have hU_eq : cayleyToU ξ (M.act v) = diskMobius a ω (cayleyToU ξ v) := by
    unfold cayleyToU; rw [hratio, ← mul_assoc, hξ_conj, one_mul]; rfl
  rw [← hU_eq, cayleyToH_cayleyToU hξ (M.act_mem_UHP hv)]

/-- Parabolic disk automorphism fixing `ξ ∈ T`, conjugate to `v ↦ v + b` in `cayleyToH ξ`. -/
def parabAut (ξ : ℂ) (b : ℝ) (x : ℂ) : ℂ :=
  ((b : ℂ) * ξ + (2 * Complex.I - b) * x) / (((b : ℂ) + 2 * Complex.I) - b * conj ξ * x)

theorem parabAut_denom_ne_zero {ξ : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) {x : ℂ} (hx : x ∈ closedBall 0 1) :
    ((b : ℂ) + 2 * Complex.I) - b * conj ξ * x ≠ 0 := by
  intro h
  have h1 : ‖(b : ℂ) * conj ξ * x‖ ≤ |b| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, hξ, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg b) (mem_closedBall_zero_iff.mp hx)
  have h2 : ‖(b : ℂ) + 2 * Complex.I‖ ^ 2 = b ^ 2 + 4 := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [sub_eq_zero.mp h] at h2
  nlinarith [norm_nonneg ((b : ℂ) * conj ξ * x), sq_abs b]

theorem parabAut_eq_cayley {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) (hx : x ∈ U) :
    parabAut ξ b x = cayleyToU ξ (cayleyToH ξ x + b) := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hξ_conj : ξ * conj ξ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; simp
  have hden : ξ - x ≠ 0 := sub_ne_zero_of_norm_eq_one_mem_U hξ hx
  have hden2 : ((b : ℂ) + 2 * Complex.I) - b * conj ξ * x ≠ 0 :=
    parabAut_denom_ne_zero hξ b (ball_subset_closedBall hx)
  have hden3 : cayleyToH ξ x + b + Complex.I ≠ 0 := by
    apply add_I_ne_zero_of_mem_UHP
    change 0 < (cayleyToH ξ x + b).im; simp [show 0 < (cayleyToH ξ x).im from cayleyToH_mem_UHP hξ hx]
  unfold cayleyToU cayleyToH parabAut
  have h1 : Complex.I * ((ξ + x) / (ξ - x)) + b - Complex.I =
      ((b : ℂ) * ξ + (2 * Complex.I - b) * x) / (ξ - x) := by field_simp [hden]; ring
  have h2 : Complex.I * ((ξ + x) / (ξ - x)) + b + Complex.I =
      ξ * (((b : ℂ) + 2 * Complex.I) - b * conj ξ * x) / (ξ - x) := by
    field_simp [hden]; linear_combination ((b : ℂ) * x) * hξ_conj
  rw [h1, h2, div_div_div_cancel_right₀ hden, ← mul_div_assoc, mul_div_mul_left _ _ hξ_ne]

theorem parabAut_mem_U {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) (hx : x ∈ U) :
    parabAut ξ b x ∈ U := by
  rw [parabAut_eq_cayley hξ b hx]
  apply cayleyToU_mem_U hξ
  change 0 < (cayleyToH ξ x + b).im
  simpa using (show 0 < (cayleyToH ξ x).im from cayleyToH_mem_UHP hξ hx)

theorem parabAut_diffOn {ξ : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) : DifferentiableOn ℂ (parabAut ξ b) U :=
  ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).div
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
    (fun _ hx => parabAut_denom_ne_zero hξ b (ball_subset_closedBall hx))

theorem parabAut_continuousOn_closedBall {ξ : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) :
    ContinuousOn (parabAut ξ b) (closedBall 0 1) :=
  ((continuousOn_const).add ((continuousOn_const).mul continuousOn_id)).div
    ((continuousOn_const).sub ((continuousOn_const).mul continuousOn_id))
    (fun _ hx => parabAut_denom_ne_zero hξ b hx)

theorem parabAut_add {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (b₁ b₂ : ℝ) (hx : x ∈ U) :
    parabAut ξ b₁ (parabAut ξ b₂ x) = parabAut ξ (b₁ + b₂) x := by
  have hm : cayleyToH ξ x + (b₂ : ℂ) ∈ UHP := by
    change 0 < (cayleyToH ξ x + b₂).im
    simpa using (show 0 < (cayleyToH ξ x).im from cayleyToH_mem_UHP hξ hx)
  rw [parabAut_eq_cayley hξ b₁ (parabAut_mem_U hξ b₂ hx), parabAut_eq_cayley hξ b₂ hx,
    cayleyToH_cayleyToU hξ hm, add_assoc, ← Complex.ofReal_add, add_comm b₂ b₁,
    ← parabAut_eq_cayley hξ (b₁ + b₂) hx]

theorem parabAut_zero_param {ξ x : ℂ} : parabAut ξ 0 x = x := by
  simp [parabAut, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)]

theorem parabAut_at_zero (ξ : ℂ) (b : ℝ) :
    parabAut ξ b 0 = (b : ℂ) * ξ / ((b : ℂ) + 2 * Complex.I) := by simp [parabAut]

theorem norm_parabAut_zero {ξ : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) :
    ‖parabAut ξ b 0‖ = |b| / Real.sqrt (b ^ 2 + 4) := by
  rw [parabAut_at_zero, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hξ, mul_one]
  congr 1
  rw [Complex.norm_def, show Complex.normSq ((b : ℂ) + 2 * Complex.I) = b ^ 2 + 4 by
    simp [Complex.normSq_apply]; ring]

theorem norm_parabAut_zero_of_inv {ξ : ℂ} (hξ : ‖ξ‖ = 1) {h : ℝ} (hh : 0 < h) :
    ‖parabAut ξ h⁻¹ 0‖ = (Real.sqrt (1 + 4 * h ^ 2))⁻¹ := by
  rw [norm_parabAut_zero hξ h⁻¹, abs_of_pos (inv_pos.mpr hh),
    div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
  have hsq : Real.sqrt (h⁻¹ ^ 2 + 4) = h⁻¹ * Real.sqrt (1 + 4 * h ^ 2) := by
    rw [show h⁻¹ ^ 2 + 4 = h⁻¹ ^ 2 * (1 + 4 * h ^ 2) by field_simp [hh.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hh).le]
  rw [hsq, mul_comm h⁻¹, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

theorem norm_sub_parabAut_zero {ξ : ℂ} (hξ : ‖ξ‖ = 1) (b : ℝ) :
    ‖ξ - parabAut ξ b 0‖ = 2 / Real.sqrt (b ^ 2 + 4) := by
  have hden : (b : ℂ) + 2 * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hsub : ξ - parabAut ξ b 0 = 2 * Complex.I * ξ / ((b : ℂ) + 2 * Complex.I) := by
    rw [parabAut_at_zero]; field_simp [hden]; ring
  rw [hsub, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, hξ, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  congr 1
  rw [Complex.norm_def, show Complex.normSq ((b : ℂ) + 2 * Complex.I) = b ^ 2 + 4 by
    simp [Complex.normSq_apply]; ring]

theorem parabAut_fixed_iff {ξ : ℂ} (hξ : ‖ξ‖ = 1) {b : ℝ} (hb : b ≠ 0)
    {x : ℂ} (hx : x ∈ closedBall 0 1) : parabAut ξ b x = x ↔ x = ξ := by
  have hden := parabAut_denom_ne_zero hξ b hx
  have hξ_conj : ξ * conj ξ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; simp
  rw [parabAut, div_eq_iff hden]
  constructor
  · intro heq
    have hsq : (b : ℂ) * conj ξ * (x - ξ) ^ 2 = 0 := by
      have : (b : ℂ) * ξ + (2 * Complex.I - b) * x - x * ((b : ℂ) + 2 * Complex.I - b * conj ξ * x) =
          (b : ℂ) * conj ξ * (x - ξ) ^ 2 := by
        linear_combination (-(b : ℂ) * ξ + 2 * (b : ℂ) * x) * hξ_conj
      linear_combination heq - this
    have hbc_ne : (b : ℂ) * conj ξ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) (norm_ne_zero_iff.mp (by rw [Complex.norm_conj, hξ]; exact one_ne_zero))
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (mul_eq_zero.mp hsq |>.resolve_left hbc_ne))
  · intro hx_eq; subst hx_eq; linear_combination ((b : ℂ) * x) * hξ_conj

/-- Horoball height `Y_{ξ, h}(x) = h (1 - |x|²) / |ξ - x|²` (eq. 6.1). -/
def horoHeight (ξ : ℂ) (h : ℝ) (x : ℂ) : ℝ := h * (1 - ‖x‖ ^ 2) / ‖ξ - x‖ ^ 2

theorem horoHeight_eq_mul_im_cayley {ξ x : ℂ} (hξ : ‖ξ‖ = 1) (h : ℝ) :
    horoHeight ξ h x = h * (cayleyToH ξ x).im := by
  rw [cayleyToH_im hξ, horoHeight, mul_div_assoc]

theorem horoHeight_pos {ξ x : ℂ} (hξ : ‖ξ‖ = 1) {h : ℝ} (hh : 0 < h) (hx : x ∈ U) :
    0 < horoHeight ξ h x := by
  rw [horoHeight_eq_mul_im_cayley hξ h]
  exact mul_pos hh (cayleyToH_mem_UHP hξ hx)

theorem horoHeight_gt_one_iff {ξ x : ℂ} (hξ : ‖ξ‖ = 1) {h : ℝ} (hh : 0 < h) (hx : x ∈ U) :
    1 < horoHeight ξ h x ↔ x ∈ ball (ξ / ((1 + h : ℝ) : ℂ)) (h / (1 + h)) := by
  have h1h : 0 < 1 + h := by linarith
  have hden : 0 < ‖ξ - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_mem_U hξ hx)) 2
  rw [horoHeight, one_lt_div hden, mem_ball, dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) (div_nonneg hh.le h1h.le)]
  have hid : ‖x - ξ / ((1 + h : ℝ) : ℂ)‖ ^ 2 - (h / (1 + h)) ^ 2 =
      (‖ξ - x‖ ^ 2 - h * (1 - ‖x‖ ^ 2)) / (1 + h) := by
    have hns : ‖x - ξ / ((1 + h : ℝ) : ℂ)‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (x * conj ξ).re / (1 + h) + 1 / (1 + h) ^ 2 := by
      have : x - ξ / ((1 + h : ℝ) : ℂ) = (((1 + h : ℝ) : ℂ) * x - ξ) / ((1 + h : ℝ) : ℂ) := by
        rw [sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h1h.ne')]
      rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg h1h.le, div_pow,
        Complex.sq_norm, Complex.normSq_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq ξ, hξ, one_pow,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq x,
        show (((1 + h : ℝ) : ℂ) * x * conj ξ).re = (1 + h) * (x * conj ξ).re by
          rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
      field_simp [h1h.ne']; ring
    have hξx : ‖ξ - x‖ ^ 2 = 1 + ‖x‖ ^ 2 - 2 * (x * conj ξ).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hξ, one_pow,
        ← Complex.sq_norm, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hns, hξx]; field_simp [h1h.ne']; ring
  constructor <;> intro hlt
  · have : (‖ξ - x‖ ^ 2 - h * (1 - ‖x‖ ^ 2)) / (1 + h) < 0 := div_neg_of_neg_of_pos (by linarith) h1h
    linarith
  · have : (‖ξ - x‖ ^ 2 - h * (1 - ‖x‖ ^ 2)) / (1 + h) < 0 := by linarith
    have := (div_neg_iff.mp this).resolve_left (fun h' => by linarith)
    linarith

/-- Disjoint horoballs `{Y_{ξᵢ, hᵢ} > 1}` imply eq. (6.2): `2 √(h₁ h₂) ≤ |ξ₁ - ξ₂|`. -/
theorem sep_of_disjoint_horoballs {ξ₁ ξ₂ : ℂ} {h₁ h₂ : ℝ}
    (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hdisj : Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x}) :
    2 * Real.sqrt (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖ := by
  let c₁ := ξ₁ / ((1 + h₁ : ℝ) : ℂ); let r₁ := h₁ / (1 + h₁)
  let c₂ := ξ₂ / ((1 + h₂ : ℝ) : ℂ); let r₂ := h₂ / (1 + h₂)
  have h1h₁ : 0 < 1 + h₁ := by linarith
  have h1h₂ : 0 < 1 + h₂ := by linarith
  have hr₁ : 0 < r₁ := div_pos hh₁ h1h₁
  have hr₂ : 0 < r₂ := div_pos hh₂ h1h₂
  have hsub₁ : ball c₁ r₁ ⊆ U := fun x hx => by
    rw [mem_ball_zero_iff]
    have hc₁ : ‖c₁‖ = 1 / (1 + h₁) := by
      dsimp only [c₁]; rw [norm_div, hξ₁, Complex.norm_real, Real.norm_of_nonneg h1h₁.le]
    have htri := norm_add_le (x - c₁) c₁; rw [sub_add_cancel] at htri
    have hx' : ‖x - c₁‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hx
    have hsum : r₁ + 1 / (1 + h₁) = 1 := by dsimp only [r₁]; field_simp [h1h₁.ne']; ring
    linarith
  have hsub₂ : ball c₂ r₂ ⊆ U := fun x hx => by
    rw [mem_ball_zero_iff]
    have hc₂ : ‖c₂‖ = 1 / (1 + h₂) := by
      dsimp only [c₂]; rw [norm_div, hξ₂, Complex.norm_real, Real.norm_of_nonneg h1h₂.le]
    have htri := norm_add_le (x - c₂) c₂; rw [sub_add_cancel] at htri
    have hx' : ‖x - c₂‖ < r₂ := by simpa [mem_ball, dist_eq_norm] using hx
    have hsum : r₂ + 1 / (1 + h₂) = 1 := by dsimp only [r₂]; field_simp [h1h₂.ne']; ring
    linarith
  have hdist : r₁ + r₂ ≤ ‖c₁ - c₂‖ := by
    by_contra! hlt
    by_cases hcc : c₁ = c₂
    · have hmem : c₁ ∈ {x ∈ U | 1 < horoHeight ξ₁ h₁ x} ∩ {x ∈ U | 1 < horoHeight ξ₂ h₂ x} :=
        ⟨⟨hsub₁ (mem_ball_self hr₁), (horoHeight_gt_one_iff hξ₁ hh₁ (hsub₁ (mem_ball_self hr₁))).mpr (mem_ball_self hr₁)⟩,
         ⟨hsub₁ (mem_ball_self hr₁), (horoHeight_gt_one_iff hξ₂ hh₂ (hsub₁ (mem_ball_self hr₁))).mpr (hcc ▸ mem_ball_self hr₂)⟩⟩
      exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
    · have hd_pos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcc)
      let t : ℝ := max 0 (min 1 ((r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖))
      let p : ℂ := c₁ + (t : ℂ) * (c₂ - c₁)
      have hp1 : ‖p - c₁‖ < r₁ := by
        rw [show p - c₁ = (t : ℂ) * (c₂ - c₁) by dsimp only [p]; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _), norm_sub_rev c₂ c₁]
        change t * ‖c₁ - c₂‖ < r₁
        by_cases h1 : (r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖ ≤ 1
        · have ht_val : t = max 0 ((r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖) := by
            dsimp only [t]; rw [min_eq_right h1]
          rw [ht_val, max_mul_of_nonneg _ _ hd_pos.le, zero_mul, div_mul_cancel₀ _ hd_pos.ne']
          exact max_lt hr₁ (by linarith)
        · push Not at h1
          have ht_val : t = 1 := by dsimp only [t]; rw [min_eq_left h1.le, max_eq_right zero_le_one]
          rw [ht_val, one_mul]
          have : ‖c₁ - c₂‖ < r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2 := (one_lt_div hd_pos).mp h1
          linarith
      have hp2 : ‖p - c₂‖ < r₂ := by
        rw [show p - c₂ = ((t - 1 : ℝ) : ℂ) * (c₂ - c₁) by dsimp only [p]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
            have : t ≤ 1 := max_le zero_le_one (min_le_left _ _); linarith),
          norm_sub_rev c₂ c₁, neg_sub]
        change (1 - t) * ‖c₁ - c₂‖ < r₂
        by_cases h0 : (r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖ ≤ 0
        · have ht_val : t = 0 := by dsimp only [t]; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
          rw [ht_val, sub_zero, one_mul]
          have hnum_le : r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2 ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg h0 hd_pos.le
            rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
          linarith
        · push Not at h0
          by_cases h1 : (r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖ ≤ 1
          · have ht_val : t = (r₁ - (r₁ + r₂ - ‖c₁ - c₂‖) / 2) / ‖c₁ - c₂‖ := by
              dsimp only [t]; rw [min_eq_right h1, max_eq_right h0.le]
            rw [ht_val, sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; linarith
          · push Not at h1
            have ht_val : t = 1 := by dsimp only [t]; rw [min_eq_left h1.le, max_eq_right zero_le_one]
            rw [ht_val, sub_self, zero_mul]; exact hr₂
      have h1p : p ∈ ball c₁ r₁ := by simpa [mem_ball, dist_eq_norm] using hp1
      have h2p : p ∈ ball c₂ r₂ := by simpa [mem_ball, dist_eq_norm] using hp2
      exact Set.disjoint_left.mp hdisj
        ⟨hsub₁ h1p, (horoHeight_gt_one_iff hξ₁ hh₁ (hsub₁ h1p)).mpr h1p⟩
        ⟨hsub₁ h1p, (horoHeight_gt_one_iff hξ₂ hh₂ (hsub₁ h1p)).mpr h2p⟩
  have hsq : (r₁ + r₂) ^ 2 ≤ ‖c₁ - c₂‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdist 2
  have hc_sq : ‖c₁ - c₂‖ ^ 2 = ((h₁ - h₂) ^ 2 + (1 + h₁) * (1 + h₂) * ‖ξ₁ - ξ₂‖ ^ 2) /
      ((1 + h₁) * (1 + h₂)) ^ 2 := by
    have hre : 2 * (ξ₁ * conj ξ₂).re = 2 - ‖ξ₁ - ξ₂‖ ^ 2 := by
      have := Complex.normSq_sub ξ₁ ξ₂
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hξ₁, hξ₂] at this
      have hmul : (ξ₁ * conj ξ₂).re = ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im := by simp [Complex.mul_re]
      linarith
    have hnum : ‖((1 + h₂ : ℝ) : ℂ) * ξ₁ - ((1 + h₁ : ℝ) : ℂ) * ξ₂‖ ^ 2 =
        (h₁ - h₂) ^ 2 + (1 + h₁) * (1 + h₂) * ‖ξ₁ - ξ₂‖ ^ 2 := by
      have hre' : 2 * (ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im) = 2 - ‖ξ₁ - ξ₂‖ ^ 2 := by
        rw [← hre]; simp [Complex.mul_re]
      have hξ₁_s : ξ₁.re ^ 2 + ξ₁.im ^ 2 = 1 := by
        have := Complex.sq_norm ξ₁; rw [hξ₁, one_pow, Complex.normSq_apply] at this; linarith
      have hξ₂_s : ξ₂.re ^ 2 + ξ₂.im ^ 2 = 1 := by
        have := Complex.sq_norm ξ₂; rw [hξ₂, one_pow, Complex.normSq_apply] at this; linarith
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
      have hid_r : ((1 + h₂) * ξ₁.re - 0 * ξ₁.im - ((1 + h₁) * ξ₂.re - 0 * ξ₂.im)) *
          ((1 + h₂) * ξ₁.re - 0 * ξ₁.im - ((1 + h₁) * ξ₂.re - 0 * ξ₂.im)) +
          ((1 + h₂) * ξ₁.im + 0 * ξ₁.re - ((1 + h₁) * ξ₂.im + 0 * ξ₂.re)) *
          ((1 + h₂) * ξ₁.im + 0 * ξ₁.re - ((1 + h₁) * ξ₂.im + 0 * ξ₂.re)) =
          (1 + h₂) ^ 2 * (ξ₁.re ^ 2 + ξ₁.im ^ 2) + (1 + h₁) ^ 2 * (ξ₂.re ^ 2 + ξ₂.im ^ 2) -
          (1 + h₁) * (1 + h₂) * (2 * (ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im)) := by ring
      rw [hid_r, hξ₁_s, hξ₂_s, hre']; ring
    have hce : c₁ - c₂ = (((1 + h₂ : ℝ) : ℂ) * ξ₁ - ((1 + h₁ : ℝ) : ℂ) * ξ₂) /
        (((1 + h₁) * (1 + h₂) : ℝ) : ℂ) := by
      dsimp only [c₁, c₂]; push_cast
      have hne1 : (1 + (h₁ : ℂ)) ≠ 0 := by exact_mod_cast h1h₁.ne'
      have hne2 : (1 + (h₂ : ℂ)) ≠ 0 := by exact_mod_cast h1h₂.ne'
      field_simp [hne1, hne2]
    rw [hce, norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos h1h₁ h1h₂).le, div_pow, hnum]
  have hr_sq : (r₁ + r₂) ^ 2 = (h₁ + h₂ + 2 * h₁ * h₂) ^ 2 / ((1 + h₁) * (1 + h₂)) ^ 2 := by
    dsimp only [r₁, r₂]; field_simp [h1h₁.ne', h1h₂.ne']; ring
  rw [hr_sq, hc_sq] at hsq
  have hden_pos : 0 < ((1 + h₁) * (1 + h₂)) ^ 2 := by positivity
  have hnum_le : (h₁ + h₂ + 2 * h₁ * h₂) ^ 2 ≤ (h₁ - h₂) ^ 2 + (1 + h₁) * (1 + h₂) * ‖ξ₁ - ξ₂‖ ^ 2 :=
    (div_le_div_iff_of_pos_right hden_pos).mp hsq
  have h4 : 4 * (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
    have : 4 * (h₁ * h₂) * ((1 + h₁) * (1 + h₂)) ≤ ‖ξ₁ - ξ₂‖ ^ 2 * ((1 + h₁) * (1 + h₂)) := by linarith
    exact le_of_mul_le_mul_right this (mul_pos h1h₁ h1h₂)
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (mul_pos hh₁ hh₂).le]
  linarith

/-! ### 2. Schwarz–Pick in `UHP`, classification of `SL2R`, and Shimizu's lemma -/

/-- Schwarz–Pick inequality in `UHP` in squared pseudohyperbolic/sinh form. -/
theorem schwarz_pick_UHP {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UHP)
    (hmaps : MapsTo f UHP UHP) {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ UHP) (hv₂ : v₂ ∈ UHP) :
    ‖f v₁ - f v₂‖ ^ 2 / (4 * (f v₁).im * (f v₂).im) ≤
      ‖v₁ - v₂‖ ^ 2 / (4 * v₁.im * v₂.im) := by
  let ψ_in : ℂ → ℂ := fun w => Complex.I * ((v₂.im : ℂ) * (1 + w) / (1 - w)) + (v₂.re : ℂ)
  have h1mw : ∀ w ∈ U, 1 - w ≠ 0 := fun w hw h => by
    have := mem_ball_zero_iff.mp hw; rw [← sub_eq_zero.mp h, norm_one] at this; exact lt_irrefl _ this
  have hψ_im : ∀ w : ℂ, (ψ_in w).im = v₂.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := fun w => by
    have : ψ_in w = (v₂.im : ℂ) * (Complex.I * Excitation.toHalf w) + (v₂.re : ℂ) := by
      dsimp only [ψ_in, Excitation.toHalf]; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [Excitation.toHalf, Complex.div_re, Complex.sq_norm]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_add, zero_sub, neg_mul, Complex.normSq_apply]
    have hn : ‖1 - w‖ ^ 2 = (1 - w.re) * (1 - w.re) + (-w.im) * (-w.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp
    rw [hn]; ring
  have hψ_m : MapsTo ψ_in U UHP := fun w hw => by
    change 0 < (ψ_in w).im; rw [hψ_im w]
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    exact div_pos (mul_pos hv₂ (by nlinarith [norm_nonneg w]))
      (pow_pos (norm_pos_iff.mpr (h1mw w hw)) 2)
  have hψ_d : DifferentiableOn ℂ ψ_in U :=
    ((differentiableOn_const Complex.I).mul
      (((differentiableOn_const (v₂.im : ℂ)).mul ((differentiableOn_const 1).add differentiableOn_id)).div
        ((differentiableOn_const 1).sub differentiableOn_id) h1mw)).add (differentiableOn_const _)
  have hψ_0 : ψ_in 0 = v₂ := by
    dsimp only [ψ_in]; simp; rw [add_comm, mul_comm]; exact Complex.re_add_im v₂
  let w₁ : ℂ := (v₁ - v₂) / (v₁ - conj v₂)
  have hne_v : v₁ - conj v₂ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
    change 0 < v₁.im at hv₁; change 0 < v₂.im at hv₂; linarith
  have hw₁_sq : 1 - ‖w₁‖ ^ 2 = 4 * v₁.im * v₂.im / ‖v₁ - conj v₂‖ ^ 2 := by
    rw [norm_div, div_pow, one_sub_div (pow_pos (norm_pos_iff.mpr hne_v) 2).ne']
    congr 1; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]; ring
  have hw₁_U : w₁ ∈ U := by
    rw [mem_ball_zero_iff]
    have hpos : 0 < 1 - ‖w₁‖ ^ 2 := by
      rw [hw₁_sq]; exact div_pos (by change 0 < v₁.im at hv₁; change 0 < v₂.im at hv₂; positivity)
        (pow_pos (norm_pos_iff.mpr hne_v) 2)
    nlinarith [norm_nonneg w₁]
  have hψ_w₁ : ψ_in w₁ = v₁ := by
    have h1 : 1 + w₁ = 2 * (v₁ - (v₂.re : ℂ)) / (v₁ - conj v₂) := by
      dsimp only [w₁]; field_simp [hne_v]; apply Complex.ext <;> (simp; ring)
    have h2 : 1 - w₁ = (2 * Complex.I * (v₂.im : ℂ)) / (v₁ - conj v₂) := by
      dsimp only [w₁]; field_simp [hne_v]; apply Complex.ext <;> simp; ring
    change Complex.I * ((v₂.im : ℂ) * (1 + w₁) / (1 - w₁)) + (v₂.re : ℂ) = v₁
    rw [mul_div_assoc, h1, h2, div_div_div_cancel_right₀ hne_v]
    have hI : v₂.im ≠ 0 := (show 0 < v₂.im from hv₂).ne'
    have hIc : (v₂.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI
    field_simp [Complex.I_ne_zero, hIc]; ring
  let g : ℂ → ℂ := fun w => (f (ψ_in w) - f v₂) / (f (ψ_in w) - conj (f v₂))
  have hne_f : ∀ w ∈ U, f (ψ_in w) - conj (f v₂) ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h; simp at this
    have h1 : 0 < (f (ψ_in w)).im := hmaps (hψ_m hw)
    have h2 : 0 < (f v₂).im := hmaps hv₂
    linarith
  have hg_d : DifferentiableOn ℂ g U :=
    ((hf.comp hψ_d hψ_m).sub (differentiableOn_const _)).div
      ((hf.comp hψ_d hψ_m).sub (differentiableOn_const _)) hne_f
  have hg_m : MapsTo g U (closedBall 0 1) := fun w hw => by
    rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.mpr (hne_f w hw))]
    have hdiff : ‖f (ψ_in w) - conj (f v₂)‖ ^ 2 - ‖f (ψ_in w) - f v₂‖ ^ 2 =
        4 * (f (ψ_in w)).im * (f v₂).im := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]; ring
    have h1 : 0 < (f (ψ_in w)).im := hmaps (hψ_m hw)
    have h2 : 0 < (f v₂).im := hmaps hv₂
    nlinarith [norm_nonneg (f (ψ_in w) - conj (f v₂)), norm_nonneg (f (ψ_in w) - f v₂)]
  have hg_0 : g 0 = 0 := by simp [g, hψ_0]
  have hsch : ‖g w₁‖ ≤ ‖w₁‖ := by
    have := Complex.dist_le_dist_of_mapsTo_ball hg_d (by rwa [hg_0]) hw₁_U
    rwa [hg_0, dist_zero_right, dist_zero_right] at this
  dsimp only [g] at hsch; rw [hψ_w₁] at hsch
  have hsq_le : ‖(f v₁ - f v₂) / (f v₁ - conj (f v₂))‖ ^ 2 ≤ ‖w₁‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsch 2
  have hLHS : ‖f v₁ - f v₂‖ ^ 2 / (4 * (f v₁).im * (f v₂).im) =
      ‖(f v₁ - f v₂) / (f v₁ - conj (f v₂))‖ ^ 2 / (1 - ‖(f v₁ - f v₂) / (f v₁ - conj (f v₂))‖ ^ 2) := by
    have hnf := hne_f w₁ hw₁_U; rw [hψ_w₁] at hnf
    have hden_eq : 1 - ‖(f v₁ - f v₂) / (f v₁ - conj (f v₂))‖ ^ 2 =
        4 * (f v₁).im * (f v₂).im / ‖f v₁ - conj (f v₂)‖ ^ 2 := by
      rw [norm_div, div_pow, one_sub_div (pow_pos (norm_pos_iff.mpr hnf) 2).ne']
      congr 1; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [hden_eq, norm_div, div_pow, div_div_div_cancel_right₀ (pow_pos (norm_pos_iff.mpr hnf) 2).ne']
  have hRHS : ‖v₁ - v₂‖ ^ 2 / (4 * v₁.im * v₂.im) = ‖w₁‖ ^ 2 / (1 - ‖w₁‖ ^ 2) := by
    rw [hw₁_sq]; dsimp only [w₁]; rw [norm_div, div_pow, div_div_div_cancel_right₀ (pow_pos (norm_pos_iff.mpr hne_v) 2).ne']
  rw [hLHS, hRHS]
  have h1m_w : 0 < 1 - ‖w₁‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hw₁_U; nlinarith [norm_nonneg w₁]
  have h1m_f : 0 < 1 - ‖(f v₁ - f v₂) / (f v₁ - conj (f v₂))‖ ^ 2 := by linarith
  rw [div_le_div_iff₀ h1m_f h1m_w]; nlinarith

/-- If `|tr M| < 2`, then `M` has a fixed point in `UHP` (elliptic). -/
theorem SL2R.fixed_point_of_abs_trace_lt_two (M : SL2R) (htr : |M.a + M.d| < 2) :
    ∃ v ∈ UHP, M.act v = v := by
  have hdisc : 0 < 4 - (M.a + M.d) ^ 2 := by have := abs_lt.mp htr; nlinarith
  have hc_ne : M.c ≠ 0 := by
    intro hc; have := M.det; rw [hc, mul_zero, sub_zero] at this
    nlinarith [sq_nonneg (M.a - M.d), abs_lt.mp htr]
  let s : ℝ := Real.sqrt (4 - (M.a + M.d) ^ 2) / (2 * |M.c|)
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hdisc) (by positivity)
  let v : ℂ := ⟨(M.a - M.d) / (2 * M.c), s⟩
  refine ⟨v, hs_pos, ?_⟩
  rw [SL2R.act, div_eq_iff (M.denom_ne_zero hs_pos)]
  have hquad : M.c * ((M.a - M.d) / (2 * M.c)) ^ 2 + (M.d - M.a) * ((M.a - M.d) / (2 * M.c)) - M.b - M.c * s ^ 2 = 0 := by
    have hs2 : s ^ 2 = (4 - (M.a + M.d) ^ 2) / (4 * M.c ^ 2) := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt hdisc.le, mul_pow, sq_abs]; ring
    rw [hs2]; field_simp [hc_ne]; linear_combination 16 * M.det
  have hlin : 2 * M.c * ((M.a - M.d) / (2 * M.c)) + M.d - M.a = 0 := by field_simp [hc_ne]; ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, v]; linarith
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, v]; nlinarith

/-- Lower bound on hyperbolic displacement in terms of `tr M` (positive when `|tr M| > 2`). -/
theorem SL2R.hyperbolic_disp_lower (M : SL2R) {v : ℂ} (hv : v ∈ UHP) :
    ((M.a + M.d) ^ 2 - 4) / 4 ≤ ‖M.act v - v‖ ^ 2 / (4 * (M.act v).im * v.im) := by
  have hden := M.denom_ne_zero hv
  have him_eq : (M.act v).im = v.im / ‖(M.c : ℂ) * v + M.d‖ ^ 2 := M.act_im hv
  have hsub : M.act v - v = -((M.c : ℂ) * v ^ 2 + ((M.d - M.a : ℝ) : ℂ) * v - (M.b : ℂ)) /
      ((M.c : ℂ) * v + M.d) := by
    rw [SL2R.act, div_sub' hden]; push_cast; ring
  rw [hsub, norm_div, norm_neg, div_pow, him_eq,
    show 4 * (v.im / ‖(M.c : ℂ) * v + M.d‖ ^ 2) * v.im =
      4 * v.im ^ 2 / ‖(M.c : ℂ) * v + M.d‖ ^ 2 by ring,
    div_div_div_cancel_right₀ (pow_pos (norm_pos_iff.mpr hden) 2).ne']
  have hid : ‖(M.c : ℂ) * v ^ 2 + ((M.d - M.a : ℝ) : ℂ) * v - (M.b : ℂ)‖ ^ 2 =
      (M.c * (v.re ^ 2 - v.im ^ 2) + (M.d - M.a) * v.re - M.b) ^ 2 +
      v.im ^ 2 * (2 * M.c * v.re + M.d - M.a) ^ 2 := by
    have hre : ((M.c : ℂ) * v ^ 2 + ((M.d - M.a : ℝ) : ℂ) * v - (M.b : ℂ)).re =
        M.c * (v.re ^ 2 - v.im ^ 2) + (M.d - M.a) * v.re - M.b := by
      simp [sq, Complex.mul_re]
    have him : ((M.c : ℂ) * v ^ 2 + ((M.d - M.a : ℝ) : ℂ) * v - (M.b : ℂ)).im =
        v.im * (2 * M.c * v.re + M.d - M.a) := by
      simp [sq, Complex.mul_im]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hring : (M.c * (v.re ^ 2 - v.im ^ 2) + (M.d - M.a) * v.re - M.b) ^ 2 +
      v.im ^ 2 * (2 * M.c * v.re + M.d - M.a) ^ 2 =
      (M.c * (v.re ^ 2 + v.im ^ 2) + (M.d - M.a) * v.re - M.b) ^ 2 +
      v.im ^ 2 * ((M.a + M.d) ^ 2 - 4) := by
    linear_combination (-4 * v.im ^ 2) * M.det
  rw [hid, hring]
  have hy2 : 0 < 4 * v.im ^ 2 := by change 0 < v.im at hv; positivity
  rw [le_div_iff₀ hy2]
  nlinarith [sq_nonneg (M.c * (v.re ^ 2 + v.im ^ 2) + (M.d - M.a) * v.re - M.b)]

/-- Every nontrivial parabolic `SL2R` matrix with `tr M = 2` conjugates on `U` to `parabAut ξ b`. -/
theorem SL2R.parabolic_conjugate {M : SL2R} (htr : M.a + M.d = 2)
    (hne : ∃ v ∈ UHP, M.act v ≠ v) :
    ∃ (ξ : ℂ) (b : ℝ), ‖ξ‖ = 1 ∧ b ≠ 0 ∧
      (∀ x ∈ U, cayleyToU 1 (M.act (cayleyToH 1 x)) = parabAut ξ b x) := by
  by_cases hc : M.c = 0
  · have ha1 : M.a = 1 := by have := M.det; rw [hc, mul_zero, sub_zero] at this; nlinarith
    have hd1 : M.d = 1 := by linarith
    have hb0 : M.b ≠ 0 := by
      intro hb; obtain ⟨v, hv, hmv⟩ := hne
      apply hmv; simp [SL2R.act, ha1, hb, hc, hd1]
    refine ⟨1, M.b, norm_one, hb0, fun x hx => ?_⟩
    have hact : M.act (cayleyToH 1 x) = cayleyToH 1 x + M.b := by
      simp [SL2R.act, ha1, hc, hd1]
    rw [hact, ← parabAut_eq_cayley norm_one M.b hx]
  · let u : ℝ := (M.a - 1) / M.c
    have ha_eq : M.a = 1 + M.c * u := by dsimp only [u]; field_simp [hc]; ring
    have hd_eq : M.d = 1 - M.c * u := by linarith
    have hb_eq : M.b = -M.c * u ^ 2 := by
      have := M.det; rw [ha_eq, hd_eq] at this
      have : M.c * (M.b + M.c * u ^ 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hc]
    let ξ : ℂ := cayleyToU 1 (u : ℂ)
    have hξ : ‖ξ‖ = 1 := cayleyToU_real_norm u
    let b : ℝ := -M.c * (1 + u ^ 2)
    have hb0 : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (by positivity)
    have hcay_u : ∀ w : ℂ, w ∈ UHP → cayleyToH ξ (cayleyToU 1 w) = -(u : ℂ) + (1 + (u : ℂ) ^ 2) / ((u : ℂ) - w) := by
      intro w hw
      have hdw : w + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP hw
      have hdu : (u : ℂ) + Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
      have huw : (u : ℂ) - w ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
      unfold cayleyToH cayleyToU
      dsimp only [ξ, cayleyToU]
      have hnum : (1 * (((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I))) +
          (1 * ((w - Complex.I) / (w + Complex.I))) =
          (2 * ((u : ℂ) * w + 1)) / (((u : ℂ) + Complex.I) * (w + Complex.I)) := by
        field_simp [hdu, hdw]
        calc ((u : ℂ) - Complex.I) * (w + Complex.I) + ((u : ℂ) + Complex.I) * (w - Complex.I)
            = 2 * ((u : ℂ) * w - Complex.I * Complex.I) := by ring
          _ = 2 * ((u : ℂ) * w + 1) := by rw [Complex.I_mul_I]; ring
      have hden : (1 * (((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I))) -
          (1 * ((w - Complex.I) / (w + Complex.I))) =
          (2 * Complex.I * ((u : ℂ) - w)) / (((u : ℂ) + Complex.I) * (w + Complex.I)) := by
        field_simp [hdu, hdw]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hdu hdw)]
      field_simp [Complex.I_ne_zero, huw]; ring
    have hshift : ∀ w ∈ UHP, cayleyToH ξ (cayleyToU 1 (M.act w)) = cayleyToH ξ (cayleyToU 1 w) + (b : ℂ) := by
      intro w hw
      rw [hcay_u (M.act w) (M.act_mem_UHP hw), hcay_u w hw]
      have huw : (u : ℂ) - w ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
      have hdenM : (M.c : ℂ) * w + M.d ≠ 0 := M.denom_ne_zero hw
      have hsubM : (u : ℂ) - M.act w = ((u : ℂ) - w) / ((M.c : ℂ) * w + M.d) := by
        rw [SL2R.act, ha_eq, hd_eq, hb_eq]; push_cast
        have hdm' : (M.c : ℂ) * w + (1 - (M.c : ℂ) * u) ≠ 0 := by
          have : (M.c : ℂ) * w + (1 - (M.c : ℂ) * u) = (M.c : ℂ) * w + M.d := by rw [hd_eq]; push_cast; ring
          rwa [this]
        rw [sub_div' hdm']; congr 1; ring
      have hdenM_eq : (M.c : ℂ) * w + M.d = 1 - (M.c : ℂ) * ((u : ℂ) - w) := by
        rw [hd_eq]; push_cast; ring
      rw [hsubM, hdenM_eq, div_div_eq_mul_div]
      dsimp only [b]; push_cast; field_simp [huw]; ring
    refine ⟨ξ, b, hξ, hb0, fun x hx => ?_⟩
    have hw : cayleyToH 1 x ∈ UHP := cayleyToH_mem_UHP norm_one hx
    have hsh := hshift (cayleyToH 1 x) hw
    rw [cayleyToU_cayleyToH norm_one hx] at hsh
    rw [parabAut_eq_cayley hξ b hx, ← hsh, cayleyToU_cayleyToH hξ (cayleyToU_mem_U norm_one (M.act_mem_UHP hw))]

/-- Version of `SL2R.parabolic_conjugate` without sign mismatch on the lower-left entry `c`. -/
theorem horoHeight_of_parab_SL2R {M : SL2R} (htr : M.a + M.d = 2) (hc : M.c ≠ 0)
    {ξ : ℂ} {b : ℝ} (hξ : ‖ξ‖ = 1) (hb : b ≠ 0)
    (heq : ∀ x ∈ U, cayleyToU 1 (M.act (cayleyToH 1 x)) = parabAut ξ b x) :
    ξ = cayleyToU 1 (((M.a - 1) / M.c : ℝ) : ℂ) ∧
    ∀ x ∈ U, horoHeight ξ |b|⁻¹ x =
      (cayleyToH 1 x).im / (|M.c| * ‖cayleyToH 1 x - (((M.a - 1) / M.c : ℝ) : ℂ)‖ ^ 2) := by
  have hne : ∃ v ∈ UHP, M.act v ≠ v := by
    refine ⟨Complex.I, I_mem_UHP, fun h => ?_⟩
    have := heq 0 (mem_ball_self one_pos)
    rw [cayleyToH_zero norm_one, h, cayleyToU_I] at this
    have h0 := (parabAut_fixed_iff hξ hb (ball_subset_closedBall (mem_ball_self one_pos))).mp this.symm
    have := congrArg (‖·‖) h0; simp [hξ] at this
  let u : ℝ := (M.a - 1) / M.c
  have ha_eq : M.a = 1 + M.c * u := by dsimp only [u]; field_simp [hc]; ring
  have hd_eq : M.d = 1 - M.c * u := by linarith
  have hb_eq : M.b = -M.c * u ^ 2 := by
    have := M.det; rw [ha_eq, hd_eq] at this
    have : M.c * (M.b + M.c * u ^ 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hc]
  let ξ₀ : ℂ := cayleyToU 1 (u : ℂ)
  have hξ₀ : ‖ξ₀‖ = 1 := cayleyToU_real_norm u
  let b₀ : ℝ := -M.c * (1 + u ^ 2)
  have hb₀ : b₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (by positivity)
  have hcay_u : ∀ w : ℂ, w ∈ UHP → cayleyToH ξ₀ (cayleyToU 1 w) = -(u : ℂ) + (1 + (u : ℂ) ^ 2) / ((u : ℂ) - w) := by
    intro w hw
    have hdw : w + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP hw
    have hdu : (u : ℂ) + Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    have huw : (u : ℂ) - w ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
    unfold cayleyToH cayleyToU
    dsimp only [ξ₀, cayleyToU]
    have hnum : (1 * (((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I))) +
        (1 * ((w - Complex.I) / (w + Complex.I))) =
        (2 * ((u : ℂ) * w + 1)) / (((u : ℂ) + Complex.I) * (w + Complex.I)) := by
      field_simp [hdu, hdw]
      calc ((u : ℂ) - Complex.I) * (w + Complex.I) + ((u : ℂ) + Complex.I) * (w - Complex.I)
          = 2 * ((u : ℂ) * w - Complex.I * Complex.I) := by ring
        _ = 2 * ((u : ℂ) * w + 1) := by rw [Complex.I_mul_I]; ring
    have hden : (1 * (((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I))) -
        (1 * ((w - Complex.I) / (w + Complex.I))) =
        (2 * Complex.I * ((u : ℂ) - w)) / (((u : ℂ) + Complex.I) * (w + Complex.I)) := by
      field_simp [hdu, hdw]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hdu hdw)]
    field_simp [Complex.I_ne_zero, huw]; ring
  have hshift : ∀ w ∈ UHP, cayleyToH ξ₀ (cayleyToU 1 (M.act w)) = cayleyToH ξ₀ (cayleyToU 1 w) + (b₀ : ℂ) := by
    intro w hw
    rw [hcay_u (M.act w) (M.act_mem_UHP hw), hcay_u w hw]
    have huw : (u : ℂ) - w ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
    have hdenM : (M.c : ℂ) * w + M.d ≠ 0 := M.denom_ne_zero hw
    have hsubM : (u : ℂ) - M.act w = ((u : ℂ) - w) / ((M.c : ℂ) * w + M.d) := by
      rw [SL2R.act, ha_eq, hd_eq, hb_eq]; push_cast
      have hdm' : (M.c : ℂ) * w + (1 - (M.c : ℂ) * u) ≠ 0 := by
        have : (M.c : ℂ) * w + (1 - (M.c : ℂ) * u) = (M.c : ℂ) * w + M.d := by rw [hd_eq]; push_cast; ring
        rwa [this]
      rw [sub_div' hdm']; congr 1; ring
    have hdenM_eq : (M.c : ℂ) * w + M.d = 1 - (M.c : ℂ) * ((u : ℂ) - w) := by
      rw [hd_eq]; push_cast; ring
    rw [hsubM, hdenM_eq, div_div_eq_mul_div]
    dsimp only [b₀]; push_cast; field_simp [huw]; ring
  have hpeq : ∀ x ∈ U, parabAut ξ b x = parabAut ξ₀ b₀ x := fun x hx => by
    have hw := cayleyToH_mem_UHP norm_one hx
    have hsh := hshift (cayleyToH 1 x) hw
    rw [cayleyToU_cayleyToH norm_one hx] at hsh
    rw [← heq x hx, parabAut_eq_cayley hξ₀ b₀ hx, ← hsh,
      cayleyToU_cayleyToH hξ₀ (cayleyToU_mem_U norm_one (M.act_mem_UHP hw))]
  have hξ_eq : ξ = ξ₀ := by
    have hcont1 := parabAut_continuousOn_closedBall hξ b
    have hcont2 := parabAut_continuousOn_closedBall hξ₀ b₀
    have heq_cl : EqOn (parabAut ξ b) (parabAut ξ₀ b₀) (closedBall 0 1) := by
      have : closure U = closedBall 0 1 := closure_ball 0 one_ne_zero
      rw [← this]
      exact (show EqOn (parabAut ξ b) (parabAut ξ₀ b₀) U from hpeq).of_subset_closure
        (this.symm ▸ hcont1) (this.symm ▸ hcont2) subset_closure Subset.rfl
    have hfix : parabAut ξ b ξ₀ = ξ₀ := by
      rw [heq_cl (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hξ₀))]
      exact (parabAut_fixed_iff hξ₀ hb₀ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hξ₀))).mpr rfl
    exact ((parabAut_fixed_iff hξ hb (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hξ₀))).mp hfix).symm
  subst hξ_eq
  have hb_eq_b₀ : b = b₀ := by
    have h0 := hpeq 0 (mem_ball_self one_pos)
    rw [parabAut_at_zero, parabAut_at_zero] at h0
    have h1 : (b : ℂ) / ((b : ℂ) + 2 * Complex.I) = (b₀ : ℂ) / ((b₀ : ℂ) + 2 * Complex.I) := by
      have hξn : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ₀]; exact one_ne_zero)
      rw [mul_div_right_comm (b : ℂ) ξ₀, mul_div_right_comm (b₀ : ℂ) ξ₀,
        mul_comm _ ξ₀, mul_comm _ ξ₀] at h0
      exact mul_left_cancel₀ hξn h0
    have hd1 : (b : ℂ) + 2 * Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    have hd2 : (b₀ : ℂ) + 2 * Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    rw [div_eq_div_iff hd1 hd2] at h1
    have him := congrArg Complex.im h1; simp at him; linarith
  subst hb_eq_b₀
  refine ⟨rfl, fun x hx => ?_⟩
  have hw := cayleyToH_mem_UHP norm_one hx
  rw [horoHeight_eq_mul_im_cayley hξ₀ |b₀|⁻¹]
  have hcay := hcay_u (cayleyToH 1 x) hw
  rw [cayleyToU_cayleyToH norm_one hx] at hcay
  rw [hcay, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
  have him_inv : ((1 + (u : ℂ) ^ 2) / ((u : ℂ) - cayleyToH 1 x)).im =
      (1 + u ^ 2) * (cayleyToH 1 x).im / ‖cayleyToH 1 x - (u : ℂ)‖ ^ 2 := by
    rw [show (1 + (u : ℂ) ^ 2) = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub,
      show ((u : ℂ) - cayleyToH 1 x).im = -(cayleyToH 1 x).im by simp,
      mul_neg, neg_div, neg_neg, Complex.normSq_eq_norm_sq, norm_sub_rev]
  rw [him_inv]
  have hab : |b₀| = |M.c| * (1 + u ^ 2) := by
    dsimp only [b₀]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
  rw [hab]; have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h1u, abs_ne_zero.mpr hc]; rfl

/-- Shimizu's lemma: in a discrete subgroup of `SL2R` containing `T(v) = v + 1`,
every matrix with `c ≠ 0` satisfies `|c| ≥ 1`. -/
theorem shimizu_lower_bound {H : Set SL2R}
    (hmul : ∀ M ∈ H, ∀ N ∈ H, M.mul N ∈ H)
    (hinv : ∀ M ∈ H, M.inv ∈ H)
    (hT : SL2R.trans 1 ∈ H)
    (hdisc : ∃ δ > 0, ∀ M ∈ H, ‖M.act Complex.I - Complex.I‖ < δ → M.act Complex.I = Complex.I)
    {G : SL2R} (hG : G ∈ H) (hc : G.c ≠ 0) : 1 ≤ |G.c| := by
  by_contra! hlt
  have hT_inv : SL2R.trans (-1) ∈ H := by
    have heq : (SL2R.trans 1).inv = SL2R.trans (-1) := by ext <;> simp [SL2R.trans, SL2R.inv]
    rw [← heq]; exact hinv _ hT
  let step : SL2R → SL2R := fun M => M.mul ((SL2R.trans 1).mul M.inv)
  let seq : ℕ → SL2R := fun n => step^[n] G
  have hseq_mem : ∀ n, seq n ∈ H := fun n => by
    induction n with
    | zero => exact hG
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact hmul _ ih _ (hmul _ hT _ (hinv _ ih))
  have hstep_eq : ∀ M : SL2R,
      (step M).a = 1 - M.a * M.c ∧ (step M).b = M.a ^ 2 ∧
      (step M).c = -M.c ^ 2 ∧ (step M).d = 1 + M.a * M.c := fun M => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [step, SL2R.mul, SL2R.trans, SL2R.inv]
    · linear_combination M.det
    · ring
    · ring
    · linear_combination M.det
  have hseq_c : ∀ n, |(seq n).c| = |G.c| ^ (2 ^ n) := fun n => by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply']
      rw [(hstep_eq _).2.2.1, abs_neg, abs_pow, ih, ← pow_mul, pow_succ]
  have hseq_c_ne : ∀ n, (seq n).c ≠ 0 := fun n => by
    rw [← abs_pos, hseq_c n]; exact pow_pos (abs_pos.mpr hc) _
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => by
    simp only [seq, Function.iterate_succ_apply']
  have hc_tend : Tendsto (fun n => |(seq n).c|) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => |G.c| ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
    have h2 : Tendsto (fun n : ℕ => |G.c| ^ (2 ^ n)) atTop (𝓝 0) :=
      hpow.comp (tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le) tendsto_id)
    exact h2.congr fun n => (hseq_c n).symm
  obtain ⟨N, hN⟩ := (hc_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  let B : ℝ := max |(seq N).a| 2
  have hB_ge : 2 ≤ B := le_max_right _ _
  have hseq_a_bd : ∀ k, |(seq (N + k)).a| ≤ B := fun k => by
    induction k with
    | zero => rw [add_zero]; exact le_max_left |(seq N).a| 2
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, hseq_succ, (hstep_eq _).1]
      have hc_le : |(seq (N + k)).c| ≤ 1 / 2 := (hN (N + k) (by omega)).le
      have h1 : |1 - (seq (N + k)).a * (seq (N + k)).c| ≤ 1 + |(seq (N + k)).a| * |(seq (N + k)).c| := by
        calc _ ≤ |(1 : ℝ)| + |(seq (N + k)).a * (seq (N + k)).c| := abs_sub _ _
          _ = 1 + |(seq (N + k)).a| * |(seq (N + k)).c| := by rw [abs_one, abs_mul]
      have hmul : |(seq (N + k)).a| * |(seq (N + k)).c| ≤ B * (1 / 2) :=
        mul_le_mul ih hc_le (abs_nonneg _) (by linarith)
      linarith
  obtain ⟨δ, hδ, hδ'⟩ := hdisc
  have ha_tend : Tendsto (fun k => (seq (N + (k + 1))).a) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc_tend (ε / B) (div_pos hε (by linarith))
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, show N + (k + 1) = (N + k) + 1 by omega, hseq_succ, (hstep_eq _).1,
      show 1 - (seq (N + k)).a * (seq (N + k)).c - 1 = -((seq (N + k)).a * (seq (N + k)).c) by ring,
      abs_neg, abs_mul]
    have hck : |(seq (N + k)).c| < ε / B := by
      have := hK (N + k) (by omega); rwa [Real.dist_eq, sub_zero, abs_abs] at this
    calc |(seq (N + k)).a| * |(seq (N + k)).c| ≤ B * |(seq (N + k)).c| :=
          mul_le_mul_of_nonneg_right (hseq_a_bd k) (abs_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hck (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hd_tend : Tendsto (fun k => (seq (N + (k + 1))).d) atTop (𝓝 1) := by
    have hsum2 : ∀ k, (seq (N + (k + 1))).d = 2 - (seq (N + (k + 1))).a := fun k => by
      rw [show N + (k + 1) = (N + k) + 1 by omega, hseq_succ, (hstep_eq _).1, (hstep_eq _).2.2.2]; ring
    have h2 : Tendsto (fun k => (2 : ℝ) - (seq (N + (k + 1))).a) atTop (𝓝 (2 - 1)) :=
      tendsto_const_nhds.sub ha_tend
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h2
    exact h2.congr fun k => (hsum2 k).symm
  have hc_sub_tend : Tendsto (fun k => (seq (N + (k + 1))).c) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hc_tend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun n => ⟨n, by omega⟩)))
  have hb_tend : Tendsto (fun k => (seq (N + (k + 1))).b) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => (seq (N + (k + 1))).a ^ 2) atTop (𝓝 1) := by simpa using ha_tend.pow 2
    have h2 : (fun k => (seq (N + (k + 2))).b) = fun k => (seq (N + (k + 1))).a ^ 2 := by
      ext k; rw [show N + (k + 2) = (N + (k + 1)) + 1 by omega]
      simpa only [seq, Function.iterate_succ_apply'] using (hstep_eq (seq (N + (k + 1)))).2.1
    rw [← tendsto_add_atTop_iff_nat 1]
    exact h2 ▸ h1
  let Q : ℕ → SL2R := fun k => (SL2R.trans (-1)).mul (seq (N + (k + 1)))
  have hQ_mem : ∀ k, Q k ∈ H := fun k => hmul _ hT_inv _ (hseq_mem _)
  have hQ_act : Tendsto (fun k => (Q k).act Complex.I) atTop (𝓝 Complex.I) := by
    have hnum : Tendsto (fun k => ((Q k).a : ℂ) * Complex.I + (Q k).b) atTop (𝓝 Complex.I) := by
      have ha' : Tendsto (fun k => (Q k).a) atTop (𝓝 1) :=
        (by simpa [sub_eq_add_neg] using ha_tend.sub hc_sub_tend : Tendsto (fun k => (seq (N + (k + 1))).a + -(seq (N + (k + 1))).c) atTop (𝓝 1)).congr
          fun k => by simp [Q, SL2R.mul, SL2R.trans]
      have hb' : Tendsto (fun k => (Q k).b) atTop (𝓝 0) :=
        (by simpa [sub_eq_add_neg] using hb_tend.sub hd_tend : Tendsto (fun k => (seq (N + (k + 1))).b + -(seq (N + (k + 1))).d) atTop (𝓝 0)).congr
          fun k => by simp [Q, SL2R.mul, SL2R.trans]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ha' |>.mul tendsto_const_nhds).add
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hb')
    have hden : Tendsto (fun k => ((Q k).c : ℂ) * Complex.I + (Q k).d) atTop (𝓝 1) := by
      have hc' : Tendsto (fun k => (Q k).c) atTop (𝓝 0) :=
        hc_sub_tend.congr fun k => by simp [Q, SL2R.mul, SL2R.trans]
      have hd' : Tendsto (fun k => (Q k).d) atTop (𝓝 1) :=
        hd_tend.congr fun k => by simp [Q, SL2R.mul, SL2R.trans]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hc' |>.mul tendsto_const_nhds).add
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hd')
    have hq_lim := hnum.div hden one_ne_zero
    rw [div_one] at hq_lim
    exact hq_lim
  have hev1 : ∀ᶠ k in atTop, ‖(Q k).act Complex.I - Complex.I‖ < δ := by
    filter_upwards [hQ_act.eventually (Metric.ball_mem_nhds Complex.I hδ)] with k hk
    simpa [mem_ball, dist_eq_norm] using hk
  have hev2 : ∀ᶠ k in atTop, (Q k).a ≠ (Q k).d := by
    have hdiff : ∀ k, (Q k).a - (Q k).d =
        (seq (N + k)).c * ((seq (N + k)).c - 2 * (seq (N + k)).a) := fun k => by
      simp only [Q, SL2R.mul, SL2R.trans, one_mul, neg_mul, zero_mul, zero_add]
      rw [show N + (k + 1) = (N + k) + 1 by omega]
      have he1 : seq (N + k + 1) = step (seq (N + k)) := by
        simp only [seq, Function.iterate_succ_apply']
      rw [he1, (hstep_eq _).1, (hstep_eq _).2.2.1, (hstep_eq _).2.2.2]; ring
    have hev_c : ∀ᶠ k in atTop, |(seq (N + k)).c| < 1 :=
      (hc_tend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun n => ⟨n, by omega⟩))).eventually (gt_mem_nhds one_pos)
    have ha_tend0 : Tendsto (fun k => (seq (N + k)).a) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat 1).mp ha_tend
    filter_upwards [hev_c, ha_tend0.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with k hck hak
    intro heq
    have hz := hdiff k; rw [heq, sub_self] at hz
    have h2 : (seq (N + k)).c - 2 * (seq (N + k)).a ≠ 0 := by
      have := (abs_lt.mp hck).2; linarith [hak.1]
    exact hseq_c_ne (N + k) ((mul_eq_zero.mp hz.symm).resolve_right h2)
  obtain ⟨k, h1, h2⟩ := (hev1.and hev2).exists
  have hfix := hδ' (Q k) (hQ_mem k) h1
  rw [SL2R.act, div_eq_iff ((Q k).denom_ne_zero I_mem_UHP)] at hfix
  have him := congrArg Complex.im hfix; simp at him
  exact h2 him

/-- A biholomorphism of `U` extending continuously to `closedBall 0 1` with no fixed point
in `U` and a unique fixed point `ξ ∈ T` is a nontrivial `parabAut ξ b`. -/
theorem parabAut_of_unique_fixed_point_T {γ γ_inv : ℂ → ℂ} {ξ : ℂ}
    (hξ : ‖ξ‖ = 1)
    (hγ : DifferentiableOn ℂ γ U) (hγ_m : MapsTo γ U U)
    (hi : DifferentiableOn ℂ γ_inv U) (hi_m : MapsTo γ_inv U U)
    (hli : ∀ x ∈ U, γ_inv (γ x) = x) (hri : ∀ x ∈ U, γ (γ_inv x) = x)
    (hcont : ContinuousOn γ (closedBall 0 1))
    (hfix_ξ : γ ξ = ξ)
    (huniq : ∀ x ∈ closedBall 0 1, γ x = x → x = ξ) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ x ∈ closedBall 0 1, γ x = parabAut ξ b x := by
  obtain ⟨a, ω, ha, hω, hmob⟩ := biholo_U_eq_diskMobius hγ hγ_m hi hi_m hli hri
  obtain ⟨M, hM⟩ := diskMobius_conj_SL2R hξ ha hω
  have hγ_eq_cl : ∀ x ∈ closedBall 0 1, γ x = diskMobius a ω x := by
    have hcm : ContinuousOn (diskMobius a ω) (closedBall 0 1) :=
      (((continuousOn_const).mul continuousOn_id).add continuousOn_const).div
        ((continuousOn_const).add ((continuousOn_const).mul continuousOn_id))
        (fun _ hx => diskMobius_denom_ne_zero ha hω hx)
    have hcl : closure U = closedBall 0 1 := closure_ball 0 one_ne_zero
    exact (show EqOn γ (diskMobius a ω) U from hmob).of_subset_closure
      (hcl.symm ▸ hcont) (hcl.symm ▸ hcm) ball_subset_closedBall hcl.symm.subset
  have hM_nofix : ∀ v ∈ UHP, M.act v ≠ v := fun v hv heq => by
    have hxU := cayleyToU_mem_U hξ hv
    have hfix : γ (cayleyToU ξ v) = cayleyToU ξ v := by
      rw [hmob _ hxU, ← cayleyToU_cayleyToH hξ (diskMobius_mem_U ha hω hxU), hM v hv, heq]
    have := huniq _ (ball_subset_closedBall hxU) hfix
    have hlt := mem_ball_zero_iff.mp hxU; rw [this, hξ] at hlt; exact lt_irrefl _ hlt
  have htr_ge : 2 ≤ |M.a + M.d| := by
    by_contra! hlt
    obtain ⟨v, hv, hfix⟩ := M.fixed_point_of_abs_trace_lt_two hlt
    exact hM_nofix v hv hfix
  have hc0 : M.c = 0 := by
    by_contra hc
    have hlim : Tendsto (fun t : ℝ => M.act (Complex.I * t)) atTop (𝓝 ((M.a / M.c : ℝ) : ℂ)) := by
      have h1 : Tendsto (fun t : ℝ => ((M.a : ℂ) * Complex.I + (M.b : ℂ) * (t : ℂ)⁻¹) /
          ((M.c : ℂ) * Complex.I + (M.d : ℂ) * (t : ℂ)⁻¹)) atTop
          (𝓝 (((M.a : ℂ) * Complex.I + 0) / ((M.c : ℂ) * Complex.I + 0))) := by
        have ht0 : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa only [norm_inv, Complex.norm_real] using
              (tendsto_inv_atTop_zero.congr' (Eventually.of_forall fun t => rfl)).congr'
                (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.norm_of_nonneg ht.le]))
        have hnum_l : Tendsto (fun t : ℝ => (M.a : ℂ) * Complex.I + (M.b : ℂ) * (t : ℂ)⁻¹) atTop
            (𝓝 ((M.a : ℂ) * Complex.I + 0)) := by
          simpa [mul_zero] using (tendsto_const_nhds (x := (M.a : ℂ) * Complex.I)).add
            ((tendsto_const_nhds (x := (M.b : ℂ))).mul ht0)
        have hden_l : Tendsto (fun t : ℝ => (M.c : ℂ) * Complex.I + (M.d : ℂ) * (t : ℂ)⁻¹) atTop
            (𝓝 ((M.c : ℂ) * Complex.I + 0)) := by
          simpa [mul_zero] using (tendsto_const_nhds (x := (M.c : ℂ) * Complex.I)).add
            ((tendsto_const_nhds (x := (M.d : ℂ))).mul ht0)
        exact hnum_l.div hden_l (by rw [add_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) Complex.I_ne_zero)
      have hval : ((M.a : ℂ) * Complex.I + 0) / ((M.c : ℂ) * Complex.I + 0) = ((M.a / M.c : ℝ) : ℂ) := by
        push_cast; rw [add_zero, add_zero, mul_comm (M.a : ℂ), mul_comm (M.c : ℂ),
          mul_div_mul_left _ _ Complex.I_ne_zero]
      rw [hval] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      simp only [SL2R.act]; field_simp [htc]
    have hU_lim : Tendsto (fun t : ℝ => cayleyToU ξ (Complex.I * t)) atTop (𝓝 ξ) := by
      have ht0 : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [norm_inv, Complex.norm_real] using
            (tendsto_inv_atTop_zero.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.norm_of_nonneg ht.le])))
      have h1 : Tendsto (fun t : ℝ => ξ * ((1 - (t : ℂ)⁻¹) / (1 + (t : ℂ)⁻¹))) atTop
          (𝓝 (ξ * ((1 - 0) / (1 + 0)))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.sub ht0).div (tendsto_const_nhds.add ht0) (by simp))
      rw [show ξ * ((1 - 0) / (1 + 0)) = ξ by simp] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      simp only [cayleyToU]
      congr 1; field_simp [htc, Complex.I_ne_zero]
    have hγ_lim : Tendsto (fun t : ℝ => γ (cayleyToU ξ (Complex.I * t))) atTop (𝓝 (γ ξ)) :=
      (hcont.continuousWithinAt (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hξ))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hU_lim
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              exact ball_subset_closedBall (cayleyToU_mem_U hξ (by change 0 < (Complex.I * t).im; simpa using ht))))
    have hγ_lim2 : Tendsto (fun t : ℝ => γ (cayleyToU ξ (Complex.I * t))) atTop
        (𝓝 (cayleyToU ξ ((M.a / M.c : ℝ) : ℂ))) := by
      have hcu : ContinuousAt (cayleyToU ξ) ((M.a / M.c : ℝ) : ℂ) :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
          (continuousAt_id.add continuousAt_const) (by intro h; have := congrArg Complex.im h; simp at this))
      refine (hcu.tendsto.comp hlim).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hvt : Complex.I * (t : ℂ) ∈ UHP := by change 0 < (Complex.I * t).im; simpa using ht
      change cayleyToU ξ (M.act (Complex.I * t)) = γ (cayleyToU ξ (Complex.I * t))
      rw [hmob _ (cayleyToU_mem_U hξ hvt),
        ← cayleyToU_cayleyToH hξ (diskMobius_mem_U ha hω (cayleyToU_mem_U hξ hvt)), hM _ hvt]
    have heq_ξ : cayleyToU ξ ((M.a / M.c : ℝ) : ℂ) = ξ :=
      (tendsto_nhds_unique hγ_lim2 hγ_lim).trans hfix_ξ
    have hden_u : ((M.a / M.c : ℝ) : ℂ) + Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
    rw [cayleyToU, mul_eq_left₀ hξ_ne, div_eq_one_iff_eq hden_u] at heq_ξ
    have := congrArg Complex.im heq_ξ; simp at this; linarith
  have htr_eq : |M.a + M.d| = 2 := by
    have had : M.a * M.d = 1 := by have := M.det; rw [hc0, mul_zero, sub_zero] at this; exact this
    refine le_antisymm ?_ htr_ge
    by_contra! hgt
    have ha_ne : M.a ≠ 0 := fun h => by rw [h, zero_mul] at had; norm_num at had
    have had_ne : M.a ≠ M.d := fun h => by
      rw [h] at had hgt
      have hsq1 : M.d ^ 2 = 1 := by nlinarith
      have habs1 : |M.d| = 1 := by
        have := sq_abs M.d; nlinarith [abs_nonneg M.d]
      rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs1] at hgt
      norm_num at hgt
    let u : ℝ := M.b / (M.d - M.a)
    let x₀ : ℂ := cayleyToU ξ (u : ℂ)
    have hx₀_T : x₀ ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]
      have h1 := cayleyToU_real_norm u
      rw [show x₀ = ξ * cayleyToU 1 (u : ℂ) by simp [x₀, cayleyToU], norm_mul, hξ, one_mul, h1]
    have hx₀_ne : x₀ ≠ ξ := fun h => by
      have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
      rw [show x₀ = ξ * cayleyToU 1 (u : ℂ) by simp [x₀, cayleyToU], mul_eq_left₀ hξ_ne] at h
      exact cayleyToU_real_ne_one u h
    have hM_fix_u : M.act (u : ℂ) = (u : ℂ) := by
      rw [SL2R.act, hc0]; simp only [Complex.ofReal_zero, zero_mul, zero_add]
      have hd_ne : (M.d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h => by rw [h, mul_zero] at had; norm_num at had)
      have hda_ne : M.d - M.a ≠ 0 := sub_ne_zero.mpr had_ne.symm
      have hda_c : (M.d : ℂ) - (M.a : ℂ) ≠ 0 := by exact_mod_cast hda_ne
      rw [div_eq_iff hd_ne]; dsimp only [u]; push_cast; field_simp [hda_c]; ring
    have hfix_x₀ : γ x₀ = x₀ := by
      have hlim_seq : Tendsto (fun n : ℕ => cayleyToU ξ ((u : ℂ) + Complex.I / (n + 1 : ℕ))) atTop (𝓝 x₀) := by
        have hcu : ContinuousAt (cayleyToU ξ) (u : ℂ) :=
          continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.add continuousAt_const) (by intro h; have := congrArg Complex.im h; simp at this))
        have ht : Tendsto (fun n : ℕ => (u : ℂ) + Complex.I / (n + 1 : ℕ)) atTop (𝓝 (u : ℂ)) := by
          have : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hc' : Tendsto (fun n : ℕ => Complex.I * (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp this)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add hc'
        exact hcu.tendsto.comp ht
      have hM_lim : Tendsto (fun n : ℕ => cayleyToU ξ (M.act ((u : ℂ) + Complex.I / (n + 1 : ℕ)))) atTop
          (𝓝 (cayleyToU ξ (M.act (u : ℂ)))) := by
        have hcu : ContinuousAt (cayleyToU ξ) (M.act (u : ℂ)) :=
          continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.add continuousAt_const) (by rw [hM_fix_u]; intro h; have := congrArg Complex.im h; simp at this))
        have hM_c : ContinuousAt M.act (u : ℂ) := by
          rw [show M.act = fun v => ((M.a : ℂ) * v + M.b) / M.d by ext v; simp [SL2R.act, hc0]]
          exact (continuousAt_const.mul continuousAt_id |>.add continuousAt_const).div_const _
        exact hcu.tendsto.comp (hM_c.tendsto.comp (by
          have : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hc' : Tendsto (fun n : ℕ => Complex.I * (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp this)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add hc'))
      have hv_in : ∀ n : ℕ, (u : ℂ) + Complex.I / (n + 1 : ℕ) ∈ UHP := fun n => by
        change 0 < ((u : ℂ) + Complex.I / (n + 1 : ℕ)).im
        rw [div_eq_mul_inv, Complex.add_im, Complex.ofReal_im, zero_add,
          show ((n + 1 : ℕ) : ℂ)⁻¹ = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
        positivity
      have hγ_l : Tendsto (fun n : ℕ => γ (cayleyToU ξ ((u : ℂ) + Complex.I / (n + 1 : ℕ)))) atTop (𝓝 (γ x₀)) :=
        (hcont.continuousWithinAt hx₀_T).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_seq
            (Eventually.of_forall fun n => ball_subset_closedBall (cayleyToU_mem_U hξ (hv_in n))))
      have hγ_l2 : Tendsto (fun n : ℕ => γ (cayleyToU ξ ((u : ℂ) + Complex.I / (n + 1 : ℕ)))) atTop
          (𝓝 (cayleyToU ξ (M.act (u : ℂ)))) :=
        hM_lim.congr fun n => by
          rw [hmob _ (cayleyToU_mem_U hξ (hv_in n)),
            ← cayleyToU_cayleyToH hξ (diskMobius_mem_U ha hω (cayleyToU_mem_U hξ (hv_in n))), hM _ (hv_in n)]
      exact (tendsto_nhds_unique hγ_l hγ_l2).trans (by rw [hM_fix_u])
    exact hx₀_ne (huniq x₀ hx₀_T hfix_x₀)
  -- Now `M.c = 0` and `|M.a + M.d| = 2` ⇒ `M.a = M.d = ±1`, so `M.act v = v + b`!
  let M' : SL2R := if M.a + M.d = 2 then M else M.neg
  have hM'_act : ∀ v, M'.act v = M.act v := fun v => by
    dsimp only [M']; split_ifs; exact rfl; exact M.act_neg v
  have hM'_c : M'.c = 0 := by dsimp only [M']; split_ifs <;> simp [SL2R.neg, hc0]
  have hM'_tr : M'.a + M'.d = 2 := by
    dsimp only [M']; split_ifs with h
    · exact h
    · have hneg : M.a + M.d = -2 := (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp htr_eq |>.resolve_left h
      simp [SL2R.neg]; linarith
  have hM'_a : M'.a = 1 := by have := M'.det; rw [hM'_c, mul_zero, sub_zero] at this; nlinarith
  have hM'_d : M'.d = 1 := by linarith
  let b : ℝ := M'.b
  have hb0 : b ≠ 0 := by
    intro hb; have hv := hM_nofix Complex.I I_mem_UHP
    rw [← hM'_act] at hv; exact hv (by simp [SL2R.act, hM'_a, hM'_c, hM'_d, show M'.b = 0 from hb])
  refine ⟨b, hb0, ?_⟩
  have heqU : EqOn γ (parabAut ξ b) U := fun x hx => by
    have h1 := hM (cayleyToH 1 x |> fun _ => cayleyToH ξ x) (cayleyToH_mem_UHP hξ hx)
    rw [cayleyToU_cayleyToH hξ hx] at h1
    have hact : M.act (cayleyToH ξ x) = cayleyToH ξ x + b := by
      rw [← hM'_act]; simp [SL2R.act, hM'_a, hM'_c, hM'_d, b]
    rw [hact] at h1
    rw [hmob x hx, ← cayleyToU_cayleyToH hξ (diskMobius_mem_U ha hω hx), h1,
      ← parabAut_eq_cayley hξ b hx]
  have hcl : closure U = closedBall 0 1 := closure_ball 0 one_ne_zero
  exact heqU.of_subset_closure (hcl.symm ▸ hcont) (hcl.symm ▸ parabAut_continuousOn_closedBall hξ b)
    ball_subset_closedBall hcl.symm.subset

/-! ### 3. `DiskFiberCover`, `IsDeck`, `IsPrimitiveCusp`, and Lemma 6.1 (eqs. 6.1–6.3) -/

/-- A holomorphic universal covering `π : U → Sᶜ` of a finitely punctured plane with `|S| ≥ 2`. -/
structure DiskFiberCover (S : Set ℂ) (π : ℂ → ℂ) : Prop where
  fin : S.Finite
  two : ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂
  diff : DifferentiableOn ℂ π U
  avoids : ∀ x ∈ U, π x ∉ S
  cov : IsCoveringMapOn (fun x : U => π x.1) Sᶜ

theorem DiskFiberCover.deriv_ne {S : Set ℂ} {π : ℂ → ℂ} (h : DiskFiberCover S π)
    {x : ℂ} (hx : x ∈ U) : deriv π x ≠ 0 := by
  obtain ⟨e, he_src, he_eq⟩ := h.cov.isLocalHomeomorphOn ⟨x, hx⟩ (h.avoids x hx)
  have hopen : IsOpen (Subtype.val '' e.source) :=
    isOpen_ball.isOpenMap_subtype_val e.source e.open_source
  have hmem : x ∈ Subtype.val '' e.source := ⟨⟨x, hx⟩, he_src, rfl⟩
  have hsub : Subtype.val '' e.source ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hinj : InjOn π (Subtype.val '' e.source) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    have h1 : e u₁ = e u₂ := by
      have e1 : e u₁ = π u₁.1 := (congrFun he_eq u₁).symm
      have e2 : e u₂ = π u₂.1 := (congrFun he_eq u₂).symm
      rw [e1, e2, heq]
    exact congrArg Subtype.val (e.injOn hu₁ hu₂ h1)
  exact Fiber.deriv_ne_zero_of_injOn' hopen hmem (h.diff.mono hsub) hinj

theorem DiskFiberCover.toCover {S : Set ℂ} {π : ℂ → ℂ} (h : DiskFiberCover S π) :
    Fiber.Cover S π := by
  refine ⟨h.fin, h.diff, h.avoids, ?_⟩
  intro c r f z x hf hm hz hx he
  have : SimplyConnectedSpace (ball c r) := by
    let := (convex_ball c r).contractibleSpace ⟨z, hz⟩; infer_instance
  have : LocallyPathConnectedSpace (ball c r) := (convex_ball c r).locallyPathConnectedSpace
  let fC : C(ball c r, ℂ) := ⟨fun w => f w.1, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  obtain ⟨g, ⟨hg0, hgl⟩, _⟩ := h.cov.existsUnique_continuousMap_lifts fC (a₀ := ⟨z, hz⟩)
    (e₀ := ⟨x, hx⟩) he (fun w => hm w.1 w.2)
  classical
  let G : ℂ → ℂ := fun w => if hw : w ∈ ball c r then (g ⟨w, hw⟩).1 else 0
  have hG_eq : ∀ {w} (hw : w ∈ ball c r), G w = (g ⟨w, hw⟩).1 := fun hw => dite_eq_left hw
  refine ⟨G, ?_, fun w hw => by rw [hG_eq hw]; exact (g ⟨w, hw⟩).2,
    by rw [hG_eq hz, hg0], fun w hw => by rw [hG_eq hw]; exact congrFun hgl ⟨w, hw⟩⟩
  intro w hw
  have hgx : (g ⟨w, hw⟩).1 ∈ U := (g ⟨w, hw⟩).2
  have hd_ne : deriv π (g ⟨w, hw⟩).1 ≠ 0 := h.deriv_ne hgx
  have han := (h.diff.analyticOnNhd isOpen_ball _ hgx).hasStrictDerivAt
  have hlinv := han.eventually_left_inverse hd_ne
  have hg_cont : ContinuousAt G w := by
    have hG_c : ContinuousOn G (ball c r) := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp g.continuous).congr fun u => (hG_eq u.2).symm)
    exact hG_c.continuousAt (isOpen_ball.mem_nhds hw)
  have hev : G =ᶠ[𝓝 w] fun u => han.localInverse π _ _ hd_ne (f u) := by
    have htend : Tendsto G (𝓝 w) (𝓝 (g ⟨w, hw⟩).1) := by
      have := hg_cont.tendsto; rwa [hG_eq hw] at this
    filter_upwards [htend.eventually hlinv, isOpen_ball.mem_nhds hw] with u hu huB
    have heq : π (G u) = f u := by rw [hG_eq huB]; exact congrFun hgl ⟨u, huB⟩
    rw [← heq]; exact hu.symm
  have hd_inv : DifferentiableAt ℂ (han.localInverse π _ _ hd_ne) (f w) := by
    rw [← show π (g ⟨w, hw⟩).1 = f w from congrFun hgl ⟨w, hw⟩]
    exact HasStrictFDerivAt.differentiableAt (han.to_localInverse hd_ne)
  exact ((hd_inv.comp w (hf.differentiableAt (isOpen_ball.mem_nhds hw))).congr_of_eventuallyEq hev).differentiableWithinAt

theorem DiskFiberCover.unique {S : Set ℂ} {π f g : ℂ → ℂ} {V : Set ℂ} {z : ℂ}
    (h : DiskFiberCover S π) (ho : IsOpen V) (hc : IsPreconnected V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) (hz : z ∈ V)
    (hx : f z ∈ U) (he : f z = g z) (hp : ∀ y ∈ V, π (f y) = π (g y)) : EqOn f g V :=
  h.toCover.unique ho hc hf hg hz hx he hp

theorem DiskFiberCover.onto {S : Set ℂ} {π : ℂ → ℂ} (h : DiskFiberCover S π)
    {y : ℂ} (hy : y ∉ S) : ∃ x ∈ U, π x = y :=
  h.toCover.onto hy

theorem DiskFiberCover.exists_inj_ball {S : Set ℂ} {π : ℂ → ℂ} (h : DiskFiberCover S π) :
    ∃ r_inj > 0, r_inj ≤ 1 ∧ InjOn π (ball 0 r_inj) := by
  have h0 : (0 : ℂ) ∈ U := mem_ball_self one_pos
  have han := (h.diff.analyticOnNhd isOpen_ball 0 h0).hasStrictDerivAt
  obtain ⟨r, hr, hr_inj⟩ := Metric.eventually_nhds_iff.mp (han.eventually_left_inverse (h.deriv_ne h0))
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun x hx y hy heq => ?_⟩
  have hx' : dist x 0 < r := (mem_ball.mp hx).trans_le (min_le_left _ _)
  have hy' : dist y 0 < r := (mem_ball.mp hy).trans_le (min_le_left _ _)
  have h1 := hr_inj hx'; have h2 := hr_inj hy'
  change _ = x at h1; change _ = y at h2
  rw [← h1, ← h2, heq]

/-- A holomorphic deck automorphism of a disk cover `π : U → Sᶜ`. -/
def IsDeck (π γ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ γ U ∧ MapsTo γ U U ∧ (∀ x ∈ U, π (γ x) = π x) ∧
    ∃ γ_inv : ℂ → ℂ, DifferentiableOn ℂ γ_inv U ∧ MapsTo γ_inv U U ∧
      (∀ x ∈ U, γ (γ_inv x) = x) ∧ (∀ x ∈ U, γ_inv (γ x) = x)

/-- Any continuous bijection `γ : U → U` with continuous inverse preserving `π` is holomorphic. -/
theorem isDeck_of_continuous_bijection {S : Set ℂ} {π γ γ_inv : ℂ → ℂ}
    (hπ : DiskFiberCover S π)
    (hγ_c : ContinuousOn γ U) (hγ_m : MapsTo γ U U)
    (hi_c : ContinuousOn γ_inv U) (hi_m : MapsTo γ_inv U U)
    (hli : ∀ x ∈ U, γ_inv (γ x) = x) (hri : ∀ x ∈ U, γ (γ_inv x) = x)
    (hpres : ∀ x ∈ U, π (γ x) = π x) : IsDeck π γ := by
  have hhol : ∀ {f : ℂ → ℂ}, ContinuousOn f U → MapsTo f U U → (∀ x ∈ U, π (f x) = π x) →
      DifferentiableOn ℂ f U := fun {f} hf_c hf_m hf_p x hx => by
    have hfx := hf_m hx
    have han := (hπ.diff.analyticOnNhd isOpen_ball _ hfx).hasStrictDerivAt
    have hlinv := han.eventually_left_inverse (hπ.deriv_ne hfx)
    have hfc := hf_c.continuousAt (isOpen_ball.mem_nhds hx)
    have hev : f =ᶠ[𝓝 x] fun w => han.localInverse π _ _ (hπ.deriv_ne hfx) (π w) := by
      filter_upwards [hfc.eventually hlinv, isOpen_ball.mem_nhds hx] with w hw hwU
      rw [← hf_p w hwU]; exact hw.symm
    have hd_inv : DifferentiableAt ℂ (han.localInverse π _ _ (hπ.deriv_ne hfx)) (π x) := by
      rw [← hf_p x hx]; exact HasStrictFDerivAt.differentiableAt (han.to_localInverse (hπ.deriv_ne hfx))
    exact ((hd_inv.comp x (hπ.diff.differentiableAt (isOpen_ball.mem_nhds hx))).congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨hhol hγ_c hγ_m hpres, hγ_m, hpres, γ_inv,
    hhol hi_c hi_m (fun x hx => by rw [← hpres _ (hi_m hx), hri x hx]), hi_m, hri, hli⟩

theorem IsDeck.id (π : ℂ → ℂ) : IsDeck π _root_.id :=
  ⟨differentiableOn_id, mapsTo_id _, fun _ _ => rfl, _root_.id, differentiableOn_id, mapsTo_id _,
    fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsDeck.comp {π γ₁ γ₂ : ℂ → ℂ} (h₁ : IsDeck π γ₁) (h₂ : IsDeck π γ₂) :
    IsDeck π (fun x => γ₁ (γ₂ x)) := by
  obtain ⟨d₁, m₁, p₁, i₁, di₁, mi₁, ri₁, li₁⟩ := h₁
  obtain ⟨d₂, m₂, p₂, i₂, di₂, mi₂, ri₂, li₂⟩ := h₂
  exact ⟨d₁.comp d₂ m₂, m₁.comp m₂, fun x hx => (p₁ _ (m₂ hx)).trans (p₂ x hx),
    fun x => i₂ (i₁ x), di₂.comp di₁ mi₁, mi₂.comp mi₁,
    fun x hx => by dsimp only; rw [ri₂ _ (mi₁ hx), ri₁ x hx],
    fun x hx => by dsimp only; rw [li₁ _ (m₂ hx), li₂ x hx]⟩

theorem IsDeck.inv {π γ : ℂ → ℂ} (h : IsDeck π γ) : ∃ γ_inv, IsDeck π γ_inv ∧
    (∀ x ∈ U, γ (γ_inv x) = x) ∧ (∀ x ∈ U, γ_inv (γ x) = x) := by
  obtain ⟨d, m, p, i, di, mi, ri, li⟩ := h
  exact ⟨i, ⟨di, mi, fun x hx => by rw [← p _ (mi hx), ri x hx], γ, d, m, li, ri⟩, ri, li⟩

theorem IsDeck.eq_id_of_fixed {S : Set ℂ} {π γ : ℂ → ℂ} (hπ : DiskFiberCover S π)
    (hγ : IsDeck π γ) {x : ℂ} (hx : x ∈ U) (hfix : γ x = x) : EqOn γ _root_.id U :=
  hπ.unique isOpen_ball (convex_ball 0 1).isPreconnected hγ.1 differentiableOn_id hx
    (hγ.2.1 hx) hfix (fun y hy => hγ.2.2.1 y hy)

theorem IsDeck.norm_zero_ge {π γ : ℂ → ℂ} {r_inj : ℝ}
    (hinj : InjOn π (ball 0 r_inj)) (_hr_le : r_inj ≤ 1)
    (hγ : IsDeck π γ) (hne : ¬EqOn γ _root_.id U) (hπ : ∃ S, DiskFiberCover S π) : r_inj ≤ ‖γ 0‖ := by
  by_contra! hlt
  obtain ⟨S, hcov⟩ := hπ
  have h0_inj : (0 : ℂ) ∈ ball 0 r_inj := mem_ball_self (by linarith [norm_nonneg (γ 0)])
  have hγ0_inj : γ 0 ∈ ball 0 r_inj := mem_ball_zero_iff.mpr hlt
  have hfix : γ 0 = 0 := hinj hγ0_inj h0_inj (hγ.2.2.1 0 (mem_ball_self one_pos))
  exact hne (hγ.eq_id_of_fixed hcov (mem_ball_self one_pos) hfix)

/-- A primitive parabolic cusp of `π` at `ξ ∈ T` with weight `h > 0` (eq. 6.1). -/
def IsPrimitiveCusp (π : ℂ → ℂ) (ξ : ℂ) (h : ℝ) : Prop :=
  ‖ξ‖ = 1 ∧ 0 < h ∧ IsDeck π (parabAut ξ h⁻¹) ∧
    ∀ b : ℝ, IsDeck π (parabAut ξ b) → ∃ k : ℤ, b = (k : ℝ) * h⁻¹

theorem IsPrimitiveCusp.unique_height {π : ℂ → ℂ} {ξ : ℂ} {h₁ h₂ : ℝ}
    (H₁ : IsPrimitiveCusp π ξ h₁) (H₂ : IsPrimitiveCusp π ξ h₂) : h₁ = h₂ := by
  obtain ⟨k₁, hk₁⟩ := H₁.2.2.2 h₂⁻¹ H₂.2.2.1
  obtain ⟨k₂, hk₂⟩ := H₂.2.2.2 h₁⁻¹ H₁.2.2.1
  have hprod : (k₁ : ℝ) * (k₂ : ℝ) = 1 := by
    have h1 : h₁⁻¹ = (k₂ : ℝ) * ((k₁ : ℝ) * h₁⁻¹) := by rwa [← hk₁]
    have h2 : (k₂ : ℝ) * (k₁ : ℝ) = 1 := mul_right_cancel₀ (inv_pos.mpr H₁.2.1).ne' (by linarith)
    linarith
  have hk₁_pos : 0 < (k₁ : ℝ) := by
    by_contra! hle
    have : (k₁ : ℝ) * h₁⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (inv_pos.mpr H₁.2.1).le
    linarith [inv_pos.mpr H₂.2.1]
  have hk₂_pos : 0 < (k₂ : ℝ) := by
    by_contra! hle
    have : (k₂ : ℝ) * h₂⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (inv_pos.mpr H₂.2.1).le
    linarith [inv_pos.mpr H₁.2.1]
  have hk₁_i : 0 < k₁ := by exact_mod_cast hk₁_pos
  have hk₂_i : 0 < k₂ := by exact_mod_cast hk₂_pos
  have h1 : k₁ * k₂ = 1 := by exact_mod_cast hprod
  have hk₁_1 : k₁ = 1 := by nlinarith
  rw [hk₁_1, Int.cast_one, one_mul] at hk₁
  exact inv_injective hk₁.symm

/-- Eq. (6.1) upper bound: `h ≤ 1 / (2 r_inj)` from `|γ(0)| = (1 + 4 h²)^{-1/2} ≥ r_inj`. -/
theorem IsPrimitiveCusp.height_le {S : Set ℂ} {π : ℂ → ℂ} {ξ : ℂ} {h r_inj : ℝ}
    (hπ : DiskFiberCover S π) (hr : 0 < r_inj) (hr_le : r_inj ≤ 1)
    (hinj : InjOn π (ball 0 r_inj)) (H : IsPrimitiveCusp π ξ h) : h ≤ 1 / (2 * r_inj) := by
  have hne : ¬EqOn (parabAut ξ h⁻¹) id U := fun heq => by
    have h0 := heq (mem_ball_self one_pos)
    have hfix := (parabAut_fixed_iff H.1 (inv_pos.mpr H.2.1).ne'
      (ball_subset_closedBall (mem_ball_self one_pos))).mp h0
    have := congrArg (‖·‖) hfix; simp [H.1] at this
  have hge := H.2.2.1.norm_zero_ge hinj hr_le hne ⟨S, hπ⟩
  rw [norm_parabAut_zero_of_inv H.1 H.2.1] at hge
  have hsq_pos : 0 < Real.sqrt (1 + 4 * h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : r_inj * Real.sqrt (1 + 4 * h ^ 2) ≤ 1 := by
    have := (le_inv_comm₀ hr hsq_pos).mp hge
    calc r_inj * Real.sqrt (1 + 4 * h ^ 2) ≤ r_inj * r_inj⁻¹ := mul_le_mul_of_nonneg_left this hr.le
      _ = 1 := mul_inv_cancel₀ hr.ne'
  have hsq : r_inj ^ 2 * (1 + 4 * h ^ 2) ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) hle 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow] at this
  have h4 : (2 * r_inj * h) ^ 2 ≤ 1 := by nlinarith
  have h2 : 2 * r_inj * h ≤ 1 := by nlinarith [mul_pos hr H.2.1]
  exact (le_div_iff₀ (by positivity : 0 < 2 * r_inj)).mpr (by linarith)

/-- Disjoint horoballs and eq. (6.2) separation for distinct primitive cusps via Shimizu's lemma. -/
theorem IsPrimitiveCusp.disjoint_horoballs_and_sep {S : Set ℂ} {π : ℂ → ℂ}
    {ξ₁ ξ₂ : ℂ} {h₁ h₂ : ℝ}
    (hπ : DiskFiberCover S π)
    (H₁ : IsPrimitiveCusp π ξ₁ h₁) (H₂ : IsPrimitiveCusp π ξ₂ h₂) (hne : ξ₁ ≠ ξ₂) :
    Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x} ∧
    2 * Real.sqrt (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖ := by
  -- Work in the upper half-plane coordinate `C₁(x) = h₁ * cayleyToH ξ₁ x`, where `γ₁` is `SL2R.trans 1`.
  let C₁ : ℂ → ℂ := fun x => (h₁ : ℂ) * cayleyToH ξ₁ x
  let C₁_inv : ℂ → ℂ := fun v => cayleyToU ξ₁ (v / (h₁ : ℂ))
  have hh₁_ne : (h₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H₁.2.1.ne'
  have hC₁_m : MapsTo C₁ U UHP := fun x hx => by
    change 0 < ((h₁ : ℂ) * cayleyToH ξ₁ x).im
    simpa [Complex.mul_im] using mul_pos H₁.2.1 (cayleyToH_mem_UHP H₁.1 hx)
  have hC₁i_m : MapsTo C₁_inv UHP U := fun v hv =>
    cayleyToU_mem_U H₁.1 (by change 0 < (v / (h₁ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hv H₁.2.1)
  have hC₁_l : ∀ x ∈ U, C₁_inv (C₁ x) = x := fun x hx => by
    dsimp only [C₁, C₁_inv]; rw [mul_div_cancel_left₀ _ hh₁_ne, cayleyToU_cayleyToH H₁.1 hx]
  have hC₁_r : ∀ v ∈ UHP, C₁ (C₁_inv v) = v := fun v hv => by
    dsimp only [C₁, C₁_inv]
    rw [cayleyToH_cayleyToU H₁.1 (by change 0 < (v / (h₁ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hv H₁.2.1),
      mul_div_cancel₀ _ hh₁_ne]
  have hC₁_d : DifferentiableOn ℂ C₁ U := (differentiableOn_const _).mul (cayleyToH_diffOn H₁.1)
  have hC₁i_d : DifferentiableOn ℂ C₁_inv UHP := (cayleyToU_diffOn ξ₁).comp (differentiableOn_id.div_const _)
    (fun v hv => by change 0 < (v / (h₁ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hv H₁.2.1)
  let deckH : Set SL2R := {M : SL2R | IsDeck π (fun x => C₁_inv (M.act (C₁ x)))}
  have hdeck_mul : ∀ M ∈ deckH, ∀ N ∈ deckH, M.mul N ∈ deckH := fun M hM N hN => by
    have heq : EqOn (fun x => C₁_inv ((M.mul N).act (C₁ x)))
        (fun x => C₁_inv (M.act (C₁ (C₁_inv (N.act (C₁ x)))))) U := fun x hx => by
      dsimp only; rw [M.act_mul N (hC₁_m hx), hC₁_r _ (N.act_mem_UHP (hC₁_m hx))]
    have hc := hM.comp hN
    exact ⟨hc.1.congr heq, fun x hx => by rw [heq hx]; exact hc.2.1 hx,
      fun x hx => by rw [heq hx]; exact hc.2.2.1 x hx, by
        obtain ⟨gi, hdi, hmi, hri, hli⟩ := hc.2.2.2
        exact ⟨gi, hdi, hmi, fun x hx => by rw [heq (hmi hx)]; exact hri x hx,
          fun x hx => by rw [heq hx]; exact hli x hx⟩⟩
  have hdeck_inv : ∀ M ∈ deckH, M.inv ∈ deckH := fun M hM => by
    obtain ⟨gi, hgi, hri, hli⟩ := hM.inv
    have heq : EqOn (fun x => C₁_inv (M.inv.act (C₁ x))) gi U := fun x hx => by
      have h1 := hli (C₁_inv (M.inv.act (C₁ x))) (hC₁i_m (M.inv.act_mem_UHP (hC₁_m hx)))
      have h2 : C₁_inv (M.act (C₁ (C₁_inv (M.inv.act (C₁ x))))) = x := by
        rw [hC₁_r _ (M.inv.act_mem_UHP (hC₁_m hx)), M.act_inv_right (hC₁_m hx), hC₁_l x hx]
      rw [h2] at h1; exact h1.symm
    exact ⟨hgi.1.congr heq, fun x hx => by rw [heq hx]; exact hgi.2.1 hx,
      fun x hx => by rw [heq hx]; exact hgi.2.2.1 x hx, by
        obtain ⟨fi, hdi, hmi, hri', hli'⟩ := hgi.2.2.2
        exact ⟨fi, hdi, hmi, fun x hx => by rw [heq (hmi hx)]; exact hri' x hx,
          fun x hx => by rw [heq hx]; exact hli' x hx⟩⟩
  have hdeck_T : SL2R.trans 1 ∈ deckH := by
    change IsDeck π (fun x => C₁_inv ((SL2R.trans 1).act (C₁ x)))
    have heq : EqOn (fun x => C₁_inv ((SL2R.trans 1).act (C₁ x))) (parabAut ξ₁ h₁⁻¹) U := fun x hx => by
      dsimp only [C₁, C₁_inv]; rw [SL2R.act_trans, add_div, mul_div_cancel_left₀ _ hh₁_ne,
        Complex.ofReal_one, one_div, ← Complex.ofReal_inv, ← parabAut_eq_cayley H₁.1 h₁⁻¹ hx]
    have hD := H₁.2.2.1
    exact ⟨hD.1.congr heq, fun x hx => by rw [heq hx]; exact hD.2.1 hx,
      fun x hx => by rw [heq hx]; exact hD.2.2.1 x hx, by
        obtain ⟨gi, hdi, hmi, hri, hli⟩ := hD.2.2.2
        exact ⟨gi, hdi, hmi, fun x hx => by rw [heq (hmi hx)]; exact hri x hx,
          fun x hx => by rw [heq hx]; exact hli x hx⟩⟩
  obtain ⟨r_inj, hr_inj, hr_le, hinj⟩ := hπ.exists_inj_ball
  have hdeck_disc : ∃ δ > 0, ∀ M ∈ deckH, ‖M.act Complex.I - Complex.I‖ < δ → M.act Complex.I = Complex.I := by
    let x₀ := C₁_inv Complex.I
    have hx₀ : x₀ ∈ U := hC₁i_m I_mem_UHP
    have hcx₀ : C₁ x₀ = Complex.I := hC₁_r Complex.I I_mem_UHP
    have han := (hπ.diff.analyticOnNhd isOpen_ball x₀ hx₀).hasStrictDerivAt
    obtain ⟨ρ, hρ, hρ_inj⟩ := Metric.eventually_nhds_iff.mp (han.eventually_left_inverse (hπ.deriv_ne hx₀))
    have hc_i : ContinuousAt C₁_inv Complex.I := hC₁i_d.continuousOn.continuousAt (isOpen_UHP.mem_nhds I_mem_UHP)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc_i ρ hρ
    refine ⟨δ, hδ, fun M hM hlt => ?_⟩
    have hlt_x : dist (C₁_inv (M.act Complex.I)) x₀ < ρ := hδ' (by rwa [dist_eq_norm])
    have hpres : π (C₁_inv (M.act Complex.I)) = π x₀ := by
      have := hM.2.2.1 x₀ hx₀; dsimp only at this; rwa [hcx₀] at this
    have h1 := hρ_inj hlt_x
    have h2 := hρ_inj (show dist x₀ x₀ < ρ by simpa using hρ)
    change _ = C₁_inv (M.act Complex.I) at h1; change _ = x₀ at h2
    have hfx : C₁_inv (M.act Complex.I) = x₀ := h1.symm.trans ((congrArg _ hpres).trans h2)
    have := congrArg C₁ hfx
    rw [hC₁_r _ (M.act_mem_UHP I_mem_UHP), hcx₀] at this
    exact this
  -- Conjugate `γ₂ = parabAut ξ₂ h₂⁻¹` into `SL2R` in the `C₁` coordinate.
  have hγ₂ := H₂.2.2.1
  obtain ⟨γ₂_inv, hγ₂_i, hri₂, hli₂⟩ := hγ₂.inv
  let g₂ : ℂ → ℂ := fun y => cayleyToU 1 (C₁ (parabAut ξ₂ h₂⁻¹ (C₁_inv (cayleyToH 1 y))))
  let g₂_inv : ℂ → ℂ := fun y => cayleyToU 1 (C₁ (γ₂_inv (C₁_inv (cayleyToH 1 y))))
  have hg₂_m : MapsTo g₂ U U := fun y hy => cayleyToU_mem_U norm_one (hC₁_m (hγ₂.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
  have hg₂i_m : MapsTo g₂_inv U U := fun y hy => cayleyToU_mem_U norm_one (hC₁_m (hγ₂_i.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
  have hg₂_d : DifferentiableOn ℂ g₂ U :=
    (cayleyToU_diffOn 1).comp (hC₁_d.comp (hγ₂.1.comp (hC₁i_d.comp (cayleyToH_diffOn norm_one)
      (fun _ hy => cayleyToH_mem_UHP norm_one hy))
      (fun _ hy => hC₁i_m (cayleyToH_mem_UHP norm_one hy)))
      (fun _ hy => hγ₂.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
      (fun _ hy => hC₁_m (hγ₂.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
  have hg₂i_d : DifferentiableOn ℂ g₂_inv U :=
    (cayleyToU_diffOn 1).comp (hC₁_d.comp (hγ₂_i.1.comp (hC₁i_d.comp (cayleyToH_diffOn norm_one)
      (fun _ hy => cayleyToH_mem_UHP norm_one hy))
      (fun _ hy => hC₁i_m (cayleyToH_mem_UHP norm_one hy)))
      (fun _ hy => hγ₂_i.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
      (fun _ hy => hC₁_m (hγ₂_i.2.1 (hC₁i_m (cayleyToH_mem_UHP norm_one hy))))
  have hli_g : ∀ y ∈ U, g₂_inv (g₂ y) = y := fun y hy => by
    dsimp only [g₂, g₂_inv]
    have hv := cayleyToH_mem_UHP norm_one hy
    rw [cayleyToH_cayleyToU norm_one (hC₁_m (hγ₂.2.1 (hC₁i_m hv))), hC₁_l _ (hγ₂.2.1 (hC₁i_m hv)),
      hli₂ _ (hC₁i_m hv), hC₁_r _ hv, cayleyToU_cayleyToH norm_one hy]
  have hri_g : ∀ y ∈ U, g₂ (g₂_inv y) = y := fun y hy => by
    dsimp only [g₂, g₂_inv]
    have hv := cayleyToH_mem_UHP norm_one hy
    rw [cayleyToH_cayleyToU norm_one (hC₁_m (hγ₂_i.2.1 (hC₁i_m hv))), hC₁_l _ (hγ₂_i.2.1 (hC₁i_m hv)),
      hri₂ _ (hC₁i_m hv), hC₁_r _ hv, cayleyToU_cayleyToH norm_one hy]
  obtain ⟨a, ω, ha, hω, hmob⟩ := biholo_U_eq_diskMobius hg₂_d hg₂_m hg₂i_d hg₂i_m hli_g hri_g
  obtain ⟨M₀, hM₀⟩ := diskMobius_conj_SL2R norm_one ha hω
  have hM₀_eq : ∀ x ∈ U, C₁_inv (M₀.act (C₁ x)) = parabAut ξ₂ h₂⁻¹ x := fun x hx => by
    have hv := hC₁_m hx
    have hy := cayleyToU_mem_U norm_one hv
    have h1 := hM₀ (C₁ x) hv
    rw [← hmob _ hy] at h1
    dsimp only [g₂] at h1
    rw [cayleyToH_cayleyToU norm_one hv, hC₁_l x hx, cayleyToH_cayleyToU norm_one (hC₁_m (hγ₂.2.1 hx))] at h1
    rw [← h1, hC₁_l _ (hγ₂.2.1 hx)]
  have hM₀_mem : M₀ ∈ deckH := by
    change IsDeck π (fun x => C₁_inv (M₀.act (C₁ x)))
    exact ⟨hγ₂.1.congr hM₀_eq, fun x hx => by dsimp only; rw [hM₀_eq x hx]; exact hγ₂.2.1 hx,
      fun x hx => by dsimp only; rw [hM₀_eq x hx]; exact hγ₂.2.2.1 x hx, by
        exact ⟨γ₂_inv, hγ₂_i.1, hγ₂_i.2.1, fun x hx => by dsimp only; rw [hM₀_eq _ (hγ₂_i.2.1 hx)]; exact hri₂ x hx,
          fun x hx => by dsimp only; rw [hM₀_eq x hx]; exact hli₂ x hx⟩⟩
  have hM₀_c_ne : M₀.c ≠ 0 := by
    intro hc0
    have hfix_ξ₁ : parabAut ξ₂ h₂⁻¹ ξ₁ = ξ₁ := by
      -- Since `M₀.c = 0`, `M₀.act v = (M₀.a/M₀.d) v + (M₀.b/M₀.d)` sends `∞ ↦ ∞`, so `parabAut ξ₂ h₂⁻¹ ξ₁ = ξ₁`!
      have hU_lim : Tendsto (fun t : ℝ => C₁_inv (Complex.I * t)) atTop (𝓝 ξ₁) := by
        have ht0 : Tendsto (fun t : ℝ => (h₁ : ℂ) * (t : ℂ)⁻¹) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa only [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg H₁.2.1.le, mul_zero] using
              ((tendsto_const_nhds (x := h₁)).mul (tendsto_inv_atTop_zero.congr'
                (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.norm_of_nonneg ht.le]))))
        have h1 : Tendsto (fun t : ℝ => ξ₁ * ((1 - (h₁ : ℂ) * (t : ℂ)⁻¹) /
            (1 + (h₁ : ℂ) * (t : ℂ)⁻¹))) atTop (𝓝 (ξ₁ * ((1 - 0) / (1 + 0)))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.sub ht0).div (tendsto_const_nhds.add ht0) (by simp))
        rw [show ξ₁ * ((1 - 0) / (1 + 0)) = ξ₁ by simp] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        dsimp only [C₁_inv, cayleyToU]; field_simp [hh₁_ne, htc, Complex.I_ne_zero]
      have hM_lim : Tendsto (fun t : ℝ => C₁_inv (M₀.act (Complex.I * t))) atTop (𝓝 ξ₁) := by
        have ha_ne : M₀.a ≠ 0 := fun h => by have := M₀.det; rw [hc0, h] at this; norm_num at this
        have hd_ne : M₀.d ≠ 0 := fun h => by have := M₀.det; rw [hc0, h] at this; norm_num at this
        have hratio_pos : 0 < M₀.a / M₀.d := by
          have := M₀.det; rw [hc0, mul_zero, sub_zero] at this
          rw [show M₀.a / M₀.d = M₀.a ^ 2 by field_simp [hd_ne]; linarith]; positivity
        have hc_r : ((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hratio_pos.ne') Complex.I_ne_zero
        have h1 : Tendsto (fun t : ℝ => ξ₁ *
            ((((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I + (((M₀.b / M₀.d : ℝ) : ℂ) - (h₁ : ℂ) * Complex.I) * (t : ℂ)⁻¹) /
             (((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I + (((M₀.b / M₀.d : ℝ) : ℂ) + (h₁ : ℂ) * Complex.I) * (t : ℂ)⁻¹)))
            atTop (𝓝 ξ₁) := by
          have hz : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr (by
              simpa only [norm_inv, Complex.norm_real] using
                (tendsto_inv_atTop_zero.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.norm_of_nonneg ht.le])))
          have hnum_l : Tendsto (fun t : ℝ => ((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I +
              (((M₀.b / M₀.d : ℝ) : ℂ) - (h₁ : ℂ) * Complex.I) * (t : ℂ)⁻¹) atTop
              (𝓝 (((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I)) := by
            simpa [mul_zero] using (tendsto_const_nhds (x := ((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I)).add
              ((tendsto_const_nhds (x := (((M₀.b / M₀.d : ℝ) : ℂ) - (h₁ : ℂ) * Complex.I))).mul hz)
          have hden_l : Tendsto (fun t : ℝ => ((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I +
              (((M₀.b / M₀.d : ℝ) : ℂ) + (h₁ : ℂ) * Complex.I) * (t : ℂ)⁻¹) atTop
              (𝓝 (((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I)) := by
            simpa [mul_zero] using (tendsto_const_nhds (x := ((M₀.a / M₀.d : ℝ) : ℂ) * Complex.I)).add
              ((tendsto_const_nhds (x := (((M₀.b / M₀.d : ℝ) : ℂ) + (h₁ : ℂ) * Complex.I))).mul hz)
          have hmul := (tendsto_const_nhds (x := ξ₁)).mul (hnum_l.div hden_l hc_r)
          rwa [div_self hc_r, mul_one] at hmul
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hdc : (M₀.d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
        simp only [C₁_inv, cayleyToU, SL2R.act, hc0]; push_cast
        field_simp [htc, hdc, hh₁_ne]; ring
      have hcont_p := (parabAut_continuousOn_closedBall H₂.1 h₂⁻¹).continuousWithinAt
        (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₁.1))
      have hp_lim : Tendsto (fun t : ℝ => parabAut ξ₂ h₂⁻¹ (C₁_inv (Complex.I * t))) atTop (𝓝 (parabAut ξ₂ h₂⁻¹ ξ₁)) :=
        hcont_p.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hU_lim
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              exact ball_subset_closedBall (hC₁i_m (by change 0 < (Complex.I * t).im; simpa using ht))))
      have hp_lim2 : Tendsto (fun t : ℝ => parabAut ξ₂ h₂⁻¹ (C₁_inv (Complex.I * t))) atTop (𝓝 ξ₁) :=
        hM_lim.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hv : Complex.I * (t : ℂ) ∈ UHP := by change 0 < (Complex.I * t).im; simpa using ht
          rw [← hM₀_eq _ (hC₁i_m hv), hC₁_r _ hv])
      exact tendsto_nhds_unique hp_lim hp_lim2
    have hξ_eq := (parabAut_fixed_iff H₂.1 (inv_pos.mpr H₂.2.1).ne'
      (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₁.1))).mp hfix_ξ₁
    exact hne hξ_eq
  -- By Shimizu's lemma, `1 ≤ |M₀.c|`.
  have hc_ge : 1 ≤ |M₀.c| := shimizu_lower_bound hdeck_mul hdeck_inv hdeck_T hdeck_disc hM₀_mem hM₀_c_ne
  -- Also `|M₀.a + M₀.d| = 2`, so normalizing sign gives `M.a + M.d = 2` and `|M.c| ≥ 1`.
  let M : SL2R := if 0 ≤ M₀.a + M₀.d then M₀ else M₀.neg
  have hM_act : ∀ v, M.act v = M₀.act v := fun v => by
    dsimp only [M]; split_ifs; exact rfl; exact M₀.act_neg v
  have hM_c : |M.c| = |M₀.c| := by dsimp only [M]; split_ifs <;> simp [SL2R.neg]
  have hM_c_ne : M.c ≠ 0 := fun h => hM₀_c_ne (abs_eq_zero.mp (by rw [← hM_c, h, abs_zero]))
  have hM_tr_eq : M.a + M.d = 2 := by
    have hnn : 0 ≤ M.a + M.d := by
      dsimp only [M]; split_ifs with h
      · exact h
      · simp [SL2R.neg]; linarith
    have hle : |M.a + M.d| ≤ 2 := by
      by_contra! hgt
      have hdisp_pos : 0 < ((M.a + M.d) ^ 2 - 4) / 4 := by nlinarith [sq_abs (M.a + M.d)]
      -- Use `schwarz_pick_UHP` on `A(v) = C₁(parabAut ξ₂ h₂⁻¹ ...)` at `v = C₁(x)` as `Y₂(x) → ∞`.
      have heq_y : ∀ w ∈ UHP, M.act w = C₁ (parabAut ξ₂ h₂⁻¹ (C₁_inv w)) := fun w hw => by
        rw [hM_act w, ← hM₀_eq _ (hC₁i_m hw), hC₁_r w hw, hC₁_r _ (M₀.act_mem_UHP hw)]
      let f_sp : ℂ → ℂ := fun w => cayleyToH ξ₂ (C₁_inv w)
      have hf_d : DifferentiableOn ℂ f_sp UHP := (cayleyToH_diffOn H₂.1).comp hC₁i_d hC₁i_m
      have hf_m : MapsTo f_sp UHP UHP := fun w hw => cayleyToH_mem_UHP H₂.1 (hC₁i_m hw)
      have hf_comm : ∀ w ∈ UHP, f_sp (M.act w) = f_sp w + ((h₂⁻¹ : ℝ) : ℂ) := fun w hw => by
        dsimp only [f_sp]; rw [heq_y w hw, hC₁_l _ (hγ₂.2.1 (hC₁i_m hw)),
          parabAut_eq_cayley H₂.1 h₂⁻¹ (hC₁i_m hw),
          cayleyToH_cayleyToU H₂.1 (by change 0 < (cayleyToH ξ₂ (C₁_inv w) + ((h₂⁻¹ : ℝ) : ℂ)).im; simpa using (show 0 < (cayleyToH ξ₂ (C₁_inv w)).im from hf_m hw))]
      -- Construct `w_t := C₁ (cayleyToU ξ₂ (I * t))` for `t > 0`.
      let w_t : ℝ → ℂ := fun t => C₁ (cayleyToU ξ₂ (Complex.I * t))
      have hw_m : ∀ t > 0, w_t t ∈ UHP := fun t ht =>
        hC₁_m (cayleyToU_mem_U H₂.1 (by change 0 < (Complex.I * t).im; simpa using ht))
      have hbd : ∀ t > 0, ((M.a + M.d) ^ 2 - 4) / 4 ≤ (h₂⁻¹) ^ 2 / (4 * t ^ 2) := fun t ht => by
        have h1 := M.hyperbolic_disp_lower (hw_m t ht)
        have h2 := schwarz_pick_UHP
          (f := fun z => C₁ (cayleyToU ξ₂ z))
          (hC₁_d.comp (cayleyToU_diffOn ξ₂) (fun _ hz => cayleyToU_mem_U H₂.1 hz))
          (fun _ hz => hC₁_m (cayleyToU_mem_U H₂.1 hz))
          (v₁ := Complex.I * t + ((h₂⁻¹ : ℝ) : ℂ)) (v₂ := Complex.I * t)
          (by change 0 < (Complex.I * t + ((h₂⁻¹ : ℝ) : ℂ)).im; simpa using ht)
          (by change 0 < (Complex.I * t).im; simpa using ht)
        have hz_eq : C₁ (cayleyToU ξ₂ (Complex.I * t + ((h₂⁻¹ : ℝ) : ℂ))) = M.act (w_t t) := by
          have hv : Complex.I * (t : ℂ) ∈ UHP := by change 0 < (Complex.I * t).im; simpa using ht
          rw [heq_y _ (hw_m t ht), hC₁_l _ (cayleyToU_mem_U H₂.1 hv),
            parabAut_eq_cayley H₂.1 h₂⁻¹ (cayleyToU_mem_U H₂.1 hv), cayleyToH_cayleyToU H₂.1 hv]
        rw [hz_eq] at h2
        have hnorm_sub : ‖Complex.I * (t : ℂ) + ((h₂⁻¹ : ℝ) : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = (h₂⁻¹) ^ 2 := by
          rw [show Complex.I * (t : ℂ) + ((h₂⁻¹ : ℝ) : ℂ) - Complex.I * (t : ℂ) = ((h₂⁻¹ : ℝ) : ℂ) by ring,
            Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr H₂.2.1).le]
        have him1 : (Complex.I * (t : ℂ) + ((h₂⁻¹ : ℝ) : ℂ)).im = t := by simp
        have him2 : (Complex.I * (t : ℂ)).im = t := by simp
        rw [hnorm_sub, him1, him2] at h2
        exact h1.trans (h2.trans_eq (by ring))
      have hh₂_pos : 0 < h₂ := H₂.2.1
      have hsub_pos : 0 < (M.a + M.d) ^ 2 - 4 := by linarith
      let t_big := h₂⁻¹ / Real.sqrt (((M.a + M.d) ^ 2 - 4)) + 1
      have ht_pos : 0 < t_big := by positivity
      have hbad := hbd t_big ht_pos
      have hs_pos : 0 < Real.sqrt ((M.a + M.d) ^ 2 - 4) := Real.sqrt_pos.mpr (by linarith)
      have hgt_t : h₂⁻¹ / Real.sqrt ((M.a + M.d) ^ 2 - 4) < t_big := by dsimp only [t_big]; linarith
      have hmul_gt : h₂⁻¹ < t_big * Real.sqrt ((M.a + M.d) ^ 2 - 4) := (div_lt_iff₀ hs_pos).mp hgt_t
      have hsq_gt : (h₂⁻¹) ^ 2 < t_big ^ 2 * ((M.a + M.d) ^ 2 - 4) := by
        have := pow_lt_pow_left₀ hmul_gt (inv_pos.mpr H₂.2.1).le (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
      have hlt_bad : (h₂⁻¹) ^ 2 / (4 * t_big ^ 2) < ((M.a + M.d) ^ 2 - 4) / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hge : 2 ≤ |M.a + M.d| := by
      by_contra! hlt
      obtain ⟨v, hv, hfix⟩ := M.fixed_point_of_abs_trace_lt_two hlt
      have hx := hC₁i_m hv
      have h1 := hM₀_eq (C₁_inv v) hx
      rw [hC₁_r v hv, ← hM_act v, hfix] at h1
      have hfix_v := (parabAut_fixed_iff H₂.1 (inv_pos.mpr H₂.2.1).ne' (ball_subset_closedBall hx)).mp h1.symm
      have hnorm := mem_ball_zero_iff.mp hx; rw [hfix_v, H₂.1] at hnorm; exact lt_irrefl _ hnorm
    linarith [abs_of_nonneg hnn]
  -- Prove `horoHeight ξ₂ h₂ x = (C₁ x).im / (|M.c| * ‖C₁ x - u‖²)` directly, then conclude disjointness.
  have hdisj : Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x} := by
    refine Set.disjoint_left.mpr fun x ⟨hxU, hY₁⟩ ⟨_, hY₂⟩ => ?_
    -- Actually prove `horoHeight ξ₂ h₂ x = (C₁ x).im / (|M.c| * ‖C₁ x - u‖²)` directly via `M_s`!
    have hY₁' : 1 < (C₁ x).im := by
      rw [horoHeight_eq_mul_im_cayley H₁.1 h₁] at hY₁
      dsimp only [C₁]
      rwa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hY₂_eq : horoHeight ξ₂ h₂ x =
        (C₁ x).im / (|M.c| * ‖C₁ x - ((((M.a - 1) / M.c : ℝ) : ℂ))‖ ^ 2) := by
      let u : ℝ := (M.a - 1) / M.c
      have ha_eq : M.a = 1 + M.c * u := by dsimp only [u]; field_simp [hM_c_ne]; ring
      have hd_eq : M.d = 1 - M.c * u := by linarith
      have hb_eq : M.b = -M.c * u ^ 2 := by
        have := M.det; rw [ha_eq, hd_eq] at this
        linarith [(mul_eq_zero.mp (show M.c * (M.b + M.c * u ^ 2) = 0 by linarith)).resolve_left hM_c_ne]
      have hξ₁_ne : ξ₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [H₁.1]; exact one_ne_zero)
      let ξ_u : ℂ := C₁_inv (u : ℂ)
      have hξ_u : ‖ξ_u‖ = 1 := by
        dsimp only [ξ_u, C₁_inv, cayleyToU]
        rw [norm_mul, H₁.1, one_mul, show (u : ℂ) / (h₁ : ℂ) = ((u / h₁ : ℝ) : ℂ) by push_cast; rfl]
        have := cayleyToU_real_norm (u / h₁); simpa [cayleyToU] using this
      have hh₁_pos : 0 < h₁ := H₁.2.1
      have hh₂_pos : 0 < h₂ := H₂.2.1
      let b_u : ℝ := -M.c * (h₁ + u ^ 2 / h₁)
      have hbu_ne : b_u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hM_c_ne) (by positivity)
      have hcay_u : ∀ w : ℂ, w ∈ UHP →
          cayleyToH ξ_u (C₁_inv w) = -(u / h₁ : ℂ) + (((h₁ + u ^ 2 / h₁ : ℝ) : ℂ)) / ((u : ℂ) - w) := by
        intro w hw
        have huw : (u : ℂ) - w ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
        have hdu : (u / h₁ : ℂ) + Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
        have hdw : w / (h₁ : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_mem_UHP (by
          change 0 < (w / (h₁ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hw H₁.2.1)
        dsimp only [ξ_u, C₁_inv, cayleyToH, cayleyToU]
        have hdu' : (u : ℂ) + (h₁ : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith
        have hdw' : w + (h₁ : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; change 0 < w.im at hw; linarith
        have hu_f : ((u : ℂ) / (h₁ : ℂ) - Complex.I) / ((u : ℂ) / (h₁ : ℂ) + Complex.I) =
            ((u : ℂ) - (h₁ : ℂ) * Complex.I) / ((u : ℂ) + (h₁ : ℂ) * Complex.I) := by
          field_simp [hdu, hdu', hh₁_ne]
        have hw_f : (w / (h₁ : ℂ) - Complex.I) / (w / (h₁ : ℂ) + Complex.I) =
            (w - (h₁ : ℂ) * Complex.I) / (w + (h₁ : ℂ) * Complex.I) := by
          field_simp [hdw, hdw', hh₁_ne]
        have hnum_c : ξ₁ * (((u : ℂ) / (h₁ : ℂ) - Complex.I) / ((u : ℂ) / (h₁ : ℂ) + Complex.I)) +
              ξ₁ * ((w / (h₁ : ℂ) - Complex.I) / (w / (h₁ : ℂ) + Complex.I)) =
              ξ₁ * (2 * ((u : ℂ) * w + (h₁ : ℂ) ^ 2)) /
                (((u : ℂ) + (h₁ : ℂ) * Complex.I) * (w + (h₁ : ℂ) * Complex.I)) := by
          rw [hu_f, hw_f]; field_simp [hdu', hdw']
          ring_nf; rw [Complex.I_sq]; ring
        have hden_c : ξ₁ * (((u : ℂ) / (h₁ : ℂ) - Complex.I) / ((u : ℂ) / (h₁ : ℂ) + Complex.I)) -
              ξ₁ * ((w / (h₁ : ℂ) - Complex.I) / (w / (h₁ : ℂ) + Complex.I)) =
              ξ₁ * (2 * Complex.I * (h₁ : ℂ) * ((u : ℂ) - w)) /
                (((u : ℂ) + (h₁ : ℂ) * Complex.I) * (w + (h₁ : ℂ) * Complex.I)) := by
          rw [hu_f, hw_f]; field_simp [hdu', hdw']; ring
        rw [hnum_c, hden_c, div_div_div_cancel_right₀ (mul_ne_zero hdu' hdw')]
        have hcast : (((h₁ + u ^ 2 / h₁ : ℝ) : ℂ)) = (h₁ : ℂ) + (u : ℂ) ^ 2 / (h₁ : ℂ) := by push_cast; rfl
        rw [hcast]; field_simp [hξ₁_ne, Complex.I_ne_zero, hh₁_ne, huw]; ring
      have hshift_u : ∀ z ∈ U, parabAut ξ_u b_u z = parabAut ξ₂ h₂⁻¹ z := fun z hz => by
        have hw := hC₁_m hz
        have huw : (u : ℂ) - C₁ z ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; change 0 < (C₁ z).im at hw; linarith
        have hdenM : (M.c : ℂ) * C₁ z + M.d ≠ 0 := M.denom_ne_zero hw
        have hsubM : (u : ℂ) - M.act (C₁ z) = ((u : ℂ) - C₁ z) / (1 - (M.c : ℂ) * ((u : ℂ) - C₁ z)) := by
          have hde : (M.c : ℂ) * C₁ z + M.d = 1 - (M.c : ℂ) * ((u : ℂ) - C₁ z) := by
            rw [hd_eq]; push_cast; ring
          have hdenM_rhs : 1 - (M.c : ℂ) * ((u : ℂ) - C₁ z) ≠ 0 := hde ▸ hdenM
          rw [SL2R.act, hde, ha_eq, hb_eq]; push_cast
          field_simp [hdenM_rhs]; ring
        have h1 : cayleyToH ξ_u (parabAut ξ₂ h₂⁻¹ z) = cayleyToH ξ_u z + (b_u : ℂ) := by
          rw [show parabAut ξ₂ h₂⁻¹ z = C₁_inv (M.act (C₁ z)) by rw [hM_act]; exact (hM₀_eq z hz).symm,
            hcay_u _ (M.act_mem_UHP hw), show cayleyToH ξ_u z = cayleyToH ξ_u (C₁_inv (C₁ z)) by rw [hC₁_l z hz],
            hcay_u _ hw, hsubM, div_div_eq_mul_div]
          dsimp only [b_u]; push_cast; field_simp [huw, hh₁_ne]; ring
        rw [parabAut_eq_cayley hξ_u b_u hz, ← h1, cayleyToU_cayleyToH hξ_u (hγ₂.2.1 hz)]
      have hξ₂_eq : ξ₂ = ξ_u := by
        have hcl : closure U = closedBall 0 1 := closure_ball 0 one_ne_zero
        have heq_cl := (show EqOn (parabAut ξ_u b_u) (parabAut ξ₂ h₂⁻¹) U from hshift_u).of_subset_closure
          (hcl.symm ▸ parabAut_continuousOn_closedBall hξ_u b_u)
          (hcl.symm ▸ parabAut_continuousOn_closedBall H₂.1 h₂⁻¹) ball_subset_closedBall hcl.symm.subset
        have hfix : parabAut ξ_u b_u ξ₂ = ξ₂ := by
          rw [heq_cl (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₂.1))]
          exact (parabAut_fixed_iff H₂.1 (inv_pos.mpr H₂.2.1).ne' (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₂.1))).mpr rfl
        exact (parabAut_fixed_iff hξ_u hbu_ne (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr H₂.1))).mp hfix
      have hb_eq_u : b_u = h₂⁻¹ := by
        have h0 := hshift_u 0 (mem_ball_self one_pos)
        rw [hξ₂_eq, parabAut_at_zero, parabAut_at_zero] at h0
        have hξ_ne : ξ_u ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_u]; exact one_ne_zero)
        have h1 : (b_u : ℂ) / ((b_u : ℂ) + 2 * Complex.I) = ((h₂⁻¹ : ℝ) : ℂ) / (((h₂⁻¹ : ℝ) : ℂ) + 2 * Complex.I) := by
          rw [mul_div_right_comm (b_u : ℂ) ξ_u, mul_div_right_comm ((h₂⁻¹ : ℝ) : ℂ) ξ_u,
            mul_comm _ ξ_u, mul_comm _ ξ_u] at h0
          exact mul_left_cancel₀ hξ_ne h0
        have hd1 : (b_u : ℂ) + 2 * Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
        have hd2 : ((h₂⁻¹ : ℝ) : ℂ) + 2 * Complex.I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
        rw [div_eq_div_iff hd1 hd2] at h1
        have him := congrArg Complex.im h1; simp at him; linarith
      rw [horoHeight_eq_mul_im_cayley H₂.1 h₂, hξ₂_eq, ← inv_inv h₂, ← hb_eq_u]
      have hcy := hcay_u (C₁ x) (hC₁_m hxU)
      rw [hC₁_l x hxU] at hcy
      rw [hcy, Complex.add_im, Complex.neg_im, show (u / h₁ : ℂ).im = 0 by simp [Complex.div_ofReal_im],
        neg_zero, zero_add]
      have him_inv : ((((h₁ + u ^ 2 / h₁ : ℝ) : ℂ)) / ((u : ℂ) - C₁ x)).im =
          (h₁ + u ^ 2 / h₁) * (C₁ x).im / ‖C₁ x - (u : ℂ)‖ ^ 2 := by
        rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub,
          show ((u : ℂ) - C₁ x).im = -(C₁ x).im by simp, mul_neg, neg_div, neg_neg,
          Complex.normSq_eq_norm_sq, norm_sub_rev]
      rw [him_inv]
      have hpos_u_pos : 0 < h₁ + u ^ 2 / h₁ := by positivity
      have hbu_abs : |b_u| = |M.c| * (h₁ + u ^ 2 / h₁) := by
        dsimp only [b_u]; rw [abs_mul, abs_neg, abs_of_pos hpos_u_pos]
      have hbu_eq_abs : b_u = |b_u| := by
        rw [hb_eq_u, abs_of_pos (inv_pos.mpr H₂.2.1)]
      rw [hbu_eq_abs, hbu_abs]; field_simp [hpos_u_pos.ne', abs_ne_zero.mpr hM_c_ne]; rfl
    rw [hY₂_eq] at hY₂
    have hnorm_ge : (C₁ x).im ≤ ‖C₁ x - ((((M.a - 1) / M.c : ℝ) : ℂ))‖ := by
      have := Complex.abs_im_le_norm (C₁ x - ((((M.a - 1) / M.c : ℝ) : ℂ)))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact (abs_of_pos (show 0 < (C₁ x).im from hC₁_m hxU)) ▸ this
    have hden_ge : |M.c| * (C₁ x).im ^ 2 ≤ |M.c| * ‖C₁ x - ((((M.a - 1) / M.c : ℝ) : ℂ))‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 < (C₁ x).im from hC₁_m hxU).le hnorm_ge 2) (abs_nonneg _)
    have hden_pos : 0 < |M.c| * (C₁ x).im ^ 2 := mul_pos (abs_pos.mpr hM_c_ne) (pow_pos (hC₁_m hxU) 2)
    have h1 : (C₁ x).im / (|M.c| * ‖C₁ x - ((((M.a - 1) / M.c : ℝ) : ℂ))‖ ^ 2) ≤
        (C₁ x).im / (|M.c| * (C₁ x).im ^ 2) :=
      div_le_div_of_nonneg_left (show 0 < (C₁ x).im from hC₁_m hxU).le hden_pos hden_ge
    have h2 : (C₁ x).im / (|M.c| * (C₁ x).im ^ 2) = 1 / (|M.c| * (C₁ x).im) := by
      field_simp [(show 0 < (C₁ x).im from hC₁_m hxU).ne', abs_ne_zero.mpr hM_c_ne]
    have hgt1 : 1 < 1 / (|M.c| * (C₁ x).im) := by linarith
    have hprod_lt : |M.c| * (C₁ x).im < 1 := (one_lt_div (mul_pos (abs_pos.mpr hM_c_ne) (hC₁_m hxU))).mp hgt1
    have hc_ge' : 1 ≤ |M.c| := by rwa [hM_c]
    nlinarith
  exact ⟨hdisj, sep_of_disjoint_horoballs H₁.1 H₂.1 H₁.2.1 H₂.2.1 hdisj⟩

/-- A bounded holomorphic function on `UHP` satisfying `g (v + 1) = g v` descends
to a holomorphic function on the punctured unit disk `ball 0 1 \ {0}`. -/
private lemma periodic_descend {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP)
    (hper : ∀ v ∈ UHP, g (v + 1) = g v) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1 \ {0}) ∧
      ∀ v ∈ UHP, G (Complex.exp (2 * Real.pi * Complex.I * v)) = g v := by
  let e : ℂ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * v)
  have he_mem : ∀ v ∈ UHP, e v ∈ ball (0 : ℂ) 1 \ {0} := fun v hv => by
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
    dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
      simp [Complex.mul_re]]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, show 0 < v.im from hv])
  have hper_int : ∀ (k : ℤ) {v : ℂ}, v ∈ UHP → g (v + k) = g v := fun k => by
    induction k using Int.induction_on with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      have hvn : v + (n : ℂ) ∈ UHP := by change 0 < (v + (n : ℂ)).im; simpa using (show 0 < v.im from hv)
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ← add_assoc, hper _ hvn]
      simpa [Int.cast_natCast] using ih hv
    | pred n ih =>
      intro v hv
      have hvn : v - ((n : ℂ) + 1) ∈ UHP := by change 0 < (v - ((n : ℂ) + 1)).im; simpa using (show 0 < v.im from hv)
      have h1 := hper _ hvn
      rw [show v - ((n : ℂ) + 1) + 1 = v + (-(n : ℤ) : ℤ) by push_cast; ring] at h1
      rw [show v + (((-(n : ℤ) - 1 : ℤ) : ℂ)) = v - ((n : ℂ) + 1) by push_cast; ring, ← h1, ih hv]
  have hwd : ∀ v₁ v₂ : ℂ, v₁ ∈ UHP → v₂ ∈ UHP → e v₁ = e v₂ → g v₁ = g v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hv_eq : v₁ = v₂ + (k : ℤ) := mul_left_cancel₀ h2piI (by linear_combination hk)
    rw [hv_eq]; exact hper_int k hv₂
  have hsurj : ∀ q ∈ ball (0 : ℂ) 1 \ {0}, ∃ v ∈ UHP, e v = q := fun q ⟨hq1, hq0⟩ => by
    let v : ℂ := Complex.log q / (2 * Real.pi * Complex.I)
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hev : e v = q := by
      dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq0]
    have hvim : 0 < v.im := by
      have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
          simp [Complex.mul_re]]
      rw [hev] at hnorm
      have hlt : Real.exp (-2 * Real.pi * v.im) < 1 := hnorm ▸ mem_ball_zero_iff.mp hq1
      have hneg := Real.exp_lt_one_iff.mp hlt
      nlinarith [Real.pi_pos]
    exact ⟨v, hvim, hev⟩
  classical
  let G : ℂ → ℂ := fun q => if hq : q ∈ ball (0 : ℂ) 1 \ {0} then g (Classical.choose (hsurj q hq)) else 0
  have hG_eq : ∀ v ∈ UHP, G (e v) = g v := fun v hv => by
    have hm := he_mem v hv
    dsimp only [G]; rw [dite_eq_left hm]
    obtain ⟨hv', hev'⟩ := Classical.choose_spec (hsurj (e v) hm)
    exact hwd _ v hv' hv hev'
  refine ⟨G, ?_, hG_eq⟩
  intro q hq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨v₀, hv₀, hev₀⟩ := hsurj q hq
  have hq0 : q ≠ 0 := hq.2
  have hlog_d : DifferentiableAt ℂ (fun w => v₀ + Complex.log (w / q) / (2 * Real.pi * Complex.I)) q := by
    have hslit : q / q ∈ Complex.slitPlane := by rw [div_self hq0]; exact Complex.one_mem_slitPlane
    exact (differentiableAt_const v₀).add
      (((differentiableAt_id.div_const q).clog hslit).div_const _)
  have hev_eq : G =ᶠ[𝓝 q] fun w => g (v₀ + Complex.log (w / q) / (2 * Real.pi * Complex.I)) := by
    have hcont_l : ContinuousAt (fun w => v₀ + Complex.log (w / q) / (2 * Real.pi * Complex.I)) q := hlog_d.continuousAt
    have hval_q : v₀ + Complex.log (q / q) / (2 * Real.pi * Complex.I) = v₀ := by simp [div_self hq0]
    have hU_nhds : UHP ∈ 𝓝 (v₀ + Complex.log (q / q) / (2 * Real.pi * Complex.I)) := by
      rw [hval_q]; exact isOpen_UHP.mem_nhds hv₀
    have hU_ev : ∀ᶠ w in 𝓝 q, v₀ + Complex.log (w / q) / (2 * Real.pi * Complex.I) ∈ UHP :=
      hcont_l.eventually hU_nhds
    filter_upwards [hU_ev, isOpen_ne.mem_nhds hq0] with w hwU hw0
    rw [← hG_eq _ hwU]
    congr 1; dsimp only [e]
    rw [mul_add, mul_div_cancel₀ _ h2piI, Complex.exp_add, show Complex.exp (2 * Real.pi * Complex.I * v₀) = q from hev₀,
      Complex.exp_log (div_ne_zero hw0 hq0), mul_div_cancel₀ _ hq0]
  have hval_q : v₀ + Complex.log (q / q) / (2 * Real.pi * Complex.I) = v₀ := by simp [div_self hq0]
  have hg_at : DifferentiableAt ℂ g (v₀ + Complex.log (q / q) / (2 * Real.pi * Complex.I)) := by
    rw [hval_q]; exact hg.differentiableAt (isOpen_UHP.mem_nhds hv₀)
  exact ((hg_at.comp q hlog_d).congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Universal lift of a punctured-disk neighborhood of a puncture (Lemma 6.1, Step 2). -/
theorem punctured_disk_lift {S : Set ℂ} {π q_inv q_map : ℂ → ℂ} {N : Set ℂ} {x₀ : ℂ}
    (hπ : DiskFiberCover S π)
    (hN_sub : N ⊆ Sᶜ)
    (hq_diff : DifferentiableOn ℂ q_inv (ball 0 1 \ {0}))
    (hq_maps : MapsTo q_inv (ball 0 1 \ {0}) N)
    (hq_left : ∀ q ∈ ball 0 1 \ {0}, q_map (q_inv q) = q)
    (hq_right : ∀ y ∈ N, q_map y ∈ ball 0 1 \ {0} ∧ q_inv (q_map y) = y)
    (hq_nonconst : ∃ q₁ ∈ ball 0 1 \ {0}, ∃ q₂ ∈ ball 0 1 \ {0}, q_inv q₁ ≠ q_inv q₂)
    (hq_bdry : ∀ w₀ ∈ U, ¬Tendsto q_inv (𝓝[≠] 0) (𝓝 (π w₀)))
    (hx₀ : x₀ ∈ U) (hy₀ : π x₀ ∈ N) :
    ∃ ξ : ℂ, ∃ h : ℝ, IsPrimitiveCusp π ξ h ∧
      Real.log (1 / ‖q_map (π x₀)‖) ≤ 2 * Real.pi * horoHeight ξ h x₀ := by
  let e : ℂ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * v)
  have he_mem : ∀ v ∈ UHP, e v ∈ ball (0 : ℂ) 1 \ {0} := fun v hv => by
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
    dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
      simp [Complex.mul_re]]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, show 0 < v.im from hv])
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  -- Choose `v₀ ∈ UHP` with `e v₀ = q_map (π x₀)`.
  have hq₀ := (hq_right (π x₀) hy₀).1
  let v₀ : ℂ := Complex.log (q_map (π x₀)) / (2 * Real.pi * Complex.I)
  have hev₀ : e v₀ = q_map (π x₀) := by dsimp only [e, v₀]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq₀.2]
  have hv₀ : v₀ ∈ UHP := by
    have hnorm : ‖e v₀‖ = Real.exp (-2 * Real.pi * v₀.im) := by
      dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v₀).re = -2 * Real.pi * v₀.im by
        simp [Complex.mul_re]]
    rw [hev₀] at hnorm
    have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hq₀.1)
    change 0 < v₀.im; nlinarith [Real.pi_pos]
  -- Lift `v ↦ q_inv (e v)` from `UHP` to `U` through `π`.
  let : ContractibleSpace UHP := convex_UHP.contractibleSpace ⟨Complex.I, I_mem_UHP⟩
  have : SimplyConnectedSpace UHP := inferInstance
  have : LocallyPathConnectedSpace UHP := convex_UHP.locallyPathConnectedSpace
  have he_diff : DifferentiableOn ℂ e UHP := (differentiableOn_id.const_mul _).cexp
  let fC : C(UHP, ℂ) := ⟨fun v => q_inv (e v.1),
    continuousOn_iff_continuous_domRestrict.mp (hq_diff.comp he_diff he_mem).continuousOn⟩
  have hf_sc : ∀ v : UHP, fC v ∈ Sᶜ := fun v => hN_sub (hq_maps (he_mem v.1 v.2))
  have hf_v₀ : π x₀ = fC ⟨v₀, hv₀⟩ := by
    change π x₀ = q_inv (e v₀); rw [hev₀, (hq_right (π x₀) hy₀).2]
  obtain ⟨A_map, ⟨hA₀, hAl⟩, hA_uniq⟩ := hπ.cov.existsUnique_continuousMap_lifts fC
    (a₀ := ⟨v₀, hv₀⟩) (e₀ := ⟨x₀, hx₀⟩) hf_v₀ hf_sc
  classical
  let A : ℂ → ℂ := fun v => if hv : v ∈ UHP then (A_map ⟨v, hv⟩).1 else 0
  have hA_eq : ∀ {v : ℂ} (hv : v ∈ UHP), A v = (A_map ⟨v, hv⟩).1 := fun hv => dite_eq_left hv
  have hA_mem : ∀ {v : ℂ} (hv : v ∈ UHP), A v ∈ U := fun {v} hv => by rw [hA_eq hv]; exact (A_map ⟨v, hv⟩).2
  have hA_proj : ∀ {v : ℂ} (hv : v ∈ UHP), π (A v) = q_inv (e v) := fun {v} hv => by
    rw [hA_eq hv]; exact congrFun hAl ⟨v, hv⟩
  have hA_diff : DifferentiableOn ℂ A UHP := fun v hv => by
    have hAv := hA_mem hv
    have hd_ne := hπ.deriv_ne hAv
    have han := (hπ.diff.analyticOnNhd isOpen_ball _ hAv).hasStrictDerivAt
    have hlinv := han.eventually_left_inverse hd_ne
    have hA_c_on : ContinuousOn A UHP := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp A_map.continuous).congr fun u => (hA_eq u.2).symm)
    have hAc : ContinuousAt A v := hA_c_on.continuousAt (isOpen_UHP.mem_nhds hv)
    have hev : A =ᶠ[𝓝 v] fun u => han.localInverse π _ _ hd_ne (q_inv (e u)) := by
      filter_upwards [hAc.eventually hlinv, isOpen_UHP.mem_nhds hv] with u hu huH
      rw [← hA_proj huH]; exact hu.symm
    have hd_inv : DifferentiableAt ℂ (han.localInverse π _ _ hd_ne) (q_inv (e v)) := by
      rw [← hA_proj hv]; exact HasStrictFDerivAt.differentiableAt (han.to_localInverse hd_ne)
    have hqe_d := (hq_diff.comp he_diff he_mem).differentiableAt (isOpen_UHP.mem_nhds hv)
    exact ((hd_inv.comp v hqe_d).congr_of_eventuallyEq hev).differentiableWithinAt
  -- Obtain the deck transformation `γ` with `A (v + 1) = γ (A v)`.
  have hv₀1 : v₀ + 1 ∈ UHP := by change 0 < (v₀ + 1).im; simpa using (show 0 < v₀.im from hv₀)
  have hπ_v₀1 : π (A (v₀ + 1)) = π x₀ := by
    rw [hA_proj hv₀1, show e (v₀ + 1) = e v₀ by
      dsimp only [e]; rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
      hev₀, (hq_right (π x₀) hy₀).2]
  have hdeck_ex : ∀ x ∈ U, ∃ y ∈ U, π y = π x := fun x hx => ⟨x, hx, rfl⟩
  let sh : UHP → UHP := fun v => ⟨v.1 + 1, by change 0 < (v.1 + 1).im; simpa using (show 0 < v.1.im from v.2)⟩
  -- Construct `γ : ℂ → ℂ` as the unique deck transformation sending `x₀ ↦ A (v₀ + 1)`.
  have hγ_ex : ∀ {a b : ℂ}, a ∈ U → b ∈ U → π a = π b → ∃ γ : ℂ → ℂ, IsDeck π γ ∧ γ a = b := by
    intro a b ha hb hab
    let : ContractibleSpace U := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨a, ha⟩
    have : SimplyConnectedSpace U := inferInstance
    have : LocallyPathConnectedSpace U := (convex_ball (0 : ℂ) 1).locallyPathConnectedSpace
    let πC : C(U, ℂ) := ⟨fun w => π w.1, continuousOn_iff_continuous_domRestrict.mp hπ.diff.continuousOn⟩
    obtain ⟨g, ⟨hg0, hgl⟩, _⟩ := hπ.cov.existsUnique_continuousMap_lifts πC
      (a₀ := ⟨a, ha⟩) (e₀ := ⟨b, hb⟩) hab.symm (fun w => hπ.avoids w.1 w.2)
    obtain ⟨gi, ⟨hgi0, hgil⟩, _⟩ := hπ.cov.existsUnique_continuousMap_lifts πC
      (a₀ := ⟨b, hb⟩) (e₀ := ⟨a, ha⟩) hab (fun w => hπ.avoids w.1 w.2)
    let γ : ℂ → ℂ := fun x => if hx : x ∈ U then (g ⟨x, hx⟩).1 else 0
    let γ_inv : ℂ → ℂ := fun x => if hx : x ∈ U then (gi ⟨x, hx⟩).1 else 0
    have hγ_c : ContinuousOn γ U := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp g.continuous).congr fun u => by
        change (g u).1 = γ u.1; dsimp only [γ]; rw [dite_eq_left u.2])
    have hi_c : ContinuousOn γ_inv U := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp gi.continuous).congr fun u => by
        change (gi u).1 = γ_inv u.1; dsimp only [γ_inv]; rw [dite_eq_left u.2])
    have hγ_m : MapsTo γ U U := fun x hx => by dsimp only [γ]; rw [dite_eq_left hx]; exact (g ⟨x, hx⟩).2
    have hi_m : MapsTo γ_inv U U := fun x hx => by dsimp only [γ_inv]; rw [dite_eq_left hx]; exact (gi ⟨x, hx⟩).2
    have hpres : ∀ x ∈ U, π (γ x) = π x := fun x hx => by
      dsimp only [γ]; rw [dite_eq_left hx]; exact congrFun hgl ⟨x, hx⟩
    have hpres_i : ∀ x ∈ U, π (γ_inv x) = π x := fun x hx => by
      dsimp only [γ_inv]; rw [dite_eq_left hx]; exact congrFun hgil ⟨x, hx⟩
    have hγ_a : γ a = b := by dsimp only [γ]; rw [dite_eq_left ha, hg0]
    have hi_b : γ_inv b = a := by dsimp only [γ_inv]; rw [dite_eq_left hb, hgi0]
    have hli : ∀ x ∈ U, γ_inv (γ x) = x := fun x hx => by
      let comp : C(U, U) := gi.comp g
      have hc0 : comp ⟨a, ha⟩ = ⟨a, ha⟩ := Subtype.ext (by
        change (gi (g ⟨a, ha⟩)).1 = a; rw [hg0, hgi0])
      have hcl : (fun w : U => π w.1) ∘ comp = πC := by
        ext w; change π (gi (g w)).1 = π w.1
        rw [show π (gi (g w)).1 = π (g w).1 from congrFun hgil (g w),
          show π (g w).1 = π w.1 from congrFun hgl w]
      obtain ⟨_, _, huniq⟩ := hπ.cov.existsUnique_continuousMap_lifts πC
        (a₀ := ⟨a, ha⟩) (e₀ := ⟨a, ha⟩) rfl (fun w => hπ.avoids w.1 w.2)
      have heq := (huniq comp ⟨hc0, hcl⟩).trans (huniq (ContinuousMap.id U) ⟨rfl, rfl⟩).symm
      have := congrArg (fun f : C(U, U) => (f ⟨x, hx⟩).1) heq
      dsimp only [γ, γ_inv]; rw [dite_eq_left hx, dite_eq_left (g ⟨x, hx⟩).2]; exact this
    have hri : ∀ x ∈ U, γ (γ_inv x) = x := fun x hx => by
      let comp : C(U, U) := g.comp gi
      have hc0 : comp ⟨b, hb⟩ = ⟨b, hb⟩ := Subtype.ext (by
        change (g (gi ⟨b, hb⟩)).1 = b; rw [hgi0, hg0])
      have hcl : (fun w : U => π w.1) ∘ comp = πC := by
        ext w; change π (g (gi w)).1 = π w.1
        rw [show π (g (gi w)).1 = π (gi w).1 from congrFun hgl (gi w),
          show π (gi w).1 = π w.1 from congrFun hgil w]
      obtain ⟨_, _, huniq⟩ := hπ.cov.existsUnique_continuousMap_lifts πC
        (a₀ := ⟨b, hb⟩) (e₀ := ⟨b, hb⟩) rfl (fun w => hπ.avoids w.1 w.2)
      have heq := (huniq comp ⟨hc0, hcl⟩).trans (huniq (ContinuousMap.id U) ⟨rfl, rfl⟩).symm
      have := congrArg (fun f : C(U, U) => (f ⟨x, hx⟩).1) heq
      dsimp only [γ, γ_inv]; rw [dite_eq_left hx, dite_eq_left (gi ⟨x, hx⟩).2]; exact this
    exact ⟨γ, isDeck_of_continuous_bijection hπ hγ_c hγ_m hi_c hi_m hli hri hpres, hγ_a⟩
  obtain ⟨γ, hγ, hγ_x₀⟩ := hγ_ex hx₀ (hA_mem hv₀1) hπ_v₀1.symm
  have hA_per : ∀ v ∈ UHP, A (v + 1) = γ (A v) := fun v hv => by
    have heq := hπ.unique isOpen_UHP convex_UHP.isPreconnected
      (hA_diff.comp (differentiableOn_id.add_const 1) (fun w hw => by change 0 < (w + 1).im; simpa using (show 0 < w.im from hw)))
      (hγ.1.comp hA_diff (fun _ hw => hA_mem hw))
      hv₀ (hA_mem hv₀1) (by change A (v₀ + 1) = γ (A v₀); rw [hA_eq hv₀, hA₀, hγ_x₀])
      (fun w hw => by
        change π (A (w + 1)) = π (γ (A w))
        rw [hA_proj (by change 0 < (w + 1).im; simpa using (show 0 < w.im from hw)), hγ.2.2.1 _ (hA_mem hw), hA_proj hw]
        congr 1; dsimp only [e]; rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
    exact heq hv
  -- Show `γ ^ m ≠ id` for all `m ≥ 1` via Riemann removable singularity + maximum modulus.
  have hγ_inf : ∀ m : ℕ, 0 < m → ¬EqOn (γ^[m]) id U := fun m hm hid => by
    have hA_m : ∀ v ∈ UHP, A (v + m) = A v := fun v hv => by
      have hit : ∀ k : ℕ, A (v + k) = γ^[k] (A v) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show v + ((k + 1 : ℕ) : ℂ) = (v + k) + 1 by push_cast; ring,
            hA_per _ (by change 0 < (v + k).im; simpa using (show 0 < v.im from hv)), ih,
            Function.iterate_succ_apply']
      rw [hit m, hid (hA_mem hv)]; rfl
    have hAm_per : ∀ v ∈ UHP, (fun y => A ((m : ℂ) * y)) (v + 1) = (fun y => A ((m : ℂ) * y)) v := fun v hv => by
      dsimp only; rw [mul_add, mul_one]
      exact hA_m ((m : ℂ) * v) (by change 0 < ((m : ℂ) * v).im; simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) (show 0 < v.im from hv))
    obtain ⟨B, hB_diff, hB_eq⟩ := periodic_descend (g := fun y => A ((m : ℂ) * y))
      (hA_diff.comp (differentiableOn_id.const_mul (m : ℂ))
        (fun w hw => by change 0 < ((m : ℂ) * w).im; simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) (show 0 < w.im from hw)))
      hAm_per
    have hB_mem : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, B w ∈ U := fun w ⟨hw1, hw0⟩ => by
      let v : ℂ := Complex.log w / (2 * Real.pi * Complex.I)
      have hv : v ∈ UHP := by
        have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
          dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
            simp [Complex.mul_re]]
        have hev : e v = w := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw0]
        rw [hev] at hnorm
        have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hw1)
        change 0 < v.im; nlinarith [Real.pi_pos]
      have hev : e v = w := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw0]
      rw [← hev, hB_eq v hv]
      exact hA_mem (by change 0 < ((m : ℂ) * v).im; simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) hv)
    have hB_proj : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, π (B w) = q_inv (w ^ m) := fun w ⟨hw1, hw0⟩ => by
      let v : ℂ := Complex.log w / (2 * Real.pi * Complex.I)
      have hv : v ∈ UHP := by
        have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
          dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
            simp [Complex.mul_re]]
        have hev : e v = w := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw0]
        rw [hev] at hnorm
        have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hw1)
        change 0 < v.im; nlinarith [Real.pi_pos]
      have hev : e v = w := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw0]
      rw [← hev, hB_eq v hv]
      rw [hA_proj (by change 0 < ((m : ℂ) * v).im; simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) hv)]
      congr 1; dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hB_bdd : BddAbove (norm ∘ B '' (ball (0 : ℂ) 1 \ {0})) :=
      ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact (mem_ball_zero_iff.mp (hB_mem w hw)).le⟩
    let B_ext := Function.update B 0 (limUnder (𝓝[≠] 0) B)
    have hBext_d : DifferentiableOn ℂ B_ext (ball 0 1) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hB_diff hB_bdd
    have hBext_le : ∀ w ∈ ball (0 : ℂ) 1, ‖B_ext w‖ ≤ 1 := fun w hw => by
      by_cases hw0 : w = 0
      · subst hw0
        have htend : Tendsto B (𝓝[≠] 0) (𝓝 (B_ext 0)) := by
          have := (hBext_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.continuousWithinAt
            (s := {0}ᶜ)
          exact this.tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact Function.update_of_ne hz _ _)
        exact le_of_tendsto htend.norm (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)), self_mem_nhdsWithin] with z hz1 hz0
          exact (mem_ball_zero_iff.mp (hB_mem z ⟨hz1, hz0⟩)).le)
      · change ‖Function.update B 0 _ w‖ ≤ 1; rw [Function.update_of_ne hw0]
        exact (mem_ball_zero_iff.mp (hB_mem w ⟨hw, hw0⟩)).le
    by_cases hlt0 : ‖B_ext 0‖ < 1
    · have hB0_U : B_ext 0 ∈ U := mem_ball_zero_iff.mpr hlt0
      have hB_lim : Tendsto B (𝓝[≠] 0) (𝓝 (B_ext 0)) := by
        have := (hBext_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.continuousWithinAt
          (s := {0}ᶜ)
        exact this.tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact Function.update_of_ne hz _ _)
      have hπ_lim : Tendsto (fun w => q_inv (w ^ m)) (𝓝[≠] 0) (𝓝 (π (B_ext 0))) :=
        (((hπ.diff.differentiableAt (isOpen_ball.mem_nhds hB0_U)).continuousAt.tendsto).comp hB_lim).congr' (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)), self_mem_nhdsWithin] with z hz1 hz0
          exact hB_proj z ⟨hz1, hz0⟩)
      -- Since `w ↦ w ^ m` maps punctured neighborhoods of `0` onto punctured neighborhoods of `0`,
      -- this implies `q_inv → π (B_ext 0)` along `𝓝[≠] 0`, contradicting `hq_bdry`!
      apply hq_bdry (B_ext 0) hB0_U
      rw [Metric.tendsto_nhdsWithin_nhds] at hπ_lim ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hπ_lim ε hε
      refine ⟨δ ^ m, pow_pos hδ m, fun q hq0 hq_lt => ?_⟩
      let w : ℂ := ((‖q‖ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp ((Complex.arg q / (m : ℝ) : ℝ) * Complex.I)
      have hw_pow : w ^ m = q := by
        dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul,
          ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
        have harg : (m : ℂ) * (((Complex.arg q / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
            (Complex.arg q : ℂ) * Complex.I := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne']
        rw [harg, Complex.norm_mul_exp_arg_mul_I]
      have hw_norm : ‖w‖ = ‖q‖ ^ ((m : ℝ)⁻¹) := by
        dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          show ((Complex.arg q / (m : ℝ) : ℝ) : ℂ) * Complex.I = Complex.I * ((Complex.arg q / (m : ℝ) : ℝ) : ℂ) by ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hq0) _)
      have hw_lt : dist w 0 < δ := by
        rw [dist_zero_right, hw_norm]
        have hq' : ‖q‖ < δ ^ m := by simpa [dist_zero_right] using hq_lt
        have := Real.rpow_lt_rpow (norm_nonneg q) hq' (inv_pos.mpr (Nat.cast_pos.mpr hm))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
          Real.rpow_one] at this
      rw [← hw_pow]; exact hδ' hw0 hw_lt
    · have heq1 : ‖B_ext 0‖ = 1 := le_antisymm (hBext_le 0 (mem_ball_self one_pos)) (not_lt.mp hlt0)
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hBext_d (mem_ball_self one_pos)
        (fun w hw => by change ‖B_ext w‖ ≤ ‖B_ext 0‖; rw [heq1]; exact hBext_le w hw)
      obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := hq_nonconst
      -- Pick `m`-th roots `w₁, w₂` of `q₁, q₂` in `ball 0 1 \ {0}`.
      have hroot : ∀ q ∈ ball (0 : ℂ) 1 \ {0}, ∃ w ∈ ball (0 : ℂ) 1 \ {0}, w ^ m = q := fun q ⟨hq1, hq0⟩ => by
        let w : ℂ := ((‖q‖ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp ((Complex.arg q / (m : ℝ) : ℝ) * Complex.I)
        have hw_pow : w ^ m = q := by
          dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul,
            ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
          have harg : (m : ℂ) * (((Complex.arg q / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
              (Complex.arg q : ℂ) * Complex.I := by push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne']
          rw [harg, Complex.norm_mul_exp_arg_mul_I]
        have hw_norm : ‖w‖ = ‖q‖ ^ ((m : ℝ)⁻¹) := by
          dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            show ((Complex.arg q / (m : ℝ) : ℝ) : ℂ) * Complex.I = Complex.I * ((Complex.arg q / (m : ℝ) : ℝ) : ℂ) by ring,
            Complex.norm_exp_I_mul_ofReal, mul_one]
        exact ⟨w, ⟨mem_ball_zero_iff.mpr (by
          rw [hw_norm]; exact Real.rpow_lt_one (norm_nonneg q) (mem_ball_zero_iff.mp hq1) (inv_pos.mpr (Nat.cast_pos.mpr hm))),
          norm_pos_iff.mp (by rw [hw_norm]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hq0) _)⟩, hw_pow⟩
      obtain ⟨w₁, hw₁, hp₁⟩ := hroot q₁ hq₁
      obtain ⟨w₂, hw₂, hp₂⟩ := hroot q₂ hq₂
      have heqB : B w₁ = B w₂ := by
        have e1 : B w₁ = B_ext 0 := by
          have := hconst hw₁.1
          change Function.update B 0 _ w₁ = _ at this; rwa [Function.update_of_ne hw₁.2] at this
        have e2 : B w₂ = B_ext 0 := by
          have := hconst hw₂.1
          change Function.update B 0 _ w₂ = _ at this; rwa [Function.update_of_ne hw₂.2] at this
        exact e1.trans e2.symm
      exact hne12 (by rw [← hp₁, ← hp₂, ← hB_proj w₁ hw₁, ← hB_proj w₂ hw₂, heqB])
  -- Show `γ` is parabolic fixing a unique `ξ ∈ T` (no fixed point in `U`, `|tr| = 2`).
  obtain ⟨γ_inv, hγ_i, hri, hli⟩ := hγ.inv
  obtain ⟨a, ω, ha, hω, hmob⟩ := biholo_U_eq_diskMobius hγ.1 hγ.2.1 hγ_i.1 hγ_i.2.1 hli hri
  obtain ⟨M, hM⟩ := diskMobius_conj_SL2R norm_one ha hω
  have hγ_nofix : ∀ x ∈ U, γ x ≠ x := fun x hx hfix =>
    hγ_inf 1 one_pos (by simpa using hγ.eq_id_of_fixed hπ hx hfix)
  have hM_tr_ge : 2 ≤ |M.a + M.d| := by
    by_contra! hlt
    obtain ⟨v, hv, hfix⟩ := M.fixed_point_of_abs_trace_lt_two hlt
    have hx := cayleyToU_mem_U norm_one hv
    apply hγ_nofix _ hx
    rw [hmob _ hx, ← cayleyToU_cayleyToH norm_one (diskMobius_mem_U ha hω hx), hM v hv, hfix]
  have hM_tr_eq : |M.a + M.d| = 2 := by
    refine le_antisymm ?_ hM_tr_ge
    by_contra! hgt
    have hdisp_pos : 0 < ((M.a + M.d) ^ 2 - 4) / 4 := by nlinarith [sq_abs (M.a + M.d)]
    let t_big : ℝ := 1 / Real.sqrt ((M.a + M.d) ^ 2 - 4) + 1
    have ht_pos : 0 < t_big := by positivity
    have hvt : Complex.I * t_big ∈ UHP := by change 0 < (Complex.I * t_big).im; simpa using ht_pos
    have hvt1 : Complex.I * t_big + 1 ∈ UHP := by change 0 < (Complex.I * t_big + 1).im; simpa using ht_pos
    let f_a : ℂ → ℂ := fun v => cayleyToH 1 (A v)
    have hf_d : DifferentiableOn ℂ f_a UHP := (cayleyToH_diffOn norm_one).comp hA_diff (fun _ hv => hA_mem hv)
    have hf_m : MapsTo f_a UHP UHP := fun _ hv => cayleyToH_mem_UHP norm_one (hA_mem hv)
    have h1 := M.hyperbolic_disp_lower (hf_m hvt)
    have h2 := schwarz_pick_UHP hf_d hf_m hvt1 hvt
    have hstep : f_a (Complex.I * t_big + 1) = M.act (f_a (Complex.I * t_big)) := by
      dsimp only [f_a]; rw [hA_per _ hvt, hmob _ (hA_mem hvt),
        ← hM _ (hf_m hvt), cayleyToU_cayleyToH norm_one (hA_mem hvt)]
    rw [hstep] at h2
    have hnorm : ‖Complex.I * (t_big : ℂ) + 1 - Complex.I * (t_big : ℂ)‖ ^ 2 = 1 := by simp
    have him1 : (Complex.I * (t_big : ℂ) + 1).im = t_big := by simp
    have him2 : (Complex.I * (t_big : ℂ)).im = t_big := by simp
    rw [hnorm, him1, him2] at h2
    have hbad : ((M.a + M.d) ^ 2 - 4) / 4 ≤ 1 / (4 * t_big ^ 2) := h1.trans (h2.trans_eq (by ring))
    have hs_pos : 0 < Real.sqrt ((M.a + M.d) ^ 2 - 4) := Real.sqrt_pos.mpr (by linarith)
    have hgt_t : 1 / Real.sqrt ((M.a + M.d) ^ 2 - 4) < t_big := by dsimp only [t_big]; linarith
    have hmul_gt : 1 < t_big * Real.sqrt ((M.a + M.d) ^ 2 - 4) := (div_lt_iff₀ hs_pos).mp hgt_t
    have hsq_gt : 1 < t_big ^ 2 * ((M.a + M.d) ^ 2 - 4) := by
      have := pow_lt_pow_left₀ hmul_gt zero_le_one (by norm_num : 2 ≠ 0)
      rwa [one_pow, mul_pow, Real.sq_sqrt (by linarith)] at this
    have hlt_bad : 1 / (4 * t_big ^ 2) < ((M.a + M.d) ^ 2 - 4) / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  -- Normalize `M` so `M.a + M.d = 2` and extract `(ξ, b)` with `γ = parabAut ξ b`.
  let M' : SL2R := if M.a + M.d = 2 then M else M.neg
  have hM'_act : ∀ v, M'.act v = M.act v := fun v => by
    dsimp only [M']; split_ifs; exact rfl; exact M.act_neg v
  have hM'_tr : M'.a + M'.d = 2 := by
    dsimp only [M']; split_ifs with h
    · exact h
    · have := (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hM_tr_eq |>.resolve_left h
      simp [SL2R.neg]; linarith
  have hM'_ne : ∃ v ∈ UHP, M'.act v ≠ v := by
    refine ⟨Complex.I, I_mem_UHP, fun h => hγ_nofix 0 (mem_ball_self one_pos) ?_⟩
    rw [hmob 0 (mem_ball_self one_pos), ← cayleyToU_cayleyToH norm_one (diskMobius_mem_U ha hω (mem_ball_self one_pos))]
    have h0I : (0 : ℂ) = cayleyToU 1 Complex.I := (cayleyToU_I 1).symm
    rw [h0I, hM Complex.I I_mem_UHP, ← hM'_act, h]
  obtain ⟨ξ, b, hξ, hb, hγ_eq_p⟩ := M'.parabolic_conjugate hM'_tr hM'_ne
  have hγ_parab : ∀ x ∈ U, γ x = parabAut ξ b x := fun x hx => by
    have h1 := hM (cayleyToH 1 x) (cayleyToH_mem_UHP norm_one hx)
    rw [cayleyToU_cayleyToH norm_one hx, ← hM'_act] at h1
    rw [hmob x hx, ← cayleyToU_cayleyToH norm_one (diskMobius_mem_U ha hω hx), h1, hγ_eq_p x hx]
  have hp_deck : IsDeck π (parabAut ξ b) := by
    have heq : EqOn (parabAut ξ b) γ U := fun x hx => (hγ_parab x hx).symm
    exact ⟨hγ.1.congr heq, fun x hx => by rw [heq hx]; exact hγ.2.1 hx,
      fun x hx => by rw [heq hx]; exact hγ.2.2.1 x hx, by
        exact ⟨γ_inv, hγ_i.1, hγ_i.2.1, fun x hx => by rw [heq (hγ_i.2.1 hx)]; exact hri x hx,
          fun x hx => by rw [heq hx]; exact hli x hx⟩⟩
  -- Define `F(q) := exp(2πi * |b|⁻¹ * cayleyToH ξ (A v))` on `ball 0 1 \ {0}`.
  let sgn : ℝ := if 0 < b then 1 else -1
  have hsgn_mul : sgn * b = |b| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  let F_per : ℂ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v)))
  have hF_shift : ∀ v ∈ UHP, F_per (v + 1) = F_per v := fun v hv => by
    dsimp only [F_per]
    rw [hA_per v hv, hγ_parab _ (hA_mem hv), parabAut_eq_cayley hξ b (hA_mem hv),
      cayleyToH_cayleyToU hξ (by change 0 < (cayleyToH ξ (A v) + b).im; simpa using (show 0 < (cayleyToH ξ (A v)).im from cayleyToH_mem_UHP hξ (hA_mem hv))),
      mul_add, mul_add]
    have hinv_b : ((|b|⁻¹ : ℝ) : ℂ) * (b : ℂ) = (sgn : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      dsimp only [sgn]; split_ifs with h
      · rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
      · rw [abs_of_nonpos (not_lt.mp h), inv_neg, neg_mul, inv_mul_cancel₀ hb]
    rw [hinv_b, Complex.exp_add]
    have hexp_s : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (sgn : ℂ)) = 1 := by
      dsimp only [sgn]; split_ifs
      · simp
      · have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
        rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, Complex.exp_neg, h1, inv_one]
    rw [hexp_s, mul_one]
  obtain ⟨F, hF_diff, hF_eq⟩ := periodic_descend (g := F_per)
    (((differentiableOn_const _).mul ((differentiableOn_const _).mul ((cayleyToH_diffOn hξ).comp hA_diff (fun _ hv => hA_mem hv)))).cexp)
    hF_shift
  have hF_norm : ∀ v ∈ UHP, ‖F (e v)‖ = Real.exp (-2 * Real.pi * horoHeight ξ |b|⁻¹ (A v)) := fun v hv => by
    rw [hF_eq v hv]; dsimp only [F_per]
    rw [Complex.norm_exp, horoHeight_eq_mul_im_cayley hξ |b|⁻¹]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hF_in_U : ∀ q ∈ ball (0 : ℂ) 1 \ {0}, 0 < ‖F q‖ ∧ ‖F q‖ < 1 := fun q ⟨hq1, hq0⟩ => by
    let v : ℂ := Complex.log q / (2 * Real.pi * Complex.I)
    have hev : e v = q := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq0]
    have hv : v ∈ UHP := by
      have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
          simp [Complex.mul_re]]
      rw [hev] at hnorm
      have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hq1)
      change 0 < v.im; nlinarith [Real.pi_pos]
    rw [← hev, hF_norm v hv]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
      nlinarith [Real.pi_pos, horoHeight_pos hξ (inv_pos.mpr (abs_pos.mpr hb)) (hA_mem hv)])⟩
  -- Extend `F` across `0` by Riemann removable singularity!
  let F_ext := Function.update F 0 (limUnder (𝓝[≠] 0) F)
  have hFext_d : DifferentiableOn ℂ F_ext (ball 0 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      hF_diff ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact (hF_in_U q hq).2.le⟩
  have hF_lim : Tendsto F (𝓝[≠] 0) (𝓝 (F_ext 0)) := by
    have := (hFext_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.continuousWithinAt
      (s := {0}ᶜ)
    exact this.tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact Function.update_of_ne hz _ _)
  have hFext_le : ∀ q ∈ ball (0 : ℂ) 1, ‖F_ext q‖ ≤ 1 := fun q hq => by
    by_cases hq0 : q = 0
    · subst hq0
      exact le_of_tendsto hF_lim.norm (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)), self_mem_nhdsWithin] with z hz1 hz0
        exact (hF_in_U z ⟨hz1, hz0⟩).2.le)
    · change ‖Function.update F 0 _ q‖ ≤ 1; rw [Function.update_of_ne hq0]
      exact (hF_in_U q ⟨hq, hq0⟩).2.le
  -- Show `F_ext 0 = 0`!
  -- First, `F` is injective on `ball 0 1 \ {0}` because `q_inv` is injective on `ball 0 1 \ {0}`!
  have hF_inj : InjOn F (ball (0 : ℂ) 1 \ {0}) := by
    intro q₁ hq₁ q₂ hq₂ hFeq
    let v₁ : ℂ := Complex.log q₁ / (2 * Real.pi * Complex.I)
    let v₂ : ℂ := Complex.log q₂ / (2 * Real.pi * Complex.I)
    have he1 : e v₁ = q₁ := by dsimp only [e, v₁]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq₁.2]
    have he2 : e v₂ = q₂ := by dsimp only [e, v₂]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq₂.2]
    have hv₁ : v₁ ∈ UHP := by
      have hnorm : ‖e v₁‖ = Real.exp (-2 * Real.pi * v₁.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v₁).re = -2 * Real.pi * v₁.im by
          simp [Complex.mul_re]]
      rw [he1] at hnorm; have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hq₁.1)
      change 0 < v₁.im; nlinarith [Real.pi_pos]
    have hv₂ : v₂ ∈ UHP := by
      have hnorm : ‖e v₂‖ = Real.exp (-2 * Real.pi * v₂.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v₂).re = -2 * Real.pi * v₂.im by
          simp [Complex.mul_re]]
      rw [he2] at hnorm; have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hq₂.1)
      change 0 < v₂.im; nlinarith [Real.pi_pos]
    rw [← he1, ← he2, hF_eq v₁ hv₁, hF_eq v₂ hv₂] at hFeq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hFeq
    have hdiff : ((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v₁) = ((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v₂) + (k : ℤ) :=
      mul_left_cancel₀ h2piI (by linear_combination hk)
    have hA_eq_iter : A v₁ = parabAut ξ ((k : ℝ) * sgn * b) (A v₂) := by
      have h1 : cayleyToH ξ (A v₁) = cayleyToH ξ (A v₂) + ((k : ℝ) * |b| : ℂ) := by
        have := congrArg (fun z : ℂ => ((|b| : ℝ) : ℂ) * z) hdiff
        have hbn : ((|b| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hb)
        rw [mul_add, ← mul_assoc, ← mul_assoc, show ((|b| : ℝ) : ℂ) * ((|b|⁻¹ : ℝ) : ℂ) = 1 by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr hb), Complex.ofReal_one],
          one_mul, one_mul, mul_comm ((|b| : ℝ) : ℂ) _] at this
        push_cast at this ⊢; exact this
      rw [parabAut_eq_cayley hξ _ (hA_mem hv₂),
        show (k : ℝ) * sgn * b = (k : ℝ) * |b| by rw [mul_assoc, hsgn_mul],
        show (((k : ℝ) * |b| : ℝ) : ℂ) = ((k : ℝ) * |b| : ℂ) by push_cast; rfl,
        ← h1, cayleyToU_cayleyToH hξ (hA_mem hv₁)]
    have hp_iter : ∀ n : ℤ, π (parabAut ξ ((n : ℝ) * b) (A v₂)) = π (A v₂) := fun n => by
      have hiter : ∀ (m : ℕ) (z : ℂ), z ∈ U → π (parabAut ξ ((m : ℝ) * b) z) = π z := fun m => by
        induction m with
        | zero => intro z _; simp [parabAut_zero_param]
        | succ m ih =>
          intro z hz
          rw [show ((m + 1 : ℕ) : ℝ) * b = b + (m : ℝ) * b by push_cast; ring,
            ← parabAut_add hξ b ((m : ℝ) * b) hz,
            hp_deck.2.2.1 _ (parabAut_mem_U hξ _ hz), ih z hz]
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn; simpa using hiter n (A v₂) (hA_mem hv₂)
      · let m : ℕ := (-n).toNat
        have hm_eq : (m : ℝ) = -(n : ℝ) := by
          have : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have h2 : parabAut ξ ((m : ℝ) * b) (parabAut ξ ((n : ℝ) * b) (A v₂)) = A v₂ := by
          rw [parabAut_add hξ _ _ (hA_mem hv₂), show (m : ℝ) * b + (n : ℝ) * b = 0 by rw [hm_eq]; ring,
            parabAut_zero_param]
        have h3 := hiter m (parabAut ξ ((n : ℝ) * b) (A v₂)) (parabAut_mem_U hξ _ (hA_mem hv₂))
        rw [h2] at h3; exact h3.symm
    have hπ_eq : π (A v₁) = π (A v₂) := by
      rw [hA_eq_iter]
      have hkn : (k : ℝ) * sgn * b = ((if 0 < b then k else -k : ℤ) : ℝ) * b := by
        dsimp only [sgn]; split_ifs <;> simp
      rw [hkn]; exact hp_iter _
    rw [hA_proj hv₁, hA_proj hv₂] at hπ_eq
    have := congrArg q_map hπ_eq
    rw [hq_left _ (he1 ▸ hq₁), hq_left _ (he2 ▸ hq₂), he1, he2] at this
    exact this
  -- Since `F_ext` is holomorphic and nonconstant on `ball 0 1`, its local degree at `0` is `≥ 1` and
  -- injectivity on `ball 0 1 \ {0}` forces `F_ext 0 = 0` and order `1` (hence `‖F_ext'(0)‖ ≤ 1`, Schwarz gives `‖F q‖ ≤ ‖q‖`).
  have hF_nonconst : ¬∀ᶠ q in 𝓝 (0 : ℂ), F_ext q = F_ext 0 := fun hconst => by
    have heq := (hFext_d.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hconst
    have h1 := heq (show (1 / 4 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
    have h2 := heq (show (1 / 2 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
    have hinj_eq := hF_inj
      ⟨show (1 / 4 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
      ⟨show (1 / 2 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
      (by simpa [F_ext] using h1.trans h2.symm)
    norm_num at hinj_eq
  have hF0_zero : F_ext 0 = 0 := by
    by_contra hne0
    have hlt1 : ‖F_ext 0‖ < 1 := by
      refine lt_of_le_of_ne (hFext_le 0 (mem_ball_self one_pos)) fun heq1 => ?_
      have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hFext_d (mem_ball_self one_pos)
        (fun w hw => by change ‖F_ext w‖ ≤ ‖F_ext 0‖; rw [heq1]; exact hFext_le w hw)
      exact hF_nonconst (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun w hw => hc hw)
    have hnorm_pos : 0 < ‖F_ext 0‖ := norm_pos_iff.mpr hne0
    let w_lim : ℂ := ((|b| : ℝ) : ℂ) * (Complex.log (F_ext 0) / (2 * Real.pi * Complex.I))
    have hw_lim_UHP : w_lim ∈ UHP := by
      change 0 < w_lim.im
      have hre : (Complex.log (F_ext 0)).re = Real.log ‖F_ext 0‖ := Complex.log_re _
      have him : (Complex.log (F_ext 0) / (2 * Real.pi * Complex.I)).im = -Real.log ‖F_ext 0‖ / (2 * Real.pi) := by
        rw [show (2 * (Real.pi : ℂ) * Complex.I) = Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          div_mul_eq_div_div, Complex.div_ofReal_im, Complex.div_I,
          Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, hre]
      dsimp only [w_lim]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
      exact mul_pos (abs_pos.mpr hb) (div_pos (neg_pos.mpr (Real.log_neg hnorm_pos hlt1)) (by positivity))
    let L_fn : ℂ → ℂ := fun q => ((|b| : ℝ) : ℂ) *
      ((Complex.log (F_ext q / F_ext 0) + Complex.log (F_ext 0)) / (2 * Real.pi * Complex.I))
    have hL_0 : L_fn 0 = w_lim := by simp [L_fn, w_lim, div_self hne0]
    have hF_c0 : ContinuousAt F_ext 0 :=
      (hFext_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    have hslit0 : F_ext 0 / F_ext 0 ∈ Complex.slitPlane := by
      rw [div_self hne0]; exact Complex.one_mem_slitPlane
    have hslit_ev : ∀ᶠ q in 𝓝 (0 : ℂ), F_ext q / F_ext 0 ∈ Complex.slitPlane :=
      (hF_c0.div_const (F_ext 0)).eventually (Complex.isOpen_slitPlane.mem_nhds hslit0)
    have hL_c0 : ContinuousAt L_fn 0 :=
      continuousAt_const.mul ((ContinuousAt.comp (g := Complex.log) (f := fun q => F_ext q / F_ext 0)
        (Complex.differentiableAt_log hslit0).continuousAt (hF_c0.div_const (F_ext 0))
        |>.add continuousAt_const).div_const _)
    have hL_exp : ∀ᶠ q in 𝓝 0, Complex.exp (2 * Real.pi * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * L_fn q)) = F_ext q := by
      filter_upwards [hF_c0.eventually_ne hne0] with q hq
      dsimp only [L_fn]
      have hbn : ((|b|⁻¹ : ℝ) : ℂ) * ((|b| : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hb), Complex.ofReal_one]
      rw [← mul_assoc ((|b|⁻¹ : ℝ) : ℂ), hbn, one_mul, mul_div_cancel₀ _ h2piI,
        Complex.exp_add, Complex.exp_log (div_ne_zero hq hne0), Complex.exp_log hne0, div_mul_cancel₀ _ hne0]
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.eventually_nhds_iff.mp
      ((hL_c0.eventually (hL_0.symm ▸ isOpen_UHP.mem_nhds hw_lim_UHP)).and
        (hL_exp.and (hslit_ev.and (isOpen_ball.mem_nhds (mem_ball_self one_pos)))))
    -- Compare `A v` and `cayleyToU ξ (L_fn (e v))` on the connected upper half-plane `{Im v > R_ρ}`.
    let R_ρ : ℝ := -Real.log ρ / (2 * Real.pi) + 1
    let H_ρ : Set ℂ := {v : ℂ | R_ρ < v.im}
    have hHρ_open : IsOpen H_ρ := isOpen_lt continuous_const Complex.continuous_im
    have hHρ_conv : Convex ℝ H_ρ := by
      intro u hu v hv a c ha hc hac; change R_ρ < (a • u + c • v).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      change R_ρ < u.im at hu; change R_ρ < v.im at hv
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hac; subst hac; simpa using hv
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc R_ρ = a * R_ρ + c * R_ρ := by rw [← add_mul, hac, one_mul]
          _ < a * u.im + c * v.im := by
              have h1 : a * R_ρ < a * u.im := mul_lt_mul_of_pos_left hu hap
              have h2 : c * R_ρ ≤ c * v.im := mul_le_mul_of_nonneg_left hv.le hc
              linarith
    have hHρ_e : ∀ v ∈ H_ρ, e v ∈ ball (0 : ℂ) ρ \ {0} := fun v hv => by
      refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
      dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
        simp [Complex.mul_re]]
      have : -2 * Real.pi * v.im < Real.log ρ := by
        change R_ρ < v.im at hv
        have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp (by linarith : -Real.log ρ / (2 * Real.pi) < v.im)
        linarith
      rwa [← Real.exp_log hρ, Real.exp_lt_exp]
    have hHρ_sub_UHP : ∀ v ∈ H_ρ, v ∈ UHP := fun v hv => by
      have hm := hHρ_e v hv
      have h1 : e v ∈ ball (0 : ℂ) 1 := (hρ_sub (mem_ball.mp hm.1)).2.2.2
      have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
          simp [Complex.mul_re]]
      have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp h1)
      change 0 < v.im; nlinarith [Real.pi_pos]
    let v_t : ℂ := Complex.I * (max R_ρ 0 + 1 : ℝ)
    have hvt_H : v_t ∈ H_ρ := by change R_ρ < v_t.im; simp [v_t]; linarith [le_max_left R_ρ 0]
    have hdiff_int : ∀ v ∈ H_ρ, ∃ k : ℤ,
        ((|b|⁻¹ : ℝ) : ℂ) * (cayleyToH ξ (A v) - L_fn (e v)) = (k : ℂ) := fun v hv => by
      have h1 := (hρ_sub (mem_ball.mp (hHρ_e v hv).1)).2.1
      have h2 : F_ext (e v) = F (e v) := Function.update_of_ne (hHρ_e v hv).2 _ _
      rw [h2, hF_eq v (hHρ_sub_UHP v hv)] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1.symm
      refine ⟨k, ?_⟩
      have := mul_left_cancel₀ h2piI (by linear_combination hk :
        2 * (Real.pi : ℂ) * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v)) =
        2 * (Real.pi : ℂ) * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * L_fn (e v) + (k : ℤ)))
      linear_combination this
    obtain ⟨k₀, hk₀⟩ := hdiff_int v_t hvt_H
    have hconst_int : ∀ v ∈ H_ρ, ((|b|⁻¹ : ℝ) : ℂ) * (cayleyToH ξ (A v) - L_fn (e v)) = (k₀ : ℂ) := by
      have hcont_g : ContinuousOn (fun v => ((|b|⁻¹ : ℝ) : ℂ) * (cayleyToH ξ (A v) - L_fn (e v))) H_ρ := by
        refine continuousOn_const.mul (((cayleyToH_diffOn hξ).continuousOn.comp hA_diff.continuousOn
          (fun v hv => hA_mem hv)).mono hHρ_sub_UHP |>.sub ?_)
        intro v hv
        have he_c : ContinuousAt e v := he_diff.differentiableAt (isOpen_UHP.mem_nhds (hHρ_sub_UHP v hv)) |>.continuousAt
        have hF_c : ContinuousAt F_ext (e v) :=
          (hFext_d.differentiableAt (isOpen_ball.mem_nhds (hρ_sub (mem_ball.mp (hHρ_e v hv).1)).2.2.2)).continuousAt
        have hslit := (hρ_sub (mem_ball.mp (hHρ_e v hv).1)).2.2.1
        have hL_at : ContinuousAt L_fn (e v) :=
          continuousAt_const.mul ((ContinuousAt.comp (g := Complex.log) (f := fun q => F_ext q / F_ext 0)
            (Complex.differentiableAt_log hslit).continuousAt (hF_c.div_const _)
            |>.add continuousAt_const).div_const _)
        exact (hL_at.comp he_c).continuousWithinAt
      have hcl : IsClopen {v : H_ρ | ((|b|⁻¹ : ℝ) : ℂ) * (cayleyToH ξ (A v.1) - L_fn (e v.1)) = (k₀ : ℂ)} := by
        have hci : Continuous (fun v : H_ρ => ((|b|⁻¹ : ℝ) : ℂ) * (cayleyToH ξ (A v.1) - L_fn (e v.1))) :=
          continuousOn_iff_continuous_domRestrict.mp hcont_g
        refine ⟨isClosed_eq hci continuous_const, isOpen_iff_mem_nhds.mpr fun v hv => ?_⟩
        filter_upwards [hci.continuousAt.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
        obtain ⟨kw, hkw⟩ := hdiff_int w.1 w.2
        have hlt : ‖((kw - k₀ : ℤ) : ℂ)‖ < 1 / 2 := by
          rw [Int.cast_sub, ← hkw, ← show _ = (k₀ : ℂ) from hv]; simpa [mem_ball, dist_eq_norm] using hw
        rw [Complex.norm_intCast] at hlt
        have heq_k : kw = k₀ := by
          have : |(kw - k₀ : ℝ)| < 1 / 2 := by exact_mod_cast hlt
          have h1 : (kw - k₀ : ℤ) = 0 := by
            have := abs_lt.mp this; have h2 : -1 < kw - k₀ := by exact_mod_cast (by linarith : (-1 : ℝ) < kw - k₀)
            have h3 : kw - k₀ < 1 := by exact_mod_cast (by linarith : (kw - k₀ : ℝ) < 1)
            omega
          omega
        rw [hkw, heq_k]
      have : PreconnectedSpace H_ρ := isPreconnected_iff_preconnectedSpace.mp hHρ_conv.isPreconnected
      intro v hv
      have := hcl.eq_univ ⟨⟨v_t, hvt_H⟩, hk₀⟩ ▸ mem_univ (⟨v, hv⟩ : H_ρ)
      exact this
    let x_lim : ℂ := cayleyToU ξ (w_lim + ((k₀ : ℝ) * |b| : ℂ))
    have hx_lim_U : x_lim ∈ U := cayleyToU_mem_U hξ (by
      change 0 < (w_lim + ((k₀ : ℝ) * |b| : ℂ)).im; simpa using (show 0 < w_lim.im from hw_lim_UHP))
    apply hq_bdry x_lim hx_lim_U
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hL_adj_c : ContinuousAt (fun q => π (cayleyToU ξ (L_fn q + ((k₀ : ℝ) * |b| : ℂ)))) 0 := by
      have hcu : ContinuousAt (cayleyToU ξ) (w_lim + ((k₀ : ℝ) * |b| : ℂ)) :=
        (cayleyToU_diffOn ξ).differentiableAt (isOpen_UHP.mem_nhds (by
          change 0 < (w_lim + ((k₀ : ℝ) * |b| : ℂ)).im; simpa using (show 0 < w_lim.im from hw_lim_UHP))) |>.continuousAt
      have h1 : ContinuousAt (fun q => cayleyToU ξ (L_fn q + ((k₀ : ℝ) * |b| : ℂ))) 0 :=
        ContinuousAt.comp (g := cayleyToU ξ) (f := fun q => L_fn q + ((k₀ : ℝ) * |b| : ℂ))
          (by rwa [hL_0]) (hL_c0.add continuousAt_const)
      have hπc : ContinuousAt π (cayleyToU ξ (L_fn 0 + ((k₀ : ℝ) * |b| : ℂ))) := by
        rw [hL_0]; exact (hπ.diff.differentiableAt (isOpen_ball.mem_nhds hx_lim_U)).continuousAt
      exact ContinuousAt.comp (g := π) (f := fun q => cayleyToU ξ (L_fn q + ((k₀ : ℝ) * |b| : ℂ))) hπc h1
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hL_adj_c ε hε
    refine ⟨min δ (Real.exp (-2 * Real.pi * R_ρ)), lt_min hδ (Real.exp_pos _), fun q hq0 hq_lt => ?_⟩
    let v : ℂ := Complex.log q / (2 * Real.pi * Complex.I)
    have hev : e v = q := by dsimp only [e, v]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq0]
    have hv_H : v ∈ H_ρ := by
      have hnorm : ‖e v‖ = Real.exp (-2 * Real.pi * v.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v).re = -2 * Real.pi * v.im by
          simp [Complex.mul_re]]
      rw [hev] at hnorm
      have hq_exp : ‖q‖ < Real.exp (-2 * Real.pi * R_ρ) := by
        simpa [dist_zero_right] using hq_lt.trans_le (min_le_right _ _)
      rw [hnorm, Real.exp_lt_exp] at hq_exp
      change R_ρ < v.im; nlinarith [Real.pi_pos]
    have hAv : A v = cayleyToU ξ (L_fn q + ((k₀ : ℝ) * |b| : ℂ)) := by
      have hc := hconst_int v hv_H
      have := congrArg (fun z : ℂ => ((|b| : ℝ) : ℂ) * z) hc
      rw [← mul_assoc, show ((|b| : ℝ) : ℂ) * ((|b|⁻¹ : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr hb), Complex.ofReal_one], one_mul] at this
      have hcay_eq : cayleyToH ξ (A v) = L_fn q + ((k₀ : ℝ) * |b| : ℂ) := by
        rw [hev] at this; push_cast at this ⊢; linear_combination this
      rw [← hcay_eq, cayleyToU_cayleyToH hξ (hA_mem (hHρ_sub_UHP v hv_H))]
    have hq_eq : q_inv q = π (cayleyToU ξ (L_fn q + ((k₀ : ℝ) * |b| : ℂ))) := by
      rw [← hAv, hA_proj (hHρ_sub_UHP v hv_H), hev]
    rw [hq_eq]
    simpa [x_lim, hL_0] using hδ' (hq_lt.trans_le (min_le_left _ _))
  -- Since `F_ext 0 = 0`, Schwarz's lemma gives `‖F q‖ ≤ ‖q‖` for all `q ∈ ball 0 1 \ {0}`!
  have hF_sch : ∀ q ∈ ball (0 : ℂ) 1 \ {0}, ‖F q‖ ≤ ‖q‖ := fun q hq => by
    have := Complex.dist_le_dist_of_mapsTo_ball hFext_d
      (fun w hw => by rw [hF0_zero]; exact mem_closedBall_zero_iff.mpr (hFext_le w hw)) hq.1
    rw [hF0_zero, dist_zero_right, dist_zero_right] at this
    rwa [show F_ext q = F q from Function.update_of_ne hq.2 _ _] at this
  -- Evaluate at `q₀ = e v₀ = q_map (π x₀)` to get `log(1 / |q_map (π x₀)|) ≤ 2π * horoHeight ξ |b|⁻¹ x₀`!
  have hF_q₀ := hF_sch (q_map (π x₀)) hq₀
  rw [← hev₀, hF_norm v₀ hv₀, show A v₀ = x₀ by rw [hA_eq hv₀, hA₀]] at hF_q₀
  have hlog_le : -2 * Real.pi * horoHeight ξ |b|⁻¹ x₀ ≤ Real.log ‖q_map (π x₀)‖ := by
    rw [← Real.exp_le_exp, Real.exp_log (norm_pos_iff.mpr hq₀.2)]; rwa [hev₀] at hF_q₀
  have hineq : Real.log (1 / ‖q_map (π x₀)‖) ≤ 2 * Real.pi * horoHeight ξ |b|⁻¹ x₀ := by
    rw [one_div, Real.log_inv]; linarith
  -- Finally, show `IsPrimitiveCusp π ξ |b|⁻¹` using openness of `F_ext` at `0`!
  have hdeck_abs : IsDeck π (parabAut ξ |b|) := by
    by_cases hbp : 0 < b
    · simpa [abs_of_pos hbp] using hp_deck
    · push Not at hbp
      have hneg : |b| = -b := abs_of_nonpos hbp
      rw [hneg]
      obtain ⟨gi, hgi, hri', hli'⟩ := hp_deck.inv
      have heq : EqOn (parabAut ξ (-b)) gi U := fun x hx => by
        have h1 := hli' (parabAut ξ (-b) x) (parabAut_mem_U hξ (-b) hx)
        rw [parabAut_add hξ b (-b) hx, add_neg_cancel, parabAut_zero_param] at h1
        exact h1.symm
      exact ⟨hgi.1.congr heq, fun x hx => by rw [heq hx]; exact hgi.2.1 hx,
        fun x hx => by rw [heq hx]; exact hgi.2.2.1 x hx,
        parabAut ξ b, parabAut_diffOn hξ b, fun _ hx => parabAut_mem_U hξ b hx,
        fun x hx => by rw [parabAut_add hξ (-b) b hx, neg_add_cancel, parabAut_zero_param],
        fun x hx => by rw [parabAut_add hξ b (-b) hx, add_neg_cancel, parabAut_zero_param]⟩
  refine ⟨ξ, |b|⁻¹, ⟨hξ, inv_pos.mpr (abs_pos.mpr hb), by simpa using hdeck_abs, ?_⟩, hineq⟩
  · -- Openness of `F_ext` at `0` gives a horoball `{horoHeight ξ |b|⁻¹ x > R_0} ⊆ A (UHP)`.
    have hF_an : AnalyticAt ℂ F_ext 0 := (hFext_d.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
    have hopen_img : F_ext '' ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := by
      have hmap := hF_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hF_nonconst
      have hmem_map : F_ext '' ball (0 : ℂ) 1 ∈ Filter.map F_ext (𝓝 (0 : ℂ)) :=
        Filter.mem_map.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self one_pos))
          (subset_preimage_image F_ext _))
      rw [hF0_zero] at hmap
      exact hmap hmem_map
    obtain ⟨r_0, hr_0, hr_sub⟩ := Metric.mem_nhds_iff.mp hopen_img
    intro b' hb'
    let R_0 : ℝ := max (-Real.log r_0 / (2 * Real.pi)) 0 + 1
    let v_big : ℂ := Complex.I * (R_0 : ℂ)
    have hv_big : v_big ∈ UHP := by change 0 < v_big.im; simp [v_big]; linarith [le_max_right (-Real.log r_0 / (2 * Real.pi)) 0]
    let x_big : ℂ := A v_big
    have hx_big : x_big ∈ U := hA_mem hv_big
    let y_big : ℂ := parabAut ξ b' x_big
    have hy_big : y_big ∈ U := parabAut_mem_U hξ b' hx_big
    have hhy_eq : horoHeight ξ |b|⁻¹ y_big = horoHeight ξ |b|⁻¹ x_big := by
      dsimp only [y_big]
      rw [horoHeight_eq_mul_im_cayley hξ, horoHeight_eq_mul_im_cayley hξ,
        parabAut_eq_cayley hξ b' hx_big,
        cayleyToH_cayleyToU hξ (by change 0 < (cayleyToH ξ x_big + b').im; simpa using (show 0 < (cayleyToH ξ x_big).im from cayleyToH_mem_UHP hξ hx_big))]
      simp
    have hY_ge : R_0 ≤ horoHeight ξ |b|⁻¹ x_big := by
      have h1 := hF_sch (e v_big) (he_mem v_big hv_big)
      rw [hF_norm v_big hv_big] at h1
      have hnorm_e : ‖e v_big‖ = Real.exp (-2 * Real.pi * R_0) := by
        dsimp only [e, v_big]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * R_0)).re = -2 * Real.pi * R_0 by
          simp [Complex.mul_re]]
      rw [hnorm_e, Real.exp_le_exp] at h1
      nlinarith [Real.pi_pos]
    let z_y : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ y_big))
    have hzy_lt : ‖z_y‖ < r_0 := by
      dsimp only [z_y]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ y_big)).re =
          -2 * Real.pi * horoHeight ξ |b|⁻¹ y_big by
        rw [horoHeight_eq_mul_im_cayley hξ]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring]
      rw [hhy_eq, ← Real.exp_log hr_0, Real.exp_lt_exp]
      have hR : -Real.log r_0 / (2 * Real.pi) < R_0 := by dsimp only [R_0]; linarith [le_max_left (-Real.log r_0 / (2 * Real.pi)) 0]
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hR
      nlinarith [Real.pi_pos]
    obtain ⟨q_y, hqy_ball, hqy_eq⟩ := hr_sub (by simpa [mem_ball_zero_iff] using hzy_lt)
    have hqy_ne : q_y ≠ 0 := fun h0 => by
      rw [h0, hF0_zero] at hqy_eq; exact Complex.exp_ne_zero _ hqy_eq.symm
    let v_y : ℂ := Complex.log q_y / (2 * Real.pi * Complex.I)
    have he_vy : e v_y = q_y := by dsimp only [e, v_y]; rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hqy_ne]
    have hvy_UHP : v_y ∈ UHP := by
      have hnorm : ‖e v_y‖ = Real.exp (-2 * Real.pi * v_y.im) := by
        dsimp only [e]; rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * v_y).re = -2 * Real.pi * v_y.im by
          simp [Complex.mul_re]]
      rw [he_vy] at hnorm; have := Real.exp_lt_one_iff.mp (hnorm ▸ mem_ball_zero_iff.mp hqy_ball)
      change 0 < v_y.im; nlinarith [Real.pi_pos]
    have hF_vy : Complex.exp (2 * Real.pi * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v_y))) = z_y := by
      rw [show Complex.exp (2 * Real.pi * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v_y))) = F_per v_y from rfl,
        ← hF_eq v_y hvy_UHP, show Complex.exp (2 * Real.pi * Complex.I * v_y) = e v_y from rfl, he_vy]
      simpa [F_ext, hqy_ne] using hqy_eq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hF_vy
    have hdiff_y : cayleyToH ξ (A v_y) = cayleyToH ξ y_big + ((m : ℝ) * |b| : ℂ) := by
      have h1 := mul_left_cancel₀ h2piI (by linear_combination hm :
        2 * (Real.pi : ℂ) * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ (A v_y)) =
        2 * (Real.pi : ℂ) * Complex.I * (((|b|⁻¹ : ℝ) : ℂ) * cayleyToH ξ y_big + (m : ℤ)))
      have := congrArg (fun z : ℂ => ((|b| : ℝ) : ℂ) * z) h1
      rw [mul_add, ← mul_assoc, ← mul_assoc, show ((|b| : ℝ) : ℂ) * ((|b|⁻¹ : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr hb), Complex.ofReal_one],
        one_mul, one_mul, mul_comm ((|b| : ℝ) : ℂ) _] at this
      push_cast at this ⊢; exact this
    have hAvy_eq : A v_y = parabAut ξ ((m : ℝ) * |b|) y_big := by
      rw [parabAut_eq_cayley hξ _ hy_big, show (((m : ℝ) * |b| : ℝ) : ℂ) = ((m : ℝ) * |b| : ℂ) by push_cast; rfl,
        ← hdiff_y, cayleyToU_cayleyToH hξ (hA_mem hvy_UHP)]
    have hπ_vy : π (A v_y) = π (A v_big) := by
      have hm_deck : ∀ n : ℤ, π (parabAut ξ ((n : ℝ) * |b|) y_big) = π y_big := fun n => by
        have hiter : ∀ (k : ℕ) (z : ℂ), z ∈ U → π (parabAut ξ ((k : ℝ) * |b|) z) = π z := fun k => by
          induction k with
          | zero => intro z _; simp [parabAut_zero_param]
          | succ k ih =>
            intro z hz
            rw [show ((k + 1 : ℕ) : ℝ) * |b| = |b| + (k : ℝ) * |b| by push_cast; ring,
              ← parabAut_add hξ |b| ((k : ℝ) * |b|) hz,
              hdeck_abs.2.2.1 _ (parabAut_mem_U hξ _ hz), ih z hz]
        by_cases hn : 0 ≤ n
        · lift n to ℕ using hn; simpa using hiter n y_big hy_big
        · let k : ℕ := (-n).toNat
          have hk_eq : (k : ℝ) = -(n : ℝ) := by
            have : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have h2 : parabAut ξ ((k : ℝ) * |b|) (parabAut ξ ((n : ℝ) * |b|) y_big) = y_big := by
            rw [parabAut_add hξ _ _ hy_big, show (k : ℝ) * |b| + (n : ℝ) * |b| = 0 by rw [hk_eq]; ring,
              parabAut_zero_param]
          have h3 := hiter k (parabAut ξ ((n : ℝ) * |b|) y_big) (parabAut_mem_U hξ _ hy_big)
          rw [h2] at h3; exact h3.symm
      rw [hAvy_eq, hm_deck m]; exact hb'.2.2.1 x_big hx_big
    rw [hA_proj hvy_UHP, hA_proj hv_big] at hπ_vy
    have he_eq : e v_y = e v_big := by
      have := congrArg q_map hπ_vy
      rwa [hq_left _ (he_mem v_y hvy_UHP), hq_left _ (he_mem v_big hv_big)] at this
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he_eq
    have hvy_eq : v_y = v_big + (n : ℤ) := mul_left_cancel₀ h2piI (by linear_combination hn)
    have hA_shift : A v_y = parabAut ξ ((n : ℝ) * b) x_big := by
      rw [hvy_eq]
      have hiter : ∀ k : ℤ, A (v_big + (k : ℤ)) = parabAut ξ ((k : ℝ) * b) x_big := fun k => by
        induction k using Int.induction_on with
        | zero => simp [parabAut_zero_param, x_big]
        | succ j ih =>
          have hv_j : v_big + (j : ℂ) ∈ UHP := by
            change 0 < (v_big + (j : ℂ)).im; simpa using (show 0 < v_big.im from hv_big)
          rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ← add_assoc, hA_per _ hv_j,
            show A (v_big + (j : ℂ)) = parabAut ξ ((j : ℝ) * b) x_big by simpa using ih,
            hγ_parab _ (parabAut_mem_U hξ _ hx_big), parabAut_add hξ _ _ hx_big]
          congr 1; push_cast; ring
        | pred j ih =>
          have hv_j : v_big + ((-(j : ℤ) - 1 : ℤ) : ℂ) ∈ UHP := by
            change 0 < (v_big + ((-(j : ℤ) - 1 : ℤ) : ℂ)).im; simpa using (show 0 < v_big.im from hv_big)
          have h1 := hA_per (v_big + ((-(j : ℤ) - 1 : ℤ) : ℂ)) hv_j
          rw [show v_big + ((-(j : ℤ) - 1 : ℤ) : ℂ) + 1 = v_big + ((-(j : ℤ) : ℤ) : ℂ) by push_cast; ring,
            ih, hγ_parab _ (hA_mem hv_j)] at h1
          have h2 := congrArg (parabAut ξ (-b)) h1
          rw [parabAut_add hξ _ _ (hA_mem hv_j),
            neg_add_cancel, parabAut_zero_param, parabAut_add hξ _ _ hx_big] at h2
          rw [← h2]; congr 1; push_cast; ring
      exact hiter n
    have hfix_x : parabAut ξ (b' + (m : ℝ) * |b| - (n : ℝ) * b) x_big = x_big := by
      rw [show b' + (m : ℝ) * |b| - (n : ℝ) * b = (-(n : ℝ) * b) + ((m : ℝ) * |b| + b') by ring,
        ← parabAut_add hξ _ _ hx_big, ← parabAut_add hξ _ _ hx_big]
      have : parabAut ξ ((m : ℝ) * |b|) (parabAut ξ b' x_big) = parabAut ξ ((n : ℝ) * b) x_big := by
        rw [← hAvy_eq, hA_shift]
      rw [this, parabAut_add hξ _ _ hx_big, show -(n : ℝ) * b + (n : ℝ) * b = 0 by ring, parabAut_zero_param]
    have hzero_p : b' + (m : ℝ) * |b| - (n : ℝ) * b = 0 := by
      by_contra hne_p
      have := (parabAut_fixed_iff hξ hne_p (ball_subset_closedBall hx_big)).mp hfix_x
      have hlt := mem_ball_zero_iff.mp hx_big; rw [this, hξ] at hlt; exact lt_irrefl _ hlt
    refine ⟨if 0 < b then n - m else -n - m, ?_⟩
    split_ifs with hbp
    · rw [abs_of_pos hbp] at hzero_p ⊢; rw [inv_inv]; push_cast; linarith
    · rw [abs_of_nonpos (not_lt.mp hbp)] at hzero_p ⊢; rw [inv_inv]; push_cast; linarith

/-- **Lemma 6.1 (`eq:cusp-sep`, `eq:height-to-puncture`)**: Uniform cusp height bound,
horoball disjointness, separation (6.2), and puncture-distance control (6.3). -/
theorem horoball_bounds {S : Set ℂ} {π : ℂ → ℂ} {r_inj c c' : ℝ}
    (hπ : DiskFiberCover S π)
    (hr : 0 < r_inj) (hr_le : r_inj ≤ 1) (hinj : InjOn π (ball 0 r_inj))
    (hc : 0 < c) (hS_sep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 2 * c ≤ ‖s₁ - s₂‖)
    (hc' : 0 < c') (hS_bd : ∀ s ∈ S, ‖s‖ + c ≤ c') :
    let C_63 := max (Real.log (2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c)) (2 * Real.pi) + 1
    0 < C_63 ∧
    (∃ ξ h, IsPrimitiveCusp π ξ h) ∧
    (∀ ξ h, IsPrimitiveCusp π ξ h → h ≤ 1 / (2 * r_inj)) ∧
    (∀ ξ₁ h₁ ξ₂ h₂, IsPrimitiveCusp π ξ₁ h₁ → IsPrimitiveCusp π ξ₂ h₂ → ξ₁ ≠ ξ₂ →
      Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x} ∧
      2 * Real.sqrt (h₁ * h₂) ≤ ‖ξ₁ - ξ₂‖) ∧
    (∀ x ∈ U, BddAbove {y : ℝ | ∃ ξ h, IsPrimitiveCusp π ξ h ∧ y = horoHeight ξ h x}) ∧
    (∀ x ∈ U, Real.log (2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹) ≤
      C_63 * (1 + sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp π ξ h ∧ y = horoHeight ξ h x})) := by
  intro C_63
  have hC63_pos : 0 < C_63 := by
    dsimp only [C_63]; linarith [le_max_right (Real.log (2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c)) (2 * Real.pi), Real.pi_pos]
  have hC63_log : Real.log (2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c) ≤ C_63 := by
    dsimp only [C_63]; linarith [le_max_left (Real.log (2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c)) (2 * Real.pi)]
  have hC63_2pi : 2 * Real.pi ≤ C_63 := by
    dsimp only [C_63]; linarith [le_max_right (Real.log (2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c)) (2 * Real.pi)]
  -- Helper: `punctured_disk_lift` applied to `∞` (`‖y‖ > c'`).
  have hinf_lift : ∀ x ∈ U, c' < ‖π x‖ →
      ∃ ξ h, IsPrimitiveCusp π ξ h ∧ Real.log (‖π x‖ / c') ≤ 2 * Real.pi * horoHeight ξ h x := by
    intro x hx hgt
    have hy_mem : π x ∈ {y : ℂ | c' < ‖y‖} := hgt
    obtain ⟨ξ, h, hcusp, hineq⟩ := punctured_disk_lift hπ
      (q_inv := fun q => (c' : ℂ) / q) (q_map := fun y => (c' : ℂ) / y)
      (N := {y : ℂ | c' < ‖y‖})
      (fun y hy hs => by have := hS_bd y hs; linarith [show c' < ‖y‖ from hy])
      ((differentiableOn_const _).div differentiableOn_id (fun _ hq => hq.2))
      (fun q hq => by
        change c' < ‖(c' : ℂ) / q‖
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc'.le]
        exact (lt_div_iff₀ (norm_pos_iff.mpr hq.2)).mpr (by nlinarith [mem_ball_zero_iff.mp hq.1]))
      (fun q hq => by field_simp [Complex.ofReal_ne_zero.mpr hc'.ne', hq.2])
      (fun y hy => by
        have hyp : 0 < ‖y‖ := hc'.trans hy
        refine ⟨⟨mem_ball_zero_iff.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc'.le, div_lt_one hyp]; exact hy),
          div_ne_zero (Complex.ofReal_ne_zero.mpr hc'.ne') (norm_pos_iff.mp hyp)⟩,
          by field_simp [Complex.ofReal_ne_zero.mpr hc'.ne', norm_pos_iff.mp hyp]⟩)
      ⟨(1 / 2 : ℂ), ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩,
       (1 / 4 : ℂ), ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩,
       fun h => by
         have := congrArg (‖·‖) h
         simp [Complex.norm_real, Real.norm_of_nonneg hc'.le] at this; linarith⟩
      (fun w₀ _ hlim => by
        have h1 : Tendsto (fun q : ℂ => ‖(c' : ℂ) / q‖) (𝓝[≠] 0) (𝓝 ‖π w₀‖) := hlim.norm
        obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 1 one_pos
        let q : ℂ := ((min (δ / 2) (c' / (‖π w₀‖ + 2)) : ℝ) : ℂ)
        have hqp : 0 < min (δ / 2) (c' / (‖π w₀‖ + 2)) := lt_min (half_pos hδ) (by positivity)
        have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hqp.ne'
        have hq_lt : dist q 0 < δ := by
          rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hqp.le]
          linarith [min_le_left (δ / 2) (c' / (‖π w₀‖ + 2))]
        have hbad := hδ' hq0 hq_lt
        rw [Real.dist_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hc'.le,
          Complex.norm_real, Real.norm_of_nonneg hqp.le] at hbad
        have hge : ‖π w₀‖ + 2 ≤ c' / min (δ / 2) (c' / (‖π w₀‖ + 2)) := by
          rw [le_div_iff₀ hqp]
          have := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (c' / (‖π w₀‖ + 2))) (by positivity : 0 ≤ ‖π w₀‖ + 2)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        have := (abs_lt.mp hbad).2; linarith)
      hx hy_mem
    refine ⟨ξ, h, hcusp, ?_⟩
    have hnorm : 1 / ‖(c' : ℂ) / π x‖ = ‖π x‖ / c' := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc'.le, one_div_div]
    rwa [hnorm] at hineq
  -- Helper: `punctured_disk_lift` applied to a finite puncture `s ∈ S` (`0 < ‖y - s‖ < c`).
  have hfin_lift : ∀ s ∈ S, ∀ x ∈ U, ‖π x - s‖ < c →
      ∃ ξ h, IsPrimitiveCusp π ξ h ∧ Real.log (c / ‖π x - s‖) ≤ 2 * Real.pi * horoHeight ξ h x := by
    intro s hs x hx hlt
    have hne_s : π x - s ≠ 0 := sub_ne_zero.mpr (fun h => hπ.avoids x hx (h ▸ hs))
    obtain ⟨ξ, h, hcusp, hineq⟩ := punctured_disk_lift hπ
      (q_inv := fun q => s + (c : ℂ) * q) (q_map := fun y => (y - s) / (c : ℂ))
      (N := ball s c \ {s})
      (fun y ⟨hy1, hy0⟩ hs' => by
        have hsep := hS_sep y hs' s hs hy0
        have := mem_ball.mp hy1; rw [dist_eq_norm] at this; linarith)
      (differentiableOn_const s |>.add ((differentiableOn_const _).mul differentiableOn_id))
      (fun q ⟨hq1, hq0⟩ => ⟨by
        rw [mem_ball, dist_eq_norm, show s + (c : ℂ) * q - s = (c : ℂ) * q by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        have := mem_ball_zero_iff.mp hq1; nlinarith,
        fun h => hq0 (mul_eq_zero.mp (by rw [mem_singleton_iff] at h; linear_combination h : (c : ℂ) * q = 0)
          |>.resolve_left (Complex.ofReal_ne_zero.mpr hc.ne'))⟩)
      (fun q _ => by field_simp [Complex.ofReal_ne_zero.mpr hc.ne']; ring)
      (fun y ⟨hy1, hy0⟩ => ⟨⟨by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_lt_one hc]
        simpa [mem_ball, dist_eq_norm] using hy1,
        div_ne_zero (sub_ne_zero.mpr hy0) (Complex.ofReal_ne_zero.mpr hc.ne')⟩,
        by field_simp [Complex.ofReal_ne_zero.mpr hc.ne']; ring⟩)
      ⟨(1 / 2 : ℂ), ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩,
       (1 / 4 : ℂ), ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩,
       fun h => by
         have : (c : ℂ) * ((1 / 2 : ℂ) - 1 / 4) = 0 := by linear_combination h
         have hq := (mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
         norm_num at hq⟩
      (fun w₀ hw₀ hlim => by
        have h1 : Tendsto (fun q : ℂ => s + (c : ℂ) * q) (𝓝[≠] 0) (𝓝 s) := by
          have hc' : Continuous (fun q : ℂ => s + (c : ℂ) * q) := by fun_prop
          have ht := (hc'.continuousAt (x := (0 : ℂ))).continuousWithinAt (s := {0}ᶜ) |>.tendsto
          simpa using ht
        exact hπ.avoids w₀ hw₀ ((tendsto_nhds_unique hlim h1) ▸ hs))
      hx ⟨by simpa [mem_ball, dist_eq_norm] using hlt, sub_ne_zero.mp hne_s⟩
    refine ⟨ξ, h, hcusp, ?_⟩
    have hnorm : 1 / ‖(π x - s) / (c : ℂ)‖ = c / ‖π x - s‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, one_div_div]
    rwa [hnorm] at hineq
  -- Nonemptiness of primitive cusps: pick `y` with `‖y‖ = c' + 1`.
  have hne_cusp : ∃ ξ h, IsPrimitiveCusp π ξ h := by
    let y : ℂ := ((c' + 1 : ℝ) : ℂ)
    have hy_not : y ∉ S := fun hs => by
      have := hS_bd y hs
      rw [show ‖y‖ = c' + 1 by dsimp only [y]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]] at this
      linarith
    obtain ⟨x, hxU, hπx⟩ := hπ.onto hy_not
    obtain ⟨ξ, h, hcusp, _⟩ := hinf_lift x hxU (by
      rw [hπx]; dsimp only [y]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    exact ⟨ξ, h, hcusp⟩
  have hbdd : ∀ x ∈ U, BddAbove {y : ℝ | ∃ ξ h, IsPrimitiveCusp π ξ h ∧ y = horoHeight ξ h x} := by
    intro x hx
    refine ⟨(1 / (2 * r_inj)) * (1 - ‖x‖ ^ 2) / (1 - ‖x‖) ^ 2, ?_⟩
    rintro _ ⟨ξ, h, hcusp, rfl⟩
    have hh_le := hcusp.height_le hπ hr hr_le hinj
    have hdist_ge : 1 - ‖x‖ ≤ ‖ξ - x‖ := by
      have := norm_sub_norm_le ξ x; rwa [hcusp.1] at this
    have h1x : 0 < 1 - ‖x‖ := by linarith [mem_ball_zero_iff.mp hx]
    have hnum_nn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, mem_ball_zero_iff.mp hx]
    dsimp only [horoHeight]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hh_le hnum_nn)
      (pow_pos h1x 2) (pow_le_pow_left₀ h1x.le hdist_ge 2)
  have h63 : ∀ x ∈ U, Real.log (2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹) ≤
      C_63 * (1 + sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp π ξ h ∧ y = horoHeight ξ h x}) := by
    intro x hx
    let S_set := {y : ℝ | ∃ ξ h, IsPrimitiveCusp π ξ h ∧ y = horoHeight ξ h x}
    have hS_ne : S_set.Nonempty := by
      obtain ⟨ξ, h, hcusp⟩ := hne_cusp; exact ⟨horoHeight ξ h x, ξ, h, hcusp, rfl⟩
    have hS_nn : 0 ≤ sSup S_set := by
      obtain ⟨ξ, h, hcusp⟩ := hne_cusp
      exact (horoHeight_pos hcusp.1 hcusp.2.1 hx).le.trans (le_csSup (hbdd x hx) ⟨ξ, h, hcusp, rfl⟩)
    let M_base : ℝ := 2 + c' + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c
    have hsum_pos : 0 < 2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ := by
      have : 0 ≤ ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
      linarith [norm_nonneg (π x)]
    by_cases hinf : c' < ‖π x‖
    · -- Case 1: `‖π x‖ > c'`, so every `‖π x - s‖ ≥ c`.
      have hdist_all : ∀ s ∈ hπ.fin.toFinset, c ≤ ‖π x - s‖ := fun s hs => by
        have h1 := hS_bd s (hπ.fin.mem_toFinset.mp hs)
        have h2 := norm_sub_norm_le (π x) s; linarith
      have hsum_le : ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ (hπ.fin.toFinset.card : ℝ) / c := by
        calc _ ≤ ∑ _s ∈ hπ.fin.toFinset, c⁻¹ := Finset.sum_le_sum fun s hs => inv_anti₀ hc (hdist_all s hs)
          _ = (hπ.fin.toFinset.card : ℝ) / c := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hprod_le : 2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ M_base * (‖π x‖ / c') := by
        have hrat : 1 ≤ ‖π x‖ / c' := (one_le_div hc').mpr hinf.le
        have h1 : 2 + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ (2 + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c) * (‖π x‖ / c') := by
          have hcard : (hπ.fin.toFinset.card : ℝ) / c ≤ ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hc.le
          have hpos_r : 0 ≤ 2 + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c := by positivity
          calc 2 + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹
              ≤ 2 + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c := by linarith
            _ = (2 + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c) * 1 := (mul_one _).symm
            _ ≤ (2 + ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c) * (‖π x‖ / c') :=
                mul_le_mul_of_nonneg_left hrat hpos_r
        have h2 : ‖π x‖ = c' * (‖π x‖ / c') := by field_simp [hc'.ne']
        dsimp only [M_base]; linarith
      obtain ⟨ξ, h, hcusp, hineq⟩ := hinf_lift x hx hinf
      have hlog_M := Real.log_le_log hsum_pos hprod_le
      rw [Real.log_mul (by positivity : 0 < M_base).ne' (div_pos (hc'.trans hinf) hc').ne'] at hlog_M
      have hY_le : horoHeight ξ h x ≤ sSup S_set := le_csSup (hbdd x hx) ⟨ξ, h, hcusp, rfl⟩
      calc Real.log (2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹)
          ≤ Real.log M_base + Real.log (‖π x‖ / c') := hlog_M
        _ ≤ Real.log M_base + 2 * Real.pi * horoHeight ξ h x := by linarith
        _ ≤ C_63 + C_63 * sSup S_set := by nlinarith [Real.pi_pos, hC63_log, hC63_2pi, horoHeight_pos hcusp.1 hcusp.2.1 hx]
        _ = C_63 * (1 + sSup S_set) := by ring
    · push Not at hinf
      by_cases hfin_near : ∃ s₀ ∈ hπ.fin.toFinset, ‖π x - s₀‖ < c
      · -- Case 2: near a unique finite puncture `s₀ ∈ S`.
        obtain ⟨s₀, hs₀, hlt₀⟩ := hfin_near
        have hdist_other : ∀ s ∈ hπ.fin.toFinset, s ≠ s₀ → c ≤ ‖π x - s‖ := fun s hs hne => by
          have hsep := hS_sep s (hπ.fin.mem_toFinset.mp hs) s₀ (hπ.fin.mem_toFinset.mp hs₀) hne
          have htri := norm_add_le (s - π x) (π x - s₀); rw [sub_add_sub_cancel, norm_sub_rev s (π x)] at htri
          linarith
        have hsum_le : ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ ‖π x - s₀‖⁻¹ + (hπ.fin.toFinset.card : ℝ) / c := by
          rw [← Finset.add_sum_erase _ _ hs₀]
          have hrest : ∑ s ∈ hπ.fin.toFinset.erase s₀, ‖π x - s‖⁻¹ ≤ (hπ.fin.toFinset.card : ℝ) / c := by
            calc _ ≤ ∑ _s ∈ hπ.fin.toFinset.erase s₀, c⁻¹ :=
                  Finset.sum_le_sum fun s hs => inv_anti₀ hc (hdist_other s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs))
              _ = ((hπ.fin.toFinset.erase s₀).card : ℝ) / c := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
              _ ≤ (hπ.fin.toFinset.card : ℝ) / c :=
                  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hc.le
          linarith
        have hpos₀ : 0 < ‖π x - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hπ.avoids x hx (h ▸ hπ.fin.mem_toFinset.mp hs₀))
        have hprod_le : 2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ M_base * (c / ‖π x - s₀‖) := by
          have hrat : 1 ≤ c / ‖π x - s₀‖ := (one_le_div hpos₀).mpr hlt₀.le
          have h1 : ‖π x - s₀‖⁻¹ = c⁻¹ * (c / ‖π x - s₀‖) := by field_simp [hc.ne', hpos₀.ne']
          have h2 : c⁻¹ + (hπ.fin.toFinset.card : ℝ) / c = ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c := by
            push_cast; field_simp [hc.ne']; ring
          have hpos_bc : 0 ≤ 2 + c' := by positivity
          have hleft : 2 + ‖π x‖ ≤ (2 + c') * (c / ‖π x - s₀‖) := by
            calc 2 + ‖π x‖ ≤ 2 + c' := by linarith
              _ = (2 + c') * 1 := (mul_one _).symm
              _ ≤ (2 + c') * (c / ‖π x - s₀‖) := mul_le_mul_of_nonneg_left hrat hpos_bc
          have hright : ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ (((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c) * (c / ‖π x - s₀‖) := by
            have hrest' : (hπ.fin.toFinset.card : ℝ) / c ≤ ((hπ.fin.toFinset.card : ℝ) / c) * (c / ‖π x - s₀‖) :=
              le_mul_of_one_le_right (by positivity) hrat
            have : ‖π x - s₀‖⁻¹ + (hπ.fin.toFinset.card : ℝ) / c ≤
                (c⁻¹ + (hπ.fin.toFinset.card : ℝ) / c) * (c / ‖π x - s₀‖) := by
              rw [add_mul, ← h1]; linarith
            rw [h2] at this; linarith
          dsimp only [M_base]; rw [add_mul]; linarith
        obtain ⟨ξ, h, hcusp, hineq⟩ := hfin_lift s₀ (hπ.fin.mem_toFinset.mp hs₀) x hx hlt₀
        have hlog_M := Real.log_le_log hsum_pos hprod_le
        rw [Real.log_mul (by positivity : 0 < M_base).ne' (div_pos hc hpos₀).ne'] at hlog_M
        have hY_le : horoHeight ξ h x ≤ sSup S_set := le_csSup (hbdd x hx) ⟨ξ, h, hcusp, rfl⟩
        calc Real.log (2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹)
            ≤ Real.log M_base + Real.log (c / ‖π x - s₀‖) := hlog_M
          _ ≤ Real.log M_base + 2 * Real.pi * horoHeight ξ h x := by linarith
          _ ≤ C_63 + C_63 * sSup S_set := by nlinarith [Real.pi_pos, hC63_log, hC63_2pi, horoHeight_pos hcusp.1 hcusp.2.1 hx]
          _ = C_63 * (1 + sSup S_set) := by ring
      · -- Case 3: compact part (`‖π x‖ ≤ c'` and every `‖π x - s‖ ≥ c`).
        push Not at hfin_near
        have hsum_le : ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ (hπ.fin.toFinset.card : ℝ) / c := by
          calc _ ≤ ∑ _s ∈ hπ.fin.toFinset, c⁻¹ := Finset.sum_le_sum fun s hs => inv_anti₀ hc (hfin_near s hs)
            _ = (hπ.fin.toFinset.card : ℝ) / c := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        have hM_le : 2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹ ≤ M_base := by
          dsimp only [M_base]
          have : (hπ.fin.toFinset.card : ℝ) / c ≤ ((hπ.fin.toFinset.card + 1 : ℕ) : ℝ) / c :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hc.le
          linarith
        calc Real.log (2 + ‖π x‖ + ∑ s ∈ hπ.fin.toFinset, ‖π x - s‖⁻¹)
            ≤ Real.log M_base := Real.log_le_log hsum_pos hM_le
          _ ≤ C_63 := hC63_log
          _ ≤ C_63 * (1 + sSup S_set) := by nlinarith [hC63_pos, hS_nn]
  exact ⟨hC63_pos, hne_cusp, fun ξ h hcusp => hcusp.height_le hπ hr hr_le hinj,
    fun ξ₁ h₁ ξ₂ h₂ H₁ H₂ hne => H₁.disjoint_horoballs_and_sep hπ H₂ hne,
    hbdd, h63⟩

end Horoballs
