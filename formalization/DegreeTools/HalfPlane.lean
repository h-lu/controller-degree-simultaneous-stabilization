/-
Adapted from Haibo Lu, critical-excitation-ratio, dd34b02e, Apache-2.0.
Selected declarations from Sample, Cayley and Harnack with narrower imports.
See sources/Excitation.LICENSE and REUSE.md.
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
open scoped ComplexConjugate
namespace Excitation

abbrev disk := closedBall (0 : ℂ) 1
def toHalf (freq : ℂ) := (1 + freq) / (1 - freq)
def toDisk (point : ℂ) := (point - 1) / (point + 1)

variable {point freq pole param : ℂ} {root : ℝ}

theorem norm_add_one_sq (point : ℂ) : ‖point + 1‖ ^ 2 = ‖point‖ ^ 2 + 1 + 2 * point.re := by
  simp [Complex.sq_norm, Complex.normSq_add]

theorem norm_sub_one_sq (point : ℂ) : ‖point - 1‖ ^ 2 = ‖point‖ ^ 2 + 1 - 2 * point.re := by
  simp [Complex.sq_norm, Complex.normSq_sub]

theorem norm_one_add_sq (point : ℂ) : ‖1 + point‖ ^ 2 = 1 + 2 * point.re + ‖point‖ ^ 2 := by
  rw [add_comm, norm_add_one_sq]
  ring

theorem norm_one_sub_sq (point : ℂ) : ‖1 - point‖ ^ 2 = 1 - 2 * point.re + ‖point‖ ^ 2 := by
  rw [norm_sub_rev, norm_sub_one_sq]
  ring

theorem norm_one_add_ge (hp : 0 ≤ point.re) : 1 ≤ ‖1 + point‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [hp]

theorem one_plus_ne (hp : 0 ≤ point.re) : 1 + point ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (norm_one_add_ge hp))

theorem plus_one_ne (hp : 0 ≤ point.re) : point + 1 ≠ 0 := add_comm point 1 ▸ one_plus_ne hp

theorem toDisk_mem (hp : 0 ≤ point.re) : toDisk point ∈ disk := by
  rw [mem_closedBall_zero_iff, toDisk, norm_div, div_le_iff₀ (norm_pos_iff.mpr (plus_one_ne hp)),
    one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sub_one_sq, norm_add_one_sq]; linarith)

theorem toDisk_back (nz : 1 - freq ≠ 0) : toDisk (toHalf freq) = freq := by
  have normer : toHalf freq + 1 = 2 / (1 - freq) := by
    unfold toHalf
    field_simp
    ring
  rw [toDisk, normer, toHalf]
  field_simp
  ring

theorem toHalf_back (hp : 0 ≤ point.re) : toHalf (toDisk point) = point := by
  have nz := plus_one_ne hp
  have normer : 1 - toDisk point = 2 / (point + 1) := by
    unfold toDisk
    field_simp
    ring
  rw [toHalf, normer, toDisk]
  field_simp
  ring

theorem toHalf_re (freq : ℂ) :
    (toHalf freq).re = (1 - ‖freq‖ ^ 2) / ‖1 - freq‖ ^ 2 := by
  rw [toHalf, Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem toHalf_pos (inside : ‖freq‖ < 1) : 0 < (toHalf freq).re := by
  have nz : 1 - freq ≠ 0 := by
    intro eq
    rw [← sub_eq_zero.mp eq, norm_one] at inside
    exact lt_irrefl _ inside
  rw [toHalf_re]
  exact div_pos (by nlinarith [norm_nonneg freq]) (pow_pos (norm_pos_iff.mpr nz) _)

abbrev rightOpen := {point : ℂ | 0 < point.re}

theorem half_sum_ne {left right : ℂ} (hl : 0 < left.re) (hr : 0 < right.re) :
    left + conj right ≠ 0 := by
  intro zero
  have eq := congrArg Complex.re zero
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at eq
  linarith

theorem half_sum_le {left right : ℂ} (hl : 0 < left.re) (hr : 0 < right.re) :
    ‖(left - right) / (left + conj right)‖ ≤ 1 := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (half_sum_ne hl hr)), one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add, Complex.normSq_conj,
    starRingEnd_self_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem harnack_bound {test : ℂ → ℂ} (diff : DifferentiableOn ℂ test rightOpen)
    (pos : ∀ point ∈ rightOpen, 0 < (test point).re) {radius : ℝ} (large : 1 ≤ radius) :
    (test radius).re ≤ radius * (test 1).re := by
  have rad : 0 ≤ (radius : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have diskNorm : ‖toDisk radius‖ = (radius - 1) / (radius + 1) := by
    rw [toDisk, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr large),
      Real.norm_of_nonneg (by linarith)]
  have inside : ‖toDisk radius‖ < 1 := by
    rw [diskNorm, div_lt_iff₀ (by linarith : 0 < radius + 1)]
    linarith
  let value := test 1
  let trial := fun freq => (test (toHalf freq) - value) / (test (toHalf freq) + conj value)
  have base : 0 < value.re := pos 1 (by simp [rightOpen])
  have map : MapsTo toHalf (ball 0 1) rightOpen :=
    fun _ member => toHalf_pos (mem_ball_zero_iff.mp member)
  have unit (freq : ℂ) (member : freq ∈ ball 0 1) : 1 - freq ≠ 0 := by
    intro eq
    have small := mem_ball_zero_iff.mp member
    rw [← sub_eq_zero.mp eq, norm_one] at small
    exact lt_irrefl _ small
  have half : DifferentiableOn ℂ toHalf (ball 0 1) :=
    DifferentiableOn.div (by fun_prop) (by fun_prop) unit
  have composed := diff.comp half map
  have analytic : DifferentiableOn ℂ trial (ball 0 1) :=
    (composed.sub (differentiableOn_const value)).div
      (composed.add (differentiableOn_const (conj value)))
      (fun _ member => half_sum_ne (pos _ (map member)) base)
  have maps : MapsTo trial (ball 0 1) disk :=
    fun _ member => mem_closedBall_zero_iff.mpr (half_sum_le (pos _ (map member)) base)
  have small := Complex.norm_le_norm_of_mapsTo_ball analytic maps
    (by simp [trial, toHalf, value]) inside
  simp only [trial, toHalf_back rad, diskNorm] at small
  have realpos := pos radius (show 0 < (radius : ℂ).re by rw [Complex.ofReal_re]; linarith)
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (half_sum_ne realpos base))
    (show 0 < radius + 1 by linarith)] at small
  have ident : test radius + conj value = test radius - value + (2 * value.re : ℝ) := by
    apply Complex.ext <;> simp <;> ring
  have le := norm_add_le (test radius - value) ((2 * value.re : ℝ) : ℂ)
  rw [← ident, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at le
  have lower := Complex.re_le_norm (test radius - value)
  rw [Complex.sub_re] at lower
  change (test radius).re ≤ radius * value.re
  nlinarith [small.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr large))]

theorem half_factor_slit {param point : ℂ} (hp : 0 < point.re) (hs : 0 ≤ param.re) :
    1 + param * point ∈ Complex.slitPlane := by
  have pos : 0 < ((1 + param * point) * conj point).re := by
    rw [add_mul, one_mul, mul_assoc, Complex.mul_conj, Complex.add_re, Complex.conj_re,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hs (Complex.normSq_nonneg _))
  rw [Complex.mem_slitPlane_iff]
  by_cases eq : (1 + param * point).im = 0
  · left
    rw [Complex.mul_re, eq, zero_mul, sub_zero, Complex.conj_re] at pos
    exact pos_of_mul_pos_left pos hp.le
  · exact Or.inr eq

theorem half_log_diff {param : ℂ} (hs : 0 ≤ param.re) :
    DifferentiableOn ℂ (fun point => Complex.log (1 + param * point)) rightOpen :=
  DifferentiableOn.clog (by fun_prop) (fun _ hp => half_factor_slit hp hs)

end Excitation
