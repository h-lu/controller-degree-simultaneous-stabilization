module

public import Boundary12.Rows
import Mathlib.Tactic.Linarith

/-! Quantitative estimates for the two distances on ordered representatives. -/

@[expose] public section
noncomputable section
open Metric DiskIndex Set
open scoped ComplexConjugate

namespace Boundary12

theorem length_nonneg (a : ℂ × ℂ) : 0 ≤ length₂ a := Real.sqrt_nonneg _

theorem length_sq (a : ℂ × ℂ) : length₂ a ^ 2 = ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem length_pos {a : ℂ × ℂ} (ha : a.1 ≠ 0 ∨ a.2 ≠ 0) : 0 < length₂ a := by
  apply Real.sqrt_pos_of_pos
  rcases ha with h|h <;> positivity

theorem first_le_length (a : ℂ × ℂ) : ‖a.1‖ ≤ length₂ a := by
  nlinarith [length_sq a, length_nonneg a, sq_nonneg ‖a.2‖]

theorem second_le_length (a : ℂ × ℂ) : ‖a.2‖ ≤ length₂ a := by
  nlinarith [length_sq a, length_nonneg a, sq_nonneg ‖a.1‖]

theorem length_le_sum (a : ℂ × ℂ) : length₂ a ≤ ‖a.1‖ + ‖a.2‖ := by
  nlinarith [length_sq a, norm_nonneg a.1, norm_nonneg a.2]

@[fun_prop] theorem length_cont : Continuous length₂ := by
  unfold length₂
  fun_prop

theorem Admissible.length_pos {e : ℝ} {v : Row} (hv : Admissible e v)
    {z : ℂ} (hz : z ∈ E) : 0 < length₂ (v z) := Boundary12.length_pos (hv.nonzero hz)

def gram (v w : ℂ × ℂ) := w.1 * conj v.1 + w.2 * conj v.2

theorem gram_self (a : ℂ × ℂ) : gram a a = ((length₂ a ^ 2 : ℝ) : ℂ) := by
  simp [gram, Complex.mul_conj, length_sq, Complex.normSq_eq_norm_sq]

theorem gram_det (a b : ℂ × ℂ) :
    ‖gram a b‖^2 + ‖det a b‖^2 = (length₂ a * length₂ b)^2 := by
  rw [mul_pow, length_sq, length_sq]
  simp only [Complex.sq_norm, Complex.normSq_apply, gram, det, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem gram_le (a b : ℂ × ℂ) : ‖gram a b‖ ≤ length₂ a * length₂ b := by
  have h := mul_nonneg (length_nonneg a) (length_nonneg b)
  nlinarith [gram_det a b, sq_nonneg ‖det a b‖]

theorem det_le (a b : ℂ × ℂ) : ‖det a b‖ ≤ length₂ a * length₂ b := by
  have h := mul_nonneg (length_nonneg a) (length_nonneg b)
  nlinarith [gram_det a b, sq_nonneg ‖gram a b‖]

theorem gram_cont {s : Set ℂ} {v w : Row} (hv : ContinuousOn v s) (hw : ContinuousOn w s) :
    ContinuousOn (pairing v w) s := by
  unfold pairing
  exact (hw.fst.mul (continuous_star.comp_continuousOn hv.fst)).add
    (hw.snd.mul (continuous_star.comp_continuousOn hv.snd))

theorem factor_le_of_bound {v w : Row} {b : ℝ}
    (h : ∀ z ∈ E, length₂ (w z - v z) ≤ b) : factorDist v w ≤ b := by
  let : Nonempty {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  exact ciSup_le (fun z => h _ (mem_closedBall_zero_iff.mpr z.2))

theorem length_le_factor {v w : Row} (hv : ContinuousOn v E) (hw : ContinuousOn w E)
    {z : ℂ} (hz : z ∈ E) : length₂ (w z - v z) ≤ factorDist v w := by
  have hc : ContinuousOn (fun z => length₂ (w z - v z)) E :=
    length_cont.comp_continuousOn (hw.sub hv)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).bddAbove_image hc
  let f := fun z : {z : ℂ // ‖z‖ ≤ 1} => length₂ (w z - v z)
  have h : BddAbove (range f) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hB (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr z.2))
  exact le_ciSup h ⟨z, mem_closedBall_zero_iff.mp hz⟩

theorem gap_le_of_bound {v w : Row} {b : ℝ} (ht : PassesGapTest v w)
    (h : ∀ z ∈ T, ‖det (v z) (w z)‖ / (length₂ (v z) * length₂ (w z)) ≤ b) :
    gap v w ≤ b := by
  let : Nonempty {z : ℂ // ‖z‖ = 1} := ⟨1, by simp⟩
  rw [gap, ite_eq_left ht]
  exact ciSup_le (fun z => h _ (mem_sphere_zero_iff_norm.mpr z.2))

theorem gap_test {v w : Row} (h : gap v w < 1) : PassesGapTest v w := by
  by_contra ht
  rw [gap, ite_eq_right ht] at h
  exact lt_irrefl _ h

theorem gap_bound {e : ℝ} {v w : Row} (hv : Admissible e v) (hw : Admissible e w)
    (ht : PassesGapTest v w) {z : ℂ} (hz : z ∈ T) :
    ‖det (v z) (w z)‖ ≤ gap v w * (length₂ (v z) * length₂ (w z)) := by
  let f := fun ζ : {z : ℂ // ‖z‖ = 1} =>
    ‖det (v ζ) (w ζ)‖ / (length₂ (v ζ) * length₂ (w ζ))
  have h : BddAbove (range f) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,rfl⟩
    have ha := sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr a.2)
    exact (div_le_one (mul_pos (hv.length_pos ha) (hw.length_pos ha))).mpr (det_le _ _)
  have ha := sphere_subset_closedBall hz
  rw [gap, ite_eq_left ht, ← div_le_iff₀ (mul_pos (hv.length_pos ha) (hw.length_pos ha))]
  exact le_ciSup h ⟨z, mem_sphere_zero_iff_norm.mp hz⟩

theorem gap_nonneg {e : ℝ} {v w : Row} (hv : Admissible e v) (hw : Admissible e w) :
    0 ≤ gap v w := by
  rcases lt_or_ge (gap v w) 1 with h|h
  · have hz : (1 : ℂ) ∈ T := by simp [T]
    have ha := sphere_subset_closedBall hz
    exact nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (gap_bound hv hw (gap_test h) hz))
      (mul_pos (hv.length_pos ha) (hw.length_pos ha))
  · exact zero_le_one.trans h

theorem det_le_gap_gram {e : ℝ} {v w : Row} (hv : Admissible e v) (hw : Admissible e w)
    (hg : gap v w < 1/2) {z : ℂ} (hz : z ∈ T) :
    ‖det (v z) (w z)‖ ≤ 2 * gap v w * ‖pairing v w z‖ := by
  have hb := gap_bound hv hw (gap_test (by linarith)) hz
  have hn := mul_nonneg (length_nonneg (v z)) (length_nonneg (w z))
  have hc := hb.trans (mul_le_mul_of_nonneg_right hg.le hn)
  have he : length₂ (v z) * length₂ (w z) ≤ 2 * ‖gram (v z) (w z)‖ := by
    nlinarith [gram_det (v z) (w z), norm_nonneg (gram (v z) (w z)),
      norm_nonneg (det (v z) (w z))]
  refine hb.trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (gap_nonneg hv hw)

theorem dist_le_max {p : ℕ} (d : Row → Row → ℝ) (V W : Fin p → Row) (i : Fin p) :
    d (V i) (W i) ≤ maxDist d V W :=
  le_ciSup ((Set.finite_range (fun i => d (V i) (W i))).bddAbove) i

theorem max_le_bound {p : ℕ} [NeZero p] {d : Row → Row → ℝ} {V W : Fin p → Row} {b : ℝ}
    (h : ∀ i, d (V i) (W i) ≤ b) : maxDist d V W ≤ b := ciSup_le h

end Boundary12
