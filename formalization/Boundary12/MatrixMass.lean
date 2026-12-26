module

public import Boundary12.Residues
public import DegreeTools.PoissonDefect
import Mathlib.Tactic.Linarith

/-! Comparing logarithmic masses before and after a two-row matrix.
The loss depends on the determinant only on the outer circle. -/

@[expose] public section
noncomputable section
open DiskBounds Set Metric DiskIndex Polynomial

namespace Boundary12

def sqSize (a : ℂ × ℂ) : ℝ := ‖a.1‖^2 + ‖a.2‖^2

theorem sqSize_nonneg (a : ℂ × ℂ) : 0 ≤ sqSize a := by unfold sqSize; positivity

theorem sqSize_cont : Continuous sqSize := by unfold sqSize; fun_prop

theorem product_sq (a b : ℂ × ℂ) :
    ‖product a b‖^2 ≤ sqSize a * sqSize b := by
  have h : product a b = det a (-b.2,b.1) := by simp [product,det,sub_eq_add_neg]
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (det_le _ _) 2).trans ?_
  rw [mul_pow,length_sq,length_sq]
  simp [sqSize,add_comm]

theorem matrix_upper (a b u : ℂ × ℂ) :
    ‖product a u‖^2 + ‖product b u‖^2 ≤ (sqSize a + sqSize b) * sqSize u := by
  rw [add_mul]
  exact add_le_add (product_sq _ _) (product_sq _ _)

theorem matrix_lower (a b u : ℂ × ℂ) :
    ‖det a b‖^2 * sqSize u ≤ (sqSize a + sqSize b) *
      (‖product a u‖^2 + ‖product b u‖^2) := by
  have h := matrix_upper (b.2,-a.2) (-b.1,a.1) (product a u,product b u)
  have he : product (b.2,-a.2) (product a u,product b u) = det a b * u.1 := by
    unfold product det; ring
  have hf : product (-b.1,a.1) (product a u,product b u) = det a b * u.2 := by
    unfold product det; ring
  rw [he,hf,norm_mul,norm_mul,mul_pow,mul_pow] at h
  simp only [sqSize,norm_neg] at h ⊢
  linarith

theorem matrix_size (a b : Row) (ha : Continuous a) (hb : Continuous b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ E, sqSize (a z) + sqSize (b z) ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image
    ((sqSize_cont.comp ha).add (sqSize_cont.comp hb)).continuousOn
  exact ⟨max 1 M,le_max_left _ _,fun z hz =>
    (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

def output (a u : Row) := fun z => product (a z) (u z)

theorem column_regular {u : Row} (hd : DifferentiableOn ℂ u D)
    (h : ∀ z ∈ D, u z ≠ 0) : Regular (fun z => (u z).1) (fun z => (u z).2) := by
  refine ⟨hd.fst,hd.snd,fun z hz => ?_⟩
  by_contra! hn
  exact h z hz (Prod.ext hn.1 hn.2)

theorem output_log_upper {a b u : Row} {z : ℂ}
    (ho : Regular (output a u) (output b u)) (hz : z ∈ D)
    {M : ℝ} (hm : 1 ≤ M) (h : sqSize (a z) + sqSize (b z) ≤ M) :
    Real.log (mass (output a u) (output b u) z) ≤ Real.log M + Real.log (sqSize (u z)) := by
  have h' : mass (output a u) (output b u) z ≤ M * sqSize (u z) :=
    (matrix_upper _ _ _).trans (mul_le_mul_of_nonneg_right h (sqSize_nonneg _))
  have hn := (ho.pos hz).trans_le h'
  have hM := zero_lt_one.trans_le hm
  rw [← Real.log_mul hM.ne' (pos_of_mul_pos_right hn hM.le).ne']
  exact Real.log_le_log (ho.pos hz) h'

theorem output_log_lower {a b u : Row} {z : ℂ}
    (ho : Regular (output a u) (output b u)) (hz : z ∈ D)
    (hdet : det (a z) (b z) ≠ 0)
    {M : ℝ} (hm : 1 ≤ M) (h : sqSize (a z) + sqSize (b z) ≤ M) :
    Real.log (sqSize (u z)) - Real.log (mass (output a u) (output b u) z) ≤
      Real.log M - 2 * Real.log ‖det (a z) (b z)‖ := by
  have hp := ho.pos hz
  have hl : ‖det (a z) (b z)‖^2 * sqSize (u z) ≤ M * mass (output a u) (output b u) z :=
    (matrix_lower _ _ _).trans (mul_le_mul_of_nonneg_right h hp.le)
  have hu : 0 < sqSize (u z) := pos_of_mul_pos_right (hp.trans_le (matrix_upper _ _ _))
    (add_nonneg (sqSize_nonneg _) (sqSize_nonneg _))
  have ht := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) hu.ne',Real.log_pow,
    Real.log_mul (zero_lt_one.trans_le hm).ne' hp.ne'] at ht
  push_cast at ht
  linarith

end Boundary12
