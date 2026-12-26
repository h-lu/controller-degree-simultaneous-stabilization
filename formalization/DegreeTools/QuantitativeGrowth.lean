module

public import DegreeTools.MajorantGrowth
import Mathlib.Tactic.Linarith

/-! Replace the compact part of the inverse-distance estimate by a
Harnack bound from the origin at a fixed intermediate radius. -/

@[expose] public section
noncomputable section
open Metric Set InnerProductSpace

namespace DiskBounds

variable {F : ℂ → ℝ} {A B : ℝ}

theorem HasMajorants.inner (h : HasMajorants F (1/2) A) (ha : 0 ≤ A)
    (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < F z) (hb : F 0 ≤ B) {z : ℂ} (hz : ‖z‖ ≤ 7/8) :
    F z ≤ 32*(B+32*A) := by
  obtain ⟨H,hH,hh⟩ := h (15/16) (by norm_num) (by norm_num)
  have hh' (w) (hw : w ∈ ball (0:ℂ) (15/16)) : 0 < H w :=
    (hp w (ball_subset_ball (by norm_num : (15:ℝ)/16 ≤ 1) hw)).trans_le (hh _ hw).1
  have hm : (0:ℂ) ∈ ball (0:ℂ) (15/16) := mem_ball_self (by norm_num)
  have he : ‖z‖ < 15/16 := by linarith
  obtain ⟨ξ,hξ,hzξ⟩ := polar_direction z
  have hr := harnack_ray hH hh' hξ le_rfl (norm_nonneg _) he
  rw [zero_add,hzξ,Complex.ofReal_zero,zero_mul,zero_add] at hr
  have hi : (15/16+‖z‖)*(15/16-0)/((15/16-‖z‖)*(15/16+0)) ≤ 32 := by
    rw [div_le_iff₀ (by have := sub_pos.mpr he; positivity)]
    linarith
  have ht := (hh 0 hm).2
  norm_num at ht
  refine ((hh _ (mem_ball_zero_iff.mpr he)).1.trans hr).trans
    ((mul_le_mul_of_nonneg_right hi (hh' _ hm).le).trans ?_)
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num : (0:ℝ) ≤ 32)) ha
  linarith

theorem HasMajorants.from_zero (h : HasMajorants F (1/2) A) (ha : 0 ≤ A)
    (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < F z) (hb : F 0 ≤ B) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    F z ≤ (9*(32*(B+32*A))+192*A)/(1-‖z‖) := by
  obtain ⟨ξ,hξ,hzξ⟩ := polar_direction z
  have hz' := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  let f := fun t : ℝ => F ((↑(1-t : ℝ) : ℂ)*ξ)
  have h₁ (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ f t := by
    apply (hp _ _).le
    rw [mem_ball_zero_iff,ray_norm (sub_nonneg.mpr ht') hξ]
    linarith
  have h₂ (t : ℝ) (ht : 1/8 ≤ t) (ht' : t ≤ 1) :
      credit A t (f t) ≤ 9*(32*(B+32*A))+192*A := by
    have hn := ray_norm (sub_nonneg.mpr ht') hξ
    have he : f t ≤ 32*(B+32*A) := h.inner ha hp hb (hn.trans_le (by linarith))
    have hs : Real.sqrt t ≤ 1 := by
      exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by linarith⟩
    exact add_le_add (mul_le_mul (by nlinarith : t*(1+8*t) ≤ 9) he
      (h₁ _ (by linarith) ht') (by norm_num))
      (mul_le_of_le_one_right (by positivity) hs)
  have h₃ := credit_bound ha le_rfl h₁ h₂
    (fun t ht ht' => h.ray hp hξ ht ht'.le (by linarith))
    (1-‖z‖) hz' (sub_le_self _ (norm_nonneg _))
  rw [le_div_iff₀ hz',mul_comm]
  simpa only [f,sub_sub_cancel,hzξ] using h₃

end DiskBounds
