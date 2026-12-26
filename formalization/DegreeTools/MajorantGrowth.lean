module

public import DegreeTools.DyadicGrowth
import Mathlib.Tactic.Linarith

/-! Positive harmonic majorants on disks approaching the unit circle
with logarithmic loss imply inverse-distance growth. -/

@[expose] public section
noncomputable section
open Metric Set InnerProductSpace

namespace DiskBounds

theorem polar_direction (z : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ (‖z‖ : ℂ)*ξ = z := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨z/‖z‖,?_,mul_div_cancel₀ _ (by exact_mod_cast hn)⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hn]

theorem ray_norm {r : ℝ} {ξ : ℂ} (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) :
    ‖(r:ℂ)*ξ‖ = r := by
  rw [norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

variable {F : ℂ → ℝ} {r A : ℝ}

def HasMajorants (F : ℂ → ℝ) (r A : ℝ) : Prop :=
  ∀ s : ℝ, r ≤ s → s < 1 → ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball 0 s) ∧
    ∀ z ∈ ball (0:ℂ) s, F z ≤ H z ∧ H z ≤ F z + A*Real.log (2/(1-s))

theorem HasMajorants.ray (h : HasMajorants F r A) (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < F z)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) (hrt : t ≤ 1-r) :
    F ((↑(1-t : ℝ) : ℂ)*ξ) ≤
      2*(1+4*t)*(F ((↑(1-2*t : ℝ) : ℂ)*ξ) + A*Real.log (2/t^2)) := by
  let s := 1-t^2
  have hs : s < 1 := sub_lt_self _ (by positivity)
  obtain ⟨H,hH,hb⟩ := h s (by unfold s; nlinarith) hs
  have hp' (z) (hz : z ∈ ball (0:ℂ) s) : 0 < H z :=
    (hp z (ball_subset_ball hs.le hz)).trans_le (hb z hz).1
  have hq : 0 ≤ 1-2*t := by linarith
  have hqr : 1-2*t ≤ 1-t := by linarith
  have hrs : 1-t < s := by unfold s; nlinarith
  have hl := harnack_ray hH hp' hξ hq hqr hrs
  rw [zero_add,zero_add] at hl
  have h₁ : (↑(1-t : ℝ) : ℂ)*ξ ∈ ball (0:ℂ) s :=
    mem_ball_zero_iff.mpr ((ray_norm (hq.trans hqr) hξ).trans_lt hrs)
  have h₂ : (↑(1-2*t : ℝ) : ℂ)*ξ ∈ ball (0:ℂ) s :=
    mem_ball_zero_iff.mpr ((ray_norm hq hξ).trans_lt (hqr.trans_lt hrs))
  have he : 1-s = t^2 := by unfold s; ring
  have hb' := (hb _ h₂).2
  rw [he] at hb'
  exact ((hb _ h₁).1.trans hl).trans
    (mul_le_mul (harnack_doubling_factor ht ht') hb' (hp' _ h₂).le (by positivity))

theorem HasMajorants.growth (h : HasMajorants F r A) (hr : r < 1) (ha : 0 ≤ A)
    (hc : ContinuousOn F (ball 0 1)) (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < F z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0:ℂ) 1, F z ≤ C/(1-‖z‖) := by
  let τ := min (1/8) (1-r)
  have hτ : 0 < τ := lt_min (by norm_num) (by linarith)
  have hτ' : τ ≤ 1/8 := min_le_left _ _
  have ht : closedBall (0:ℂ) (1-τ) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have he : ContinuousOn (fun z => credit A (1-‖z‖) (F z)) (closedBall 0 (1-τ)) := by
    have hf := hc.mono ht
    unfold credit
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).bddAbove_image he
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hz => ?_⟩
  obtain ⟨ξ,hξ,hzξ⟩ := polar_direction z
  have hz' := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  let f := fun t : ℝ => F ((↑(1-t : ℝ) : ℂ)*ξ)
  have h₁ (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ f t := by
    apply (hp _ _).le
    rw [mem_ball_zero_iff,ray_norm (sub_nonneg.mpr ht') hξ]
    linarith
  have h₂ (t : ℝ) (ht : τ ≤ t) (ht' : t ≤ 1) : credit A t (f t) ≤ M := by
    have hn := ray_norm (sub_nonneg.mpr ht') hξ
    have hx : (↑(1-t : ℝ) : ℂ)*ξ ∈ closedBall (0:ℂ) (1-τ) :=
      mem_closedBall_zero_iff.mpr (hn.trans_le (by linarith))
    have hi := hM (mem_image_of_mem _ hx)
    change credit A (1-‖(↑(1-t : ℝ) : ℂ)*ξ‖) (f t) ≤ M at hi
    rwa [hn,sub_sub_cancel] at hi
  have h₃ := credit_bound ha hτ' h₁ h₂
    (fun t ht ht' => h.ray hp hξ ht (ht'.le.trans hτ') (ht'.le.trans (min_le_right _ _)))
    (1-‖z‖) hz' (sub_le_self _ (norm_nonneg _))
  rw [le_div_iff₀ hz',mul_comm]
  simpa only [f,sub_sub_cancel,hzξ] using h₃.trans (le_max_right 1 M)

end DiskBounds
