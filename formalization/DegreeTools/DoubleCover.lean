module

public import DegreeTools.FiberDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A based two-sheeted disk map. Its only critical value is b².
The inverse at an arbitrary chosen point lifts any disk map omitting
that value. -/

@[expose] public section
noncomputable section
open DiskBounds Metric Set DiskIndex
open scoped ComplexConjugate

namespace Fiber

def double (b z : ℂ) := swap (b^2) ((swap b z)^2)

variable {b x : ℂ}

theorem sq_open (hb : b ∈ U) : b^2 ∈ U := by
  rw [mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hb) (by decide)

theorem open_of_sq (hb : b^2 ∈ U) : b ∈ U := by
  rw [mem_ball_zero_iff,norm_pow] at hb
  rw [mem_ball_zero_iff]
  nlinarith

theorem sq_closed (hb : b ∈ E) : b^2 ∈ E := by
  rw [mem_closedBall_zero_iff,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hb)

theorem double_open (hb : b ∈ U) (hx : x ∈ U) : double b x ∈ U :=
  swap_open (sq_open hb) (sq_open (swap_open hb hx))

theorem double_closed (hb : b ∈ U) (hx : x ∈ E) : double b x ∈ E :=
  swap_closed (sq_open hb) (sq_closed (swap_closed hb hx))

theorem double_zero (b : ℂ) : double b 0 = 0 := by
  rw [double,swap_zero,swap_self]

theorem double_diff (hb : b ∈ U) : DifferentiableOn ℂ (double b) U :=
  swap_comp (sq_open hb) ((swap_diff hb).pow 2) (fun _ hx => sq_open (swap_open hb hx))

theorem swap_d0 (hb : b ∈ U) : HasDerivAt (swap b) (-(depth b:ℂ)) 0 := by
  have h := swap_deriv hb (mem_ball_self one_pos)
  rw [zero_mul,sub_zero,one_pow,div_one,← neg_sub,← show kernel b b = 1-b*conj b from rfl,
    kernel_center] at h
  exact h

theorem swap_db (hb : b ∈ U) : HasDerivAt (swap b) (-(depth b:ℂ)⁻¹) b := by
  have h := swap_deriv hb hb
  have he : ((depth b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (depth_pos hb).ne'
  rw [← neg_sub,← show kernel b b = 1-b*conj b from rfl,kernel_center] at h
  convert h using 1
  field_simp

theorem double_ratio (hb : b ∈ U) : ‖deriv (double b) 0‖ = 2*‖b‖/(1+‖b‖^2) := by
  have h := (swap_d0 hb).pow 2
  rw [swap_zero] at h
  have hx := swap_db (sq_open hb)
  rw [show b^2 = (swap b ^ 2) 0 by rw [Pi.pow_apply,swap_zero]] at hx
  have he := hx.comp 0 h
  rw [Pi.pow_apply,swap_zero] at he
  change HasDerivAt (double b) _ 0 at he
  rw [he.deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,norm_mul,norm_neg,norm_inv,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg (depth_pos hb).le,
    Real.norm_of_nonneg (depth_pos (sq_open hb)).le]
  have he' : depth (b^2) = depth b * (1+‖b‖^2) := by
    unfold depth
    rw [norm_pow]
    ring
  rw [he']
  have := depth_pos hb
  field_simp

theorem double_bound (hb : b ∈ U) {r : ℝ} (hr : r < 1) (h : ‖b^2‖ ≤ r) :
    ‖deriv (double b) 0‖ ≤ 1-(1-r)^2/8 := by
  have hx := mem_ball_zero_iff.mp hb
  rw [norm_pow] at h
  rw [double_ratio hb,div_le_iff₀ (by positivity)]
  have h1 : (1-r)^2 ≤ 4*(1-‖b‖)^2 := by
    have hm : 1-r ≤ 2*(1-‖b‖) := by nlinarith [sq_nonneg (1-‖b‖)]
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ 1-r) (by linarith : 0 ≤ 2*(1-‖b‖)) |>.mpr hm]
  nlinarith [mul_le_mul_of_nonneg_right (show 1+‖b‖^2 ≤ 2 by linarith) (sq_nonneg (1-r))]

theorem sqrt_at {f : ℂ → ℂ} {c z y : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hn : ∀ w ∈ ball c R, f w ≠ 0)
    (hz : z ∈ ball c R) (hy : y^2 = f z) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ g z = y ∧ ∀ w ∈ ball c R, g w ^ 2 = f w := by
  obtain ⟨g,hg,he⟩ := sqrt_lift hR hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hz).trans hy.symm) with h|h
  · exact ⟨g,hg,h,he⟩
  exact ⟨-g,hg.neg,by simp [h],fun w hw => by simp [he w hw]⟩

theorem double_lift (hb : b ∈ U) {f : ℂ → ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hm : MapsTo f (ball c R) U)
    (hn : ∀ w ∈ ball c R, f w ≠ b^2)
    (hz : z ∈ ball c R) (hx : x ∈ U) (he : double b x = f z) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧ MapsTo g (ball c R) U ∧ g z = x ∧
      ∀ w ∈ ball c R, double b (g w) = f w := by
  have ht := sq_open hb
  have hq : (swap b x)^2 = swap (b^2) (f z) := by
    rw [← he,double,swap_twice ht (ball_subset_closedBall (sq_open (swap_open hb hx)))]
  obtain ⟨g,hg,hg',h⟩ := sqrt_at hR (swap_comp ht hf hm)
    (fun w hw => swap_ne ht (hm hw) (hn w hw)) hz hq
  have hgu : MapsTo g (ball c R) U := fun w hw => open_of_sq
    (by rw [h w hw]; exact swap_open ht (hm hw))
  exact ⟨fun w => swap b (g w),swap_comp hb hg hgu,fun _ hw => swap_open hb (hgu hw),
    by dsimp; rw [hg',swap_twice hb (ball_subset_closedBall hx)],fun w hw => by
      rw [double,swap_twice hb (ball_subset_closedBall (hgu hw)),h w hw,
        swap_twice ht (ball_subset_closedBall (hm hw))]⟩

end Fiber
