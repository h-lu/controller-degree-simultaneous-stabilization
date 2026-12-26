module

public import DegreeTools.BlaschkeProduct
public import DegreeTools.LogLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Disk involutions and their complexified parameters. The second
coefficient is kept independent in the algebraic identities for later
holomorphic motion of the branch points. -/

@[expose] public section
noncomputable section
open DiskBounds Metric Set DiskIndex
open scoped ComplexConjugate

namespace Fiber

abbrev U := ball (0:ℂ) 1

def flipAt (a b z : ℂ) := (a-z)/(1-z*b)
def swap (a : ℂ) := flipAt a (conj a)

variable {a b x y : ℂ}

theorem flip_den (hab : 1-a*b ≠ 0) (hx : 1-x*b ≠ 0) :
    1 - flipAt a b x * b ≠ 0 := by
  have he : 1 - flipAt a b x * b = (1-a*b)/(1-x*b) := by
    unfold flipAt
    field_simp
    ring
  rw [he]
  exact div_ne_zero hab hx

theorem flip_twice (hab : 1-a*b ≠ 0) (hx : 1-x*b ≠ 0) :
    flipAt a b (flipAt a b x) = x := by
  change (a-flipAt a b x)/(1-flipAt a b x*b) = x
  rw [div_eq_iff (flip_den hab hx)]
  unfold flipAt
  field_simp
  ring

theorem flip_pair (hab : 1-a*b ≠ 0) (hx : 1-x*b ≠ 0) (hy : 1-y*a ≠ 0) :
    flipAt a b x * flipAt b a y = 1 ↔ x*y = 1 := by
  have hh : (a-x)*(b-y)-(1-x*b)*(1-y*a) = (1-a*b)*(x*y-1) := by ring
  unfold flipAt
  rw [div_mul_div_comm,div_eq_one_iff_eq (mul_ne_zero hx hy),
    ← sub_eq_zero,hh,mul_eq_zero,or_iff_right hab,sub_eq_zero]

theorem swap_den (ha : a ∈ U) (hx : x ∈ E) : 1-x*conj a ≠ 0 :=
  kernel_closed (mem_ball_zero_iff.mp ha) hx

theorem swap_zero (a : ℂ) : swap a 0 = a := by simp [swap,flipAt]
theorem swap_self (a : ℂ) : swap a a = 0 := by simp [swap,flipAt]

theorem swap_twice (ha : a ∈ U) (hx : x ∈ E) : swap a (swap a x) = x :=
  flip_twice (swap_den ha (ball_subset_closedBall ha)) (swap_den ha hx)

theorem swap_ne (ha : a ∈ U) (hx : x ∈ U) (h : x ≠ a) : swap a x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.symm) (kernel_ne ha hx)

theorem swap_open (ha : a ∈ U) (hx : x ∈ U) : swap a x ∈ U := by
  rw [mem_ball_zero_iff,swap,flipAt,norm_div,norm_sub_rev,
    div_lt_one (norm_pos_iff.mpr (swap_den ha (ball_subset_closedBall hx)))]
  change ‖x-a‖ < ‖kernel a x‖
  nlinarith [depth_mul a x,mul_pos (depth_pos hx) (depth_pos ha),norm_nonneg (kernel a x)]

theorem swap_boundary (ha : a ∈ U) (hx : x ∈ T) : swap a x ∈ T := by
  have hd : depth x = 0 := by simp [depth,mem_sphere_zero_iff_norm.mp hx]
  have he := depth_mul a x
  rw [hd,zero_mul] at he
  have he' : ‖x-a‖ = ‖kernel a x‖ := by nlinarith [norm_nonneg (x-a),norm_nonneg (kernel a x)]
  rw [mem_sphere_zero_iff_norm,swap,flipAt,norm_div,norm_sub_rev,he']
  exact div_self (norm_ne_zero_iff.mpr (swap_den ha (sphere_subset_closedBall hx)))

theorem swap_closed (ha : a ∈ U) (hx : x ∈ E) : swap a x ∈ E := by
  rcases (mem_closedBall.mp hx).lt_or_eq with h|h
  · exact ball_subset_closedBall (swap_open ha (mem_ball.mpr h))
  exact sphere_subset_closedBall (swap_boundary ha (mem_sphere.mpr h))

theorem swap_deriv (ha : a ∈ U) (hx : x ∈ U) :
    HasDerivAt (swap a) ((a * conj a-1)/(1-x*conj a)^2) x := by
  have he := ((hasDerivAt_id' x).const_sub a).div
    (((hasDerivAt_id' x).mul_const (conj a)).const_sub 1) (swap_den ha (ball_subset_closedBall hx))
  convert he using 1
  · rfl
  ring

theorem swap_diff (ha : a ∈ U) : DifferentiableOn ℂ (swap a) U :=
  fun _ hx => (swap_deriv ha hx).differentiableAt.differentiableWithinAt

theorem swap_comp (ha : a ∈ U) {X : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f X)
    (h : MapsTo f X U) : DifferentiableOn ℂ (fun x => swap a (f x)) X :=
  (swap_diff ha).comp hf h

end Fiber
