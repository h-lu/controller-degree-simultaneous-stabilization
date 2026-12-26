module

public import DegreeTools.BlaschkeProduct
public import DegreeTools.AnalyticDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Analytic division with degree control and exterior cancellation.
For a divisor P with all roots in the open disk, the reflected boundary
values of 1/P extend holomorphically, and those of the proper remainder
R/P extend with value zero at the origin. -/

@[expose] public section
noncomputable section
open Set Polynomial DiskIndex Metric
open scoped ComplexConjugate

namespace DiskBounds

variable {P : ℂ[X]} {x a : ℂ} {f : ℂ → ℂ}

theorem unit_inv_ne (hx : x ∈ T) : x ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero)

theorem one_sub_ne (ha : ‖a‖ < 1) (hx : x ∈ E) : 1 - x*a ≠ 0 := by
  simpa [kernel] using kernel_closed (x := conj a) (by simpa using ha) hx

def inverseFactor (a x : ℂ) := x / (1 - x*a)

theorem inverseFactor_diff (ha : ‖a‖ < 1) : DifferentiableOn ℂ (inverseFactor a) E :=
  differentiableOn_id.div ((differentiableOn_const _).sub (differentiableOn_id.mul_const a))
    (fun _ hx => one_sub_ne ha hx)

theorem inverseFactor_at (ha : ‖a‖ < 1) (hx : x ∈ T) :
    (x⁻¹-a) * inverseFactor a x = 1 := by
  have hn := one_sub_ne ha (sphere_subset_closedBall hx)
  have hx' := unit_inv_ne hx
  unfold inverseFactor
  field_simp

theorem exterior_division {P : ℂ[X]} {f : ℂ → ℂ} (hp : ∀ z : ℂ, 1 ≤ ‖z‖ → P.eval z ≠ 0)
    (hf : DifferentiableOn ℂ f E) :
    ∃ (R : ℂ[X]) (g u v : ℂ → ℂ), R.natDegree ≤ P.natDegree ∧
      DifferentiableOn ℂ g E ∧ DifferentiableOn ℂ u E ∧ DifferentiableOn ℂ v E ∧ v 0 = 0 ∧
      (∀ z ∈ E, f z = R.eval z + P.eval z * g z) ∧
      ∀ z ∈ T, P.eval z⁻¹ * u z = 1 ∧ P.eval z⁻¹ * v z = R.eval z⁻¹ := by
  by_cases hl : P.natDegree = 0
  · let c := P.coeff 0
    have he (z) : P.eval z = c := congrArg (eval z) (eq_C_of_natDegree_eq_zero hl) |>.trans eval_C
    have hn : c ≠ 0 := by rw [← he 1]; exact hp 1 (by simp)
    refine ⟨0,fun z => f z/c,fun _ => c⁻¹,fun _ => 0,by simp,hf.div_const _,
      differentiableOn_const _,differentiableOn_const _,rfl,fun z _ => ?_,fun z _ => ?_⟩
    · rw [he,eval_zero,zero_add,mul_div_cancel₀ _ hn]
    · simp [he,hn]
  have hP : P ≠ 0 := by rintro rfl; simp at hl
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (by rw [degree_eq_natDegree hP]; exact_mod_cast hl)
  have ha' : ‖a‖ < 1 := lt_of_not_ge (fun h => hp a h ha)
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr ha
  have hQ : Q ≠ 0 := fun h => hP (by rw [hq,h,mul_zero])
  have hdeg : P.natDegree = 1+Q.natDegree := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hQ,natDegree_X_sub_C]
  have hlt : Q.natDegree < P.natDegree := by omega
  have hq' (z : ℂ) (hz : 1 ≤ ‖z‖) : Q.eval z ≠ 0 := fun h =>
    hp z hz (by rw [hq,eval_mul,h,mul_zero])
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr ha'))).mpr hf
  obtain ⟨S,g,u,v,hs,hg,hu,hv,h0,he,hi⟩ := exterior_division hq' hd
  let U := fun z => inverseFactor a z * u z
  have hU : DifferentiableOn ℂ U E := (inverseFactor_diff ha').mul hu
  refine ⟨C (f a) + (X-C a)*S,g,U,fun z => f a * U z + v z,?_,hg,hU,
    (hU.const_mul _).add hv,by simp [U,inverseFactor,h0],fun z hz => ?_,fun z hz => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [natDegree_X_sub_C,hdeg]
    exact Nat.add_le_add_left hs _
  · have ht := sub_smul_dslope f a z
    rw [smul_eq_mul,he z hz] at ht
    rw [hq,eval_add,eval_C,eval_mul,eval_mul,eval_sub,eval_X,eval_C]
    linear_combination -ht
  · obtain ⟨h₁,h₂⟩ := hi _ hz
    have ht : P.eval z⁻¹ * U z = 1 := by
      rw [hq,eval_mul,eval_sub,eval_X,eval_C,show U z = inverseFactor a z * u z from rfl,mul_mul_mul_comm,
        inverseFactor_at ha' hz,h₁,one_mul]
    refine ⟨ht,?_⟩
    rw [mul_add,mul_left_comm,ht,mul_one,hq,eval_mul,mul_assoc,h₂,eval_add,eval_C,eval_mul]
termination_by P.natDegree

end DiskBounds
