module

public import DegreeTools.ExteriorDivision
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A polynomial interpolation inequality. The exterior term of the
proper remainder has mean zero after inversion. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Metric Real Set

namespace DiskBounds

variable {P Q : ℂ[X]} {N : ℕ} {f g v : ℂ → ℂ} {x z : ℂ}

theorem inv_unit (hz : z ∈ T) : z⁻¹ ∈ T := by
  simpa only [T,mem_sphere_zero_iff_norm,norm_inv,inv_eq_one] using hz

theorem cauchy_ne (hx : ‖x‖ < 1) (hz : z ∈ T) : z-x ≠ 0 :=
  sub_ne_zero.mpr fun he => by rw [← he,mem_sphere_zero_iff_norm.mp hz] at hx; exact lt_irrefl _ hx

theorem unit_dcc (hf : DifferentiableOn ℂ f E) :
    DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) := hf.diffContOnCl_ball (by rw [abs_one])

theorem mean_quotient (hg : DifferentiableOn ℂ g E) (hv : DifferentiableOn ℂ v E) (h0 : v 0 = 0)
    (hx : ‖x‖ < 1) (h : ∀ z ∈ T, ‖g z + v z⁻¹‖ ≤ 1) :
    ‖g x‖ ≤ 1/(1-‖x‖) := by
  let F := fun z => z/(z-x)*g z
  let G : ℂ → ℂ := fun z => v z / (1-z*x)
  have hg' : ContinuousOn F T :=
    (continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => cauchy_ne hx hz)).mul (hg.continuousOn.mono sphere_subset_closedBall)
  have hv' : DifferentiableOn ℂ G E :=
    hv.div ((differentiableOn_const _).sub (differentiableOn_id.mul_const x))
      (fun _ hz => one_sub_ne hx hz)
  have hv₁ : ContinuousOn (fun z => G z⁻¹) T :=
    hv'.continuousOn.comp (continuousOn_id.inv₀ (fun _ hz => unit_inv_ne hz))
      (fun _ hz => sphere_subset_closedBall (inv_unit hz))
  have hF : circleAverage F 0 1 = g x := by
    simpa only [sub_zero,smul_eq_mul] using
      (unit_dcc hg).circleAverage_smul_div (w := x) (by rwa [abs_one,mem_ball_zero_iff])
  have hG : circleAverage (fun z => G z⁻¹) 0 1 = 0 := by
    rw [circleAverage_zero_one_congr_inv,(unit_dcc hv').circleAverage]
    simp [G,h0]
  have he : circleAverage (fun z => F z + G z⁻¹) 0 1 = g x := by
    rw [circleAverage_fun_add (hg'.circleIntegrable zero_le_one) (hv₁.circleIntegrable zero_le_one),
      hF,hG,add_zero]
  rw [← he]
  refine norm_circleAverage_le_circleAverage_norm.trans
    (circleAverage_mono_on_of_le_circle ((hg'.add hv₁).norm.circleIntegrable zero_le_one) ?_)
  intro z hz
  rw [abs_one] at hz
  have hn := unit_inv_ne hz
  have hxz := cauchy_ne hx hz
  have hc : 1-z⁻¹*x ≠ 0 := one_sub_ne hx (sphere_subset_closedBall (inv_unit hz))
  have ha : F z + G z⁻¹ = z/(z-x)*(g z + v z⁻¹) := by
    unfold F G
    rw [mul_add]
    congr 1
    field_simp
  change ‖F z + G z⁻¹‖ ≤ _
  rw [ha,norm_mul,norm_div,mem_sphere_zero_iff_norm.mp hz]
  exact (mul_le_of_le_one_right (by positivity) (h _ hz)).trans
    (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hx)
      (by linarith [norm_sub_norm_le z x,mem_sphere_zero_iff_norm.mp hz]))

theorem BlaschkeData.interpolate (h : BlaschkeData P Q N)
    (hf : DifferentiableOn ℂ f E) (hb : ∀ z ∈ T, ‖f z‖ ≤ 1) :
    ∃ R : ℂ[X], R.natDegree ≤ N ∧ ∀ x : ℂ, ‖x‖ < 1 →
      ‖Q.eval x * f x - R.eval x‖ ≤ ‖P.eval x‖ * (1/(1-‖x‖)) := by
  obtain ⟨R,g,u,v,hR,hg,_,hv,h0,he,hi⟩ :=
    exterior_division h.zeros (Q.differentiable.differentiableOn.mul hf)
  have hh (z : ℂ) (hz : z ∈ T) : ‖g z + v z⁻¹‖ ≤ 1 := by
    have hz' := (hi _ (inv_unit hz)).2
    rw [inv_inv] at hz'
    have he' : Q.eval z * f z = R.eval z + P.eval z * g z := he z (sphere_subset_closedBall hz)
    have hp := norm_pos_iff.mpr (h.zeros _ (mem_sphere_zero_iff_norm.mp hz).ge)
    apply le_of_mul_le_mul_left _ hp
    rw [← norm_mul,mul_add,hz',add_comm,← he',norm_mul,h.unit _ hz,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ hz)
  refine ⟨R,hR.trans h.num_degree,fun x hx => ?_⟩
  have he' : Q.eval x * f x = R.eval x + P.eval x * g x :=
    he x (mem_closedBall_zero_iff.mpr hx.le)
  rw [he',add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left (mean_quotient hg hv h0 hx hh) (norm_nonneg _)

end DiskBounds
