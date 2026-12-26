module

public import DegreeTools.EdgeStart
public import Boundary12.Unpaired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real contacts. Only the sign test for a row that actually meets
the distinguished row at the endpoint is needed. -/

@[expose] public section
noncomputable section
open Polynomial Filter Set Boundary12
open scoped Topology ComplexConjugate

namespace EdgeShift

variable {P : ℝ[X]} {q x : ℝ}

theorem radial_sign (hq : 0 < q) (hp : ∀ z : ℂ, ‖z‖ < q → atC P z ≠ 0)
    (hx : |x| = q) {t : ℝ} (ht : t ∈ Ico 0 1) : 0 < P.eval 0 * P.eval (t*x) := by
  have hn (r : ℝ) (hr : r ∈ Icc 0 t) : P.eval (r*x) ≠ 0 := by
    have hs : ‖((r*x:ℝ):ℂ)‖ < q := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hx,abs_of_nonneg hr.1]
      exact mul_lt_of_lt_one_left hq (hr.2.trans_lt ht.2)
    exact fun he => hp _ hs (by rw [atC_real,he,Complex.ofReal_zero])
  let f := fun r => P.eval 0 * P.eval (r*x)
  have hc : Continuous f := continuous_const.mul (P.continuous.comp (continuous_id.mul_const _))
  have hn' : P.eval 0 ≠ 0 := by simpa using hn 0 (left_mem_Icc.mpr ht.1)
  have h₀ : 0 < f 0 := by simpa [f] using mul_self_pos.mpr hn'
  by_contra! he
  obtain ⟨r,hr,he'⟩ := intermediate_value_Icc' ht.1 hc.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨he,h₀.le⟩)
  exact mul_ne_zero hn' (hn r hr) he'

theorem ray_facet (hx : x ≠ 0) (t : ℝ) :
    facet (x:ℂ) ((t*x:ℝ):ℂ) = ((1-t:ℝ):ℂ) := by
  rw [facet,Complex.ofReal_mul,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hx)]
  simp

theorem sign_quotient {r u v : ℝ} (hu : 0 < r*u) (hv : 0 < r*v) : 0 < u/v := by
  have hr : r ≠ 0 := left_ne_zero_of_mul hu.ne'
  rw [← mul_div_mul_left u v hr]
  exact div_pos hu hv

theorem endpoint_phase (hq : 0 < q) (hp : ∀ z : ℂ, ‖z‖ < q → atC P z ≠ 0)
    (hx : |x| = q) {m : ℕ} {d : ℂ → ℂ} (hd : Continuous d) (hn : d x ≠ 0)
    (hf : ∀ z, atC P z = facet (x:ℂ) z ^ m * d z)
    {w : ℝ} (hw : 0 < P.eval 0 * w) : OffRay (-(w:ℂ)/d x) := by
  have hx' : x ≠ 0 := abs_pos.mp (hx ▸ hq)
  have hne : -(w:ℂ)/d x ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hw.ne'))) hn
  let F := fun t : ℝ => -(w:ℂ)/d ((t*x:ℝ):ℂ)
  have hc : ContinuousAt F 1 := by
    unfold F
    exact continuousAt_const.div (hd.continuousAt.comp (by fun_prop)) (by simpa using hn)
  have hlim : Tendsto F (𝓝[<] 1) (𝓝 (-(w:ℂ)/d x)) := by
    simpa only [F,one_mul] using (hc.continuousWithinAt (s := Iio 1)).tendsto
  have he : (-(w:ℂ)/d x).re ≤ 0 := by
    apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    have hpos : 0 < (1-t)^m := pow_pos (sub_pos.mpr ht) _
    have hτ := hf ((t*x:ℝ):ℂ)
    rw [atC_real,ray_facet hx',← Complex.ofReal_pow] at hτ
    have hδ : d ((t*x:ℝ):ℂ) = ((P.eval (t*x)/(1-t)^m:ℝ):ℂ) := by
      rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne'),mul_comm,← hτ]
    have hh := sign_quotient hw (v := P.eval (t*x)/(1-t)^m)
      (by rw [← mul_div_assoc]; exact div_pos (radial_sign hq hp hx ⟨le_of_lt ht',ht⟩) hpos)
    change (-(w:ℂ)/d ((t*x:ℝ):ℂ)).re ≤ 0
    rw [hδ,neg_div,← Complex.ofReal_div,Complex.neg_re,Complex.ofReal_re]
    exact neg_nonpos.mpr hh.le
  rcases he.eq_or_lt with h|h
  · exact Or.inr fun hi => hne (Complex.ext h hi)
  exact Or.inl h

end EdgeShift
