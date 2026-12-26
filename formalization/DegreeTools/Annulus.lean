module

public import DegreeTools.RationalArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Step 3 of §7.2, with an explicit constant. The good angles need not
be independent of the radius, and no measurable choice is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Polynomial
open scoped Real ENNReal

namespace ControllerArea

/-- For each depth in (h,2h), at least half of the circle has speed ≥ c/depth. -/
def FastOnAnnulus (v : ℂ → ℝ) (h c : ℝ) : Prop :=
  ∀ d ∈ Ioo h (2*h), ∃ S : Set ℝ, S ⊆ Ioo (-π) π ∧ ENNReal.ofReal π ≤ volume S ∧
    ∀ t ∈ S, c / d ≤ v (Complex.polarCoord.symm (1 - d, t))

private theorem polar_measurable : Measurable (fun x => Complex.polarCoord.symm x) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

/-- Integrate first along angles. A positive lower bound on the area
survives even when the measurable good arcs change with every circle. -/
theorem polar_lower {v : ℂ → ℝ} (hv : Measurable v) {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hsmall : h ≤ 1/4) (hfast : FastOnAnnulus v h c) :
    ENNReal.ofReal (c ^ 2 / (8 * h) * π) ≤ ∫⁻ z, ENNReal.ofReal (v z ^ 2) := by
  let L := 1 / 2 * (c / (2 * h)) ^ 2
  let F := fun x : ℝ × ℝ => ENNReal.ofReal x.1 *
    ENNReal.ofReal (v (Complex.polarCoord.symm x) ^ 2)
  have hf : Measurable F := measurable_fst.ennreal_ofReal.mul
    (((hv.comp polar_measurable).pow_const 2).ennreal_ofReal)
  have heq : (∫⁻ z, ENNReal.ofReal (v z ^ 2)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π, F (r,t) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    exact setLIntegral_prod F hf.aemeasurable
  rw [heq]
  let I := Ioo (1 - 2 * h) (1 - h)
  have hi : I ⊆ Ioi 0 := by
    intro x hx
    exact show 0 < x by linarith [hx.1]
  have hi' : volume I = ENNReal.ofReal h := by
    rw [show I = Ioo _ _ from rfl, Real.volume_Ioo]
    congr 1
    ring
  calc
    _ = ∫⁻ _r in I, ENNReal.ofReal L * ENNReal.ofReal π := by
      have hL : 0 ≤ L := by unfold L; positivity
      rw [setLIntegral_const, hi', ← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_mul (mul_nonneg hL Real.pi_pos.le)]
      congr 1
      unfold L
      field_simp
      ring
    _ ≤ ∫⁻ r in I, ∫⁻ t in Ioo (-π) π, F (r,t) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have hd : 1 - r ∈ Ioo h (2 * h) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      obtain ⟨S,hS,hvol,hval⟩ := hfast (1 - r) hd
      calc
        _ ≤ ENNReal.ofReal L * volume S := mul_le_mul_right hvol _
        _ = ∫⁻ _t in S, ENNReal.ofReal L := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in S, F (r,t) := by
          refine setLIntegral_mono (hf.comp (measurable_const.prodMk measurable_id)) ?_
          intro t ht
          have hv' := hval t ht
          rw [sub_sub_cancel] at hv'
          have hb := (div_le_div_of_nonneg_left hc.le (by linarith [hd.1]) hd.2.le).trans hv'
          have hr' : 1/2 ≤ r := by linarith [hr.1]
          dsimp [F]
          rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ r)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul hr' (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg _) (by linarith))
        _ ≤ _ := lintegral_mono_set hS
    _ ≤ _ := lintegral_mono_set hi

theorem degree_of_fast {Q P : ℂ[X]} {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hsmall : h ≤ 1/4)
    (hfast : FastOnAnnulus (speed Q P) h c) :
    c ^ 2 / (8 * h) ≤ (max Q.natDegree P.natDegree : ℕ) := by
  have harea := (polar_lower (measurable_speed Q P) hc hh hsmall hfast).trans
    (spherical_area_le Q P)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at harea
  exact le_of_mul_le_mul_right harea Real.pi_pos

end ControllerArea
