module

public import Boundary12.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Attainment of any positive finite feasible supremum by dilation.
The auxiliary point e/R is used only to choose proper representatives. -/

@[expose] public section
noncomputable section
open Polynomial Metric Set DiskIndex Filter
open scoped ComplexConjugate ENNReal Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e R r : ℝ}

def dilate (V : Fin p → PairR) (R : ℝ) : Fin p → PairR :=
  fun i => ((V i).1.comp (C R * X),(V i).2.comp (C R * X))

theorem rows_dilate (V : Fin p → PairR) (R : ℝ) : rows (dilate V R) = radial V R := by
  funext i z
  simp [rows,values,dilate,radial,atC,eval₂_comp,eval₂_mul]

theorem radial_dilate (V : Fin p → PairR) (R r : ℝ) :
    radial (dilate V R) r = radial V (R*r) := by
  funext i z
  change rows (dilate V R) i (r*z) = _
  rw [rows_dilate]
  simp [radial,mul_assoc]

theorem dilate_twice (V : Fin p → PairR) (R r : ℝ) :
    dilate (dilate V R) r = dilate V (R*r) := by
  funext i
  simp [dilate,comp_assoc,mul_comp,mul_assoc]

theorem dilate_inverse (V : Fin p → PairR) (h : R ≠ 0) :
    dilate (dilate V R) R⁻¹ = V := by
  rw [dilate_twice,mul_inv_cancel₀ h]
  funext i
  simp [dilate]

theorem ProperRows.dilate (hv : ProperRows e V) (h : R ≠ 0) :
    ProperRows (e/R) (Boundary12.dilate V R) := by
  intro i
  refine ⟨(hv i).1.map (compRingHom (C R * X)),?_⟩
  simpa [Boundary12.dilate,eval_comp,eval_mul,mul_div_cancel₀ _ h] using (hv i).2

theorem DistinctPlants.dilate (hd : DistinctPlants V) (h : R ≠ 0) :
    DistinctPlants (Boundary12.dilate V R) := by
  intro i j hij he
  apply hd i j hij
  have h' := congrArg (compRingHom (C R⁻¹ * X)) he
  rw [map_sub,map_mul,map_mul,map_zero] at h'
  generalize hv : Boundary12.dilate V R = W at h'
  have hw : Boundary12.dilate W R⁻¹ = V := hv ▸ dilate_inverse V h
  rw [← hw]
  exact h'

theorem Feasible.dilate (hf : Feasible V (R*r)) (hR : 0 < R) :
    Feasible (Boundary12.dilate V R) r := by
  obtain ⟨u,hd,hu⟩ := hf
  have ht : MapsTo (fun z : ℂ => (R:ℂ)*z) {z | ‖z‖ < r} {z | ‖z‖ < R*r} := by
    intro z hz
    change ‖(R:ℂ)*z‖ < R*r
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left hz hR
  refine ⟨fun z => u (R*z),hd.comp (by fun_prop) ht,fun z hz => ?_⟩
  obtain ⟨hs,hn⟩ := hu _ (ht hz)
  refine ⟨?_,fun i => ?_⟩
  · simpa only [map_mul,Complex.conj_ofReal] using hs
  · change product (rows (Boundary12.dilate V R) i z) _ ≠ 0
    rw [rows_dilate]
    exact hn i

theorem feasible_dilate_iff (hR : 0 < R) : Feasible (dilate V R) r ↔ Feasible V (R*r) := by
  refine ⟨fun hf => ?_,fun hf => hf.dilate hR⟩
  have h' : Feasible (dilate V R) (R⁻¹ * (R*r)) := by rwa [inv_mul_cancel_left₀ hR.ne']
  simpa only [dilate_inverse V hR.ne'] using h'.dilate (inv_pos.mpr hR)

/-- No separation hypothesis on the limiting circle. -/
theorem feasible_closed (hp : 3 ≤ p) (hv : ProperRows e V) (hd : DistinctPlants V)
    (hR : 0 < R) (h : ∀ r : ℝ, 0 < r → r < R → Feasible V r) : Feasible V R := by
  have : NeZero p := ⟨by omega⟩
  rw [← mul_one R,← feasible_dilate_iff hR]
  have hv' := hv.dilate hR.ne'
  refine feasible_of_factor_approx hp hv' (hd.dilate hR.ne') ?_
  obtain ⟨C,hC,hb⟩ := radial_estimates hv'
  intro ε hε
  have hm : ∀ᶠ r : ℝ in 𝓝[<] 1, C*(1-r) < ε :=
    (show Continuous (fun r : ℝ => C*(1-r)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hε : C*(1-1) < ε))
  obtain ⟨r,⟨ha,hf,_⟩,hb',hr,hr'⟩ := (hb.and (hm.and
    (((lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin)))).exists
  refine ⟨_,⟨ha,?_⟩,hf.trans_lt hb'⟩
  rw [radial_dilate]
  have hpos := mul_pos hR hr
  obtain ⟨s,hs,hs'⟩ := exists_between (mul_lt_of_lt_one_right hR hr')
  exact (h s (hpos.trans hs) hs').radial_works hpos hs _

theorem feasible_iff_le_radius (hp : 3 ≤ p) (hv : ProperRows e V) (hd : DistinctPlants V)
    (hR : 0 < R) : Feasible V R ↔ ENNReal.ofReal R ≤ radius V := by
  refine ⟨fun h => h.radius_ge hR,fun h => feasible_closed hp hv hd hR ?_⟩
  intro r _ hr
  obtain ⟨s,hs,hf⟩ := below_radius ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hr |>.trans_le h)
  exact hf.mono hs.le

end Boundary12
