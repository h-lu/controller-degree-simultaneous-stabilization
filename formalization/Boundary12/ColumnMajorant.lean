module

public import Boundary12.AuxiliaryPair
public import Boundary12.PolynomialLoss
import Mathlib.Tactic.Linarith

/-! A majorant for an arbitrary feasible column. The estimates here
are for a fixed disk. Only the comparison on its outer circles needs a
lower bound on the auxiliary determinant. -/

@[expose] public section
noncomputable section
open Polynomial DiskBounds Set Metric DiskIndex OAI.CrouzeixHilbert.Conformal

namespace Boundary12

theorem polynomial_log_collar {P : ℝ[X]} (hp : P ≠ 0) :
    ∃ r C : ℝ, 1/2 ≤ r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 →
      atC P z ≠ 0 ∧ -Real.log ‖atC P z‖ ≤ C * Real.log (2/(1-‖z‖)) := by
  let Q := P.map (algebraMap ℝ ℂ)
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hp
  obtain ⟨r,_,hr,h⟩ := eval_lower_annulus hQ
  let C := |Real.log ‖Q.leadingCoeff‖| + Q.natDegree
  refine ⟨max (1/2) r,C,le_max_left _ _,max_lt (by norm_num) hr,by unfold C; positivity,
    fun z hz hz' => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := max_le_iff.mp hz
  have h₁ := leading_loss Q (sub_pos.mpr hz') (by linarith : 1-‖z‖ ≤ 1/2) hQ le_rfl
  have h₂ : 1 ≤ Real.exp (C * Real.log (2/(1-‖z‖))) * ‖atC P z‖ := by
    rw [atC_map]
    exact h₁.trans (mul_le_mul_of_nonneg_left (h z hz₂ hz'.le) (Real.exp_pos _).le)
  have h₃ := pos_of_mul_pos_right (zero_lt_one.trans_le h₂) (Real.exp_pos _).le
  have h₄ := Real.log_le_log zero_lt_one h₂
  rw [Real.log_one,Real.log_mul (Real.exp_pos _).ne' h₃.ne',Real.log_exp] at h₄
  exact ⟨norm_pos_iff.mp h₃,by linarith⟩

theorem log_depth_loss {s : ℝ} (hs : 1/2 ≤ s) (hs' : s < 1) :
    -Real.log (1-s^2) ≤ Real.log (2/(1-s)) := by
  have h := Real.log_le_log (sub_pos.mpr hs') (show 1-s ≤ 1-s^2 by nlinarith)
  rw [Real.log_div two_ne_zero (sub_pos.mpr hs').ne']
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

def logSize (u : Row) := fun z => Real.log (sqSize (u z))

variable {p : ℕ} {V : Fin p → PairR} {u : Row}

theorem regular_of_output {a : Row} (hu : DifferentiableOn ℂ u D)
    (hn : ∀ z ∈ D, product (a z) (u z) ≠ 0) :
    Regular (fun z => (u z).1) (fun z => (u z).2) := by
  apply column_regular hu
  intro z hz he
  exact hn z hz (by rw [he]; simp [product])

theorem column_majorant (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hu : DifferentiableOn ℂ u D) (hn : ∀ i, ∀ z ∈ D, product (rows V i z) (u z) ≠ 0) :
    ∃ r A : ℝ, 1/2 ≤ r ∧ r < 1 ∧ 0 < A ∧ ∀ s : ℝ, r ≤ s → s < 1 →
      ∀ z ∈ closedBall (0:ℂ) s,
        0 ≤ dirichletExtension s (logSize u) z - logSize u z ∧
        dirichletExtension s (logSize u) z - logSize u z ≤ A * Real.log (2/(1-s)) := by
  have hu' := regular_of_output hu (hn ⟨0,by omega⟩)
  obtain ⟨a,b,hab,ho,A,_,hw⟩ := auxiliary_pair hp hd hu hn
  obtain ⟨M,hm,hm'⟩ := matrix_size _ _ (values_cont a) (values_cont b)
  obtain ⟨r,C,hr,hr',hc,h⟩ := polynomial_log_collar hab
  have hM := Real.log_nonneg hm
  have hA : 0 ≤ barrier A := sq_nonneg _
  refine ⟨r,1+2*Real.log M+2*C+barrier A,hr,hr',by positivity,fun s hs hs' z hz => ?_⟩
  have hs₀ : 0 < s := by linarith
  have hs₁ : 1/2 ≤ s := hr.trans hs
  have ht : closedBall (0:ℂ) s ⊆ D := closedBall_subset_ball hs'
  have hu₁ : ContinuousOn (logSize u) D := hu'.log_cont
  have hh := harmonicContOnCl_dirichletExtension hs₀
    (hu₁.mono (sphere_subset_closedBall.trans ht))
  have hl := hu'.lower hs₀ hs' hh (B := 0)
    (fun x hx => by rw [dirichletExtension_eq_on_sphere hx]; exact (sub_self _).le) _ hz
  refine ⟨sub_nonneg.mpr (sub_nonpos.mp hl),?_⟩
  have hE : closedBall (0:ℂ) s ⊆ E := closedBall_subset_closedBall hs'.le
  let L := Real.log (2/(1-s))
  have hb (x) (hx : x ∈ sphere (0:ℂ) s) :
      dirichletExtension s (logSize u) x -
        Real.log (mass (output (values a) u) (output (values b) u) x) ≤
          Real.log M + 2*C*L := by
    rw [dirichletExtension_eq_on_sphere hx]
    have hx' := sphere_subset_closedBall hx
    have he := mem_sphere_zero_iff_norm.mp hx
    have h' := h x (by rwa [he]) (by rwa [he])
    rw [minor_at,he] at h'
    have hl' := output_log_lower ho (ht hx') h'.1 hm (hm' x (hE hx'))
    unfold L logSize
    linarith [h'.2]
  have hi := ho.upper hs₀ hs' hw hh hb z hz
  have hi' := output_log_upper ho (ht hz) hm (hm' z (hE hz))
  have hd' := mul_le_mul_of_nonneg_left (log_depth_loss hs₁ hs') hA
  have hL := log_loss (sub_pos.mpr hs') (by linarith : 1-s ≤ 1/2)
  change _ - Real.log (sqSize (u z)) ≤ _
  unfold L at hi
  linarith [mul_le_mul_of_nonneg_left hL hM]

end Boundary12
