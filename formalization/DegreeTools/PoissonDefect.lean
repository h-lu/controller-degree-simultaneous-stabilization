module

public import DegreeTools.LogPotential
import Mathlib.Tactic.Linarith

/-! Projective growth controls the gap between log squared length and
a harmonic majorant. An additive error on the boundary is permitted. -/

@[expose] public section
noncomputable section
open Set Metric Filter InnerProductSpace OAI.CrouzeixHilbert.Conformal
open scoped Topology

namespace DiskBounds

variable {f g : ℂ → ℂ} {H : ℂ → ℝ} {s A B : ℝ}

theorem Supported.add_harmonic {u : ℂ → ℝ} {z : ℂ} (h : Supported u z)
    (hh : HarmonicAt H z) : Supported (u + H) z := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v+H,hv.add hh,?_⟩
  filter_upwards [he] with x hx
  simp only [Pi.add_apply]
  linarith

theorem Regular.log_cont (h : Regular f g) :
    ContinuousOn (fun z => Real.log (mass f g z)) (ball 0 1) :=
  h.cont.log fun _ hz => (h.pos hz).ne'

theorem harmonic_closed (hh : HarmonicContOnCl H (ball 0 s)) (hs : 0 < s) :
    ContinuousOn H (closedBall 0 s) := by
  rw [← closure_ball 0 hs.ne']
  exact hh.continuousOn

theorem Regular.lower (h : Regular f g) (hs : 0 < s) (hs' : s < 1)
    (hh : HarmonicContOnCl H (ball 0 s))
    (hb : ∀ z ∈ sphere (0:ℂ) s, Real.log (mass f g z) - H z ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) s, Real.log (mass f g z) - H z ≤ B := by
  let u := fun z => Real.log (mass f g z)
  have hu : ContinuousOn u (closedBall 0 s) := h.log_cont.mono (closedBall_subset_ball hs')
  intro z hz
  exact supported_disk_max hs (hu.add (harmonic_closed hh hs).neg)
    (fun x hx => (h.lower_support (ball_subset_ball hs'.le hx)).add_harmonic
      (hh.harmonicOnNhd x hx).neg)
    (fun x hx => by simpa only [u,Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg] using hb x hx) hz

theorem Regular.upper (h : Regular f g) (hs : 0 < s) (hs' : s < 1)
    (hw : ∀ z ∈ ball (0:ℂ) 1, (1-‖z‖) * ‖wedge f g z‖ ≤ A * mass f g z)
    (hh : HarmonicContOnCl H (ball 0 s))
    (hb : ∀ z ∈ sphere (0:ℂ) s, H z - Real.log (mass f g z) ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) s,
      H z - Real.log (mass f g z) ≤ B - barrier A * Real.log (1-s^2) := by
  let u := fun z => -Real.log (mass f g z) - barrier A * Real.log (depth z)
  have ht : closedBall (0:ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs'
  have hc : ContinuousOn (fun z => Real.log (depth z)) (closedBall 0 s) :=
    (show Continuous depth by unfold depth; fun_prop).continuousOn.log
      (fun z hz => (depth_pos (ht hz)).ne')
  have hu : ContinuousOn u (closedBall 0 s) :=
    (h.log_cont.mono ht).neg.sub (continuousOn_const.mul hc)
  have hsupp (x) (hx : x ∈ ball (0:ℂ) s) : Supported (u + H) x := by
    have hx' := ht (ball_subset_closedBall hx)
    exact (h.upper_support hx' (hw x hx')).add_harmonic (hh.harmonicOnNhd x hx)
  have hl (x) (hx : x ∈ sphere (0:ℂ) s) : (u+H) x ≤ B - barrier A * Real.log (1-s^2) := by
    simp only [Pi.add_apply,u,depth,mem_sphere_zero_iff_norm.mp hx]
    linarith [hb x hx]
  intro z hz
  have he := supported_disk_max hs (hu.add (harmonic_closed hh hs)) hsupp hl hz
  have hn := Real.log_nonpos (depth_pos (ht hz)).le
    (show depth z ≤ 1 from sub_le_self _ (sq_nonneg _))
  have hn' : barrier A * Real.log (depth z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  simp only [Pi.add_apply,u] at he
  linarith

theorem Regular.poisson_defect (h : Regular f g) (hs : 0 < s) (hs' : s < 1)
    (hw : ∀ z ∈ ball (0:ℂ) 1, (1-‖z‖) * ‖wedge f g z‖ ≤ A * mass f g z)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) s) :
    let u := fun w => Real.log (mass f g w)
    0 ≤ poissonExtension s u z - u z ∧
      poissonExtension s u z - u z ≤ -barrier A * Real.log (1-s^2) := by
  let u := fun w => Real.log (mass f g w)
  have hh := harmonicContOnCl_dirichletExtension hs (u := u) (h.log_cont.mono
    (sphere_subset_closedBall.trans (closedBall_subset_ball hs')))
  have hl := h.lower hs hs' hh (B := 0)
    (fun x hx => by rw [dirichletExtension_eq_on_sphere hx]; exact sub_self _ |>.le)
    _ (ball_subset_closedBall hz)
  have hu := h.upper hs hs' hw hh (B := 0)
    (fun x hx => by rw [dirichletExtension_eq_on_sphere hx]; exact sub_self _ |>.le)
    _ (ball_subset_closedBall hz)
  rw [(dirichletExtension_eventuallyEq hz).eq_of_nhds] at hl hu
  change 0 ≤ poissonExtension s u z - u z ∧ _
  exact ⟨sub_nonneg.mpr (sub_nonpos.mp hl),by simpa only [zero_sub,neg_mul] using hu⟩

end DiskBounds
