module

public import DegreeTools.JointLimits
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A minimum modulus proof of persistence of a zero and of Hurwitz's alternative. -/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace DiskBounds

variable {s : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem JointOn.persist (h : JointOn F f s) (hc : ContinuousOn f s)
    (hd : ∀ n, DifferentiableOn ℂ (F n) s) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hs : closedBall c r ⊆ s) (hb : ∀ z ∈ sphere c r, f z ≠ 0)
    {a : ℂ} (ha : a ∈ closedBall c r) (hz : f a = 0) :
    ∀ᶠ n in atTop, ∃ z ∈ closedBall c r, F n z = 0 := by
  obtain ⟨m,_,hm,_,hB⟩ := h.bounds hc (isCompact_sphere c r)
    ⟨_,circleMap_mem_sphere c hr 0⟩ (sphere_subset_closedBall.trans hs) hb
  have h0 := (h.at_point (hs ha)).norm
  rw [hz,norm_zero] at h0
  filter_upwards [hB,h0.eventually (gt_mem_nhds hm)] with n hn hn'
  by_contra! hne
  obtain ⟨z,hz',hle⟩ := circle_min ((hd n).mono hs) hne ha
  exact not_lt_of_ge ((hn z hz').1.trans hle) hn'

theorem JointOn.hurwitz (h : JointOn F f s) (hs : IsOpen s) (hp : IsPreconnected s)
    (hf : DifferentiableOn ℂ f s) (hd : ∀ n, DifferentiableOn ℂ (F n) s)
    (hn : ∀ n, ∀ z ∈ s, F n z ≠ 0) {a : ℂ} (ha : a ∈ s) (hz : f a = 0) :
    EqOn f 0 s := by
  have hh := hf.analyticOnNhd hs
  rcases (hh a ha).eventually_eq_zero_or_eventually_ne_zero with h0|h0
  · exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp ha h0
  have he := (eventually_nhdsWithin_iff.mp h0).and (eventually_mem_set.mpr (hs.mem_nhds ha))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  have ht : closedBall a r ⊆ s := fun _ h' => (hb h').2
  have hu : ∀ z ∈ sphere a r, f z ≠ 0 := by
    intro z h'
    apply (hb (sphere_subset_closedBall h')).1
    intro heq
    have hn' : z = a := heq
    exact hr.ne (by simpa [hn'] using mem_sphere.mp h')
  obtain ⟨n,z,hle,hz'⟩ := (h.persist hf.continuousOn hd hr.le ht hu
    (mem_closedBall_self hr.le) hz).exists
  exact (hn n z (ht hle) hz').elim

end DiskBounds
