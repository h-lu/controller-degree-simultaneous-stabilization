module

public import DegreeTools.PoissonExtension
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith

/-! Maximum principle from pointwise harmonic supports. This lets us
compare logarithmic potentials without expanding a real Laplacian. -/

@[expose] public section
noncomputable section
open Metric Set Filter InnerProductSpace
open scoped Topology

namespace DiskBounds

variable {f : ℂ → ℝ} {c : ℂ} {s : ℝ}

theorem harmonic_max_local (hf : HarmonicAt f c)
    (h : ∀ᶠ z in 𝓝 c, f z ≤ f c) : ∀ᶠ z in 𝓝 c, f z = f c := by
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hf.eventually
  have ha : HarmonicOnNhd f (ball c r) := fun _ hz => ht hz
  obtain ⟨g,hg,he⟩ := ha.exists_analyticOnNhd_ball_re_eq
  have hc : c ∈ ball c r := mem_ball_self hr
  have hn (z) (hz : z ∈ ball c r) : ‖Complex.exp (g z)‖ = Real.exp (f z) := by
    rw [Complex.norm_exp]; exact congrArg Real.exp (he hz)
  have hd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (fun w => Complex.exp (g w)) z :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hc)).mono fun z hz =>
      (hg z hz).differentiableAt.cexp
  have hm : IsLocalMax (norm ∘ fun z => Complex.exp (g z)) c := by
    filter_upwards [isOpen_ball.mem_nhds hc,h] with z hz h'
    simp only [Function.comp_apply,hn z hz,hn c hc,Real.exp_le_exp,h']
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hd hm,isOpen_ball.mem_nhds hc] with z hz ht
  rw [hn z ht,hn c hc] at hz
  exact Real.exp_injective hz

/-- Locally supported from below at c by a harmonic function with the
same increment origin. -/
def Supported (f : ℂ → ℝ) (c : ℂ) : Prop :=
  ∃ g : ℂ → ℝ, HarmonicAt g c ∧ ∀ᶠ z in 𝓝 c, g z - g c ≤ f z - f c

theorem Supported.local_const (hs : Supported f c)
    (h : ∀ᶠ z in 𝓝 c, f z ≤ f c) : ∀ᶠ z in 𝓝 c, f z = f c := by
  obtain ⟨g,hg,he⟩ := hs
  have h' := harmonic_max_local hg (by
    filter_upwards [he,h] with z hz ht
    linarith)
  filter_upwards [he,h,h'] with z hz ht he'
  linarith

theorem supported_disk_max (hs : 0 < s) (hc : ContinuousOn f (closedBall 0 s))
    (h : ∀ z ∈ ball (0:ℂ) s, Supported f z)
    {B : ℝ} (hb : ∀ z ∈ sphere (0:ℂ) s, f z ≤ B) {x : ℂ} (hx : x ∈ closedBall 0 s) :
    f x ≤ B := by
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨x,hx⟩ hc
  refine (hm hx).trans ?_
  by_contra! hu
  have hl (z : ℂ) (hz : z ∈ closedBall (0:ℂ) s) :
      ∀ᶠ y in 𝓝[closedBall (0:ℂ) s] z, (f z = f a ↔ f y = f a) := by
    by_cases he : f z = f a
    · have ht : z ∈ ball (0:ℂ) s := mem_ball.mpr
        ((mem_closedBall.mp hz).lt_of_ne fun he' =>
          hu.not_ge (he ▸ hb z (mem_sphere.mpr he')))
      have hh := (h z ht).local_const (by
        filter_upwards [isOpen_ball.mem_nhds ht] with y hy
        rw [he]; exact hm (ball_subset_closedBall hy))
      exact (hh.filter_mono nhdsWithin_le_nhds).mono (fun y hy => by rw [hy])
    · have hh : Tendsto f (𝓝[closedBall (0:ℂ) s] z) (𝓝 (f z)) := hc z hz
      exact (hh.eventually_ne he).mono (fun y hy => iff_of_false he hy)
  have ht := circleMap_mem_sphere (0:ℂ) hs.le 0
  have he := (convex_closedBall (0:ℂ) s).isPreconnected.induction₂
    (fun z y => f z = f a ↔ f y = f a) hl
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
    ha (sphere_subset_closedBall ht)
  exact hu.not_ge ((he.mp rfl).symm.trans_le (hb _ ht))

end DiskBounds
