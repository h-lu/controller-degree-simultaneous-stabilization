module

public import DegreeTools.ProjectionLimit
import Mathlib.Tactic.Linarith

/-! Passage of disk lifting to an analytic limit of finite stages. The
translation at each stage pins the initial lift exactly. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskBounds
open scoped Topology

namespace Fiber

variable {S : Set ℂ} {R : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {p f : ℂ → ℂ} {x z c : ℂ} {r t : ℝ}

theorem Exhaust.translated (h : Exhaust S R F) (hs : Punctures S)
    (hl : JointOn F p U) (hf : DifferentiableOn ℂ f (ball c r))
    (hm : ∀ y ∈ ball c r, f y ∉ S) (ht : t < r)
    (hz : z ∈ ball c t) (hx : x ∈ U) (he : p x = f z) :
    ∀ᶠ j in atTop, Lifts (F j) (fun w => f w + (F j x - p x)) (ball c t) z x := by
  have hk := (isCompact_closedBall c t).image_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball ht))
  obtain ⟨δ,hδ,ho⟩ := hk.exists_thickening_subset_open hs.fin.isClosed.isOpen_compl
    (image_subset_iff.mpr fun y hy => hm y (closedBall_subset_ball ht hy))
  obtain ⟨M,hM⟩ := hk.bddAbove_image continuous_norm.continuousOn
  filter_upwards [(hl.at_point hx).eventually (ball_mem_nhds _ hδ),
    h.grows.eventually (eventually_ge_atTop (M+δ))] with j hj hR
  have hd : ‖F j x-p x‖ < δ := by simpa [mem_ball,dist_eq_norm] using hj
  refine (h.stage j).lift (h.pos j) ((dist_nonneg.trans_lt (mem_ball.mp hz)))
    ((hf.mono (ball_subset_ball ht.le)).add_const _) ?_ hz hx (by rw [← he,add_sub_cancel])
  intro w hw
  have hi := mem_image_of_mem f (ball_subset_closedBall hw)
  refine ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hM (mem_image_of_mem _ hi)) hd).trans_le hR)),?_⟩
  exact ho (mem_thickening_iff.mpr ⟨f w,hi,by simpa [dist_eq_norm] using hd⟩)

theorem montel_disk {G : ℕ → ℂ → ℂ} {s : ℕ → ℝ}
    (ht : Tendsto s atTop (𝓝 r)) (hd : ∀ i, DifferentiableOn ℂ (G i) (ball c (s i)))
    (hm : ∀ i, MapsTo (G i) (ball c (s i)) U)
    (hz : z ∈ ball c r) (hx : x ∈ U) (he : ∀ i, G i z = x) :
    ∃ g, DifferentiableOn ℂ g (ball c r) ∧ MapsTo g (ball c r) U ∧ g z = x ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ JointOn (G ∘ ψ) g (ball c r) := by
  have hh (w) (hw : w ∈ ball c r) : ∃ t : ℝ, 0 < t ∧ ∃ M : ℝ, 0 < M ∧
      ball w t ⊆ ball c r ∧ ∀ᶠ i in atTop, DifferentiableOn ℂ (G i) (ball w t) ∧
        ∀ y ∈ ball w t, ‖G i y‖ ≤ M := by
    obtain ⟨u,hu,hu'⟩ := exists_between (mem_ball.mp hw)
    have hi : ball w (u-dist w c) ⊆ ball c u :=
      ball_subset_ball' (by rw [sub_add_cancel])
    refine ⟨_,sub_pos.mpr hu,1,one_pos,hi.trans (ball_subset_ball hu'.le),?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hu')] with i hi'
    have hsub := hi.trans (ball_subset_ball hi'.le)
    exact ⟨(hd i).mono hsub,fun _ hy => (mem_ball_zero_iff.mp (hm i (hsub hy))).le⟩
  obtain ⟨g,hg,ψ,hψ,hl⟩ := OAI.Release061.montel_expanding_domains isOpen_ball G hh
  have hj := joint_limit isOpen_ball hg.continuousOn hl
  have hz' : g z = x := tendsto_nhds_unique (hj.at_point hz)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he (ψ i)).symm))
  have hle (w) (hw : w ∈ ball c r) : ‖g w‖ ≤ 1 := by
    refine le_of_tendsto (hj.at_point hw).norm ?_
    filter_upwards [(ht.comp hψ.tendsto_atTop).eventually
      (lt_mem_nhds (mem_ball.mp hw))] with i hi
    exact (mem_ball_zero_iff.mp (hm _ (mem_ball.mpr hi))).le
  refine ⟨g,hg,?_,hz',ψ,hψ,hj⟩
  intro w hw
  apply mem_ball_zero_iff.mpr
  by_contra! hge
  have hmax : IsMaxOn (norm ∘ g) (ball c r) w :=
    isMaxOn_iff.mpr fun y hy => (hle _ hy).trans hge
  have hne : ‖g z‖ = ‖g w‖ := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball _ _).isPreconnected isOpen_ball hg hw hmax hz
  exact (mem_ball_zero_iff.mp hx).not_ge (by rwa [← hne,hz'] at hge)

theorem Exhaust.lift (h : Exhaust S R F) (hs : Punctures S)
    (hl : JointOn F p U) (hf : DifferentiableOn ℂ f (ball c r))
    (hm : ∀ y ∈ ball c r, f y ∉ S) (hz : z ∈ ball c r) (hx : x ∈ U) (he : p x = f z) :
    Lifts p f (ball c r) z x := by
  obtain ⟨s,_,hs',ht⟩ := exists_seq_strictMono_tendsto' (mem_ball.mp hz)
  choose j hj G hd hG h₀ hF using fun i =>
    ((eventually_ge_atTop i).and (h.translated hs hl hf hm (hs' i).2
      (mem_ball.mpr (hs' i).1) hx he)).exists
  obtain ⟨g,hg,hgm,hgz,ψ,hψ,hl'⟩ := montel_disk ht hd hG hz hx h₀
  have ht' := (show Tendsto j atTop atTop from tendsto_atTop_mono hj tendsto_id).comp
    hψ.tendsto_atTop
  refine ⟨g,hg,hgm,hgz,fun w hw => ?_⟩
  refine tendsto_nhds_unique ((hl _ (hgm hw)).comp (ht'.prodMk (hl'.at_point hw))) ?_
  have ht'' := (tendsto_const_nhds (x := f w)).add
    (((hl.at_point hx).comp ht').sub (tendsto_const_nhds (x := p x)))
  rw [sub_self,add_zero] at ht''
  apply ht''.congr'
  filter_upwards [(ht.comp hψ.tendsto_atTop).eventually
    (lt_mem_nhds (mem_ball.mp hw))] with i hi
  exact (hF (ψ i) w (mem_ball.mpr hi)).symm

end Fiber
