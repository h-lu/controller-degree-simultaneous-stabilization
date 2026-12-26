module

public import DegreeTools.BoundedLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exhaust the plane and the source disk simultaneously. All finite
maps lift from arbitrary base points. Their limit omits all punctures. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskBounds
open scoped Topology

namespace Fiber

structure Punctures (S : Set ℂ) : Prop where
  fin : S.Finite
  zero : 0 ∉ S
  two : ∃ a ∈ S, ∃ b ∈ S, a ≠ b

structure Exhaust (S : Set ℂ) (R : ℕ → ℝ) (F : ℕ → ℂ → ℂ) : Prop where
  grows : Tendsto R atTop atTop
  pos : ∀ j, 0 < R j
  stage : ∀ j, Stage S (R j) (F j)
  eventual : ∀ r : ℝ, r < 1 → ∀ᶠ j in atTop, ∀ x ∈ closedBall (0:ℂ) r, F j x ∉ S

variable {S : Set ℂ} {R : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {p : ℂ → ℂ}

theorem Punctures.exhaust (h : Punctures S) :
    ∃ R F, Exhaust S R F := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.fin.isClosed.isOpen_compl _ h.zero
  let R := fun j : ℕ => (j:ℝ)+r
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictMono_tendsto (1:ℝ)
  choose F hF ho using fun j => exists_stage (ht j) hr
    (show r ≤ R j from le_add_of_nonneg_left (Nat.cast_nonneg _)) (S := S) (fun _ hz => hs hz)
  refine ⟨R,F,?_,fun j => by unfold R; positivity,hF,fun s h₁ => ?_⟩
  · exact tendsto_atTop_mono (fun j => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  · filter_upwards [ht'.eventually (lt_mem_nhds h₁)] with j hj
    exact fun _ hx => ho j _ (closedBall_subset_closedBall hj.le hx)

theorem Exhaust.subseq (h : Exhaust S R F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Exhaust S (R ∘ φ) (F ∘ φ) :=
  ⟨h.grows.comp hφ.tendsto_atTop,fun _ => h.pos _,fun _ => h.stage _,
    fun _ hr => hφ.tendsto_atTop.eventually (h.eventual _ hr)⟩

theorem Exhaust.bounds (h : Exhaust S R F) (hs : Punctures S) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ z ∈ closedBall (0:ℂ) r, ‖F j z‖ ≤ B := by
  obtain ⟨t,ht,ht'⟩ := exists_between hr'
  obtain ⟨a,ha,b,hb,hne⟩ := hs.two
  have hd := sub_ne_zero.mpr hne.symm
  obtain ⟨B,hB,hf⟩ := two_points hr ht ‖(0-a)/(b-a)‖
  refine ⟨1 + B*‖b-a‖ + ‖a‖,by positivity,?_⟩
  filter_upwards [h.eventual _ ht'] with j hj
  let f := fun z => (F j z-a)/(b-a)
  have h₁ : DifferentiableOn ℂ f (ball 0 t) :=
    ((((h.stage j).diff.mono (ball_subset_ball ht'.le)).sub_const a).div_const _)
  have h₂ (w) (hw : w ∈ ball (0:ℂ) t) : f w ≠ 0 ∧ f w ≠ 1 := by
    have he := hj w (ball_subset_closedBall hw)
    refine ⟨div_ne_zero (sub_ne_zero.mpr (fun h' => he (h'.symm ▸ ha))) hd,fun he' => ?_⟩
    have he'' := sub_left_inj.mp ((div_eq_one_iff_eq hd).mp he')
    exact he (he''.symm ▸ hb)
  intro z hz
  have ht₁ := hf f h₁ h₂ (by simp [f,(h.stage j).zero]) _ hz
  unfold f at ht₁
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hd)] at ht₁
  linarith [norm_sub_norm_le (F j z) a]

theorem Exhaust.limit (h : Exhaust S R F) (hs : Punctures S) :
    ∃ p, DifferentiableOn ℂ p U ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ JointOn (F ∘ φ) p U := by
  have hh (x) (hx : x ∈ U) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 < M ∧ ball x r ⊆ U ∧
      ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ y ∈ ball x r, ‖F j y‖ ≤ M := by
    obtain ⟨t,ht,ht'⟩ := exists_between (mem_ball_zero_iff.mp hx)
    obtain ⟨M,hM,hb⟩ := h.bounds hs ((norm_nonneg x).trans ht.le) ht'
    have hi : ball x (t-‖x‖) ⊆ closedBall (0:ℂ) t :=
      (ball_subset_ball' (by rw [dist_zero_right,sub_add_cancel] :
        t-‖x‖ + dist x 0 ≤ t)).trans ball_subset_closedBall
    have he := hi.trans (closedBall_subset_ball ht')
    exact ⟨_,sub_pos.mpr ht,M,hM,he,hb.mono fun j hj =>
      ⟨(h.stage j).diff.mono he,fun _ hy => hj _ (hi hy)⟩⟩
  obtain ⟨p,hp,φ,hφ,hl⟩ := OAI.Release061.montel_expanding_domains isOpen_ball F hh
  exact ⟨p,hp,φ,hφ,joint_limit isOpen_ball hp.continuousOn hl⟩

theorem Exhaust.center (h : Exhaust S R F) (hl : JointOn F p U) : p 0 = 0 :=
  tendsto_nhds_unique (hl.at_point (mem_ball_self one_pos))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (h.stage j).zero.symm))

theorem Exhaust.avoids (h : Exhaust S R F) (hs : Punctures S)
    (hp : DifferentiableOn ℂ p U) (hl : JointOn F p U) : ∀ x ∈ U, p x ∉ S := by
  intro x hx he
  obtain ⟨t,ht,ht'⟩ := exists_between (mem_ball_zero_iff.mp hx)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventual _ ht')
  let G := fun j z => F (j+N) z - p x
  have hl' : JointOn G (fun z => p z - p x) (ball 0 t) := fun z hz =>
    (hl.subseq (show StrictMono (fun j => j+N) from fun i j hij => Nat.add_lt_add_right hij N) z
      (ball_subset_ball ht'.le hz)).sub tendsto_const_nhds
  have hd := ball_subset_ball (x := (0:ℂ)) ht'.le
  have hz := hl'.hurwitz isOpen_ball (convex_ball _ _).isPreconnected
    ((hp.mono hd).sub_const _) (fun j => ((h.stage _).diff.mono hd).sub_const _)
    (fun j z hz => sub_ne_zero.mpr fun hg =>
      hN (j+N) (by omega) _ (ball_subset_closedBall hz) (hg.symm ▸ he))
    (mem_ball_zero_iff.mpr ht) (sub_self _)
  have h₀ : p 0 = p x := sub_eq_zero.mp
    (hz (mem_ball_self ((norm_nonneg x).trans_lt ht)))
  exact hs.zero ((h₀.symm.trans (h.center hl)) ▸ he)

end Fiber
