module

public import DegreeTools.ParameterRoot
import Mathlib.Tactic.FieldSimp

/-! Holomorphic motion on the closed disk with preservation of the
reflected incidence relation. The motion is based at 0. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r : ℝ} {t : X}

structure Motion (r : ℝ) (F : X → ℂ → ℂ) : Prop where
  pos : 0 < r
  diff : ∀ x ∈ E, DifferentiableOn ℂ (fun t => F t x) (ball 0 r)
  zero : ∀ t ∈ ball 0 r, F t 0 = 0
  base : ∀ x ∈ E, F 0 x = x
  inj : ∀ t ∈ ball 0 r, InjOn (F t) E
  pair : ∀ t ∈ ball 0 r, ∀ x ∈ E, ∀ y ∈ E,
    F t x * conj (F (star t) y) = 1 ↔ x * conj y = 1

variable {F : X → ℂ → ℂ} {x y a : ℂ}

theorem zero_E : (0:ℂ) ∈ E := mem_closedBall_self zero_le_one
theorem one_E : (1:ℂ) ∈ E := by simp [E]

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Motion.ne (h : Motion r F) (ht : t ∈ ball 0 r)
    (hx : x ∈ E) (hn : x ≠ 0) : F t x ≠ 0 :=
  fun he => hn (h.inj _ ht hx zero_E (he.trans (h.zero t ht).symm))

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Motion.den (h : Motion r F) (ht : t ∈ ball 0 r)
    (ha : a ∈ U) (hx : x ∈ E) : 1 - F t x * conj (F (star t) a) ≠ 0 := by
  intro he
  apply swap_den ha hx
  exact sub_eq_zero.mpr ((h.pair _ ht x hx a (ball_subset_closedBall ha)).mp
    (sub_eq_zero.mp he).symm).symm

omit [StarModule ℂ X] in
theorem Motion.den' (h : Motion r F) (ht : t ∈ ball 0 r)
    (ha : a ∈ U) (hx : x ∈ E) : 1 - conj (F (star t) x) * F t a ≠ 0 := by
  have hn := h.den (reflect_mem ht) ha hx
  rw [star_star] at hn
  simpa using (map_ne_zero (conj : ℂ →+* ℂ)).mpr hn

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem ratio_diff {A B : X → ℂ} {s : Set X} (ha : DifferentiableOn ℂ A s)
    (hb : DifferentiableOn ℂ B s) (hn : ∀ t ∈ s, B t ≠ 0) :
    DifferentiableOn ℂ (fun t => A t/B t) s := by
  simp_rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hn)

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem flip_diff {A B Y : X → ℂ} {s : Set X} (ha : DifferentiableOn ℂ A s)
    (hb : DifferentiableOn ℂ B s) (hy : DifferentiableOn ℂ Y s)
    (hn : ∀ t ∈ s, 1 - Y t * B t ≠ 0) :
    DifferentiableOn ℂ (fun t => flipAt (A t) (B t) (Y t)) s :=
  ratio_diff (ha.sub hy) ((hy.mul hb).const_sub 1) hn

theorem conj_flip (a b x : ℂ) :
    conj (flipAt a b x) = flipAt (conj a) (conj b) (conj x) := by simp [flipAt]

theorem swap_pair (ha : a ∈ U) (hx : x ∈ E) (hy : y ∈ E) :
    swap a x * conj (swap a y) = 1 ↔ x * conj y = 1 := by
  rw [swap,conj_flip,starRingEnd_self_apply]
  exact flip_pair (swap_den ha (ball_subset_closedBall ha)) (swap_den ha hx)
    (by simpa using (map_ne_zero (conj : ℂ →+* ℂ)).mpr (swap_den ha hy))

def twist (F : X → ℂ → ℂ) (a : ℂ) (t : X) (x : ℂ) :=
  flipAt (F t a) (conj (F (star t) a)) (F t (swap a x))

theorem Motion.twist (h : Motion r F) (ha : a ∈ U) : Motion r (Fiber.twist F a) := by
  have hae := ball_subset_closedBall ha
  refine ⟨h.pos,fun x hx => flip_diff (h.diff _ hae) (reflect_diff (h.diff _ hae))
    (h.diff _ (swap_closed ha hx)) (fun _ ht => h.den ht ha (swap_closed ha hx)),?_,?_,?_,?_⟩
  · intro t ht
    simp [Fiber.twist,swap_zero,flipAt]
  · intro x hx
    rw [Fiber.twist,star_zero,h.base _ hae,h.base _ (swap_closed ha hx)]
    exact swap_twice ha hx
  · intro t ht x hx y hy he
    unfold Fiber.twist at he
    have he' := congrArg (flipAt (F t a) (conj (F (star t) a))) he
    have hh := h.den ht ha hae
    rw [flip_twice hh (h.den ht ha (swap_closed ha hx)),
      flip_twice hh (h.den ht ha (swap_closed ha hy))] at he'
    have he'' := congrArg (swap a) (h.inj _ ht (swap_closed ha hx) (swap_closed ha hy) he')
    rwa [swap_twice ha hx,swap_twice ha hy] at he''
  · intro t ht x hx y hy
    have h₁ := swap_closed ha hx
    have h₂ := swap_closed ha hy
    rw [Fiber.twist,Fiber.twist,conj_flip,star_star,starRingEnd_self_apply,
      flip_pair (h.den ht ha hae) (h.den ht ha h₁) (h.den' ht ha h₂),
      h.pair _ ht _ h₁ _ h₂,swap_pair ha hx hy]

end Fiber
