module

public import DegreeTools.DiskMotion

/-! Choice of compatible holomorphic square roots for all points of a
moving disk. Equality and incidence propagate by constancy of sign. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r : ℝ} {t : X}

variable {F : X → ℂ → ℂ}

theorem Motion.root (h : Motion r F) :
    ∃ G, Motion r G ∧ ∀ t ∈ ball 0 r, ∀ x ∈ E, G t x ^ 2 = F t (x^2) := by
  have ht₀ : (0:X) ∈ ball 0 r := mem_ball_self h.pos
  have hh (x : ℂ) : ∃ g : X → ℂ, x ∈ E → DifferentiableOn ℂ g (ball 0 r) ∧
      g 0 = x ∧ ∀ t ∈ ball 0 r, g t ^ 2 = F t (x^2) := by
    by_cases hx : x ∈ E
    · by_cases he : x = 0
      · subst x
        exact ⟨fun _ => 0,fun _ => ⟨differentiableOn_const _,rfl,
          fun t ht => by simp [h.zero t ht]⟩⟩
      obtain ⟨g,hg⟩ := root_at h.pos (h.diff _ (sq_closed hx))
        (fun _ ht => h.ne ht (sq_closed hx) (pow_ne_zero _ he)) (h.base _ (sq_closed hx))
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose g hg using hh
  have hd := fun x hx => (hg x hx).1
  have hb := fun x hx => (hg x hx).2.1
  have he := fun x hx => (hg x hx).2.2
  have hn (x) (hx : x ∈ E) (hx' : x ≠ 0) (t) (ht : t ∈ ball 0 r) : g x t ≠ 0 := by
    intro hz
    apply h.ne ht (sq_closed hx) (pow_ne_zero _ hx')
    rw [← he x hx t ht,hz,zero_pow (by decide : 2 ≠ 0)]
  refine ⟨fun t x => g x t,⟨h.pos,hd,?_,hb,?_,?_⟩,fun t ht x hx => he x hx t ht⟩
  · intro t ht
    have h₀ := he 0 zero_E t ht
    simpa [h.zero t ht] using h₀
  · intro t ht x hx y hy hxy
    change g x t = g y t at hxy
    have hsq : x^2 = y^2 := h.inj _ ht (sq_closed hx) (sq_closed hy)
      (by rw [← he _ hx t ht,← he _ hy t ht,hxy])
    by_cases hy' : y = 0
    · simpa [hy'] using hsq
    have hi := root_sign (convex_ball _ _).isPreconnected
      (hd x hx).continuousOn (hd y hy).continuousOn
      (fun s hs => by rw [he _ hx s hs,he _ hy s hs,hsq]) (hn _ hy hy') ht ht₀ hxy
    rwa [hb _ hx,hb _ hy] at hi
  · intro t ht x hx y hy
    let A (u : X) := g x u * conj (g y (star u))
    have hc : ContinuousOn A (ball 0 r) :=
      ((hd x hx).mul (reflect_diff (hd y hy))).continuousOn
    have hsq (s) (hs : s ∈ ball (0:X) r) : A s ^ 2 = 1 ↔ (x * conj y) ^ 2 = 1 := by
      unfold A
      rw [mul_pow,← map_pow,he x hx s hs,he y hy _ (reflect_mem hs),
        h.pair s hs _ (sq_closed hx) _ (sq_closed hy),mul_pow,← map_pow]
    have ha : A 0 = x * conj y := by simp [A,hb x hx,hb y hy]
    change A t = 1 ↔ _
    have hs (hi : (x * conj y)^2 = 1) : A t = x * conj y :=
      (sign_constant (convex_ball _ _).isPreconnected hc
        (fun u hu => (hsq u hu).mpr hi) ht ht₀).trans ha
    exact ⟨fun hi => (hs ((hsq t ht).mp (by rw [hi,one_pow]))).symm.trans hi,
      fun hi => (hs (by rw [hi,one_pow])).trans hi⟩

def pin (F : X → ℂ → ℂ) (t : X) (x : ℂ) := F t x / F t 1

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Motion.pin (h : Motion r F) : Motion r (Fiber.pin F) := by
  have hn := fun t ht => h.ne (t := t) ht one_E one_ne_zero
  refine ⟨h.pos,fun x hx => ratio_diff (h.diff x hx) (h.diff 1 one_E) hn,?_,?_,?_,?_⟩
  · intro t ht
    simp [Fiber.pin,h.zero t ht]
  · intro x hx
    simp [Fiber.pin,h.base x hx,h.base _ one_E]
  · intro t ht x hx y hy he
    exact h.inj _ ht hx hy ((div_left_inj₀ (hn _ ht)).mp he)
  · intro t ht x hx y hy
    have he := (h.pair _ ht _ one_E _ one_E).mpr (by simp)
    unfold Fiber.pin
    rw [map_div₀,div_mul_div_comm,he,div_one]
    exact h.pair _ ht x hx y hy

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Motion.pin_one (h : Motion r F) (ht : t ∈ ball 0 r) : Fiber.pin F t 1 = 1 :=
  div_self (h.ne ht one_E one_ne_zero)

end Fiber
