module

public import DegreeTools.MotionRoot

/-! Transport of a moving projection across one based double cover.
Joint holomorphy is checked on the graph of the moved disk. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r : ℝ} {t : X}

structure Moves (r : ℝ) (H : X → ℂ → ℂ) (p : ℂ → ℂ)
    (F : X → ℂ → ℂ) (P : X × ℂ → ℂ) : Prop where
  motion : Motion r F
  diff : ∀ t ∈ ball 0 r, ∀ x ∈ U, DifferentiableAt ℂ P (t,F t x)
  comm : ∀ t ∈ ball 0 r, ∀ x ∈ U, P (t,F t x) = H t (p x)

variable {F G H : X → ℂ → ℂ} {p : ℂ → ℂ} {P : X × ℂ → ℂ} {a b : ℂ}

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Moves.pull (h : Moves r H p F P) (hg : Motion r G)
    {q : ℂ → ℂ} (hq : MapsTo q U U) {Q : X × ℂ → ℂ}
    (hd : ∀ t ∈ ball 0 r, ∀ x ∈ U, DifferentiableAt ℂ Q (t,G t x))
    (he : ∀ t ∈ ball 0 r, ∀ x ∈ U, Q (t,G t x) = F t (q x)) :
    Moves r H (p ∘ q) G (fun u => P (u.1,Q u)) := by
  refine ⟨hg,?_,?_⟩
  · intro t ht x hx
    have hh := h.diff _ ht _ (hq hx)
    rw [← he _ ht _ hx] at hh
    exact hh.comp (f := fun u : X × ℂ => (u.1,Q u)) (t,G t x) (differentiableAt_fst.prodMk (hd _ ht _ hx))
  · intro t ht x hx
    dsimp
    rw [he _ ht _ hx,h.comm t ht _ (hq hx)]

theorem Moves.twist (h : Moves r H p F P) (ha : a ∈ U) :
    ∃ P', Moves r H (p ∘ swap a) (Fiber.twist F a) P' := by
  let Q (u : X × ℂ) := flipAt (F u.1 a) (conj (F (star u.1) a)) u.2
  refine ⟨_,h.pull (h.motion.twist ha) (fun _ hx => swap_open ha hx) (Q := Q) ?_ ?_⟩
  · intro t ht x hx
    have hn := isOpen_ball.mem_nhds ht
    have hd := h.motion.diff _ (ball_subset_closedBall ha)
    have h₁ : DifferentiableAt ℂ (fun u : X × ℂ => F u.1 a) (t,Fiber.twist F a t x) :=
      (hd.differentiableAt hn).comp (f := Prod.fst) (t,Fiber.twist F a t x) differentiableAt_fst
    have h₂ : DifferentiableAt ℂ (fun u : X × ℂ => conj (F (star u.1) a))
        (t,Fiber.twist F a t x) := (reflect_diff hd).differentiableAt hn |>.comp (f := Prod.fst) (t,Fiber.twist F a t x) differentiableAt_fst
    have he : 1 - Fiber.twist F a t x * conj (F (star t) a) ≠ 0 :=
      flip_den (h.motion.den ht ha (ball_subset_closedBall ha))
        (h.motion.den ht ha (ball_subset_closedBall (swap_open ha hx)))
    unfold Q flipAt
    simp_rw [div_eq_mul_inv]
    exact (h₁.sub differentiableAt_snd).mul
      (((differentiableAt_snd.mul h₂).const_sub _).inv he)
  · exact fun _ ht _ hx => flip_twice (h.motion.den ht ha (ball_subset_closedBall ha))
      (h.motion.den ht ha (ball_subset_closedBall (swap_open ha hx)))

omit [StarModule ℂ X] [NormedStarGroup X] in
theorem Moves.pin (h : Moves r H p F P) :
    ∃ P', Moves r H p (Fiber.pin F) P' := by
  let Q (u : X × ℂ) := u.2 * F u.1 1
  refine ⟨_,h.pull h.motion.pin (q := id) (fun _ hx => hx) (Q := Q) ?_ ?_⟩
  · intro t ht x _
    exact differentiableAt_snd.mul (((h.motion.diff _ one_E).differentiableAt
      (isOpen_ball.mem_nhds ht)).comp (f := Prod.fst) (t,Fiber.pin F t x) differentiableAt_fst)
  · exact fun _ ht _ _ => div_mul_cancel₀ _ (h.motion.ne ht one_E one_ne_zero)

theorem Moves.step (h : Moves r H p F P) (hb : b ∈ U) :
    ∃ G P', Moves r H (p ∘ double b) G P' ∧ ∀ t ∈ ball 0 r, G t 1 = 1 := by
  obtain ⟨P₁,h₁⟩ := h.twist (sq_open hb)
  obtain ⟨G,hG,he⟩ := h₁.motion.root
  have h₂ := h₁.pull hG (q := fun x => x^2) (fun _ hx => sq_open hx)
    (Q := fun u => u.2^2) (fun _ _ _ _ => differentiableAt_snd.pow 2)
    (fun t ht x hx => he t ht x (ball_subset_closedBall hx))
  obtain ⟨P₃,h₃⟩ := h₂.twist hb
  obtain ⟨P₄,h₄⟩ := h₃.pin
  exact ⟨_,P₄,h₄,fun _ ht => h₃.motion.pin_one ht⟩

end Fiber
