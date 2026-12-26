module

public import DegreeTools.MotionStep

/-! Lift a compactly supported change of coordinates to any finite stage. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex
open scoped ComplexConjugate Topology

namespace Fiber

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
    [StarModule ℂ X] [NormedStarGroup X] {r : ℝ} {t : X}

structure Shift (r R : ℝ) (H : X → ℂ → ℂ) : Prop where
  pos : 0 < r
  base : ∀ x, H 0 x = x
  diff : ∀ x, DifferentiableOn ℂ (fun t => H t x) (ball 0 r)
  zero : ∀ t ∈ ball 0 r, H t 0 = 0
  inj : ∀ t ∈ ball 0 r, Function.Injective (H t)
  fixed : ∀ t ∈ ball 0 r, ∀ x, R ≤ ‖x‖ → H t x = x

variable {H : X → ℂ → ℂ} {R : ℝ} {S : Set ℂ} {p : ℂ → ℂ} {x : ℂ}

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem Shift.maps (h : Shift r R H) (ht : t ∈ ball 0 r) (hx : ‖x‖ < R) :
    ‖H t x‖ < R := by
  by_contra! he
  have hn := h.inj _ ht (h.fixed _ ht _ he)
  exact hx.not_ge (hn ▸ he)

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem Shift.mono (h : Shift r R H) {R' : ℝ} (hle : R ≤ R') : Shift r R' H :=
  ⟨h.pos,h.base,h.diff,h.zero,h.inj,fun _ ht _ hx => h.fixed _ ht _ (hle.trans hx)⟩

def scale (R : ℝ) (H : X → ℂ → ℂ) (t : X) (x : ℂ) := H t (R*x) / R

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem Shift.boundary (h : Shift r R H) (hR : 0 < R)
    (ht : t ∈ ball 0 r) (hx : x ∈ T) : scale R H t x = x := by
  have he : R ≤ ‖(R:ℂ)*x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp hx,mul_one]
  rw [scale,h.fixed _ ht _ he,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem Shift.open_disk (h : Shift r R H) (hR : 0 < R)
    (ht : t ∈ ball 0 r) (hx : x ∈ U) : scale R H t x ∈ U := by
  rw [mem_ball_zero_iff,scale,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,
    div_lt_one hR]
  apply h.maps ht
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
  exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hx)

omit [StarAddMonoid X] [StarModule ℂ X] [NormedStarGroup X] in
theorem disk_pair {a b x y : ℂ} (hx : x ∈ E) (hy : y ∈ E)
    (ha : x ∈ U → a ∈ U) (hb : y ∈ U → b ∈ U)
    (he : x ∈ T → a = x) (he' : y ∈ T → b = y) :
    a * conj b = 1 ↔ x * conj y = 1 := by
  have hn {u v : ℂ} (hu : u ∈ E) (hv : v ∈ U) : u * conj v ≠ 1 :=
    fun heq => swap_den hv hu (sub_eq_zero.mpr heq.symm)
  have hn' {u v : ℂ} (hu : u ∈ U) (hv : v ∈ E) : u * conj v ≠ 1 := by
    intro heq
    apply hn hv hu
    simpa [mul_comm] using congrArg conj heq
  rcases (mem_closedBall.mp hx).lt_or_eq with hx'|hx'
  · have hu := mem_ball.mpr hx'
    have hv : b ∈ E := by
      rcases (mem_closedBall.mp hy).lt_or_eq with h|h
      · exact ball_subset_closedBall (hb (mem_ball.mpr h))
      rw [he' (mem_sphere.mpr h)]
      exact hy
    exact iff_of_false (hn' (ha hu) hv) (hn' hu hy)
  rw [he (mem_sphere.mpr hx')]
  rcases (mem_closedBall.mp hy).lt_or_eq with hy'|hy'
  · exact iff_of_false (hn hx (hb (mem_ball.mpr hy'))) (hn hx (mem_ball.mpr hy'))
  rw [he' (mem_sphere.mpr hy')]

omit [StarModule ℂ X] in
theorem Shift.start (h : Shift r R H) (hR : 0 < R) :
    Moves r H (initial R) (scale R H) (fun u => (R:ℂ)*u.2) := by
  have hn := Complex.ofReal_ne_zero.mpr hR.ne'
  refine ⟨⟨h.pos,?_,?_,?_,?_,?_⟩,fun _ _ _ _ => differentiableAt_snd.const_mul _,
    fun _ _ _ _ => mul_div_cancel₀ _ hn⟩
  · exact fun _ _ => ratio_diff (h.diff _) (differentiableOn_const _) (fun _ _ => hn)
  · intro t ht
    simp [scale,h.zero t ht]
  · intro x _
    rw [scale,h.base,mul_div_cancel_left₀ _ hn]
  · exact fun _ ht _ _ _ _ he => mul_left_cancel₀ hn
      (h.inj _ ht ((div_left_inj₀ hn).mp he))
  · exact fun _ ht _ hx _ hy => disk_pair hx hy
      (fun hu => h.open_disk hR ht hu) (fun hu => h.open_disk hR (reflect_mem ht) hu)
      (fun hu => h.boundary hR ht hu) (fun hu => h.boundary hR (reflect_mem ht) hu)

theorem Stage.move (h : Stage S R p) (hR : 0 < R) (hh : Shift r R H) :
    ∃ F P, Moves r H p F P ∧ ∀ t ∈ ball 0 r, F t 1 = 1 := by
  induction h with
  | base => exact ⟨_,_,hh.start hR,fun _ ht => hh.boundary hR ht (by simp [T])⟩
  | branch _ hb _ ih =>
    obtain ⟨F,P,hF,_⟩ := ih
    exact hF.step hb

end Fiber
