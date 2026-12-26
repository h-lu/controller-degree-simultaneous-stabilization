module

public import Effective13.RadiusCases
public import Boundary12.AnchorAlgebra
import Mathlib.Tactic.Linarith

/-! The algebraic rows still act on arbitrary analytic columns. The whole
trial disk is open, including for a column chosen by the finite searches. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped ComplexConjugate

namespace Effective13

def resp (v : PairA) (u : Row) (z : ℂ) := product (values (AR.row v) z) (u z)

structure OpenSolution (L : Family) (R : ℝ) (u : Row) : Prop where
  diff : DifferentiableOn ℂ u (ball 0 R)
  real : ∀ z ∈ ball (0:ℂ) R, u (conj z) = (conj (u z).1, conj (u z).2)
  ok : ∀ v ∈ L, ∀ z ∈ ball (0:ℂ) R, resp v u z ≠ 0

variable {L : Family} {a b : AR} {R : ℝ} {u : Row} {n p : ℕ} {V : Fin p → PairR}
  {v w : PairA}

theorem Feasible.openSolution (h : Feasible V R) (he : L.map AR.row = List.ofFn V) :
    ∃ u, OpenSolution L R u := by
  obtain ⟨u,hd,hu⟩ := h
  refine ⟨u,hd.mono (fun _ hz => mem_ball_zero_iff.mp hz),
    fun z hz => (hu z (mem_ball_zero_iff.mp hz)).1,?_⟩
  intro v hv z hz
  have hm := List.mem_map_of_mem (f := AR.row) hv
  rw [he,List.mem_ofFn] at hm
  obtain ⟨i,hi⟩ := hm
  unfold resp
  rw [← hi]
  exact (hu z (mem_ball_zero_iff.mp hz)).2 i

theorem PolyCase.solution (h : PolyCase n L b R) (hr : 0 < R) (hb : 0 ≤ b) :
    ∃ u, OpenSolution L R u ∧ ∀ v ∈ L, ‖u 0‖ ≤ (n:ℝ)^2 * ‖resp v u 0‖ := by
  obtain ⟨q,hq,c,hc,hb'⟩ := h
  have ho : OpenSolution L R (values (AR.row c)) := by
    refine ⟨(Boundary12.values_diff _).differentiableOn,fun z _ =>
      Prod.ext (Boundary12.atC_conj _ z) (Boundary12.atC_conj _ z),?_⟩
    intro v hv z hz
    unfold resp
    rw [← pairing_at]
    exact (offOpen_iff (q := q) (hr.trans_le hq) _).mp (hc v hv) z
      ((mem_ball_zero_iff.mp hz).trans_le hq)
  refine ⟨_,ho,fun v hv => ?_⟩
  have hn := ho.ok v hv 0 (mem_ball_self hr)
  unfold resp at hn ⊢
  rw [← pairing_at] at hn ⊢
  rw [sq,mul_assoc]
  exact (hb'.1.eval (z := 0) (by rw [norm_zero]; exact hb)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) ((hb'.2 v hv).at_zero hn))

namespace OpenSolution

theorem diff_resp (h : OpenSolution L R u) (v : PairA) :
    DifferentiableOn ℂ (resp v u) (ball 0 R) :=
  Boundary12.product_diff (Boundary12.values_diff _).differentiableOn h.diff

theorem real_axis (h : OpenSolution L R u) {x : ℝ} (hx : |x| < R) :
    conj (u x).1 = (u x).1 ∧ conj (u x).2 = (u x).2 := by
  have he := h.real x (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
  rw [Complex.conj_ofReal] at he
  exact ⟨congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩

theorem resp_real (h : OpenSolution L R u) (v : PairA) {x : ℝ} (hx : |x| < R) :
    ((resp v u x).re : ℂ) = resp v u x := by
  apply Complex.conj_eq_iff_re.mp
  unfold resp product values
  change conj (Boundary12.atC _ _ * _ + Boundary12.atC _ _ * _) = _
  rw [map_add,map_mul,map_mul,← Boundary12.atC_conj,← Boundary12.atC_conj,
    Complex.conj_ofReal,(h.real_axis hx).1,(h.real_axis hx).2]
  rfl

theorem sign (h : OpenSolution L R u) (hv : v ∈ L) {x : ℝ} (hx : |x| < R) :
    0 < (resp v u 0).re * (resp v u x).re := by
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*x| < R := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hx
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ((t*x:ℝ):ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact hm t ht
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (resp v u ((t*x:ℝ):ℂ)).re ≠ 0 := by
    intro he
    exact h.ok v hv _ (hz t ht) ((h.resp_real v (hm t ht)).symm.trans (by rw [he]; simp))
  let f := fun t : ℝ => (resp v u 0).re * (resp v u ((t*x:ℝ):ℂ)).re
  have hc : ContinuousOn f (Icc 0 1) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((h.diff_resp v).continuousOn.comp (by fun_prop) hz))
  have h₀ : (resp v u 0).re ≠ 0 := by simpa using hn 0 (left_mem_Icc.mpr zero_le_one)
  by_contra! he
  have h₁ : f 1 ≤ 0 := by simpa [f] using he
  have h₂ : 0 < f 0 := by simpa [f] using mul_self_pos.mpr h₀
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨h₁,h₂.le⟩)
  exact mul_ne_zero h₀ (hn _ ht) he'

end OpenSolution
end Effective13
