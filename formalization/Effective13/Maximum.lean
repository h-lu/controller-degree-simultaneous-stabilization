module

public import Effective13.CompactWindow
public import Boundary12.Dilation
import Mathlib.Tactic.Linarith

/-! A single solution for a whole nonempty window. The maximizer
is an existence statement and is not used as input to a computation. -/

@[expose] public section
noncomputable section
open Set Metric
open scoped ComplexConjugate

namespace Effective13

variable {p : ℕ} {V : Fin p → PairR} {e a b R : ℝ}

theorem window_maximum (hp : 3 ≤ p) (hd : DistinctPlants V) (hv : ProperRows e V)
    (ha : 0 < a) (h : ∃ R ∈ Icc a b, Feasible V R) :
    ∃ Q ∈ Icc a b, Feasible V Q ∧ ∀ R ∈ Icc a b, Feasible V R → R ≤ Q := by
  let S := {R | R ∈ Icc a b ∧ Feasible V R}
  have hs : S.Nonempty := h
  have hb : BddAbove S := ⟨b,fun _ hx => hx.1.2⟩
  obtain ⟨x,hx⟩ := h
  have hl : a ≤ sSup S := hx.1.1.trans (le_csSup hb (show x ∈ S from hx))
  refine ⟨sSup S,⟨hl,csSup_le hs (fun _ hx => hx.1.2)⟩,?_,
    fun r hr hf => le_csSup hb (show r ∈ S from ⟨hr,hf⟩)⟩
  refine Boundary12.feasible_closed (V := V) (e := e) hp hv hd (ha.trans_le hl) ?_
  intro r _ hr
  obtain ⟨q,hq,hq'⟩ := exists_lt_of_lt_csSup hs hr
  exact Boundary12.Feasible.mono (V := V) (R := q) hq.2 hq'.le

theorem window_column (hp : 3 ≤ p) (hd : DistinctPlants V) (hv : ProperRows e V)
    (ha : 0 < a) (h : ∃ R ∈ Icc a b, Feasible V R) :
    ∃ Q ∈ Icc a b, ∃ u : Row, DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, u (conj z) = (conj (u z).1,conj (u z).2) ∧
        ∀ i, product (radial V Q i z) (u z) ≠ 0) ∧
      ∀ R ∈ Icc a b, Feasible V R → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
        ∃ r : ℝ, 0 < r ∧ r ≤ 1-δ ∧
          ∀ i z, radial V (R*(1-δ)) i z = radial V Q i (r*z) := by
  obtain ⟨Q,hQ,hf,hall⟩ := window_maximum hp hd hv ha h
  have hp' := ha.trans_le hQ.1
  have hf' : Boundary12.Feasible (Boundary12.dilate V Q) 1 :=
    (Boundary12.feasible_dilate_iff hp').mpr (by rw [mul_one]; exact hf)
  obtain ⟨u,hu,hs⟩ := hf'
  refine ⟨Q,hQ,u,hu.mono (fun _ hz => mem_ball_zero_iff.mp hz),?_,?_⟩
  · intro z hz
    obtain ⟨hc,hn⟩ := hs z (mem_ball_zero_iff.mp hz)
    refine ⟨hc,fun i => ?_⟩
    have hrow := congrFun (congrFun (Boundary12.rows_dilate V Q) i) z
    rw [← show Boundary12.values (Boundary12.dilate V Q i) z = radial V Q i z from hrow]
    exact hn i
  · intro R hR hf δ _ hδ
    have hr := ha.trans_le hR.1
    have h' : 0 < 1-δ := by linarith
    refine ⟨R*(1-δ)/Q,by positivity,(div_le_iff₀ hp').mpr ?_,fun i z => ?_⟩
    · rw [mul_comm (1-δ)]
      exact mul_le_mul_of_nonneg_right (hall R hR hf) h'.le
    · simp only [radial,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ hp'.ne']

end Effective13
