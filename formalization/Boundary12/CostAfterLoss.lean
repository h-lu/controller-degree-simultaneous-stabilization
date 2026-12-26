module

public import Boundary12.RelativeAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Closing the integer estimate on a fixed feasible disk. A smaller
positive loss may be used in the interpolation, since the resulting
polynomials can be dilated before rounding. -/

@[expose] public section
noncomputable section
open DiskIndex DiskBounds Metric

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {u : Row} {δ r M C K : ℝ}

def price (M K : ℝ) := 210003*K + M + 2

theorem price_pos (hm : 1 ≤ M) (hk : 0 < K) : 0 < price M K := by unfold price; linarith

theorem price_bounds (hm : 1 ≤ M) (hk : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    let t := 210000*K*baseCost δ
    let T₀ := price M K * baseCost δ
    t ≤ T₀ ∧ M ≤ Real.exp T₀ ∧ 2 * Real.exp t ≤ Real.exp T₀ ∧
      2 * Real.exp (t+3*K*baseCost δ) ≤ Real.exp T₀ := by
  have hl := (load_core hδ hδ' (show ‖(0:ℂ)‖ ≤ core δ by
    rw [norm_zero]; exact (core_pos hδ').le)).1
  have h₁ := mul_le_mul_of_nonneg_left hl (zero_le_one.trans hm)
  have h₂ := mul_pos hk (baseCost_pos hδ hδ')
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  dsimp only [price]
  refine ⟨by linarith,?_,?_,?_⟩
  · exact le_trans (by linarith) (Real.add_one_le_exp _)
  · exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add,Real.exp_le_exp]; linarith)
  · exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add,Real.exp_le_exp]; linarith)

theorem core_scale (hδ' : δ ≤ 1/2) (hr : 0 < r) (hr' : r ≤ 1-δ) :
    0 < r/core δ ∧ ∀ z ∈ E, ‖(↑(r/core δ : ℝ) : ℂ)*z‖ ≤ core δ := by
  have hc := core_pos hδ'
  have hs := div_pos hr hc
  have ht : r/core δ ≤ core δ := (div_le_iff₀ hc).mpr (by unfold core; nlinarith [sq_nonneg δ])
  refine ⟨hs,fun z hz => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp hz)).trans ht

theorem Ready.round (h : Ready (radial V (core δ)) u δ M C)
    (hm : 1 ≤ M) (hc : 0 < C) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1-δ) (e : ℝ) :
    ∃ v : PairZ, Works e (radial V r) (toRealPair v) ∧
      SizeAtMost v (8 * (price M (envelopeBound p M C) * baseCost δ) + 12) := by
  let K := envelopeBound p M C
  have hk : 0 < K := envelopeBound_pos p hm hc
  have hh := h.envelope hδ hδ' hm
  obtain ⟨P,Q,N,hd⟩ := hh.data hδ hδ' hk
  obtain ⟨b,hb,he⟩ := hd.pair hδ (h.symmetric hδ) h
  obtain ⟨hs,hx⟩ := core_scale hδ' hr hr'
  obtain ⟨ht,hM,ht₁,ht₂⟩ := price_bounds hm hk hδ hδ'
  have ha (i) (z : ℂ) : radial V r i z =
      radial V (core δ) i (↑(r/core δ : ℝ) * z) := by
    simp only [radial,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (core_pos hδ').ne']
  apply integer_exponential (u := compose b (r/core δ)) e
  · rw [compose_degree _ hs]
    exact (Nat.cast_le.mpr hb).trans (hd.degree.trans ht)
  · intro z hz
    rw [compose_at]
    exact (h.upper_column hm hδ hδ' hd (hx z hz) (he _ (hx z hz))).trans ht₁
  · intro i z hz
    rw [ha]
    exact (h.rows _ _ (closedBall_subset_ball (width_gt hδ) (core_mem hδ (hx z hz)))).trans hM
  · intro i z hz
    rw [ha,compose_at]
    have hl := h.lower_column hm hδ hδ' hk hh hd (hx z hz) (he _ (hx z hz)) i
    rw [mul_left_comm,← mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _))

theorem Feasible.uniform_integer (hp : 3 ≤ p) (hd : DistinctPlants V) (hf : Feasible V 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ r : ℝ, 0 < r → r ≤ 1-δ →
      ∀ e : ℝ, ∃ v : PairZ, Works e (radial V r) (toRealPair v) ∧ SizeAtMost v (B * baseCost δ) := by
  obtain ⟨η,M,C,hη,hm,hc,h⟩ := hf.ready hp hd
  let D₀ := price M (envelopeBound p M C)
  have hD : 0 < D₀ := price_pos hm (envelopeBound_pos p hm hc)
  let A := max 1 (baseCost η)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' := zero_lt_one.trans_le hA
  refine ⟨8*D₀*A+12,by positivity,fun δ hδ hδ' r hr hr' e => ?_⟩
  have h₁ : 0 < min δ η := lt_min hδ hη
  have h₂ := (min_le_left δ η).trans hδ'
  obtain ⟨u,hu⟩ := h _ h₁ h₂ (min_le_right _ _)
  obtain ⟨v,hv,hs⟩ := hu.round hm hc h₁ h₂ hr
    (hr'.trans (sub_le_sub_left (min_le_left _ _) _)) e
  have hl := (load_core hδ hδ' (show ‖(0:ℂ)‖ ≤ core δ by
    rw [norm_zero]; exact (core_pos hδ').le)).1
  have ht : baseCost (min δ η) ≤ A * baseCost δ := by
    rcases le_total δ η with h'|h'
    · rw [min_eq_left h']
      exact le_mul_of_one_le_left (baseCost_pos hδ hδ').le hA
    · rw [min_eq_right h']
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hA'.le hl)
  exact ⟨v,hv,hs.mono (by linarith [mul_le_mul_of_nonneg_left ht hD.le])⟩

end Boundary12
