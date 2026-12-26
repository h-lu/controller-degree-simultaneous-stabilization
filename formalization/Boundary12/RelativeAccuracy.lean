module

public import Boundary12.RealInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Error transfer from the interpolant to every row and the absolute
sizes needed for dyadic rounding. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric Polynomial

namespace Boundary12

variable {p : ℕ} {W : Fin p → Row} {u : Row} {δ K M C : ℝ} {x : ℂ} {Q : ℂ[X]}

theorem load_core (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : ‖x‖ ≤ core δ) :
    1 ≤ baseCost δ ∧ 1/(1-‖x‖) ≤ Real.exp (loss δ) ∧ loadAt δ x ≤ 3 * baseCost δ := by
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have hi : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr (by linarith)
  have hb : loss δ ≤ baseCost δ := le_mul_of_one_le_left (by linarith) hi
  have hc : δ⁻¹ ≤ baseCost δ := le_mul_of_one_le_right (by positivity) hl
  have hx' := sub_pos.mpr (hx.trans_lt (core_lt hδ))
  have hs : 1/(1-‖x‖) ≤ 2/δ := (div_le_div_iff₀ hx' hδ).mpr (by unfold core at hx; linarith)
  refine ⟨hl.trans hb,by rwa [loss,Real.exp_log (by positivity)],?_⟩
  rw [div_eq_mul_inv (2:ℝ)] at hs
  unfold loadAt
  linarith

theorem tolerance_le (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : ‖x‖ ≤ core δ)
    {H : ℂ → ℝ} (hh : 8*loss δ ≤ H x) (Q : ℂ[X]) :
    tolerance H Q x ≤ ‖Q.eval x‖ := by
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have he := (load_core hδ hδ' hx).2.1
  have ha : Real.exp (-H x) * Real.exp (loss δ) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  unfold tolerance
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ha)

theorem Ready.relative (h : Ready W u δ M C) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hm : 1 ≤ M) (hx : ‖x‖ ≤ core δ) (Q : ℂ[X]) (i : Fin p) :
    4*M*tolerance (Boundary12.envelope W u δ M) Q x ≤ ‖Q.eval x‖ * ‖output (W i) u x‖ := by
  have hx' := closedBall_subset_ball (width_gt hδ) (core_mem hδ hx)
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have he := (load_core hδ hδ' hx).2.1
  have hp := norm_pos_iff.mpr (h.avoid i x hx')
  have hm' := zero_lt_one.trans_le hm
  have ht := h.dominates hm i hx'
  let H := Boundary12.envelope W u δ M
  have ha : 4*M * Real.exp (-H x) * Real.exp (loss δ) ≤ ‖output (W i) u x‖ := by
    rw [← Real.log_le_log_iff (by positivity) hp,Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (by norm_num) hm'.ne',
      Real.log_exp,Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hb := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*M*Real.exp (-H x))).trans ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  unfold H tolerance
  exact le_of_eq (by ring)

theorem transfer_product {a b v : ℂ × ℂ} {q : ℂ} {ε : ℝ} (ha : ‖a‖ ≤ M)
    (he : ‖q • v - b‖ ≤ ε) (hl : 4*M*ε ≤ ‖q‖ * ‖product a v‖) :
    ‖q‖ * ‖product a v‖ ≤ 2 * ‖product a b‖ := by
  have hm := (norm_nonneg _).trans ha
  rw [Prod.norm_def,max_le_iff] at ha he
  have he' : q * product a v - product a b = product a (q • v - b) := by
    simp only [product,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h := norm_sub_norm_le (q * product a v) (product a b)
  rw [norm_mul,he'] at h
  have h₁ := h.trans (norm_add_le (a.1 * (q • v - b).1) (a.2 * (q • v - b).2))
  rw [norm_mul,norm_mul] at h₁
  linarith [mul_le_mul ha.1 he.1 (norm_nonneg _) hm,mul_le_mul ha.2 he.2 (norm_nonneg _) hm]

end Boundary12

namespace Boundary12

variable {p : ℕ} {W : Fin p → Row} {u : Row} {δ K M C t : ℝ} {x : ℂ}
  {P Q : ℂ[X]} {N : ℕ} {b : PairR}

theorem Ready.height (h : Ready W u δ M C) (hm : 1 ≤ M) (hδ : 0 < δ)
    (hx : ‖x‖ ≤ core δ) : 8*loss δ ≤ Boundary12.envelope W u δ M x := by
  have hx' := closedBall_subset_ball (width_gt hδ) (core_mem hδ hx)
  exact le_add_of_le_of_nonneg (by linarith [Real.log_nonneg hm])
    (Finset.sum_nonneg fun i _ => (h.positive i _ hx').le)

theorem Ready.upper_column (h : Ready W u δ M C) (hm : 1 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hd : InterpolationData δ t (Boundary12.envelope W u δ M) P Q N)
    (hx : ‖x‖ ≤ core δ)
    (he : ‖Q.eval x • u x - values b x‖ ≤ tolerance (Boundary12.envelope W u δ M) Q x) :
    ‖values b x‖ ≤ 2 * Real.exp t := by
  have hx' := closedBall_subset_ball (width_gt hδ) (core_mem hδ hx)
  have hn := norm_pos_iff.mpr (hd.basic.den_ne x (core_mem hδ hx))
  have ht := (Real.log_le_iff_le_exp hn).mp (abs_le.mp (hd.den_log _ hx)).2
  have hl := he.trans (tolerance_le hδ hδ' hx (h.height hm hδ hx) Q)
  have hh := norm_sub_norm_le (values b x) (Q.eval x • u x)
  rw [norm_sub_rev,norm_smul] at hh
  linarith [mul_le_of_le_one_right hn.le (h.bound _ hx')]

theorem Ready.lower_column (h : Ready W u δ M C) (hm : 1 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hk : 0 < K) (hh : Envelope δ K (Boundary12.envelope W u δ M))
    (hd : InterpolationData δ t (Boundary12.envelope W u δ M) P Q N)
    (hx : ‖x‖ ≤ core δ)
    (he : ‖Q.eval x • u x - values b x‖ ≤ tolerance (Boundary12.envelope W u δ M) Q x)
    (i : Fin p) :
    1 ≤ Real.exp (t + 3*K*baseCost δ) * (2 * ‖product (W i x) (values b x)‖) := by
  have hx' := closedBall_subset_ball (width_gt hδ) (core_mem hδ hx)
  have hy := hh.upper _ (zero_disk.mpr (hx.trans_lt (core_lt hδ)))
  have hl := h.dominates hm i hx'
  have hz := mul_le_mul_of_nonneg_left (load_core hδ hδ' hx).2.2 hk.le
  have hn := norm_pos_iff.mpr (hd.basic.den_ne x (core_mem hδ hx))
  have hp := norm_pos_iff.mpr (h.avoid i _ hx')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (transfer_product (h.rows i _ hx') he (h.relative hδ hδ' hm hx Q i)) (Real.exp_pos _).le)
  change 1 ≤ _ * (‖Q.eval x‖ * ‖output (W i) u x‖)
  rw [← Real.log_le_log_iff zero_lt_one (by positivity),Real.log_one,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul hn.ne' hp.ne']
  have h₁ : 1 ≤ loss δ := log_loss hδ hδ'
  linarith [(abs_le.mp (hd.den_log x hx)).1,Real.log_nonneg hm]

end Boundary12
