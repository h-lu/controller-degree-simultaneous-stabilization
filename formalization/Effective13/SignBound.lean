module

public import Effective13.OpenSolution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! If a free row fails the outward sign test for both choices of sign,
an analytic solution on a larger disk has bounded value in that chart. -/

@[expose] public section
noncomputable section
open Metric
open scoped ComplexConjugate

namespace Effective13

variable {L : Family} {b q : AR} {R : ℝ} {u : Row} {n : ℕ} {v w : PairA}

def residue (v : PairA) (u : Row) :=
  Boundary12.det (u 0) (values (AR.row (dual v)) 0)

theorem split_column (d c y : ℂ × ℂ) (hc : product d c = 1) :
    y = product d y • c - Boundary12.det y c • Boundary12.turnRow d := by
  unfold product at hc
  apply Prod.ext
  · change y.1 = (d.1*y.1 + d.2*y.2)*c.1 - (y.1*c.2-y.2*c.1)*(-d.2)
    linear_combination -y.1*hc
  · change y.2 = (d.1*y.1 + d.2*y.2)*c.2 - (y.1*c.2-y.2*c.1)*d.1
    linear_combination -y.2*hc

theorem split_eval (a d c y : ℂ × ℂ) (hc : product d c = 1) :
    product a y = Boundary12.det y c * Boundary12.det a d + product d y * product a c := by
  unfold product at hc ⊢
  unfold Boundary12.det
  linear_combination -(a.1*y.1 + a.2*y.2)*hc

theorem OpenSolution.origin_real (h : OpenSolution L R u) (hr : 0 < R) (v : PairA) :
    ((resp v u 0).re : ℂ) = resp v u 0 := by
  simpa using h.resp_real v (x := 0) (by simpa using hr)

theorem OpenSolution.residue_real (h : OpenSolution L R u) (hr : 0 < R) (v : PairA) :
    ((residue v u).re : ℂ) = residue v u := by
  have he := h.real_axis (x := 0) (by simpa using hr)
  simp only [Complex.ofReal_zero] at he
  apply Complex.conj_eq_iff_re.mp
  unfold residue Boundary12.det values AR.row
  simp only [real_at_origin,map_sub,map_mul,Complex.conj_ofReal,he]

theorem OpenSolution.split (h : OpenSolution L R u) (hr : 0 < R)
    (hc : IsCoprime v.1 v.2) (w : PairA) :
    (resp w u 0).re = (residue v u).re * (((cross w v).eval (0 : AR) : AR) : ℝ) +
      (resp v u 0).re * (((pairing w (dual v)).eval (0 : AR) : AR) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,h.origin_real hr,
    h.origin_real hr,h.residue_real hr,← real_at_origin,← real_at_origin,cross_at,pairing_at]
  exact split_eval _ _ _ _ (dual_at hc _)

theorem OpenSolution.contact (h : OpenSolution L R u)
    (hc : IsCoprime v.1 v.2) (hv : v ∈ L) (hw : w ∈ L) {x : AR}
    (hx : |(x:ℝ)| < R) (he : (cross w v).eval x = 0) :
    0 < (resp w u 0).re * ((resp v u 0).re * (((pairing w (dual v)).eval x : AR) : ℝ)) := by
  have ha (P : PA) : atC (AR.realize P) ((x:ℝ):ℂ) = (((P.eval x : AR) : ℝ):ℂ) :=
    (Boundary12.atC_real _ _).trans (congrArg Complex.ofReal (AR.realize_eval _ _))
  have hs := cross_dual hc w ((x:ℝ):ℂ) (by rw [ha,he]; rfl)
  rw [ha] at hs
  have hs' : (resp w u (x:ℝ)).re =
      (((pairing w (dual v)).eval x : AR) : ℝ) * (resp v u (x:ℝ)).re := by
    unfold resp product
    rw [hs,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
      mul_assoc,mul_assoc,← mul_add,Complex.re_ofReal_mul]
  have h1 := h.sign hw hx
  have h2 := h.sign hv hx
  rw [hs'] at h1
  exact pos_of_mul_pos_left (b := (resp v u (x:ℝ)).re^2)
    (by convert mul_pos h1 h2 using 1; ring) (sq_nonneg _)

theorem sign_small {x y z : ℝ} (hp : 0 < (x+y)*z) (hn : x*z ≤ 0) : |x| ≤ |y| := by
  rw [add_mul] at hp
  have h : |x*z| ≤ |y*z| := by
    rw [abs_of_nonpos hn,abs_of_pos (show 0 < y*z by linarith)]
    linarith
  rw [abs_mul,abs_mul] at h
  exact le_of_mul_le_mul_right h (abs_pos.mpr (right_ne_zero_of_mul
    (show 0 < (x+y)*z by rwa [add_mul]).ne'))

theorem SignCase.residue_bound (hs : SignCase L R v) (h : OpenSolution L R u)
    (hv : v ∈ L) (hc : IsCoprime v.1 v.2) (hc' : RowCap n L b v) (hb : 0 ≤ b) :
    ‖residue v u‖ ≤ (n:ℝ)^2 * ‖resp v u 0‖ := by
  obtain ⟨q,hq,hR,hf,he⟩ := hs
  have hr := (show 0 < (q:ℝ) from hq).trans hR
  obtain ⟨s,hs,hsg⟩ : ∃ s : AR, (s = 1 ∨ s = -1) ∧
      0 ≤ (residue v u).re * (resp v u 0).re * (s:ℝ) := by
    rcases le_total 0 ((residue v u).re * (resp v u 0).re) with h'|h'
    · exact ⟨1,Or.inl rfl,by simpa using h'⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h'⟩
  have hn : ¬ compatible L q v s := by
    intro ht
    apply he
    refine ⟨v,hv,?_⟩
    rcases hs with rfl|rfl
    · exact Or.inl ⟨hq,hc,one_ne_zero,hf,ht⟩
    · exact Or.inr ⟨hq,hc,neg_ne_zero.mpr one_ne_zero,hf,ht⟩
  unfold compatible at hn
  push Not at hn
  obtain ⟨w,hw,hne,x,hx,hd,hn⟩ := hn
  have hx' : |(x:ℝ)| < R := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx|hx <;> rw [hx] <;> simpa [abs_of_pos (show 0 < (q:ℝ) from hq)] using hR
  have hp := h.contact hc hv hw hx' hd
  rw [h.split hr hc w] at hp
  let D := (cross w v).eval 0
  let A := (pairing w (dual v)).eval x
  let B := (pairing w (dual v)).eval 0
  have ht : (D:ℝ) * ((s:ℝ)*(A:ℝ)) ≤ 0 := hn
  have ht' : (s:ℝ)^2 = 1 := by rcases hs with rfl|rfl <;> simp
  have ht'' : (residue v u).re * (D:ℝ) * ((resp v u 0).re * (A:ℝ)) ≤ 0 := by
    convert mul_nonpos_of_nonneg_of_nonpos hsg ht using 1
    linear_combination -(residue v u).re*(D:ℝ)*(resp v u 0).re*(A:ℝ)*ht'
  have hsmall : |(residue v u).re| * |(D:ℝ)| ≤ |(resp v u 0).re| * |(B:ℝ)| := by
    rw [← abs_mul,← abs_mul]
    exact sign_small hp ht''
  have hD := (hc'.2.2 w hw).1.at_zero
    ((offOpen_iff hq _).mp (hf w hw hne) 0 (by rw [norm_zero]; exact hq))
  have hB := (hc'.2.2 w hw).2.1.eval (z := 0) (by rw [norm_zero]; exact hb)
  rw [real_at_origin,Complex.norm_real,Real.norm_eq_abs] at hD hB
  rw [← h.residue_real hr v,← h.origin_real hr v,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ |(residue v u).re| * (n * |(D:ℝ)|) :=
      le_mul_of_one_le_right (abs_nonneg _) hD
    _ = n * (|(residue v u).re| * |(D:ℝ)|) := by ring
    _ ≤ n * (|(resp v u 0).re| * n) :=
      mul_le_mul_of_nonneg_left (hsmall.trans (mul_le_mul_of_nonneg_left hB (abs_nonneg _)))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem SignCase.origin (hs : SignCase L R v) (h : OpenSolution L R u)
    (hv : v ∈ L) (hc : IsCoprime v.1 v.2) (hc' : RowCap n L b v) (hb : 0 ≤ b) :
    ‖u 0‖ ≤ ((n:ℝ) + n^2*n) * ‖resp v u 0‖ := by
  have he := congrArg norm (split_column _ _ (u 0) (dual_at hc 0))
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Boundary12.norm_turn]
  change ‖resp v u 0‖ * _ + ‖residue v u‖ * _ ≤ _
  have hz : ‖(0:ℂ)‖ ≤ (b:ℝ) := by rw [norm_zero]; exact hb
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc'.2.1.eval hz) (norm_nonneg _))
    (mul_le_mul (hs.residue_bound h hv hc hc' hb) (hc'.1.eval hz)
      (norm_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end Effective13
