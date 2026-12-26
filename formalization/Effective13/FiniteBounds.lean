module

public import Effective13.FreeSearch
import Mathlib.Tactic.Linarith

/-! Simultaneous upper and nonzero lower bounds. The comparison tests
are decidable by algebraic arithmetic; their real interpretations are
used without rounding in subsequent estimates. -/

@[expose] public section
noncomputable section
open Polynomial Filter Set

namespace Effective13

namespace AR

def absolute (x : AR) : AR := if 0 ≤ x then x else -x

@[simp] theorem absolute_val (x : AR) : (absolute x : ℝ) = |(x:ℝ)| := by
  unfold absolute
  split
  · exact (abs_of_nonneg ‹_›).symm
  · exact (abs_of_neg (lt_of_not_ge ‹_›)).symm

@[simp] theorem val_nat (n : ℕ) : ((n:AR) : ℝ) = n := map_natCast val n

@[fun_prop] theorem absolute_comp {α : Type} [Primcodable α] {f : α → AR} (hf : Computable f) :
    Computable fun a => absolute (f a) := by unfold absolute; fun_prop

def major (b : AR) (P : PA) :=
  ∑ i ∈ Finset.range (P.natDegree+1), absolute (P.coeff i) * b^i

@[fun_prop] theorem major_comp {α : Type} [Primcodable α] {b : α → AR} {p : α → PA}
    (h : Computable b) (k : Computable p) :
    Computable fun a => major (b a) (p a) := by
  unfold major
  apply NumericCode.sum_range <;> fun_prop

theorem major_val (b : AR) (P : PA) : (major b P : ℝ) =
    ∑ i ∈ Finset.range (P.natDegree+1), |(P.coeff i : ℝ)| * (b:ℝ)^i := by
  change val _ = _
  simp only [major,map_sum,map_mul,map_pow,val_apply,absolute_val]

theorem eval_major {b : AR} (P : PA) {z : ℂ} (hz : ‖z‖ ≤ (b:ℝ)) :
    ‖atC (realize P) z‖ ≤ (major b P : ℝ) := by
  rw [major_val,atC,eval₂_eq_sum_range,realize_degree]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow,realize_coeff]
  change ‖((P.coeff i:ℝ):ℂ)‖ * _ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (abs_nonneg _)

end AR

def Limited (n : ℕ) (x : AR) :=
  |(x:ℝ)| ≤ n ∧ ((x:ℝ) ≠ 0 → 1 ≤ (n:ℝ)*|(x:ℝ)|)

theorem limited_iff (n : ℕ) (x : AR) : Limited n x ↔
    AR.absolute x ≤ (n:AR) ∧ (x ≠ 0 → 1 ≤ (n:AR) * AR.absolute x) := by
  have he : x ≠ 0 ↔ (x:ℝ) ≠ 0 :=
    not_congr (show x = 0 ↔ (x:ℝ) = 0 from ⟨fun h => by rw [h]; rfl,fun h => Subtype.ext h⟩)
  rw [he]
  change Limited n x ↔ (AR.absolute x:ℝ) ≤ ((n:AR):ℝ) ∧
    ((x:ℝ) ≠ 0 → (1:ℝ) ≤ (((n:AR) * AR.absolute x : AR):ℝ))
  rw [IntermediateField.coe_mul,AR.absolute_val,AR.val_nat]
  rfl

theorem limited_eventually (x : AR) : ∀ᶠ n in atTop, Limited n x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (|(x:ℝ)| + |(x:ℝ)|⁻¹)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := hm.trans_le (Nat.cast_le.mpr hn)
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.le,fun hx =>
    (inv_le_iff_one_le_mul₀ (abs_pos.mpr hx)).mp
      ((le_add_of_nonneg_left (abs_nonneg _)).trans h.le)⟩

def BPoly (n : ℕ) (b : AR) (P : PA) :=
  P.natDegree ≤ n ∧ Limited n (AR.major b P) ∧ Limited n P.leadingCoeff ∧ Limited n (P.eval 0)

def BRow (n : ℕ) (b : AR) (v : PairA) := BPoly n b v.1 ∧ BPoly n b v.2

theorem bound_poly (b : AR) (P : PA) : ∀ᶠ n in atTop, BPoly n b P :=
  (eventually_ge_atTop _).and ((limited_eventually _).and
    ((limited_eventually _).and (limited_eventually _)))

theorem bound_row (b : AR) (v : PairA) : ∀ᶠ n in atTop, BRow n b v :=
  (bound_poly _ _).and (bound_poly _ _)

variable {α : Type} [Primcodable α] {k : α → ℕ} {f : α → AR}

@[fun_prop] theorem limited_comp (h : Computable k) (g : Computable f) :
    ComputablePred fun a => Limited (k a) (f a) := by
  simp only [limited_iff]
  fun_prop

@[fun_prop] theorem bpoly_comp {p : α → PA} (h : Computable k) (g : Computable f)
    (u : Computable p) : ComputablePred fun a => BPoly (k a) (f a) (p a) := by
  unfold BPoly
  fun_prop

@[fun_prop] theorem brow_comp {p : α → PairA} (h : Computable k) (g : Computable f)
    (u : Computable p) : ComputablePred fun a => BRow (k a) (f a) (p a) := by
  unfold BRow
  fun_prop

variable {n : ℕ} {b : AR} {P : PA} {v : PairA} {z : ℂ}

theorem BPoly.eval (h : BPoly n b P) (hz : ‖z‖ ≤ (b:ℝ)) :
    ‖atC (AR.realize P) z‖ ≤ n :=
  (AR.eval_major _ hz).trans ((le_abs_self _).trans h.2.1.1)

theorem BRow.eval (h : BRow n b v) (hz : ‖z‖ ≤ (b:ℝ)) :
    ‖values (AR.row v) z‖ ≤ n :=
  max_le (h.1.eval hz) (h.2.eval hz)

theorem real_at_origin (P : PA) : atC (AR.realize P) 0 = (((P.eval 0 : AR) : ℝ):ℂ) := by
  rw [← Complex.ofReal_zero]
  exact (Boundary12.atC_real _ _).trans (congrArg Complex.ofReal (AR.realize_eval P 0))

theorem BPoly.at_zero (h : BPoly n b P) (hn : atC (AR.realize P) 0 ≠ 0) :
    1 ≤ n * ‖atC (AR.realize P) 0‖ := by
  rw [real_at_origin] at hn ⊢
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h.2.2.2.2 (Complex.ofReal_ne_zero.mp hn)

end Effective13
