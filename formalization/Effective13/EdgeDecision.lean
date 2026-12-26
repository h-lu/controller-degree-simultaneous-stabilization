module

public import Effective13.DiskDecision
public import Effective13.PolynomialEdge
import Mathlib.Tactic.Ring

/-! A decidable sufficient condition for strict extension past a first
collision. At a real endpoint only a row proportional to the selected
row imposes a sign constraint. -/

@[expose] public section
noncomputable section
open Polynomial Filter Set EdgeShift Metric
open scoped Topology ComplexConjugate

namespace Effective13

def dual (v : PairA) : PairA := NumericCode.Dense.bezout v

def compatible (L : Family) (q : AR) (v : PairA) (b : AR) :=
  ∀ w ∈ L, w ≠ v → ∀ x ∈ [q,-q], (cross w v).eval x = 0 →
    0 < (cross w v).eval 0 * (b * (pairing w (dual v)).eval x)

def edge (L : Family) (q : AR) (v : PairA) (b : AR) :=
  0 < q ∧ IsCoprime v.1 v.2 ∧ b ≠ 0 ∧ freeAt L q v ∧ compatible L q v b

def edgeTest (L : Family) (q : AR) :=
  ∃ v ∈ L, edge L q v 1 ∨ edge L q v (-1)

variable {α : Type} [Primcodable α] {f : α → PairA} {r t : α → AR} {l : α → Family}

@[fun_prop] theorem dual_comp (h : Computable f) : Computable fun a => dual (f a) :=
  NumericCode.Dense.bezout_comp h

@[fun_prop] theorem compatible_comp (hl : Computable l) (hr : Computable r)
    (hf : Computable f) (ht : Computable t) :
    ComputablePred fun a => compatible (l a) (r a) (f a) (t a) := by
  unfold compatible
  apply NumericCode.every hl
  apply ComputablePred.imp (by fun_prop)
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem edge_comp (hl : Computable l) (hr : Computable r)
    (hf : Computable f) (ht : Computable t) :
    ComputablePred fun a => edge (l a) (r a) (f a) (t a) := by
  unfold edge
  fun_prop

@[fun_prop] theorem edgeTest_comp (hl : Computable l) (hr : Computable r) :
    ComputablePred fun a => edgeTest (l a) (r a) := by
  unfold edgeTest
  apply NumericCode.some_mem hl
  fun_prop

variable {L : Family} {q b : AR} {v w : PairA}

theorem dual_one (hv : IsCoprime v.1 v.2) : pairing v (dual v) = 1 := by
  rw [pairing,mul_comm v.1,mul_comm v.2]
  exact NumericCode.Dense.bezout_spec v hv

theorem dual_at (hv : IsCoprime v.1 v.2) (z : ℂ) :
    product (values (AR.row v) z) (values (AR.row (dual v)) z) = 1 := by
  rw [← pairing_at,dual_one hv,AR.realize,Polynomial.map_one]
  exact eval₂_one ..

theorem cross_dual (hv : IsCoprime v.1 v.2) (w : PairA) (z : ℂ)
    (hc : atC (AR.realize (cross w v)) z = 0) :
    values (AR.row w) z =
      (atC (AR.realize (pairing w (dual v))) z) • values (AR.row v) z := by
  rw [pairing_at]
  rw [cross_at] at hc
  have h1 := dual_at hv z
  generalize values (AR.row w) z = a, values (AR.row v) z = d,
    values (AR.row (dual v)) z = c at *
  unfold Boundary12.det at hc
  unfold product at h1 ⊢
  apply Prod.ext
  · change a.1 = _ * d.1
    linear_combination -a.1*h1 + c.2*hc
  · change a.2 = _ * d.2
    linear_combination -a.2*h1 - c.1*hc

theorem edge_transverse (h : IsCoprime v.1 v.2)
    (hc : IsCoprime w.1 w.2) (z : ℂ) (hz : atC (AR.realize (cross w v)) z = 0) :
    atC (AR.realize (pairing w (dual v))) z ≠ 0 := by
  intro he
  have hf := cross_dual h w z hz
  rw [he,zero_smul] at hf
  exact (Boundary12.no_common_zero ((realize_coprime w).mpr hc) z).elim
    (fun hn => hn (congrArg Prod.fst hf)) (fun hn => hn (congrArg Prod.snd hf))

theorem compatible_sign (h : compatible L q v b) (hw : w ∈ L) (hne : w ≠ v)
    (x : ℝ) (hx : |x| = (q:ℝ)) (hz : (AR.realize (cross w v)).eval x = 0) :
    0 < (AR.realize (cross w v)).eval 0 * ((b:ℝ)*(AR.realize (pairing w (dual v))).eval x) := by
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ [q,-q], (y:ℝ) = x := by
    rcases le_total 0 x with hx'|hx'
    · exact ⟨q,by simp,by rwa [abs_of_nonneg hx',eq_comm] at hx⟩
    · rw [abs_of_nonpos hx'] at hx
      exact ⟨-q,by simp,by rw [IntermediateField.coe_neg,← hx,neg_neg]⟩
  rw [AR.realize_eval] at hz
  have he := h w hw hne y hy (Subtype.ext hz)
  rw [AR.realize_eval,show (0:ℝ) = ((0:AR):ℝ) from rfl,AR.realize_eval]
  exact he

end Effective13
