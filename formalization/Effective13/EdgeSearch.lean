module

public import Effective13.EdgeExtension
public import Boundary12.PolynomialLoss
import Mathlib.Tactic.FieldSimp

/-! A single total search for a strictly larger algebraic radius and
an algebraic polynomial column in the edge case. Decisions on inputs
outside this case are made before requiring a certificate. -/

@[expose] public section
noncomputable section
open Polynomial

namespace Effective13

theorem ar_between {a b : ℝ} (h : a < b) : ∃ x : AR, a < (x:ℝ) ∧ (x:ℝ) < b := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
  refine ⟨(r:AR),?_⟩
  have he : ((r:AR):ℝ) = (r:ℝ) := map_ratCast AR.val r
  rw [he]
  exact ⟨hr,hr'⟩

def back (q : AR) (P : ℤ[X]) : PA :=
  (P.map (Int.castRingHom AR)).comp (C q⁻¹ * X)

theorem back_value (q : AR) (P : ℤ[X]) :
    AR.realize (back q P) =
      (P.map (Int.castRingHom ℝ)).comp (C (q:ℝ)⁻¹ * X) := by
  have he : AR.val.comp (Int.castRingHom AR) = Int.castRingHom ℝ := Subsingleton.elim _ _
  rw [AR.realize,back,Polynomial.map_comp,Polynomial.map_map,he,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,AR.val_apply,IntermediateField.coe_inv]

def backColumn (q : AR) (u : PairZ) : PairA := (back q u.1,back q u.2)

theorem backColumn_value (q : AR) (u : PairZ) (z : ℂ) :
    values (AR.row (backColumn q u)) z = values (toRealPair u) (z/(q:ℝ)) := by
  have hh : AR.row (backColumn q u) = Boundary12.compose (toRealPair u) (q:ℝ)⁻¹ :=
    Prod.ext (back_value _ _) (back_value _ _)
  rw [hh,div_eq_inv_mul,← Complex.ofReal_inv]
  exact Boundary12.compose_at _ _ _

variable {L : Family} {q : AR} {R : ℝ}

theorem strictAt_of_solution (h : Feasible (plants L) R) (hp : 0 < (q:ℝ)) (hr : (q:ℝ) < R) :
    ∃ u : PairA, strictAt L q u := by
  obtain ⟨u,hu⟩ := Boundary12.Feasible.radial_integer (V := plants L) h hp hr 0
  refine ⟨backColumn q u,(strictAt_iff hp.le _).mpr ?_⟩
  intro v hv z hz
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  have hq : ((q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hh := hu.2 i (z/(q:ℝ)) (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (div_le_one hp).mpr hz)
  rw [Boundary12.radial,mul_div_cancel₀ _ hq] at hh
  rw [backColumn_value]
  exact hh

def extension (t : Family × AR) (y : AR × PairA) :=
  reduced t.1 ∧ edgeTest t.1 t.2 → t.2 < y.1 ∧ strictAt t.1 y.1 y.2

theorem extension_exists (t : Family × AR) : ∃ y, extension t y := by
  rcases t with ⟨L,q⟩
  by_cases h : reduced L ∧ edgeTest L q
  swap
  · exact ⟨(0,0),fun h' => (h h').elim⟩
  obtain ⟨hr,v,_,he⟩ := h
  obtain ⟨b,hb⟩ : ∃ b, edge L q v b := he.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨R,hR,hf⟩ := edge_extension hr hb
  obtain ⟨x,hx,hx'⟩ := ar_between hR
  obtain ⟨u,hu⟩ := strictAt_of_solution hf ((show 0 < (q:ℝ) from hb.1).trans hx) hx'
  exact ⟨(x,u),fun _ => ⟨hx,hu⟩⟩

theorem extension_search :
    ∃ f : Family × AR → AR × PairA, Computable f ∧ ∀ t, extension t (f t) :=
  NumericCode.search (P := extension) (by unfold extension; fun_prop) extension_exists

def larger (L : Family) (q : AR) := extension_search.choose (L,q)

theorem larger_spec (hr : reduced L) (he : edgeTest L q) :
    q < (larger L q).1 ∧ strictAt L (larger L q).1 (larger L q).2 :=
  extension_search.choose_spec.2 (L,q) ⟨hr,he⟩

@[fun_prop] theorem larger_comp {α : Type} [Primcodable α] {l : α → Family} {q : α → AR}
    (h : Computable l) (g : Computable q) :
    Computable fun a => larger (l a) (q a) := extension_search.choose_spec.1.comp (h.pair g)

end Effective13
