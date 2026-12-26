module

public import Effective13.Statement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Field.Rat

/-! Existence and uniqueness of the data represented by the frozen input format.
No squarefreeness or irreducibility is required of a name. -/

@[expose] public section
noncomputable section
open Polynomial Filter Set
open scoped Topology

namespace Effective13

def encodeRat (q : ℚ) : ℤ × ℕ := (q.num,q.den-1)

theorem rational_encode (q : ℚ) : rational (encodeRat q) = q := by
  simp only [encodeRat,rational,Rat.cast_def]
  rw [← Nat.cast_add_one,Nat.sub_add_cancel q.den_pos]

theorem root_name {x : ℝ} (hx : IsAlgebraic ℚ x) : ∃ c, NamesRoot c x := by
  obtain ⟨P,hP,hx'⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hx
  have hp : P.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr hP
  have hi := (Polynomial.eventually_cofinite_not_isRoot hp).filter_mono (nhdsNE_le_cofinite x)
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hl
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hu
  refine ⟨(P.coeffList.reverse,encodeRat r,encodeRat s),?_⟩
  simp only [NamesRoot,rational_encode,ofCoeffList_reverse_coeffList]
  refine ⟨hP,hr',hs,?_,fun y hy hy' hy0 => ?_⟩
  · rwa [aeval_def] at hx'
  · by_contra hne
    apply hlu (show y ∈ Ioo l u from ⟨hr.trans hy,hy'.trans hs'⟩) hne
    rw [IsRoot.def,eval_map]
    exact hy0

theorem NamesRoot.unique {c : RootCode} {x y : ℝ}
    (hx : NamesRoot c x) (hy : NamesRoot c y) : x = y :=
  (hx.2.2.2.2 y hy.2.1 hy.2.2.1 hy.2.2.2.1).symm

theorem NamesRoot.algebraic {c : RootCode} {x : ℝ} (h : NamesRoot c x) :
    IsAlgebraic ℚ x := by
  apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp
  exact ⟨ofCoeffList c.1,h.1,by rw [aeval_def]; exact h.2.2.2.1⟩

theorem name_list {α β : Type} {R : α → β → Prop} {l : List β}
    (h : ∀ x ∈ l, ∃ c, R c x) : ∃ code : List α, List.Forall₂ R code l := by
  induction l with
  | nil => exact ⟨[],.nil⟩
  | cons x l ih =>
    obtain ⟨c,hc⟩ := h x List.mem_cons_self
    obtain ⟨t,ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨c::t,.cons hc ht⟩

theorem named_unique {α β : Type} {R : α → β → Prop}
    (h : ∀ c x y, R c x → R c y → x = y)
    {l : List α} {x y : List β} (hx : List.Forall₂ R l x) (hy : List.Forall₂ R l y) : x = y := by
  induction hx generalizing y with
  | nil => cases hy; rfl
  | cons ha _ ih =>
    cases hy with
    | cons hb ht => rw [h _ _ _ ha hb,ih ht]

theorem poly_name {P : ℝ[X]} (h : ∀ k, IsAlgebraic ℚ (P.coeff k)) :
    ∃ c, NamesPoly c P := by
  refine name_list (fun x hx => root_name ?_)
  by_cases h0 : P = 0
  · simp [h0] at hx
  rw [List.mem_reverse,coeffList_of_ne_zero h0,List.mem_map] at hx
  obtain ⟨k,_,rfl⟩ := hx
  exact h k

theorem NamesPoly.unique {c : List RootCode} {P Q : ℝ[X]}
    (hP : NamesPoly c P) (hQ : NamesPoly c Q) : P = Q := by
  have h := named_unique (R := NamesRoot) (fun _ _ _ => NamesRoot.unique) hP hQ
  simpa only [ofCoeffList_reverse_coeffList] using congrArg ofCoeffList h

variable {p : ℕ} {V W : Fin p → PairR} {a b x y : ℝ} {code : Input}

theorem AlgebraicData.has_name (h : AlgebraicData V a b) :
    ∃ code, NamesData code V a b := by
  obtain ⟨ca,ha⟩ := root_name h.1
  obtain ⟨cb,hb⟩ := root_name h.2.1
  suffices ∃ r, List.Forall₂
      (fun (c : List RootCode × List RootCode) (v : PairR) =>
        NamesPoly c.1 v.1 ∧ NamesPoly c.2 v.2) r (List.ofFn V) by
    obtain ⟨r,hr⟩ := this
    exact ⟨(r,ca,cb),hr,ha,hb⟩
  refine name_list ?_
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨d,hd⟩ := poly_name (fun k => (h.2.2 i k).1)
  obtain ⟨n,hn⟩ := poly_name (fun k => (h.2.2 i k).2)
  exact ⟨(d,n),hd,hn⟩

theorem NamesData.length (h : NamesData code V a b) : code.1.length = p := by
  simpa using h.1.length_eq

theorem NamesData.unique (hv : NamesData code V a b) (hw : NamesData code W x y) :
    V = W ∧ a = x ∧ b = y := by
  refine ⟨List.ofFn_injective (named_unique ?_ hv.1 hw.1),
    hv.2.1.unique hw.2.1,hv.2.2.unique hw.2.2⟩
  exact fun _ _ _ h h' => Prod.ext (h.1.unique h'.1) (h.2.unique h'.2)

end Effective13
