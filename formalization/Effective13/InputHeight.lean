module

public import Effective13.CanonicalHeight

/-! A single representation-independent size bound for the plant count,
all polynomial degrees, all coefficient heights and the two endpoints. -/

@[expose] public section
open Polynomial RootBounds

namespace Effective13

def listCost {α : Type} (g : α → ℕ) (l : List α) : ℕ := 2 + l.length + (l.map g).sum

def polyHeight := listCost rootHeight

def rowHeight (r : List RootCode × List RootCode) := polyHeight r.1 + polyHeight r.2

def dataHeight (c : Input) :=
  listCost rowHeight c.1 + rootHeight c.2.1 + rootHeight c.2.2

theorem prim_listCost {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) :
    Primrec (listCost g) := by
  have hm := Primrec.list_sum (Primrec.list_map (g := fun (_ : List α) x => g x)
    Primrec.id (h.comp Primrec.snd))
  unfold listCost
  fun_prop

theorem prim_polyHeight : Primrec polyHeight := prim_listCost prim_height

theorem prim_rowHeight : Primrec rowHeight :=
  NumericCode.nadd (prim_polyHeight.comp Primrec.fst) (prim_polyHeight.comp Primrec.snd)

theorem prim_dataHeight : Primrec dataHeight :=
  NumericCode.nadd (NumericCode.nadd ((prim_listCost prim_rowHeight).comp Primrec.fst)
    (prim_height.comp (Primrec.fst.comp Primrec.snd)))
    (prim_height.comp (Primrec.snd.comp Primrec.snd))

theorem listCost_eq {α β : Type} {g : α → ℕ} {S : α → β → Prop}
    (he : ∀ c d x, S c x → S d x → g c = g d) {l r : List α} {s : List β}
    (hl : List.Forall₂ S l s) (hr : List.Forall₂ S r s) : listCost g l = listCost g r := by
  have hm : l.map g = r.map g := by
    induction hl generalizing r with
    | nil => cases hr; rfl
    | cons ha _ ih =>
      cases hr with
      | cons hb ht => rw [List.map_cons,List.map_cons,he _ _ _ ha hb,ih ht]
  rw [listCost,listCost,hm,hl.length_eq,hr.length_eq]

theorem listCost_member {α β : Type} (g : α → ℕ) {S : α → β → Prop}
    {l : List α} {s : List β} (h : List.Forall₂ S l s) {x} (hx : x ∈ s) :
    ∃ c, S c x ∧ g c ≤ listCost g l := by
  suffices ∃ c ∈ l, S c x by
    obtain ⟨c,hc,he⟩ := this
    exact ⟨c,he,(List.le_sum_of_mem (List.mem_map_of_mem hc)).trans (Nat.le_add_left _ _)⟩
  induction h with
  | nil => cases hx
  | @cons a b t u ha _ ih =>
    rcases List.mem_cons.mp hx with rfl | hi
    · exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨c,hc,he⟩ := ih hi
    exact ⟨c,List.mem_cons_of_mem _ hc,he⟩

theorem NamesPoly.height_eq {P : ℝ[X]} {c d : List RootCode} (h : NamesPoly c P)
    (k : NamesPoly d P) : polyHeight c = polyHeight d := by
  unfold polyHeight
  exact listCost_eq (S := NamesRoot) (g := rootHeight) (fun _ _ _ => NamesRoot.height_eq) h k

variable {p : ℕ} {V : Fin p → PairR} {a b : ℝ} {c d : Input} {n : ℕ}

theorem NamesData.height_eq (h : NamesData c V a b) (k : NamesData d V a b) :
    dataHeight c = dataHeight d := by
  have he : listCost rowHeight c.1 = listCost rowHeight d.1 :=
    listCost_eq (fun _ _ _ hi ki => congrArg₂ Nat.add (hi.1.height_eq ki.1)
      (hi.2.height_eq ki.2)) h.1 k.1
  rw [dataHeight,dataHeight,he,h.2.1.height_eq k.2.1,h.2.2.height_eq k.2.2]

structure PolyBound (n : ℕ) (P : ℝ[X]) : Prop where
  degree : P.natDegree ≤ n
  coeff : ∀ j, Named n (P.coeff j)

structure DataBound (n : ℕ) (V : Fin p → PairR) (a b : ℝ) : Prop where
  count : p ≤ n
  rows : ∀ i, PolyBound n (V i).1 ∧ PolyBound n (V i).2
  left : Named n a
  right : Named n b

theorem NamesPoly.bounded {P : ℝ[X]} {l : List RootCode}
    (h : NamesPoly l P) (hl : polyHeight l ≤ n) : PolyBound n P := by
  unfold polyHeight listCost at hl
  have hz : Named n 0 := by
    have h0 : Named 2 0 := by simpa using Named.rat 0 1 Nat.one_pos
    exact h0.mono (by omega)
  by_cases hp : P = 0
  · subst P; exact ⟨by simp,by simpa using hz⟩
  have hh := h.length_eq
  rw [List.length_reverse,coeffList_of_ne_zero hp,List.length_map,List.length_reverse,
    List.length_range] at hh
  refine ⟨by omega,fun j => ?_⟩
  by_cases hj : P.natDegree < j
  · rwa [coeff_eq_zero_of_natDegree_lt hj]
  have hc : P.coeff j ∈ P.coeffList.reverse := by
    rw [List.mem_reverse,coeffList_of_ne_zero hp]
    exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
  obtain ⟨z,hr,he⟩ := listCost_member rootHeight h hc
  exact hr.named.mono (he.trans hl)

theorem NamesData.bounded (h : NamesData c V a b) : DataBound (dataHeight c) V a b := by
  refine ⟨?_,fun i => ?_,h.2.1.named.mono ?_,h.2.2.named.mono ?_⟩
  · rw [← h.length]
    unfold dataHeight listCost
    omega
  · obtain ⟨r,⟨hd,hn⟩,hr⟩ := listCost_member rowHeight h.1
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change polyHeight r.1 + polyHeight r.2 ≤ listCost rowHeight c.1 at hr
    unfold dataHeight
    exact ⟨hd.bounded (by omega),hn.bounded (by omega)⟩
  · unfold dataHeight; omega
  · unfold dataHeight; omega

end Effective13
