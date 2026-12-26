module

public import Effective13.AlgebraicRoots

/-! Interpretation of the frozen input as computable finite data. The
interpretation agrees on every pair of legal names for the same input. -/

@[expose] public section
noncomputable section
open Polynomial

namespace Effective13

abbrev Family := List PairA
abbrev Data := Family × AR × AR

def readPoly (l : List RootCode) : PA := ofCoeffList (l.map AR.read)

def readRow (r : List RootCode × List RootCode) := (readPoly r.1,readPoly r.2)

def readData (c : Input) : Data := (c.1.map readRow,AR.read c.2.1,AR.read c.2.2)

def interpret (d : Data) := (d.1.map AR.row,(d.2.1:ℝ),(d.2.2:ℝ))

theorem readPoly_comp : Computable readPoly := by unfold readPoly; fun_prop

theorem readRow_comp : Computable readRow := by
  exact (readPoly_comp.comp Computable.fst).pair (readPoly_comp.comp Computable.snd)

theorem readData_comp : Computable readData := by
  exact (NumericCode.map (f := fun (_ : Input) => readRow)
    Computable.fst (readRow_comp.comp Computable.snd)).pair
      ((AR.read_comp (Computable.fst.comp Computable.snd)).pair
        (AR.read_comp (Computable.snd.comp Computable.snd)))

theorem AR.realize_injective : Function.Injective AR.realize :=
  Polynomial.map_injective AR.val AR.val.injective

theorem AR.row_injective : Function.Injective AR.row :=
  fun _ _ h => Prod.ext (AR.realize_injective (congrArg Prod.fst h))
    (AR.realize_injective (congrArg Prod.snd h))

theorem interpret_inj : Function.Injective interpret := by
  rintro ⟨l,a,b⟩ ⟨r,x,y⟩ he
  simp only [interpret,Prod.mk.injEq] at he
  exact Prod.ext (List.map_injective_iff.mpr AR.row_injective he.1)
    (Prod.ext (Subtype.ext he.2.1) (Subtype.ext he.2.2))

theorem read_list {α β γ : Type} {l : List α} {s : List β} {R : α → β → Prop}
    {f : α → γ} {g : γ → β} (h : List.Forall₂ R l s)
    (hfg : ∀ a b, R a b → g (f a) = b) : (l.map f).map g = s := by
  induction h with
  | nil => rfl
  | cons ha _ ih => rw [List.map_cons,List.map_cons,hfg _ _ ha,ih]

theorem NamesPoly.read {P : ℝ[X]} {c : List RootCode} (h : NamesPoly c P) :
    AR.realize (readPoly c) = P := by
  have hh : (c.map AR.read).map AR.val = P.coeffList.reverse :=
    read_list h (fun _ _ hx => AR.read_val hx)
  rw [readPoly,AR.realize,map_ofCoeffList,hh,ofCoeffList_reverse_coeffList]

variable {p : ℕ} {V : Fin p → PairR} {a b : ℝ} {c d : Input}

theorem NamesData.read (h : NamesData c V a b) :
    interpret (readData c) = (List.ofFn V,a,b) := by
  exact Prod.ext (read_list h.1 (fun _ _ hr => Prod.ext hr.1.read hr.2.read))
    (Prod.ext (AR.read_val h.2.1) (AR.read_val h.2.2))

theorem NamesData.read_eq (h : NamesData c V a b) (k : NamesData d V a b) :
    readData c = readData d := interpret_inj (h.read.trans k.read.symm)

theorem matches_of_interpret {l : Family} (h : l.map AR.row = List.ofFn V) :
    ∃ W : Fin p → PairA, List.ofFn W = l ∧ ∀ i, AR.row (W i) = V i := by
  have hl : l.length = p := by simpa using congrArg List.length h
  let W := fun i : Fin p => l.get (Fin.cast hl.symm i)
  have hh : List.ofFn W = l := by
    simpa [W] using (List.ofFn_congr hl.symm W).trans (by
      simp [W])
  refine ⟨W,hh,?_⟩
  have he : AR.row ∘ W = V := List.ofFn_injective (by rw [← List.map_ofFn,hh,h])
  exact congrFun he

end Effective13
