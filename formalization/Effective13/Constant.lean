module

public import Effective13.ComputedWindow

/-! Total function on the frozen input type. Its value is independent of
which simultaneous list of polynomial and endpoint names was supplied. -/

@[expose] public section
noncomputable section

namespace Effective13

def computed (c : Input) : ℕ := controllerCost (commonBound (readData c))

theorem computed_comp : Computable computed :=
  controllerCost_comp.comp (commonBound_comp.comp readData_comp)

theorem computed_pos (c : Input) : 0 < computed c := controllerCost_pos _

variable {p : ℕ} {V : Fin p → PairR} {a b e R δ : ℝ} {c d : Input}

theorem NamesData.computed_eq (h : NamesData c V a b) (h' : NamesData d V a b) :
    computed c = computed d :=
  congrArg (fun x => controllerCost (commonBound x)) (h.read_eq h')

theorem NamesData.window (h : NamesData c V a b)
    (hp : 3 ≤ p) (hd : DistinctPlants V) (hr : ProperRows e V) (ha : 0 < a)
    (hl : a ≤ R) (hu : R ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hf : Feasible V R) (e' : ℝ) :
    ∃ u : PairZ, Works e' (radial V (R*(1-δ))) (toRealPair u) ∧
      SizeAtMost u (computed c * δ⁻¹ * Real.log (2/δ)) := by
  have he := h.read
  unfold computed
  generalize readData c = t at he ⊢
  obtain ⟨L,x,y⟩ := t
  simp only [interpret,Prod.mk.injEq] at he
  obtain ⟨hm,rfl,rfl⟩ := he
  exact (commonBound_spec (L := L) (a := x) (b := y)).integer hp hm hd hr ha hl hu hδ hδ' hf e'

end Effective13
