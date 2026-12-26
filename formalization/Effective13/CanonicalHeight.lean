module

public import Effective13.OpenTest
public import Effective13.Names

/-! An extensional height, invariant under all legal changes of the root
name. Search only up to the given polynomial's code. On arbitrary inputs
the same bounded procedure still gives a total primitive recursive map. -/

@[expose] public section
open Encodable Polynomial RootBounds

namespace Effective13

def trial (n : ℕ) := (decode (α := List ℤ) n).getD []

def accepts (c : RootCode) (n : ℕ) : Prop :=
  (∃ a ∈ trial n, a ≠ 0) ∧ openTest c.1 (trial n) c.2.1 c.2.2

instance acceptsDec : DecidableRel accepts := fun c n => by
  unfold accepts openTest closedTest sampleSmall Fraction.lt Fraction.le
  infer_instance

def leastIndex (c : RootCode) : ℕ :=
  (List.range (encode c.1+1)).findIdx fun i => decide (accepts c i)

def rootHeight (c : RootCode) := weightZ (trial (leastIndex c))

@[fun_prop] theorem prim_trial {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) :
    Primrec (fun a => trial (f a)) :=
  Primrec.option_getD.comp (Primrec.decode.comp h) (Primrec.const [])

theorem prim_accepts : PrimrecRel accepts := by
  have hz : PrimrecPred (fun a : ℤ => a ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  unfold PrimrecRel accepts
  exact (hz.exists_mem_list.comp (prim_trial Primrec.snd)).and
    (prim_openTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

@[fun_prop] theorem prim_least : Primrec leastIndex := by
  exact Primrec.list_findIdx (Primrec.list_range.comp (by fun_prop)) prim_accepts.decide

@[fun_prop] theorem prim_height : Primrec rootHeight := prim_weightZ (prim_trial prim_least)

theorem list_nonzero (l : List ℤ) :
    (∃ a ∈ l, a ≠ 0) ↔ ofCoeffList l ≠ 0 := by
  constructor
  · rintro ⟨a,ha,hn⟩ he
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
    have hh := congrArg (fun p : ℤ[X] => p.coeff i) he
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hh
    exact hn hh
  · intro hn
    by_contra! hz
    apply hn
    ext i
    rw [coeff_ofCoeffList,coeff_zero,List.getD_eq_getElem?_getD]
    by_cases hi : i < l.length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact hz _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (le_of_not_gt hi)]
      rfl

variable {x : ℝ} {c d : RootCode}

theorem NamesRoot.accepts_iff (h : NamesRoot c x) (n : ℕ) :
    accepts c n ↔ ofCoeffList (trial n) ≠ 0 ∧ realEval (ofCoeffList (trial n)) x = 0 :=
  and_congr (list_nonzero _) (h.test _)

theorem NamesRoot.least (h : NamesRoot c x) :
    accepts c (leastIndex c) ∧ ∀ i, accepts c i → leastIndex c ≤ i := by
  let l := List.range (encode c.1+1)
  let p := fun i => decide (accepts c i)
  have hh : ∃ i ∈ l, p i = true := by
    refine ⟨encode c.1,List.mem_range.mpr (Nat.lt_succ_self _),decide_eq_true ?_⟩
    rw [h.accepts_iff,trial,encodek,Option.getD_some]
    exact ⟨h.1,h.2.2.2.1⟩
  have ht := List.findIdx_lt_length_of_exists hh
  obtain ⟨hp,he⟩ := (List.findIdx_eq ht).mp rfl
  simp only [l,List.getElem_range] at hp he
  refine ⟨of_decide_eq_true hp,fun i hi => le_of_not_gt fun hil => ?_⟩
  exact (of_decide_eq_false (he i hil)) hi

theorem NamesRoot.height_eq (h : NamesRoot c x) (k : NamesRoot d x) :
    rootHeight c = rootHeight d := by
  have he (i) : accepts c i ↔ accepts d i := (h.accepts_iff i).trans (k.accepts_iff i).symm
  have hl : leastIndex c = leastIndex d := le_antisymm
    (h.least.2 _ ((he _).mpr k.least.1)) (k.least.2 _ ((he _).mp h.least.1))
  rw [rootHeight,rootHeight,hl]

theorem NamesRoot.named (h : NamesRoot c x) : Named (rootHeight c) x := by
  obtain ⟨hp,he⟩ := (h.accepts_iff _).mp h.least.1
  exact ⟨_,fits_list _,hp,he⟩

end Effective13
