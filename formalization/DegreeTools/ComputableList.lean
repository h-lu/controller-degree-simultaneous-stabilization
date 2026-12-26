module

public import DegreeTools.ComputableRing

/-! Computable operations on finite lists. Iteration is implemented by
natural recursion on the length, allowing a total recursive step. -/

@[expose] public section
namespace NumericCode

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem cons {f : α → β} {l : α → List β} (h : Computable f) (hl : Computable l) :
    Computable fun a => f a :: l a := Computable.list_cons.comp h hl

@[fun_prop] theorem reverse {l : α → List β} (hl : Computable l) :
    Computable fun a => (l a).reverse := Computable.list_reverse.comp hl

@[fun_prop] theorem length {l : α → List β} (hl : Computable l) :
    Computable fun a => (l a).length := Computable.list_length.comp hl

@[fun_prop] theorem range {n : α → ℕ} (h : Computable n) :
    Computable fun a => List.range (n a) := Primrec.list_range.to_comp.comp h

@[fun_prop] theorem append {l r : α → List β} (hl : Computable l) (hr : Computable r) :
    Computable fun a => l a ++ r a := Computable.list_append.comp hl hr

@[fun_prop] theorem getD {l : α → List β} {i : α → ℕ} {x : α → β} (hl : Computable l)
    (hi : Computable i) (hx : Computable x) :
    Computable fun a => (l a).getD (i a) (x a) := by
  simp only [List.getD_eq_getElem?_getD]
  exact Computable.option_getD (Computable.list_getElem?.comp hl hi) hx

@[fun_prop] theorem nsub_comp {n m : α → ℕ} (h : Computable n) (k : Computable m) :
    Computable fun a => n a - m a := Primrec.nat_sub.to_comp.comp h k

theorem fold_left {l : α → List β} {s : α → γ} {f : α → γ → β → γ}
    (hl : Computable l) (hs : Computable s)
    (hf : Computable (fun t : α × γ × β => f t.1 t.2.1 t.2.2)) :
    Computable fun a => (l a).foldl (f a) (s a) := by
  let step := fun (a : α) (p : ℕ × γ) => Option.casesOn (motive := fun _ => γ) ((l a)[p.1]?) p.2 (f a p.2)
  have hc : Computable₂ step := by
    apply Computable.option_casesOn
    · exact Computable.list_getElem?.comp (hl.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    · exact Computable.snd.comp Computable.snd
    · exact hf.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
  apply (Computable.nat_rec (length hl) hs hc).of_eq
  intro a
  have he (i : ℕ) : Nat.rec (motive := fun _ => γ) (s a) (fun j v => step a (j,v)) i =
      ((l a).take i).foldl (f a) (s a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.take_add_one,List.foldl_append]
      simp only [step] at *
      rw [ih]
      cases (l a)[i]? <;> rfl
  simpa using he (l a).length

@[fun_prop] theorem fold_right {l : α → List β} {s : α → γ} {f : α → β → γ → γ}
    (hl : Computable l) (hs : Computable s)
    (hf : Computable (fun t : α × β × γ => f t.1 t.2.1 t.2.2)) :
    Computable fun a => (l a).foldr (f a) (s a) := by
  simpa only [List.foldl_reverse] using fold_left (f := fun a g b => f a b g)
    (reverse hl) hs (hf.comp (by fun_prop : Computable
      (fun t : α × γ × β => (t.1,t.2.2,t.2.1))))

@[fun_prop] theorem map {l : α → List β} {f : α → β → γ}
    (hl : Computable l) (hf : Computable (fun t : α × β => f t.1 t.2)) :
    Computable fun a => (l a).map (f a) := by
  simp only [List.map_eq_foldr]
  apply fold_right
  · exact hl
  · exact Computable.const _
  · exact cons (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)

theorem every {l : α → List β} {P : α → β → Prop} (hl : Computable l)
    (hp : ComputablePred (fun t : α × β => P t.1 t.2)) :
    ComputablePred fun a => ∀ x ∈ l a, P a x := by
  classical
  let u := fun a x => decide (P a x)
  have hm : Computable (fun a => (l a).map (u a)) :=
    map hl hp.test
  have h' : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp Primrec.id (Primrec.const _)
  apply (h'.not.exists_mem_list.compPred.comp hm).not.of_eq
  intro a
  simp [u]

theorem some_mem {l : α → List β} {P : α → β → Prop} (hl : Computable l)
    (hp : ComputablePred (fun t : α × β => P t.1 t.2)) :
    ComputablePred fun a => ∃ x ∈ l a, P a x := by
  apply (every (P := fun a x => ¬ P a x) hl hp.not).not.of_eq
  simp

end NumericCode
