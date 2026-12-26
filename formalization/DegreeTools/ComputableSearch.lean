module

public import DegreeTools.PrimitiveRetract
public import Mathlib.Computability.RE

/-! Search for certified outputs. Totality follows from a separate
existence proof on every input, including degenerate data. -/

@[expose] public section

open Encodable

attribute [fun_prop] Computable ComputablePred
attribute [fun_prop] Computable.const Computable.comp Computable.pair ComputablePred.not

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem PrimrecPred.compPred {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  classical
  exact ⟨_,h.decide.to_comp⟩

namespace ComputablePred

theorem test {P : α → Prop} [DecidablePred P] (hp : ComputablePred P) :
    Computable (fun a => decide (P a)) := by
  obtain ⟨d,h⟩ := hp
  exact h.of_eq fun _ => by congr 1

theorem comp {P : β → Prop} (hp : ComputablePred P) {f : α → β}
    (hf : Computable f) : ComputablePred fun a => P (f a) := by
  obtain ⟨d,h⟩ := hp
  exact ⟨fun a => d (f a),h.comp hf⟩

@[fun_prop] theorem and {P Q : α → Prop} (hp : ComputablePred P) (hq : ComputablePred Q) :
    ComputablePred fun a => P a ∧ Q a := by
  classical
  exact ⟨fun _ => Classical.propDecidable _,(Computable.cond hp.test hq.test (Computable.const false)).of_eq fun a => by
    by_cases h : P a <;> simp [h]⟩

@[fun_prop] theorem or {P Q : α → Prop} (hp : ComputablePred P) (hq : ComputablePred Q) :
    ComputablePred fun a => P a ∨ Q a := by
  classical
  exact ⟨fun _ => Classical.propDecidable _,(Computable.cond hp.test (Computable.const true) hq.test).of_eq fun a => by
    by_cases h : P a <;> simp [h]⟩

@[fun_prop] theorem imp {P Q : α → Prop} (hp : ComputablePred P) (hq : ComputablePred Q) :
    ComputablePred fun a => P a → Q a :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

@[fun_prop] theorem eq {f g : α → β} (h : Computable f) (k : Computable g) :
    ComputablePred fun a => f a = g a :=
  (Primrec.eq (α := β)).compPred.comp (h.pair k)

@[fun_prop] theorem ne {f g : α → β} (h : Computable f) (k : Computable g) :
    ComputablePred fun a => f a ≠ g a := (eq h k).not

@[fun_prop] theorem branch {P : α → Prop} [DecidablePred P] (hp : ComputablePred P)
    {f g : α → β} (h : Computable f) (k : Computable g) :
    Computable fun a => if P a then f a else g a := by
  exact (Computable.cond hp.test h k).of_eq fun a => by by_cases ha : P a <;> simp [ha]

end ComputablePred

namespace NumericCode

@[fun_prop] theorem c_id : Computable (fun x : α => x) := Computable.id

@[fun_prop] theorem c_fst {f : α → β × γ} (h : Computable f) :
    Computable fun x => (f x).1 := Computable.fst.comp h

@[fun_prop] theorem c_snd {f : α → β × γ} (h : Computable f) :
    Computable fun x => (f x).2 := Computable.snd.comp h

theorem search {P : α → β → Prop}
    (h : ComputablePred (fun t : α × β => P t.1 t.2))
    (total : ∀ a, ∃ b, P a b) : ∃ f, Computable f ∧ ∀ a, P a (f a) := by
  classical
  let test := fun a (n : ℕ) => (decode (α := β) n).bind (fun b =>
    if P a b then some b else none)
  have ht : Computable₂ test := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact ComputablePred.branch (h.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.option_some.comp Computable.snd) (Computable.const none)
  have hd (a : α) : (Nat.rfindOpt (test a)).Dom := by
    obtain ⟨b,hb⟩ := total a
    exact Nat.rfindOpt_dom.mpr ⟨encode b,b,by simp [test,hb]⟩
  refine ⟨fun a => (Nat.rfindOpt (test a)).get (hd a),
    (Partrec.rfindOpt ht).of_eq_tot fun a => Part.get_mem _,fun a => ?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hd a))
  simp only [test,Option.mem_def,Option.bind_eq_some_iff] at hn
  obtain ⟨b,_,he⟩ := hn
  split at he
  · dsimp only [test]
    rwa [← Option.some.inj he]
  · contradiction

theorem of_graph {f : α → β}
    (h : ComputablePred (fun t : α × β => f t.1 = t.2)) : Computable f := by
  obtain ⟨g,hg,he⟩ := search (P := fun a b => f a = b) h (fun a => ⟨_,rfl⟩)
  exact hg.of_eq fun a => (he a).symm

end NumericCode
