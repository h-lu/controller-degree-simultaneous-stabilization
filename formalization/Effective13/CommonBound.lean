module

public import Effective13.FiniteBounds

/-! A common integer for all the algebraic bounds used before the
disk estimates. Every list and every entry is determined by the input
alone. Trial radii and solutions do not participate in the search. -/

@[expose] public section
noncomputable section
open Polynomial Filter

namespace Effective13

def each {β : Type} (l : List β) (p : β → Prop) := ∀ x ∈ l, p x

@[fun_prop] theorem each_comp {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Prop} (hl : Computable l)
    (h : ComputablePred fun a : α × β => p a.1 a.2) :
    ComputablePred fun a => each (l a) (p a) := NumericCode.every hl h

theorem each_eventually {β : Type} {p : ℕ → β → Prop} {l : List β}
    (h : ∀ x ∈ l, ∀ᶠ n in atTop, p n x) : ∀ᶠ n in atTop, each l (p n) :=
  (eventually_all_finite (List.finite_toSet l)).mpr h

def pool (L : Family) : List AC :=
  L.flatMap fun v => L.flatMap fun w => AR.zeros (cross v w)

def disks (L : Family) (a b : AR) : List AR :=
  a :: b :: (collisions L ++ (collisions L).map fun q => (larger L q).1)

def aux (v w k : PairA) : PairA × PairA :=
  let u := (NumericCode.Dense.reduction (cross w k,cross v k)).2.1
  ((u.1*v.1,u.1*v.2),(u.2*w.1,u.2*w.2))

def MatrixCap (n : ℕ) (b : AR) (r : PairA × PairA) :=
  BRow n b r.1 ∧ BRow n b r.2 ∧ BPoly n b (cross r.1 r.2)

def RowCap (n : ℕ) (L : Family) (b : AR) (v : PairA) :=
  BRow n b v ∧ BRow n b (dual v) ∧
    each L fun w => BPoly n b (cross w v) ∧ BPoly n b (pairing w (dual v)) ∧
      each L fun k => MatrixCap n b (aux v w k)

def SolutionCap (n : ℕ) (L : Family) (b : AR) (u : PairA) :=
  BRow n b u ∧ each L (fun v => BPoly n b (pairing v u))

def GeometryCap (n : ℕ) (L : Family) (a b : AR) :=
  (each (disks L a b) fun q => Limited n q ∧ each (collisions L) fun r => Limited n (q-r)) ∧
  each (pool L) fun x => each (pool L) fun y => Limited n (AC.modulus (x-y))

def Caps (n : ℕ) (L : Family) (a b : AR) :=
  2 ≤ n ∧ L.length ≤ n ∧ (each L fun v => RowCap n L b v) ∧ GeometryCap n L a b ∧
    each (b :: collisions L) fun q =>
      SolutionCap n L b (freePoly L q) ∧ SolutionCap n L b (larger L q).2

variable {α : Type} [Primcodable α] {l : α → Family} {x y : α → AR} {m : α → ℕ}
  {f g j : α → PairA}

@[fun_prop] theorem pool_comp (h : Computable l) : Computable fun a => pool (l a) := by
  unfold pool
  fun_prop

@[fun_prop] theorem disks_comp (h : Computable l) (hx : Computable x) (hy : Computable y) :
    Computable fun a => disks (l a) (x a) (y a) := by unfold disks; fun_prop

@[fun_prop] theorem aux_comp (hf : Computable f) (hg : Computable g) (hj : Computable j) :
    Computable fun a => aux (f a) (g a) (j a) := by
  dsimp only [aux]
  fun_prop

@[fun_prop] theorem matrixCap_comp {t : α → PairA × PairA} (h : Computable m)
    (hb : Computable y) (ht : Computable t) :
    ComputablePred fun a => MatrixCap (m a) (y a) (t a) := by unfold MatrixCap; fun_prop

@[fun_prop] theorem rowCap_comp (h : Computable m) (hl : Computable l) (hb : Computable y)
    (hf : Computable f) :
    ComputablePred fun a => RowCap (m a) (l a) (y a) (f a) := by unfold RowCap; fun_prop

@[fun_prop] theorem solutionCap_comp (h : Computable m) (hl : Computable l) (hb : Computable y)
    (hf : Computable f) :
    ComputablePred fun a => SolutionCap (m a) (l a) (y a) (f a) := by unfold SolutionCap; fun_prop

@[fun_prop] theorem geometryCap_comp (h : Computable m) (hl : Computable l)
    (ha : Computable x) (hb : Computable y) :
    ComputablePred fun a => GeometryCap (m a) (l a) (x a) (y a) := by
  unfold GeometryCap
  apply ComputablePred.and
  · apply each_comp (by fun_prop)
    apply ComputablePred.and (by fun_prop)
    apply each_comp (by fun_prop)
    exact limited_comp (h.comp (Computable.fst.comp Computable.fst))
      (NumericCode.sub (Computable.snd.comp Computable.fst) Computable.snd)
  · apply each_comp (by fun_prop)
    apply each_comp (by fun_prop)
    exact limited_comp (h.comp (Computable.fst.comp Computable.fst))
      (AC.modulus_comp (NumericCode.sub (Computable.snd.comp Computable.fst) Computable.snd))

@[fun_prop] theorem caps_comp (h : Computable m) (hl : Computable l)
    (ha : Computable x) (hb : Computable y) :
    ComputablePred fun a => Caps (m a) (l a) (x a) (y a) := by
  unfold Caps
  fun_prop

variable (L : Family) (a b : AR)

theorem rowCap_eventually (v : PairA) : ∀ᶠ n in atTop, RowCap n L b v := by
  refine (bound_row _ _).and ((bound_row _ _).and (each_eventually ?_))
  intro w _
  refine (bound_poly _ _).and ((bound_poly _ _).and (each_eventually ?_))
  intro k _
  exact (bound_row _ _).and ((bound_row _ _).and (bound_poly _ _))

theorem solutionCap_eventually (u : PairA) : ∀ᶠ n in atTop, SolutionCap n L b u :=
  (bound_row _ _).and (each_eventually fun _ _ => bound_poly _ _)

theorem geometryCap_eventually : ∀ᶠ n in atTop, GeometryCap n L a b :=
  (each_eventually fun _ _ => (limited_eventually _).and
    (each_eventually fun _ _ => limited_eventually _)).and
  (each_eventually fun _ _ => each_eventually fun _ _ => limited_eventually _)

theorem caps_eventually : ∀ᶠ n in atTop, Caps n L a b :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((each_eventually fun _ _ => rowCap_eventually L b _).and
      ((geometryCap_eventually L a b).and
        (each_eventually fun _ _ => (solutionCap_eventually L b _).and
          (solutionCap_eventually L b _)))))

theorem caps_search : ∃ f : Data → ℕ, Computable f ∧
    ∀ d, Caps (f d) d.1 d.2.1 d.2.2 :=
  NumericCode.search (P := fun d : Data => fun n => Caps n d.1 d.2.1 d.2.2)
    (by fun_prop) fun d => (caps_eventually _ _ _).exists

def commonBound : Data → ℕ := caps_search.choose

theorem commonBound_comp : Computable commonBound := caps_search.choose_spec.1

theorem commonBound_spec : Caps (commonBound (L,a,b)) L a b := caps_search.choose_spec.2 _

end Effective13
