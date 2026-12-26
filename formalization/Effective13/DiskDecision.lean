module

public import Effective13.Decode
public import DegreeTools.ComputableBezout
public import Boundary12.Unpaired

/-! Decision of the open and closed disk tests over algebraic data.
A root on the circle is treated differently by the two tests. -/

@[expose] public section
noncomputable section
open Polynomial

namespace Effective13

def cross (v w : PairA) : PA := v.1*w.2 - v.2*w.1
def pairing (v u : PairA) : PA := v.1*u.1 + v.2*u.2

theorem realize_cross (v w : PairA) :
    AR.realize (cross v w) = Boundary12.minorPoly (AR.row v) (AR.row w) := by
  simp only [cross,AR.realize,Polynomial.map_mul,Polynomial.map_sub,
    Boundary12.minorPoly,AR.row]

theorem cross_at (v w : PairA) (z : ℂ) :
    atC (AR.realize (cross v w)) z =
      Boundary12.det (values (AR.row v) z) (values (AR.row w) z) := by
  rw [realize_cross]
  exact Boundary12.minor_at _ _ _

theorem pairing_at (v u : PairA) (z : ℂ) :
    atC (AR.realize (pairing v u)) z = product (values (AR.row v) z) (values (AR.row u) z) := by
  simp only [pairing,AR.realize,Polynomial.map_mul,Polynomial.map_add,AR.row,values,
    product,atC,eval₂_mul,eval₂_add]

theorem realize_coprime (v : PairA) :
    IsCoprime (AR.row v).1 (AR.row v).2 ↔ IsCoprime v.1 v.2 :=
  Polynomial.isCoprime_map _

def offOpen (q : AR) (P : PA) := P ≠ 0 ∧ ∀ z ∈ AR.zeros P, q ≤ AC.modulus z
def offClosed (q : AR) (P : PA) := P ≠ 0 ∧ ∀ z ∈ AR.zeros P, q < AC.modulus z

theorem offOpen_iff {q : AR} (hq : 0 < q) (P : PA) :
    offOpen q P ↔ ∀ z : ℂ, ‖z‖ < (q:ℝ) → atC (AR.realize P) z ≠ 0 := by
  constructor
  · rintro ⟨hp,h⟩ z hz he
    obtain ⟨r,hr,rfl⟩ := (AR.roots_iff hp _).mp he
    exact (not_lt.mpr (h _ hr)) hz
  intro h
  have hp : P ≠ 0 := by
    intro he
    apply h 0 (by rw [norm_zero]; exact hq)
    rw [(AR.realize_zero _).mpr he]
    exact eval₂_zero ..
  exact ⟨hp,fun r hr => le_of_not_gt fun he =>
    h r he ((AR.roots_iff hp _).mpr ⟨r,hr,rfl⟩)⟩

theorem offClosed_iff {q : AR} (hq : 0 ≤ q) (P : PA) :
    offClosed q P ↔ ∀ z : ℂ, ‖z‖ ≤ (q:ℝ) → atC (AR.realize P) z ≠ 0 := by
  constructor
  · rintro ⟨hp,h⟩ z hz he
    obtain ⟨r,hr,rfl⟩ := (AR.roots_iff hp _).mp he
    exact (not_le.mpr (h _ hr)) hz
  intro h
  have hp : P ≠ 0 := by
    intro he
    apply h 0 (by rw [norm_zero]; exact hq)
    rw [(AR.realize_zero _).mpr he]
    exact eval₂_zero ..
  exact ⟨hp,fun r hr => lt_of_not_ge fun he =>
    h r he ((AR.roots_iff hp _).mpr ⟨r,hr,rfl⟩)⟩

def strictAt (L : Family) (q : AR) (u : PairA) :=
  ∀ v ∈ L, offClosed q (pairing v u)

def freeAt (L : Family) (q : AR) (v : PairA) :=
  ∀ w ∈ L, w ≠ v → offOpen q (cross w v)

def collisions (L : Family) : List AR :=
  L.flatMap fun v => L.flatMap fun w => (AR.zeros (cross v w)).map AC.modulus

theorem strictAt_iff {L : Family} {q : AR} (hq : 0 ≤ q) (u : PairA) :
    strictAt L q u ↔ ∀ v ∈ L, ∀ z : ℂ, ‖z‖ ≤ (q:ℝ) →
      product (values (AR.row v) z) (values (AR.row u) z) ≠ 0 := by
  simp only [strictAt,offClosed_iff hq,pairing_at]

theorem freeAt_iff {L : Family} {q : AR} (hq : 0 < q) (v : PairA) :
    freeAt L q v ↔ ∀ w ∈ L, w ≠ v → ∀ z : ℂ, ‖z‖ < (q:ℝ) →
      Boundary12.det (values (AR.row w) z) (values (AR.row v) z) ≠ 0 := by
  simp only [freeAt,offOpen_iff hq,cross_at]

theorem collision_mem {L : Family} {v w : PairA} (hv : v ∈ L) (hw : w ∈ L)
    (hd : cross v w ≠ 0) {z : ℂ}
    (hz : Boundary12.det (values (AR.row v) z) (values (AR.row w) z) = 0) :
    ∃ q ∈ collisions L, (q:ℝ) = ‖z‖ := by
  rw [← cross_at] at hz
  obtain ⟨r,hr,rfl⟩ := (AR.roots_iff hd _).mp hz
  exact ⟨AC.modulus r,List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr
    ⟨w,hw,List.mem_map_of_mem hr⟩⟩,rfl⟩

variable {α : Type} [Primcodable α] {v w : α → PairA} {q : α → AR} {L : α → Family}

@[fun_prop] theorem cross_comp (h : Computable v) (g : Computable w) :
    Computable fun a => cross (v a) (w a) := by unfold cross; fun_prop

@[fun_prop] theorem pairing_comp (h : Computable v) (g : Computable w) :
    Computable fun a => pairing (v a) (w a) := by unfold pairing; fun_prop

@[fun_prop] theorem offClosed_comp {p : α → PA} (h : Computable q) (g : Computable p) :
    ComputablePred fun a => offClosed (q a) (p a) := by
  unfold offClosed
  apply ComputablePred.and (by fun_prop)
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem offOpen_comp {p : α → PA} (h : Computable q) (g : Computable p) :
    ComputablePred fun a => offOpen (q a) (p a) := by
  unfold offOpen
  apply ComputablePred.and (by fun_prop)
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem strictAt_comp (hl : Computable L) (h : Computable q) (g : Computable v) :
    ComputablePred fun a => strictAt (L a) (q a) (v a) := by
  unfold strictAt
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem freeAt_comp (hl : Computable L) (h : Computable q) (g : Computable v) :
    ComputablePred fun a => freeAt (L a) (q a) (v a) := by
  unfold freeAt
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem flatMap_comp {β : Type} [Primcodable β] {γ : Type} [Primcodable γ]
    {l : α → List β} {f : α → β → List γ} (h : Computable l)
    (g : Computable fun a : α × β => f a.1 a.2) :
    Computable fun a => (l a).flatMap (f a) := by
  have hh : Computable (fun t : α × β × List γ => f t.1 t.2.1 ++ t.2.2) :=
    NumericCode.append (g.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  apply (NumericCode.fold_right (f := fun a x l => f a x ++ l) h (Computable.const []) hh).of_eq
  intro a
  induction l a <;> simp [*]

@[fun_prop] theorem collisions_comp (hl : Computable L) :
    Computable fun a => collisions (L a) := by unfold collisions; fun_prop

end Effective13
