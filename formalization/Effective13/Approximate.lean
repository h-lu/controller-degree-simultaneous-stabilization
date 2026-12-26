module

public import Effective13.CanonicalHeight
public import DegreeTools.ArithmeticHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Upper approximations by a uniform rational mesh. Even with a multiple
root, strict comparison with a rational is an open-interval test. -/

@[expose] public section
open Polynomial RootBounds

namespace Effective13

variable {c d : RootCode} {x : ℝ} {k : ℕ}

def below (c : RootCode) (q : Fraction) : Prop := openTest c.1 [] c.2.1 q

instance belowDec : DecidableRel below := fun c q => by
  unfold below openTest closedTest sampleSmall Fraction.lt Fraction.le
  infer_instance

theorem NamesRoot.below_iff (h : NamesRoot c x) (q : Fraction) :
    below c q ↔ x < rational q := by
  rw [below,open_iff h.1]
  constructor
  · rintro ⟨y,⟨hl,hu⟩,hy,_⟩
    rcases lt_or_ge y (rational c.2.2) with he|he
    · rwa [h.2.2.2.2 y hl he hy] at hu
    exact lt_trans h.2.2.1 (he.trans_lt hu)
  · exact fun hq => ⟨x,⟨h.2.1,hq⟩,h.2.2.2.1,by simp [realEval]⟩

def gridValue (n k i : ℕ) : Fraction :=
  Fraction.add (Fraction.integral (-(n+1:ℕ) : ℤ))
    (Fraction.mul (Fraction.integral i) (Fraction.recip k))

theorem gridValue_eq (n : ℕ) (hk : 0 < k) (i : ℕ) :
    rational (gridValue n k i) = -((n:ℝ)+1) + i*(k:ℝ)⁻¹ := by
  simp only [gridValue,Fraction.add_val,Fraction.integral_val,Fraction.mul_val,
    Fraction.recip_val hk,Int.cast_neg,Int.cast_natCast,Nat.cast_add_one,Int.cast_add,Int.cast_one]

def meshLimit (n k : ℕ) := 2*(n+1)*k + 1

def meshIndex (c : RootCode) (k : ℕ) :=
  (List.range (meshLimit (rootHeight c) k + 1)).findIdx
    (fun i => decide (below c (gridValue (rootHeight c) k i)))

def upper (c : RootCode) (k : ℕ) := gridValue (rootHeight c) k (meshIndex c k)

theorem NamesRoot.upper_eq (h : NamesRoot c x) (g : NamesRoot d x) (k : ℕ) :
    upper c k = upper d k := by
  have he : (fun q => decide (below c q)) = (fun q => decide (below d q)) :=
    funext fun q => by simp only [h.below_iff,g.below_iff]
  unfold upper meshIndex
  rw [h.height_eq g]
  simp only [show ∀ q, decide (below c q) = decide (below d q) from congrFun he]

theorem NamesRoot.approx (h : NamesRoot c x) (hk : 0 < k) :
    x < rational (upper c k) ∧ rational (upper c k) ≤ x + (k:ℝ)⁻¹ := by
  let n := rootHeight c
  let v := fun i => gridValue n k i
  let l := List.range (meshLimit n k + 1)
  let p := fun i => decide (below c (v i))
  have hk' : 0 < (k:ℝ) := by positivity
  have hb : |x| ≤ (n:ℝ)+1 := h.named.abs
  have hh : ∃ i ∈ l, p i = true := by
    refine ⟨meshLimit n k,List.mem_range.mpr (Nat.lt_succ_self _),decide_eq_true
      ((h.below_iff _).mpr ?_)⟩
    rw [show v (meshLimit n k) = gridValue n k (meshLimit n k) from rfl,gridValue_eq n hk,
      meshLimit]
    push_cast
    rw [add_mul,one_mul,mul_inv_cancel_right₀ hk'.ne']
    linarith [(abs_le.mp hb).2,inv_pos.mpr hk']
  have ht := List.findIdx_lt_length_of_exists hh
  obtain ⟨hp,he⟩ := (List.findIdx_eq ht).mp rfl
  simp only [l,List.getElem_range] at hp he
  let i := meshIndex c k
  refine ⟨(h.below_iff _).mp (of_decide_eq_true hp),?_⟩
  change rational (gridValue n k i) ≤ _
  rw [gridValue_eq n hk]
  by_cases hi : i = 0
  · rw [hi,Nat.cast_zero,zero_mul,add_zero]
    exact (abs_le.mp hb).1.trans (le_add_of_nonneg_right (inv_pos.mpr hk').le)
  have hj : i-1 < i := by omega
  have hu : ¬ below c (gridValue n k (i-1)) := of_decide_eq_false (he _ hj)
  rw [h.below_iff,gridValue_eq n hk,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one] at hu
  linarith

variable {α : Type} [Primcodable α]

@[fun_prop] theorem prim_gapScale {f : α → ℕ} (h : Primrec f) :
    Primrec fun a => gapScale (f a) := by unfold gapScale binaryCap rootCap; fun_prop

@[fun_prop] theorem prim_rootHeight {f : α → RootCode} (h : Primrec f) :
    Primrec fun a => rootHeight (f a) := prim_height.comp h

@[fun_prop] theorem prim_gridValue {f g j : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hj : Primrec j) : Primrec fun a => gridValue (f a) (g a) (j a) := by
  unfold gridValue
  fun_prop

@[fun_prop] theorem prim_meshIndex {f : α → RootCode} {g : α → ℕ}
    (h : Primrec f) (hg : Primrec g) : Primrec fun a => meshIndex (f a) (g a) := by
  apply Primrec.list_findIdx
  · apply Primrec.list_range.comp
    unfold meshLimit
    fun_prop
  · unfold Primrec₂
    apply PrimrecPred.decide
    unfold below
    apply prim_openTest <;> fun_prop

@[fun_prop] theorem prim_upper {f : α → RootCode} {g : α → ℕ}
    (h : Primrec f) (hg : Primrec g) : Primrec fun a => upper (f a) (g a) := by
  unfold upper
  fun_prop

end Effective13
