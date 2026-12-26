module

public import Effective13.AlgebraicReal
public import DegreeTools.ComputableSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A height bound and a controlled rational approximation give a
decision procedure for the graph of a real algebraic operation. -/

@[expose] public section
noncomputable section
open RootBounds

namespace Effective13.AR

variable {α : Type} [Primcodable α]

@[fun_prop] theorem prim_c {f : α → AR} (hf : Primrec f) :
    Primrec (fun a => code (f a)) := prim_code.comp hf

@[fun_prop] theorem prim_h {f : α → AR} (hf : Primrec f) :
    Primrec (fun a => height (f a)) := prim_height.comp hf

@[fun_prop] theorem prim_cap {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => binaryCap (f a)) := by unfold binaryCap rootCap; fun_prop

theorem prim_below {f : α → AR} {q : α → Fraction} (h : Primrec f) (k : Primrec q) :
    PrimrecPred (fun a => (f a : ℝ) < rational (q a)) := by
  exact (prim_openTest (Primrec.fst.comp (prim_c h)) (Primrec.const [])
    (Primrec.fst.comp (Primrec.snd.comp (prim_c h))) k).of_eq
      fun a => (names _).below_iff _

theorem prim_le : PrimrecRel ((· ≤ ·) : AR → AR → Prop) := by
  let k := fun t : AR × AR => gapScale (height t.1 + height t.2)
  have hk : Primrec k := by unfold k; fun_prop
  apply (prim_below Primrec.fst (prim_upper (prim_c Primrec.snd) hk)).of_eq
  rintro ⟨x,y⟩
  have hp : 0 < k (x,y) := gapScale_pos _
  obtain ⟨hu,hb⟩ := (names y).approx hp
  constructor
  · intro hx
    by_contra hn
    have hlt : (y:ℝ) < x := lt_of_not_ge hn
    have hs := ((named x).mono (Nat.le_add_right _ (height y))).gap
      ((named y).mono (Nat.le_add_left _ _)) hlt.ne'
    rw [abs_of_pos (sub_pos.mpr hlt)] at hs
    have ht : (x:ℝ) - y < (k (x,y):ℝ)⁻¹ := sub_lt_iff_lt_add'.mpr (hx.trans_le hb)
    have hz := mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hp)
    rw [mul_inv_cancel₀ (by positivity)] at hz
    exact hs.not_gt hz
  · exact fun h => lt_of_le_of_lt h hu

def tolerance (m k : ℕ) : Fraction :=
  Fraction.mul (Fraction.integral (2*m:ℕ)) (Fraction.recip k)

theorem tolerance_val (m : ℕ) {k : ℕ} (hk : 0 < k) :
    rational (tolerance m k) = 2*m*(k:ℝ)⁻¹ := by
  simp [tolerance,Fraction.recip_val hk]

@[fun_prop] theorem prim_tolerance {m k : α → ℕ} (h : Primrec m) (g : Primrec k) :
    Primrec fun a => tolerance (m a) (k a) := by unfold tolerance; fun_prop

theorem graph_iff {x y : ℝ} {m n : ℕ} {q : Fraction} (hx : Named n x)
    (hy : Named n y) (hm : 0 < m) (k : ℕ) (hk : k = 4*m*gapScale n)
    (he : |rational q - x| ≤ m*(k:ℝ)⁻¹) :
    (y < rational (Fraction.add q (tolerance m k)) ∧
      ¬y < rational (Fraction.add q (Fraction.neg (tolerance m k)))) ↔ x = y := by
  have hg := gapScale_pos n
  have hpos : 0 < k := by rw [hk]; positivity
  have hr : 0 < m*(k:ℝ)⁻¹ := by positivity
  have ht : (gapScale n:ℝ)*(4*(m*(k:ℝ)⁻¹)) = 1 := by
    rw [show (k:ℝ) = 4*m*(gapScale n:ℝ) by rw [hk]; push_cast; rfl]
    field_simp
  rw [Fraction.add_val,Fraction.add_val,Fraction.neg_val,tolerance_val m hpos,not_lt]
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hn
    have hb : |x-y| < 4*(m*(k:ℝ)⁻¹) := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (hx.gap hy hn).not_gt (ht ▸ mul_lt_mul_of_pos_left hb (Nat.cast_pos.mpr hg))
  · rintro rfl
    constructor <;> linarith

theorem computable_of_estimate {f : α → AR} {b m : α → ℕ} {q : α → ℕ → Fraction}
    (hb : Primrec b) (hm : Primrec m) (hq : Primrec₂ q)
    (hf : ∀ a, Named (b a) (f a : ℝ)) (hp : ∀ a, 0 < m a)
    (he : ∀ a k, 0 < k → |rational (q a k) - (f a : ℝ)| ≤ m a*(k:ℝ)⁻¹) :
    Computable f := by
  apply NumericCode.of_graph
  let k := fun t : α × AR => 4*m t.1 * gapScale (b t.1 + height t.2)
  have hk : Primrec k := by unfold k; fun_prop
  have hq' := hq.comp (Primrec.fst (β := AR)) hk
  have ht := prim_tolerance (hm.comp Primrec.fst) hk
  apply ((prim_below Primrec.snd (Fraction.prim_add hq' ht)).and
    (prim_below Primrec.snd (Fraction.prim_add hq' (Fraction.prim_neg ht))).not).compPred.of_eq
  rintro ⟨a,y⟩
  have hpos : 0 < k (a,y) := Nat.mul_pos (Nat.mul_pos (by decide) (hp a)) (gapScale_pos _)
  exact (graph_iff ((hf a).mono (Nat.le_add_right _ (height y)))
    ((named y).mono (Nat.le_add_left _ _)) (hp a) _ rfl (he a _ hpos)).trans Subtype.val_injective.eq_iff

end Effective13.AR
