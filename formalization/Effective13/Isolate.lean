module

public import Effective13.Approximate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Conversion of any legal name to a canonical name with a decidable
isolation certificate. No promise of well-formedness is needed to run
the conversion or to test the resulting certificate. -/

@[expose] public section
open Polynomial RootBounds

namespace Effective13

def narrow (c : RootCode) :=
  Fraction.lt (Fraction.mul (Fraction.integral (gapScale (weightZ c.1)))
    (Fraction.add c.2.2 (Fraction.neg c.2.1))) (Fraction.integral 1)

def certified (c : RootCode) :=
  (∃ a ∈ c.1, a ≠ 0) ∧ openTest c.1 [] c.2.1 c.2.2 ∧ narrow c

instance certDec : DecidablePred certified := fun c => by
  unfold certified narrow openTest closedTest sampleSmall Fraction.lt Fraction.le
  infer_instance

theorem prim_certified : PrimrecPred certified := by
  have hz : PrimrecPred (fun a : ℤ => a ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  unfold certified narrow
  exact (hz.exists_mem_list.comp Primrec.fst).and
    ((prim_openTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).and
      (Fraction.prim_lt (by fun_prop) (by fun_prop)))

theorem narrow_iff (c : RootCode) : narrow c ↔
    (gapScale (weightZ c.1):ℝ) * (rational c.2.2 - rational c.2.1) < 1 := by
  simp [narrow,sub_eq_add_neg]

theorem interval_unique {c : RootCode} (hc : narrow c) (h : ofCoeffList c.1 ≠ 0)
    {x : ℝ} (hl : rational c.2.1 < x) (hu : x < rational c.2.2)
    (hx : realEval (ofCoeffList c.1) x = 0) : NamesRoot c x := by
  refine ⟨h,hl,hu,hx,fun y h₁ h₂ hy => ?_⟩
  by_contra hn
  have hg : Named (weightZ c.1) y := ⟨_,fits_list _,h,hy⟩
  have hs := hg.gap ⟨_,fits_list _,h,hx⟩ hn
  have hm : |y-x| ≤ rational c.2.2 - rational c.2.1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (not_lt_of_ge (hs.trans
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)))) ((narrow_iff _).mp hc)

theorem cert_name {c : RootCode} (h : certified c) : ∃ x, NamesRoot c x := by
  have hp := (list_nonzero _).mp h.1
  obtain ⟨x,⟨hl,hu⟩,hx,_⟩ := (open_iff hp _ _ _).mp h.2.1
  exact ⟨x,interval_unique h.2.2 hp hl hu hx⟩

def precision (c : RootCode) := 4*gapScale (rootHeight c)

def canonical (c : RootCode) : RootCode :=
  let u := upper c (precision c)
  (trial (leastIndex c),Fraction.add u
    (Fraction.neg (Fraction.mul (Fraction.integral 2) (Fraction.recip (precision c)))),u)

theorem prim_precision : Primrec precision := by unfold precision; fun_prop

theorem prim_canonical : Primrec canonical := by
  have h := prim_upper Primrec.id prim_precision
  exact (prim_trial prim_least).pair
    ((Fraction.prim_add h (Fraction.prim_neg (Fraction.prim_mul (Primrec.const _)
      (Fraction.prim_recip prim_precision)))).pair h)

variable {c d : RootCode} {x : ℝ}

theorem NamesRoot.canonical_eq (h : NamesRoot c x) (g : NamesRoot d x) :
    canonical c = canonical d := by
  have he (i) : accepts c i ↔ accepts d i := (h.accepts_iff i).trans (g.accepts_iff i).symm
  have hl : leastIndex c = leastIndex d := le_antisymm
    (h.least.2 _ ((he _).mpr g.least.1)) (g.least.2 _ ((he _).mp h.least.1))
  have hp : precision c = precision d := by rw [precision,precision,h.height_eq g]
  dsimp only [canonical]
  rw [hp,hl,h.upper_eq g]

theorem NamesRoot.canonical_cert (h : NamesRoot c x) :
    certified (canonical c) ∧ NamesRoot (canonical c) x := by
  have hg := gapScale_pos (rootHeight c)
  have hk : 0 < precision c := Nat.mul_pos (by decide) hg
  obtain ⟨hu,hb⟩ := h.approx hk
  have he : rational (canonical c).2.1 =
      rational (upper c (precision c)) - 2*(precision c:ℝ)⁻¹ := by
    simp [canonical,Fraction.recip_val hk,sub_eq_add_neg]
  have hl : rational (canonical c).2.1 < x := by
    rw [he]
    linarith [inv_pos.mpr (Nat.cast_pos.mpr hk : (0:ℝ) < precision c)]
  have ht : narrow (canonical c) := by
    rw [narrow_iff,he]
    change (gapScale (rootHeight c) : ℝ) * (rational (upper c (precision c)) - _) < 1
    rw [sub_sub_cancel,show (precision c : ℝ) = 4 * (gapScale (rootHeight c) : ℝ)
      by rw [precision]; push_cast; rfl]
    have hpos : (0:ℝ) < gapScale (rootHeight c) := by exact_mod_cast hg
    field_simp
    linarith
  obtain ⟨hp,hx⟩ := (h.accepts_iff _).mp h.least.1
  exact ⟨⟨(list_nonzero _).mpr hp,(open_iff hp _ _ _).mpr
    ⟨x,⟨hl,hu⟩,hx,by simp [realEval]⟩,ht⟩,interval_unique ht hp hl hu hx⟩

end Effective13
