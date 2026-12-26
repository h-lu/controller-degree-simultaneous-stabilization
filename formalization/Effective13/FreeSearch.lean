module

public import Effective13.EdgeSearch
import Mathlib.Tactic.Ring

/-! The open disk alternative when one row has no partner. The
polynomial column may vanish in a row product on the boundary. -/

@[expose] public section
noncomputable section
open Polynomial Metric Filter Set
open scoped Topology

namespace Effective13

def openAt (L : Family) (q : AR) (u : PairA) :=
  ∀ v ∈ L, offOpen q (pairing v u)

def hasFree (L : Family) (q : AR) :=
  ∃ v ∈ L, freeAt L q v

variable {α : Type} [Primcodable α] {f : α → PairA} {r : α → AR} {l : α → Family}

@[fun_prop] theorem openAt_comp (hl : Computable l) (hr : Computable r) (hf : Computable f) :
    ComputablePred fun a => openAt (l a) (r a) (f a) := by
  unfold openAt
  apply NumericCode.every <;> fun_prop

@[fun_prop] theorem hasFree_comp (hl : Computable l) (hr : Computable r) :
    ComputablePred fun a => hasFree (l a) (r a) := by
  unfold hasFree
  apply NumericCode.some_mem <;> fun_prop

variable {L : Family} {q : AR} {v : PairA}

theorem strictAt.openAt {u : PairA} (h : strictAt L q u) : openAt L q u :=
  fun _ hv => ⟨(h _ hv).1,fun _ hz => ((h _ hv).2 _ hz).le⟩

theorem small_algebraic {ι : Type} [Finite ι] (P : ι → PA) (r : ℝ) :
    ∃ t : AR, 0 < t ∧ ∀ i, ∀ z : ℂ, ‖z‖ ≤ r →
      1 + ((t:ℝ):ℂ) * atC (AR.realize (P i)) z ≠ 0 := by
  have hs : ∀ᶠ (s : ℝ) in 𝓝[>] 0, ∀ i, ∀ z ∈ EdgeShift.disk r,
      1 + (s:ℂ) * atC (AR.realize (P i)) z ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply EdgeShift.uniform_on (isCompact_closedBall _ _)
    intro x _
    have hp : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝[EdgeShift.disk r] x) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hz : Tendsto Prod.snd (𝓝[>] (0:ℝ) ×ˢ 𝓝[EdgeShift.disk r] x) (𝓝 x) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp hp).mul
      ((Boundary12.atC_cont _).continuousAt.tendsto.comp hz)).const_add 1).eventually_ne
      (by simp)
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨x,hx,hy⟩ := ar_between ha
  exact ⟨x,hx,fun i z hz => hb ⟨hx,hy⟩ i z (mem_closedBall_zero_iff.mpr hz)⟩

def evalA (z : ℂ) : PA →+* ℂ :=
  (eval₂RingHom (algebraMap ℝ ℂ) z).comp (mapRingHom AR.val)

theorem evalA_eq (P : PA) (z : ℂ) : evalA z P = atC (AR.realize P) z := rfl

@[simp] theorem evalA_C (x : AR) (z : ℂ) : evalA z (C x) = ((x:ℝ):ℂ) := by
  rw [evalA_eq,AR.realize,Polynomial.map_C]
  exact eval₂_C _ _

theorem free_column (hq : 0 < q) (hv : IsCoprime v.1 v.2) (hf : freeAt L q v) :
    ∃ u : PairA, openAt L q u := by
  classical
  let I := L.toFinset.erase v
  let H := ∏ w ∈ I, cross w v
  let c := dual v
  let Q := fun w => (∏ a ∈ I.erase w, cross a v) * pairing w c
  have hmem (w) : w ∈ I ↔ w ≠ v ∧ w ∈ L := by simp [I]
  obtain ⟨t,ht,hs⟩ := small_algebraic (fun w : I => Q w) q
  let u : PairA := (v.2 + C t * H * c.1,-v.1 + C t * H * c.2)
  have hu (w) : pairing w u = cross w v + C t * H * pairing w c := by
    unfold pairing cross u
    ring
  refine ⟨u,fun w hw => (offOpen_iff hq _).mpr ?_⟩
  intro z hz
  have hd (a) (ha : a ∈ I) : evalA z (cross a v) ≠ 0 :=
    (offOpen_iff hq _).mp (hf a ((hmem a).mp ha).2 ((hmem a).mp ha).1) z hz
  rw [← evalA_eq,hu]
  by_cases he : w = v
  · subst w
    have he : evalA z (C t) ≠ 0 := by
      rw [evalA_C]
      exact Complex.ofReal_ne_zero.mpr (show (0:ℝ) < t from ht).ne'
    have hh : evalA z H ≠ 0 := by
      rw [show H = _ from rfl,map_prod]
      exact Finset.prod_ne_zero_iff.mpr hd
    rw [show pairing v c = 1 from dual_one hv,show cross v v = 0 by unfold cross; ring,
      zero_add,mul_one,map_mul]
    exact mul_ne_zero he hh
  have hi := (hmem w).mpr ⟨he,hw⟩
  have hh : H = cross w v * ∏ a ∈ I.erase w, cross a v := (Finset.mul_prod_erase _ _ hi).symm
  have heq : cross w v + C t * H * pairing w c = cross w v * (1 + C t * Q w) := by
    rw [hh]
    unfold Q
    ring
  rw [heq,map_mul,map_add,map_one,map_mul,evalA_C]
  exact mul_ne_zero (hd w hi) (hs (⟨w,hi⟩ : I) z hz.le)

theorem free_search : ∃ f : Family × AR → PairA, Computable f ∧ ∀ t,
    reduced t.1 ∧ 0 < t.2 ∧ hasFree t.1 t.2 → openAt t.1 t.2 (f t) := by
  apply NumericCode.search (P := fun (t : Family × AR) (u : PairA) =>
    reduced t.1 ∧ 0 < t.2 ∧ hasFree t.1 t.2 → openAt t.1 t.2 u)
  · fun_prop
  rintro ⟨l,x⟩
  by_cases h : reduced l ∧ 0 < x ∧ hasFree l x
  · obtain ⟨hr,hx,w,hw,he⟩ := h
    obtain ⟨u,hu⟩ := free_column hx (hr _ hw) he
    exact ⟨u,fun _ => hu⟩
  exact ⟨0,fun he => (h he).elim⟩

def freePoly (L : Family) (q : AR) := free_search.choose (L,q)

theorem freePoly_spec (hr : reduced L) (hq : 0 < q) (h : hasFree L q) :
    openAt L q (freePoly L q) := free_search.choose_spec.2 (L,q) ⟨hr,hq,h⟩

@[fun_prop] theorem freePoly_comp (hl : Computable l) (hr : Computable r) :
    Computable fun a => freePoly (l a) (r a) := free_search.choose_spec.1.comp (hl.pair hr)

end Effective13
