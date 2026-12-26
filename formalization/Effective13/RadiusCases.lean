module

public import Effective13.CommonBound
import Mathlib.Data.Finset.Max

/-! One first collision per row suffices for the theorem's quantifiers.
The same effective list of disks covers every real trial radius. -/

@[expose] public section
noncomputable section

namespace Effective13

def simple (L : Family) :=
  ∀ v ∈ L, ∀ w ∈ L, v ≠ w → cross v w ≠ 0

def meets (L : Family) (v : PairA) (q : AR) :=
  ∃ w ∈ L, w ≠ v ∧ ∃ z ∈ AR.zeros (cross w v), AC.modulus z = q

def PolyCase (n : ℕ) (L : Family) (b : AR) (R : ℝ) :=
  ∃ Q : AR, R ≤ (Q:ℝ) ∧ ∃ u, openAt L Q u ∧ SolutionCap n L b u

def AnchorCase (L : Family) (a b : AR) (R : ℝ) (v : PairA) :=
  ∃ s ∈ disks L a b, (s:ℝ) ≤ R ∧ ∃ q, meets L v q ∧ q < s

def SignCase (L : Family) (R : ℝ) (v : PairA) :=
  ∃ q : AR, 0 < q ∧ (q:ℝ) < R ∧ freeAt L q v ∧ ¬edgeTest L q

variable {L : Family} {v : PairA} {a b q : AR} {R : ℝ} {n : ℕ}

theorem meets.mem (h : meets L v q) (hv : v ∈ L) : q ∈ collisions L := by
  obtain ⟨w,hw,_,z,hz,rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hz⟩⟩

theorem free_iff (hd : simple L) (hv : v ∈ L) :
    freeAt L q v ↔ ∀ r, meets L v r → q ≤ r := by
  constructor
  · rintro h _ ⟨w,hw,he,z,hz,rfl⟩
    exact (h _ hw he).2 _ hz
  · intro h w hw he
    exact ⟨hd w hw v hv he,fun z hz => h _ ⟨w,hw,he,z,hz,rfl⟩⟩

theorem first_meeting (hd : simple L) (hv : v ∈ L) (hb : ¬ freeAt L b v) :
    ∃ q, meets L v q ∧ freeAt L q v := by
  classical
  rw [free_iff hd hv] at hb
  push Not at hb
  obtain ⟨q,hq,_⟩ := hb
  let S := (collisions L).toFinset.filter (meets L v)
  have he (r) : r ∈ S ↔ meets L v r := by
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun hr => ⟨hr.mem hv,hr⟩⟩
  have hs : S.Nonempty := ⟨q,(he q).mpr hq⟩
  exact ⟨S.min' hs,(he _).mp (S.min'_mem hs),(free_iff hd hv).mpr
    (fun r hr => S.min'_le _ ((he r).mpr hr))⟩

theorem Caps.free_case (h : Caps n L a b) (hr : reduced L)
    (hR : 0 < R) (hq : q ∈ b :: collisions L) (he : R ≤ (q:ℝ))
    (hv : v ∈ L) (hf : freeAt L q v) : PolyCase n L b R :=
  ⟨q,he,freePoly L q,freePoly_spec hr (hR.trans_le he) ⟨v,hv,hf⟩,(h.2.2.2.2 q hq).1⟩

theorem Caps.one_row (h : Caps n L a b) (hr : reduced L) (hd : simple L)
    (ha : 0 < a) (hl : (a:ℝ) ≤ R) (hu : R ≤ (b:ℝ)) (hv : v ∈ L) :
    PolyCase n L b R ∨ AnchorCase L a b R v ∨ SignCase L R v := by
  have hR := (show 0 < (a:ℝ) from ha).trans_le hl
  by_cases hf : freeAt L b v
  · exact Or.inl (h.free_case hr hR List.mem_cons_self hu hv hf)
  obtain ⟨q,hq,he⟩ := first_meeting hd hv hf
  have hm := hq.mem hv
  have hm' : q ∈ b :: collisions L := List.mem_cons_of_mem _ hm
  rcases le_or_gt R (q:ℝ) with hh|hh
  · exact Or.inl (h.free_case hr hR hm' hh hv he)
  rcases lt_or_ge q a with hqa|hqa
  · exact Or.inr (Or.inl ⟨a,List.mem_cons_self,hl,q,hq,hqa⟩)
  by_cases hs : edgeTest L q
  swap
  · exact Or.inr (Or.inr ⟨q,ha.trans_le hqa,hh,he,hs⟩)
  obtain ⟨ht,hw⟩ := larger_spec hr hs
  rcases le_total R ((larger L q).1:ℝ) with hle|hle
  · exact Or.inl ⟨_,hle,_,hw.openAt,(h.2.2.2.2 _ hm').2⟩
  have hm'' : (larger L q).1 ∈ disks L a b := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hm)))
  exact Or.inr (Or.inl ⟨_,hm'',hle,_,hq,ht⟩)

theorem Caps.cases (h : Caps n L a b) (hr : reduced L) (hd : simple L)
    (ha : 0 < a) (hl : (a:ℝ) ≤ R) (hu : R ≤ (b:ℝ)) :
    PolyCase n L b R ∨ ∀ v ∈ L, AnchorCase L a b R v ∨ SignCase L R v := by
  by_cases hp : PolyCase n L b R
  · exact Or.inl hp
  exact Or.inr fun _ hv => (h.one_row hr hd ha hl hu hv).resolve_left hp

end Effective13
