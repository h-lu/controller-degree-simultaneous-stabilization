module

public import Effective13.OriginAnchor
public import Effective13.SignBound
import Mathlib.Tactic.Linarith

/-! End of the effective normalization. The analytic column can depend
on the real trial radius. Its bounds at zero depend only on input data. -/

@[expose] public section
noncomputable section
open DiskBounds

namespace Effective13

def origin (n : ℕ) := 1 + n^2 + (n + n^2*n) + originCost n

theorem origin_comp : Computable origin := by
  unfold origin originCost detCost secondCost ratioCost turns circleCost
  unfold detCost
  fun_prop

variable {n p : ℕ} {L : Family} {a b : AR} {R e : ℝ} {V : Fin p → PairR}

theorem Caps.choose (hc : Caps n L a b) (hd : simple L) (hr : reduced L) (ht : hasThird L)
    (ha : 0 < a) (hl : (a:ℝ) ≤ R) (hu : R ≤ (b:ℝ)) {u : Row} (ho : OpenSolution L R u) :
    ∃ f, OpenSolution L R f ∧ ∀ v ∈ L, ‖f 0‖ ≤ origin n * ‖resp v f 0‖ := by
  have hz : 0 < R := lt_of_lt_of_le ha hl
  have hb : 0 ≤ b := (hz.le.trans hu)
  have he : (origin n:ℝ) = 1 + (n:ℝ)^2 + (n+n^2*n) + originCost n := by
    unfold origin
    push_cast
    rfl
  rcases hc.cases hr hd ha hl hu with h|h
  · obtain ⟨f,hf,hf'⟩ := h.solution hz hb
    refine ⟨f,hf,fun v hv => (hf' _ hv).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    rw [he]
    linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) (originCost n),
      show 0 ≤ (n:ℝ)^2*n by positivity]
  refine ⟨u,ho,fun v hv => ?_⟩
  rcases h v hv with h'|h'
  · refine (h'.origin hc hd hr ht hu ho hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  · refine (h'.origin ho hv (hr v hv) (hc.2.2.1 _ hv) hb).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [he]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem member_of_map (hm : L.map AR.row = List.ofFn V) (i : Fin p) :
    ∃ v ∈ L, AR.row v = V i := by
  apply List.mem_map.mp
  rw [hm,List.mem_ofFn]
  exact ⟨i,rfl⟩

theorem map_of_member (hm : L.map AR.row = List.ofFn V) {v : PairA} (hv : v ∈ L) :
    ∃ i, V i = AR.row v := by
  rw [← List.mem_ofFn,← hm]
  exact List.mem_map_of_mem hv

theorem map_properties (hp : 3 ≤ p) (hm : L.map AR.row = List.ofFn V)
    (hd : DistinctPlants V) (hr : ProperRows e V) :
    reduced L ∧ simple L ∧ hasThird L := by
  have hi : Function.Injective V := by
    intro i j he
    by_contra h
    apply hd i j h
    rw [he,mul_comm,sub_self]
  refine ⟨fun v hv => ?_,fun v hv w hw hne => ?_,fun v hv w hw hne => ?_⟩
  · obtain ⟨i,h⟩ := map_of_member hm hv
    rw [← realize_coprime,← h]
    exact (hr _).1
  · obtain ⟨i,h⟩ := map_of_member hm hv
    obtain ⟨j,h'⟩ := map_of_member hm hw
    have hij : i ≠ j := fun he => hne (AR.row_injective (h.symm.trans (he ▸ h')))
    apply mt (AR.realize_zero (cross v w)).mpr
    rw [realize_cross,← h,← h']
    exact hd i j hij
  · obtain ⟨i,h⟩ := map_of_member hm hv
    obtain ⟨j,h'⟩ := map_of_member hm hw
    have hij : i ≠ j := fun he => hne (AR.row_injective (h.symm.trans (he ▸ h')))
    obtain ⟨k,hik,hjk⟩ := Boundary12.third_index hp hij
    obtain ⟨x,hx,h''⟩ := member_of_map hm k
    exact ⟨x,hx,fun he => hik (hi (h.trans (he ▸ h''))),fun he => hjk (hi (h'.trans (he ▸ h'')))⟩

theorem Caps.choose_for (hc : Caps n L a b) (hp : 3 ≤ p) (hm : L.map AR.row = List.ofFn V)
    (hd : DistinctPlants V) (hr : ProperRows e V) (ha : 0 < a)
    (hl : (a:ℝ) ≤ R) (hu : R ≤ (b:ℝ)) (hf : Feasible V R) :
    ∃ f, OpenSolution L R f ∧ ∀ v ∈ L, ‖f 0‖ ≤ origin n * ‖resp v f 0‖ := by
  obtain ⟨hr',hd',ht⟩ := map_properties hp hm hd hr
  obtain ⟨u,ho⟩ := hf.openSolution hm
  exact hc.choose hd' hr' ht ha hl hu ho

end Effective13
