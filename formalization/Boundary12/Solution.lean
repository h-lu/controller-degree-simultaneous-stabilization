module

public import Boundary12.Statement
public import Boundary12.Closure
public import Boundary12.LowerBound
public import Boundary12.SharpUpper
public import Boundary12.RateTransfer
public import Boundary12.Subfamilies

/-! Controller Degree at the Boundary of Simultaneous Stabilization.
Theorem 1.2, with the exact same input type and quantifiers as the separate
challenge. Qualitative openness and equivalences hold without circle separation;
the sharp degree bounds, integer bit bounds, and proper-subfamily conclusion
use separation on the unit circle. -/

@[expose] public section
noncomputable section
namespace Boundary12

theorem theorem_1_2 :
    ∀ (p : ℕ), 3 ≤ p → ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      OpenStabilizable e p ∧
      ∀ V : Fin p → PairR, ProperRows e V → DistinctPlants V →
        (Boundary e (rows V) ↔ radius V = 1) ∧
        (radius V = 1 ↔ Critical e V) ∧
        (Boundary e (rows V) → Separated V →
          SharpDistances e V ∧ SharpRadial e V ∧ AllProperSubfamilies e V) := by
  intro p hp e he
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hopen, hqual⟩ := qualitative p hp e he
  refine ⟨hopen, fun V hv hd => ?_⟩
  obtain ⟨hbr, hrc⟩ := hqual V hv hd
  refine ⟨hbr, hrc, fun hb hs => ?_⟩
  have hcrit : Critical e V := hrc.mp (hbr.mp hb)
  have heE := infinity_mem he
  obtain ⟨c, hc, hlow⟩ := critical_degree_lower hp heE hv hd hs hcrit
  obtain ⟨C, hC, hup⟩ := critical_sharp_upper hp heE hv hd hs hcrit
  exact ⟨sharp_distances hv heE hc hC hlow hup,
    sharp_radial hv hc hC hlow hup,
    all_proper_subfamilies hp he hv hd hs hcrit⟩

end Boundary12
