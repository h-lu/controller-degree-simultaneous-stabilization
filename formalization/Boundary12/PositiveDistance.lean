module

public import Boundary12.CoefficientSphere
public import Mathlib.Topology.Instances.ENat
import Mathlib.Tactic.Linarith

/-! Every finite degree has a positive separation from a separated critical
family. This is qualitative in n, with no rate implicit in the result. -/

@[expose] public section
noncomputable section
open Set Metric Filter DiskIndex DiskBounds Polynomial
open scoped Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : ℕ → Fin p → Row} {e : ℝ}

theorem vanish_open {P : ℝ[X]} (h : ∀ z ∈ D, atC P z = 0) : P = 0 := by
  refine P.eq_zero_of_infinite_isRoot (Set.Infinite.mono ?_
    (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)))
  intro x hx
  have h' := h x (zero_disk.mpr (by rw [Complex.norm_real,Real.norm_of_nonneg hx.1.le]; exact hx.2))
  exact Complex.ofReal_eq_zero.mp ((atC_real P x).symm.trans h')

theorem two_identically_zero {i j : Fin p} (hd : DistinctPlants V) (hij : i ≠ j)
    {v : PairR} (hi : ∀ z ∈ D, product (rows V i z) (values v z) = 0)
    (hj : ∀ z ∈ D, product (rows V j z) (values v z) = 0) :
    v.1 = 0 ∧ v.2 = 0 := by
  have h (z) (hz : z ∈ D) : atC (minorPoly (V i) (V j)) z • values v z = 0 := by
    rw [minor_at]
    change det (rows V i z) (rows V j z) • values v z = 0
    rw [solve_rows,hi z hz,hj z hz,zero_smul,zero_smul,sub_zero]
  have hm : minorPoly (V i) (V j) ≠ 0 := hd i j hij
  constructor
  · apply (mul_eq_zero.mp (vanish_open (P := minorPoly (V i) (V j) * v.1) ?_)).resolve_left hm
    intro z hz
    rw [atC_mul]
    exact congrArg Prod.fst (h z hz)
  · apply (mul_eq_zero.mp (vanish_open (P := minorPoly (V i) (V j) * v.2) ?_)).resolve_left hm
    intro z hz
    rw [atC_mul]
    exact congrArg Prod.snd (h z hz)

theorem Moving.polynomial_limit (h : Moving V W) (hv : ProperRows e V)
    (hd : DistinctPlants V) (ht : ∀ i, Partner V i)
    {u : ℕ → Row} {v : PairR}
    (hu : ∀ n, DifferentiableOn ℂ (u n) D)
    (hn : ∀ n i, ∀ z ∈ D, product (W n i z) (u n z) ≠ 0)
    (hl : JointOn u (values v) D) (h0 : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∀ i, ∀ z ∈ D, product (rows V i z) (values v z) ≠ 0 := by
  have hz (i : Fin p) (a) (ha : a ∈ D) (he : product (rows V i a) (values v a) = 0) :
      ∀ z ∈ D, product (rows V i z) (values v z) = 0 :=
    (joint_product (h.lim i) hl).hurwitz isOpen_ball (convex_ball _ _).isPreconnected
      (product_diff (values_diff _).differentiableOn (values_diff _).differentiableOn)
      (fun n => product_diff (h.diff n i) (hu n)) (fun n => hn n i) ha he
  intro i a ha he
  have hi := hz i a ha he
  obtain ⟨j,hj,b,hb,hcol⟩ := ht i
  have hb' := zero_disk.mpr hb
  have hj' : product (rows V j b) (values v b) = 0 := by
    have hc := collision_norm (u := values v b) hcol
    rw [hi b hb',norm_zero,zero_mul] at hc
    exact norm_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_right
      (norm_ne_zero_iff.mpr (row_ne_zero hv i b)))
  have hh := two_identically_zero hd hj (hz j b hb' hj') hi
  exact h0.elim (· hh.1) (· hh.2)

theorem Moving.bounded_order (h : Moving V W) (hv : ProperRows e V)
    (hd : DistinctPlants V) (ht : ∀ i, Partner V i) {n : ℕ}
    (hn : ∀ m, nu e (W m) ≤ (n : ℕ∞)) :
    ∃ v : PairR, ∀ i, ∀ z ∈ D, product (rows V i z) (values v z) ≠ 0 := by
  choose a ha hu using fun m => sphere_witness (hn m)
  obtain ⟨b,hb,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq ha
  have h' : Moving V (fun m => W (φ m)) :=
    ⟨fun m => h.diff (φ m),fun i => (h.lim i).subseq hφ⟩
  exact ⟨column b,h'.polynomial_limit hv hd ht
    (fun m => (values_diff _).differentiableOn) (fun m => hu (φ m))
    (joint_column hlim) (column_nonzero hb)⟩

variable [NeZero p]

theorem Critical.factor_floor (h : Critical e V) (hv : ProperRows e V)
    (hd : DistinctPlants V) (hs : Separated V) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ W, Ambient e W → nu e W ≤ (n : ℕ∞) →
      η ≤ maxDist factorDist (rows V) W := by
  by_contra! he
  obtain ⟨ε,_,hε,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose W ha hn hf using fun m => he (ε m) (hε m)
  have hm := moving_of_factor hv ha hl hf
  obtain ⟨v,hu⟩ := hm.bounded_order hv hd (h.partner hv hs) hn
  obtain ⟨i,z,hz,h₀⟩ := h.no_polynomial hv hs v
  exact hu i z hz h₀

theorem Critical.delta_pos (h : Critical e V) (he : (e:ℂ) ∈ E) (hv : ProperRows e V)
    (hd : DistinctPlants V) (hs : Separated V) (n : ℕ) :
    0 < delta factorDist e V n ∧ 0 < delta gap e V n := by
  obtain ⟨η,hη,hf⟩ := h.factor_floor hv hd hs n
  obtain ⟨_,b,_,hb,hl⟩ := compare_delta he hv
  have ht := hη.trans_le (le_delta hf)
  exact ⟨ht,pos_of_mul_pos_right (ht.trans_le (hl n).2) hb.le⟩

theorem Critical.order_diverges (h : Critical e V) (hv : ProperRows e V)
    (hd : DistinctPlants V) (hs : Separated V) :
    Tendsto (fun r => nu e (radial V r)) (𝓝[<] 1) (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  obtain ⟨η,hη,hf⟩ := h.factor_floor hv hd hs n
  obtain ⟨C,hC,hb⟩ := radial_estimates hv
  have hm : ∀ᶠ r : ℝ in 𝓝[<] 1, C*(1-r) < η :=
    (show Continuous (fun r : ℝ => C*(1-r)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hη : C*(1-1) < η))
  filter_upwards [hb,hm] with r hr h'
  exact lt_of_not_ge fun hn => (hf _ hr.1 hn).not_gt (hr.2.1.trans_lt h')

end Boundary12
