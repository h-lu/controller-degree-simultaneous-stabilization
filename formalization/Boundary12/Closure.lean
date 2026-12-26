module

public import Boundary12.NormalLimit
import Mathlib.Tactic.Linarith

/-! The qualitative conclusions of Theorem 1.2 in the frozen conventions. -/

@[expose] public section
noncomputable section
open Set Metric Filter DiskIndex DiskBounds
open scoped Topology ComplexConjugate

namespace Boundary12

variable {p : ℕ} {e : ℝ} {V : Fin p → PairR}

theorem Admissible.conj_eq {w : Row} (hw : Admissible e w) {z : ℂ} (hz : z ∈ D) :
    w (conj z) = (conj (w z).1,conj (w z).2) := by
  obtain ⟨_,P,Q,R,U,_,hs,hu⟩ := hw
  rw [(hu _ (hs (zero_disk.mp (conj_disk hz)).le)).2.2,
    (hu _ (hs (zero_disk.mp hz).le)).2.2]
  simp

theorem make_normalized {W : Fin p → Row} {u : Row} (i : Fin p)
    (hw : ∀ i, DifferentiableOn ℂ (W i) D)
    (hr : ∀ z ∈ D, W i (conj z) = (conj (W i z).1,conj (W i z).2))
    (hd : DifferentiableOn ℂ u D)
    (hs : ∀ z ∈ D, u (conj z) = (conj (u z).1,conj (u z).2))
    (hn : ∀ j, ∀ z ∈ D, product (W j z) (u z) ≠ 0) :
    ∃ v, Normalized W v i := by
  let f := fun z => product (W i z) (u z)
  refine ⟨fun z => (f z)⁻¹ • u z,
    ((product_diff (hw i) hd).inv (hn i)).smul hd,fun z hz => ?_,
    fun z hz => ?_,fun j z hz => ?_⟩
  · ext1 <;> simp only [f,hs z hz,hr z hz,product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      map_inv₀,map_add,map_mul]
  · have h : f z ≠ 0 := hn i z hz
    change product _ ((f z)⁻¹ • u z) = 1
    refine Eq.trans ?_ (inv_mul_cancel₀ h)
    simp only [f,product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · have hi : product (W j z) ((f z)⁻¹ • u z) = (f z)⁻¹ * product (W j z) (u z) := by
      simp only [product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [hi]
    exact mul_ne_zero (inv_ne_zero (hn i z hz)) (hn j z hz)

theorem normalized_of_mem {W : Fin p → Row} (i : Fin p) (hw : W ∈ S e p) :
    ∃ v, Normalized W v i := by
  obtain ⟨ha,u,hu⟩ := hw
  exact make_normalized i (fun j => (ha j).diff.mono ball_subset_closedBall)
    (fun _ hz => (ha i).conj_eq hz) (values_diff u).differentiableOn
    (fun _ _ => by simp [values]) (fun j z hz => hu.2 j z (zero_disk.mp hz).le)

theorem moving_of_factor {W : ℕ → Fin p → Row} (hv : ProperRows e V)
    (ha : ∀ n, Ambient e (W n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, maxDist factorDist (rows V) (W n) < ε n) : Moving V W := by
  refine ⟨fun n i => (ha n i).diff.mono ball_subset_closedBall,?_⟩
  intro i z hz
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hc : ContinuousAt (rows V i) z := (values_cont _).continuousAt
  have ht := Metric.tendsto_nhds.mp hc (δ/2) (by positivity)
  have he := hε.eventually (gt_mem_nhds (by positivity : 0 < δ/2))
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually ht,
    tendsto_snd.eventually (eventually_mem_set.mpr (isOpen_ball.mem_nhds hz))]
    with ⟨n,w⟩ he' hw hw'
  have hb := (length_le_factor (ambient_rows hv i).cont (ha n i).cont
    (ball_subset_closedBall hw')).trans ((dist_le_max _ _ _ i).trans (h n).le)
  have hdist : dist (W n i w) (rows V i w) < δ/2 := by
    rw [dist_eq_norm,Prod.norm_def]
    exact (max_le (first_le_length _) (second_le_length _)).trans_lt (hb.trans_lt he')
  exact (dist_triangle _ (rows V i w) _).trans_lt ((add_lt_add hdist hw).trans_eq (add_halves δ))

theorem feasible_of_factor_approx (hp : 3 ≤ p) (hv : ProperRows e V) (hd : DistinctPlants V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ W ∈ S e p, maxDist factorDist (rows V) W < ε) :
    Feasible V 1 := by
  by_cases ht : ∀ i, Partner V i
  · obtain ⟨ε,_,hε,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose W hw hW using fun n => h (ε n) (hε n)
    have hm := moving_of_factor hv (fun n => (hw n).1) hlim hW
    let i : Fin p := ⟨0,by omega⟩
    choose u hu using fun n => normalized_of_mem i (hw n)
    obtain ⟨g,hg,_⟩ := hm.compactness hp hv hd ht hu
    exact ⟨g,hg.diff.mono (fun _ hz => zero_disk.mpr hz),fun z hz =>
      ⟨hg.symm z (zero_disk.mpr hz),fun j => hg.ne j z (zero_disk.mpr hz)⟩⟩
  · obtain ⟨j,hj⟩ := not_forall.mp ht
    exact feasible_unpaired hv hj

theorem Boundary.critical (hp : 3 ≤ p) (he : (e:ℂ) ∈ E)
    (hv : ProperRows e V) (hd : DistinctPlants V) (h : Boundary e (rows V)) :
    Critical e V := by
  have : NeZero p := ⟨by omega⟩
  exact ⟨feasible_of_factor_approx hp hv hd (h.factor_approx he hv),h.nu_top⟩

theorem infinity_mem (he : e = 0 ∨ e = 1) : (e:ℂ) ∈ E := by
  rcases he with rfl|rfl <;> simp [E]

/-- Openness and both equivalences with exactly the quantifiers and assumptions
of the qualitative part of the frozen statement. -/
theorem qualitative :
    ∀ (p : ℕ), 3 ≤ p → ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      OpenStabilizable e p ∧
      ∀ V : Fin p → PairR, ProperRows e V → DistinctPlants V →
        (Boundary e (rows V) ↔ radius V = 1) ∧ (radius V = 1 ↔ Critical e V) := by
  intro p hp e he
  have : NeZero p := ⟨by omega⟩
  refine ⟨open_stabilizable e p,fun V hv hd => ?_⟩
  have hc := Boundary.critical hp (infinity_mem he) hv hd
  exact ⟨⟨fun h => (hc h).radius_eq,boundary_of_radius_eq hv⟩,
    ⟨fun hr => hc (boundary_of_radius_eq hv hr),Critical.radius_eq⟩⟩

end Boundary12
