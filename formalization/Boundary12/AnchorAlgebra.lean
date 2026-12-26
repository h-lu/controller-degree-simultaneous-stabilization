module

public import Boundary12.Unpaired
public import Boundary12.Distances
public import DegreeTools.ZeroPersistence
import Mathlib.Tactic.Linarith

/-! Algebra and choice of an ordinary circle for the interior collision argument. -/

@[expose] public section
noncomputable section
open Set Metric Filter Polynomial DiskIndex DiskBounds
open scoped Topology

namespace Boundary12

abbrev D : Set ℂ := ball 0 1

theorem zero_disk {x : ℂ} : x ∈ D ↔ ‖x‖ < 1 := mem_ball_zero_iff

theorem det_product (a b c u : ℂ × ℂ) :
    det a b * product c u = det a c * product b u - det b c * product a u := by
  unfold det product
  ring

def turnRow (v : ℂ × ℂ) : ℂ × ℂ := (-v.2,v.1)

theorem norm_turn (v : ℂ × ℂ) : ‖turnRow v‖ = ‖v‖ := by
  simp [turnRow,Prod.norm_def,max_comm]

theorem solve_rows (a b u : ℂ × ℂ) :
    det a b • u = product b u • turnRow a - product a u • turnRow b := by
  ext1 <;> simp only [turnRow,det,product,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul] <;> ring

theorem solve_bound (a b u : ℂ × ℂ) (ha : product a u = 1) :
    ‖det a b‖ * ‖u‖ ≤ ‖product b u‖ * ‖a‖ + ‖b‖ := by
  rw [← norm_smul,solve_rows,ha,one_smul]
  exact (norm_sub_le _ _).trans (by rw [norm_smul,norm_turn,norm_turn])

theorem collision_norm {a b u : ℂ × ℂ} (h : det a b = 0) :
    ‖product b u‖ * ‖a‖ = ‖product a u‖ * ‖b‖ := by
  have he := solve_rows a b u
  rw [h,zero_smul,eq_comm,sub_eq_zero] at he
  rw [← norm_turn a,← norm_turn b,← norm_smul,← norm_smul,he]

theorem product_diff {s : Set ℂ} {a b : Row} (ha : DifferentiableOn ℂ a s)
    (hb : DifferentiableOn ℂ b s) : DifferentiableOn ℂ (fun z => product (a z) (b z)) s :=
  (ha.fst.mul hb.fst).add (ha.snd.mul hb.snd)

theorem det_diff {s : Set ℂ} {a b : Row} (ha : DifferentiableOn ℂ a s)
    (hb : DifferentiableOn ℂ b s) : DifferentiableOn ℂ (fun z => det (a z) (b z)) s :=
  (ha.fst.mul hb.snd).sub (ha.snd.mul hb.fst)

theorem joint_product {s : Set ℂ} {a b : Row} {A B : ℕ → Row}
    (ha : JointOn A a s) (hb : JointOn B b s) :
    JointOn (fun n z => product (A n z) (B n z)) (fun z => product (a z) (b z)) s :=
  fun z hz => (((ha z hz).fst_nhds).mul (hb z hz).fst_nhds).add
    (((ha z hz).snd_nhds).mul (hb z hz).snd_nhds)

theorem joint_det {s : Set ℂ} {a b : Row} {A B : ℕ → Row}
    (ha : JointOn A a s) (hb : JointOn B b s) :
    JointOn (fun n z => det (A n z) (B n z)) (fun z => det (a z) (b z)) s :=
  fun z hz => (((ha z hz).fst_nhds).mul (hb z hz).snd_nhds).sub
    (((ha z hz).snd_nhds).mul (hb z hz).fst_nhds)

variable {p : ℕ} {V : Fin p → PairR} {e : ℝ} {i j : Fin p}

theorem row_ne_zero (hv : ProperRows e V) (i : Fin p) (z : ℂ) :
    rows V i z ≠ 0 := by
  intro h
  rcases no_common_zero (hv i).1 z with h1|h2
  · exact h1 (congrArg Prod.fst h)
  · exact h2 (congrArg Prod.snd h)

theorem third_index (hp : 3 ≤ p) (hi : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin p)).card < Finset.univ.card by
      rw [Finset.card_pair hi,Finset.card_univ,Fintype.card_fin]; omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨k,Ne.symm hk.1,Ne.symm hk.2⟩

theorem ordinary_circle (hv : DistinctPlants V) {t : ℝ} (ht : t < 1) :
    ∃ ρ : ℝ, t < ρ ∧ ρ < 1 ∧ ∀ i j, i ≠ j →
      ∀ z ∈ sphere (0:ℂ) ρ, det (rows V i z) (rows V j z) ≠ 0 := by
  let bad (i j : Fin p) := {r : ℝ | i ≠ j ∧ ∃ z : ℂ, ‖z‖ = r ∧
    det (rows V i z) (rows V j z) = 0}
  have hb (i j : Fin p) : (bad i j).Finite := by
    by_cases h : i = j
    · simp [bad,h]
    have hn : (minorPoly (V i) (V j)).map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (hv i j h)
    refine ((Polynomial.finite_setOfPred_isRoot hn).image norm).subset ?_
    rintro _ ⟨_,z,rfl,hz⟩
    refine ⟨z,?_,rfl⟩
    rw [mem_ofPred_eq,IsRoot.def,eval_map]
    exact (minor_at _ _ _).trans hz
  obtain ⟨ρ,hr,hρ⟩ := (Set.Ioo_infinite ht).exists_notMem_finite
    (finite_iUnion fun i => finite_iUnion (hb i))
  exact ⟨ρ,hr.1,hr.2,fun i j h z hz he => hρ
    (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h,z,mem_sphere_zero_iff_norm.mp hz,he⟩⟩)⟩

end Boundary12
