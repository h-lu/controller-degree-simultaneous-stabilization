module

public import Boundary12.GapGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Openness for every ordered tuple, without separation or distinctness. -/

@[expose] public section
noncomputable section
open Metric DiskIndex Set
open scoped ComplexConjugate

namespace Boundary12

def cross (a u : ℂ × ℂ) : ℂ := u.2 * conj a.1 - u.1 * conj a.2

theorem projective_error (a b u : ℂ × ℂ) :
    gram a a * product b u - gram a b * product a u = det a b * cross a u := by
  unfold gram product det cross
  ring

variable {e : ℝ} {v w : Row} {u : PairR}

theorem Admissible.self_pairing_ne (hv : Admissible e v) {z : ℂ} (hz : z ∈ E) :
    pairing v v z ≠ 0 := by
  change gram (v z) (v z) ≠ 0
  rw [gram_self]
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hv.length_pos hz).ne')

theorem PassesGapTest.inc {v w : Row} (ht : PassesGapTest v w) : Inc (pairing v w) 0 := by
  obtain ⟨A,hA,he⟩ := ht.2
  exact ⟨A,hA,sub_eq_zero.mpr he⟩

theorem passes_of_inc (hn : ∀ z ∈ T, pairing v w z ≠ 0)
    (hi : Inc (pairing v w) 0) : PassesGapTest v w := by
  obtain ⟨A,hA,he⟩ := hi
  exact ⟨fun z hz => hn z (mem_sphere_zero_iff_norm.mpr hz),A,hA,sub_eq_zero.mp he⟩

/-- Uniform control of the fixed column in the reference row's coordinates. -/
theorem cross_bound (hv : Admissible e v)
    (hu : ∀ z ∈ E, product (v z) (values u z) ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ E, ‖cross (v z) (values u z)‖ ≤
      M * ‖product (v z) (values u z)‖ := by
  have hc : ContinuousOn (fun z => cross (v z) (values u z)) E :=
    ((values_cont u).continuousOn.snd.mul hv.cont.fst.star).sub
      ((values_cont u).continuousOn.fst.mul hv.cont.snd.star)
  have hb := hc.norm.div (hv.product_cont u).norm (fun z hz => norm_ne_zero_iff.mpr (hu z hz))
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).bddAbove_image hb
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro z hz
  exact (div_le_iff₀ (norm_pos_iff.mpr (hu z hz))).mp
    ((hM (mem_image_of_mem _ hz)).trans (le_max_right _ _))

theorem relative_error (hv : Admissible e v) (hw : Admissible e w)
    (hg : gap v w < 1/2) {M : ℝ}
    (hb : ∀ z ∈ E, ‖cross (v z) (values u z)‖ ≤ M * ‖product (v z) (values u z)‖)
    {z : ℂ} (hz : z ∈ T) :
    ‖pairing v v z * product (w z) (values u z) -
      pairing v w z * product (v z) (values u z)‖ ≤
      (2 * gap v w * M) * ‖pairing v w z * product (v z) (values u z)‖ := by
  change ‖gram (v z) (v z) * _ - gram (v z) (w z) * _‖ ≤ _
  rw [projective_error, norm_mul, norm_mul]
  refine (mul_le_mul (det_le_gap_gram hv hw hg hz) (hb z (sphere_subset_closedBall hz))
    (norm_nonneg _) ((norm_nonneg _).trans (det_le_gap_gram hv hw hg hz))).trans ?_
  exact le_of_eq (by ring)

theorem preserve_one (hv : Admissible e v) (hw : Admissible e w)
    (hu : ∀ z ∈ E, product (v z) (values u z) ≠ 0)
    (ht : PassesGapTest v w)
    (herr : ∀ z ∈ T, ‖pairing v v z * product (w z) (values u z) -
        pairing v w z * product (v z) (values u z)‖ <
        ‖pairing v w z * product (v z) (values u z)‖) :
    ∀ z ∈ E, product (w z) (values u z) ≠ 0 := by
  have hs := inc_zero_of_disk (gram_cont hv.cont hv.cont) (fun _ => hv.self_pairing_ne)
  have hi := ht.inc.mul_zero (inc_zero_of_disk (hv.product_cont u) hu)
  have hj := hi.perturb (((gram_cont hv.cont hv.cont).mul
      (hw.product_cont u)).mono sphere_subset_closedBall) herr
  apply hw.avoid_of_inc
  · intro z hz hn
    have h := herr z hz
    rw [hn, mul_zero, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  · refine (hj.mul_zero hs.inv_zero).congr (fun z hz => ?_)
    dsimp
    field_simp [hv.self_pairing_ne (sphere_subset_closedBall hz)]

theorem preserve_threshold (hv : Admissible e v)
    (hu : ∀ z ∈ E, product (v z) (values u z) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Row, Admissible e w → gap v w < δ →
      ∀ z ∈ E, product (w z) (values u z) ≠ 0 := by
  obtain ⟨M,hM,hb⟩ := cross_bound hv hu
  have hM' : 0 < M := by linarith
  refine ⟨min (1/2) (1/(2*M)),by positivity,?_⟩
  intro w hw hg
  obtain ⟨hg',hg''⟩ := lt_min_iff.mp hg
  have ht := gap_test (show gap v w < 1 by linarith)
  have hl : 2 * gap v w * M < 1 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*M)).mp hg'']
  apply preserve_one hv hw hu ht
  intro z hz
  exact (relative_error hv hw hg' hb hz).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr (mul_ne_zero
      (ht.1 z (mem_sphere_zero_iff_norm.mp hz)) (hu z (sphere_subset_closedBall hz)))) hl)

/-- A single stabilizing column persists in a maximum ν-gap ball. -/
theorem works_near {p : ℕ} [NeZero p] {V : Fin p → Row}
    (hv : Ambient e V) (hu : Works e V u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : Fin p → Row, Ambient e W → maxDist gap V W < ε → Works e W u := by
  choose δ hδ hk using fun i =>
    preserve_threshold (u := u) (hv i) (fun z hz => hu.2 i z (mem_closedBall_zero_iff.mp hz))
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ j,hδ j,fun W hw hd => ⟨hu.1,fun i z hz => ?_⟩⟩
  exact hk i (W i) (hw i) ((dist_le_max gap V W i).trans_lt
    (hd.trans_le (hj i (Finset.mem_univ i)))) z (mem_closedBall_zero_iff.mpr hz)

/-- The openness clause of Theorem 1.2. The infinity point can even be arbitrary. -/
theorem open_stabilizable (e : ℝ) (p : ℕ) [NeZero p] : OpenStabilizable e p := by
  rintro V ⟨hv,u,hu⟩
  obtain ⟨ε,hε,hk⟩ := works_near hv hu
  exact ⟨ε,hε,fun W hw hd => ⟨hw,u,hk W hw hd⟩⟩

end Boundary12
