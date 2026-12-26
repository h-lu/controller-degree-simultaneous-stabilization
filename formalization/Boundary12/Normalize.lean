module

public import Boundary12.Radial
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalization by a fixed polynomial Bézout column near a polynomial row. -/

@[expose] public section
noncomputable section
open Polynomial Metric Set DiskIndex

namespace Boundary12

theorem disk_max {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {x : ℂ} {r C : ℝ} (hf : DifferentiableOn ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) {z : ℂ} (hz : z ∈ closedBall x r) : ‖f z‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    (hf.mono isClosed_closedBall.closure_subset).diffContOnCl
    (fun w hw => hb w (frontier_closedBall_subset_sphere hw)) (subset_closure hz)

def normalize (w : Row) (c : PairR) : Row :=
  fun z => (product (w z) (values c z))⁻¹ • w z

variable {e : ℝ} {w v : Row} {c : PairR}

theorem Admissible.normalize (he : (e : ℂ) ∈ E) (hw : Admissible e w)
    (h : ∀ z ∈ E, product (w z) (values c z) ≠ 0) : Admissible e (normalize w c) := by
  refine ⟨mul_ne_zero (inv_ne_zero (h e he)) hw.1,?_⟩
  obtain ⟨_,D,N,Q,U,hU,hs,hu⟩ := hw
  let A := D * c.1 + N * c.2
  have hf (z) (hz : z ∈ U) : product (w z) (values c z) = atC A z / atC Q z := by
    rw [(hu z hz).2.2]
    simp only [product,values,A,atC_add,atC_mul]
    ring
  refine ⟨D,N,A,U ∩ {z | atC A z ≠ 0},hU.inter (isOpen_ne_fun (atC_cont _) continuous_const),
    fun z hz => ⟨hs hz,?_⟩,?_⟩
  · exact fun ha => h z (mem_closedBall_zero_iff.mpr hz) (by rw [hf z (hs hz),ha,zero_div])
  rintro z ⟨hz,ha⟩
  obtain ⟨hq,hn,hw⟩ := hu z hz
  refine ⟨ha,hn,?_⟩
  change atC A z ≠ 0 at ha
  unfold Boundary12.normalize
  rw [hf z hz,hw]
  ext1 <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

theorem normalized_product (a b u : ℂ × ℂ) :
    product ((product a b)⁻¹ • a) u = (product a b)⁻¹ * product a u := by
  simp only [product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem normalized_delta (a b u : ℂ × ℂ) (ha : product a u = 1)
    (hb : product b u ≠ 0) :
    ‖(product b u)⁻¹ • b - a‖ = ‖det a b‖ / ‖product b u‖ * ‖u‖ := by
  have hi : (product b u)⁻¹ • b - a = (det a b / product b u) • (-u.2,u.1) := by
    unfold product det at *
    ext1 <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;>
      field_simp
    · linear_combination -b.1 * ha
    · linear_combination -b.2 * ha
  rw [hi,norm_smul,norm_div,Prod.norm_def,Prod.norm_def u]
  simp [max_comm]

theorem normalized_on_circle (hv : Admissible e v)
    (hc : ∀ z, product (v z) (values c z) = 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ w : Row, Admissible e w → gap v w < δ →
      (∀ z ∈ E, product (w z) (values c z) ≠ 0) ∧
      ∀ z ∈ T, ‖normalize w c z - v z‖ ≤ B * gap v w := by
  have hu : ∀ z ∈ E, product (v z) (values c z) ≠ 0 := fun z _ => by rw [hc]; exact one_ne_zero
  obtain ⟨δ,hδ,hs⟩ := preserve_threshold hv hu
  obtain ⟨M,hM,hb⟩ := cross_bound hv hu
  have hmp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).bddAbove_image
    ((gram_cont hv.cont hv.cont).norm.mul (values_cont c).continuousOn.norm)
  refine ⟨min δ (min (1/2) (1/(4*M))),4 * max 1 B,by positivity,by positivity,?_⟩
  intro w hw hg
  obtain ⟨hδ',ht⟩ := lt_min_iff.mp hg
  obtain ⟨hg',hg''⟩ := lt_min_iff.mp ht
  have hn := hs w hw hδ'
  refine ⟨hn,fun z hz => ?_⟩
  have he := sphere_subset_closedBall hz
  have hp := norm_pos_iff.mpr (hn z he)
  have h1 := relative_error hv hw hg' hb hz
  rw [hc,mul_one] at h1
  have h2 : 2 * gap v w * M ≤ 1/2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*M)).mp hg'']
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have h4 := norm_sub_norm_le (pairing v w z) (pairing v v z * product (w z) (values c z))
  rw [norm_sub_rev,norm_mul] at h4
  have h5 : ‖pairing v w z‖ ≤ 2 * (‖pairing v v z‖ * ‖product (w z) (values c z)‖) := by
    linarith
  have hg0 := gap_nonneg hv hw
  have h6 : ‖det (v z) (w z)‖ / ‖product (w z) (values c z)‖ ≤
      4 * gap v w * ‖pairing v v z‖ := by
    rw [div_le_iff₀ hp]
    refine (det_le_gap_gram hv hw hg' hz).trans
      ((mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * gap v w)).trans ?_)
    exact le_of_eq (by ring)
  have h7 : ‖pairing v v z‖ * ‖values c z‖ ≤ max 1 B :=
    (hB (mem_image_of_mem _ he)).trans (le_max_right _ _)
  unfold Boundary12.normalize
  rw [normalized_delta _ _ _ (hc z) (hn z he)]
  refine (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * gap v w)).trans
    (le_of_eq (by ring))

end Boundary12
