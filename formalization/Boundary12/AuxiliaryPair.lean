module

public import Boundary12.MatrixMass
import Mathlib.Tactic.Linarith

/-! Removing common polynomial factors from the three-minor coordinate
before applying the projective estimate, even with poles in the unit disk. -/

@[expose] public section
noncomputable section
open Polynomial DiskBounds Metric DiskIndex Set

namespace Boundary12

def scaled (P : ℝ[X]) (v : PairR) : PairR := (P*v.1,P*v.2)

theorem output_scaled (P : ℝ[X]) (v : PairR) (u : Row) (z : ℂ) :
    output (values (scaled P v)) u z = atC P z * product (values v z) (u z) := by
  simp only [output,product,values,scaled,atC_mul]
  ring

theorem scaled_minor (P Q : ℝ[X]) (v w : PairR) :
    minorPoly (scaled P v) (scaled Q w) = P * Q * minorPoly v w := by
  unfold minorPoly scaled
  ring

theorem nonzero_collar (P : ℝ[X]) (hp : P ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ D, r < ‖z‖ → atC P z ≠ 0 := by
  obtain ⟨r,hr,hr',h⟩ := ordinary_annulus
    (Polynomial.map_ne_zero (f := algebraMap ℝ ℂ) hp)
  refine ⟨r,hr,hr',fun z hz hl he => ?_⟩
  rw [atC_map] at he
  have hi := h z hl.le z he
  rw [sub_self,norm_zero] at hi
  exact not_lt_of_ge hi (sub_pos.mpr (zero_disk.mp hz))

variable {p : ℕ} {V : Fin p → PairR} {u : Row}

theorem auxiliary_pair (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hu : DifferentiableOn ℂ u D) (hn : ∀ i, ∀ z ∈ D, product (rows V i z) (u z) ≠ 0) :
    ∃ a b : PairR, minorPoly a b ≠ 0 ∧
      Regular (output (values a) u) (output (values b) u) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ z ∈ D,
        (1 - ‖z‖) * ‖wedge (output (values a) u) (output (values b) u) z‖ ≤
          A * mass (output (values a) u) (output (values b) u) z := by
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin p := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; simp [i,j] at h'
  obtain ⟨k,hik,hjk⟩ := third_index hp hij
  let D₁ := minorPoly (V j) (V k)
  let D₂ := minorPoly (V i) (V k)
  let D₃ := minorPoly (V i) (V j)
  have h₁ : D₁ ≠ 0 := hd j k hjk
  have h₂ : D₂ ≠ 0 := hd i k hik
  have h₃ : D₃ ≠ 0 := hd i j hij
  obtain ⟨q,hq,H,h₁',h₂'⟩ := reduce_pair (D₁,D₂) (Or.inl h₁)
  change D₁ = H * q.1 at h₁'
  change D₂ = H * q.2 at h₂'
  have hq₁ : q.1 ≠ 0 := fun h => h₁ (by rw [h₁',h,mul_zero])
  have hq₂ : q.2 ≠ 0 := fun h => h₂ (by rw [h₂',h,mul_zero])
  let a := scaled q.1 (V i)
  let b := scaled q.2 (V j)
  let f := output (values a) u
  let g := output (values b) u
  have he : minorPoly a b ≠ 0 := by
    rw [scaled_minor]
    exact mul_ne_zero (mul_ne_zero hq₁ hq₂) h₃
  have hf (z) : f z = atC q.1 z * product (rows V i z) (u z) := output_scaled _ _ _ _
  have hg (z) : g z = atC q.2 z * product (rows V j z) (u z) := output_scaled _ _ _ _
  have hreg : Regular f g := by
    refine ⟨product_diff (values_diff _).differentiableOn hu,
      product_diff (values_diff _).differentiableOn hu,fun z hz => ?_⟩
    rw [hf,hg]
    exact (no_common_zero hq z).imp (fun h => mul_ne_zero h (hn i z hz))
      (fun h => mul_ne_zero h (hn j z hz))
  obtain ⟨r,hr,hr',hb⟩ := nonzero_collar _ he
  refine ⟨a,b,he,hreg,hreg.bounded hr' ?_⟩
  intro z hl hz
  have hz' := zero_disk.mpr hz
  have hdet := hb z hz' hl
  rw [scaled_minor,atC_mul,atC_mul] at hdet
  have hu' := left_ne_zero_of_mul hdet
  refine ⟨by rw [hf]; exact mul_ne_zero (left_ne_zero_of_mul hu') (hn i z hz'),
    by rw [hg]; exact mul_ne_zero (right_ne_zero_of_mul hu') (hn j z hz'),fun hg' => ?_⟩
  have hne : atC D₃ z * product (rows V k z) (u z) ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul hdet) (hn k z hz')
  apply hne
  have hx : atC D₃ z * product (rows V k z) (u z) =
      atC D₂ z * product (rows V j z) (u z) - atC D₁ z * product (rows V i z) (u z) := by
    simp only [D₁,D₂,D₃,minor_at,rows]
    exact det_product _ _ _ _
  rw [hx,h₁',h₂',atC_mul,atC_mul,mul_assoc,mul_assoc,← hf,← hg,hg',sub_self]

end Boundary12
