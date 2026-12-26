module

public import Boundary12.Closure
public import DegreeTools.JetInterpolation
import Mathlib.Tactic.Linarith

/-! Two prescribed products. A logarithmic interpolant for the second
product extends past the unit circle while the first stays equal to one. -/

@[expose] public section
noncomputable section
open Polynomial Metric Set DiskIndex DiskBounds
open scoped ComplexConjugate

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {i j : Fin p} {e : ℝ}

theorem Feasible.normalized (hf : Feasible V 1) (i : Fin p) :
    ∃ u, Normalized (rows V) u i := by
  obtain ⟨u,hd,hu⟩ := hf
  exact make_normalized i (fun _ => (values_diff _).differentiableOn)
    (fun z _ => by simp [rows,values]) (hd.mono (fun _ hz => zero_disk.mp hz))
    (fun z hz => (hu z (zero_disk.mp hz)).1) (fun j z hz => (hu z (zero_disk.mp hz)).2 j)

theorem product_symmetric {u : Row} {z : ℂ} (v : PairR)
    (h : u (conj z) = (conj (u z).1,conj (u z).2)) :
    product (values v (conj z)) (u (conj z)) = conj (product (values v z) (u z)) := by
  simp [product,values,h]

theorem two_products (a b c u : ℂ × ℂ) (hc : product a c = 1) (hu : product a u = 1) :
    product b u - product b c = det a b * det c u := by
  calc
    _ = product a c * product b u - product a u * product b c := by rw [hc,hu,one_mul,one_mul]
    _ = _ := by unfold product det; ring

theorem extend_products (hv : ProperRows e V) (hd : DistinctPlants V)
    (hs : Separated V) (hf : Feasible V 1) (hij : i ≠ j) :
    ∃ R : ℝ, 1 < R ∧ ∃ v : Row, DifferentiableOn ℂ v (ball 0 R) ∧
      (∀ z ∈ E, v (conj z) = (conj (v z).1,conj (v z).2)) ∧
      ∀ z ∈ E, product (rows V i z) (v z) = 1 ∧ product (rows V j z) (v z) ≠ 0 := by
  obtain ⟨u,hu⟩ := hf.normalized i
  obtain ⟨c,hc⟩ := bezout (hv i).1
  let P := (minorPoly (V i) (V j)).map (algebraMap ℝ ℂ)
  let A := fun z => product (rows V j z) (values c z)
  let F := fun z => product (rows V j z) (u z)
  have hP : P ≠ 0 := Polynomial.map_ne_zero (hd i j hij)
  have hp (z : ℂ) : P.eval z = det (rows V i z) (rows V j z) := by
    rw [show P = _ from rfl,eval_map]
    exact minor_at _ _ _
  have hpc (z) : P.eval (conj z) = conj (P.eval z) := by
    simp [hp,det,rows,values]
  have hAc (z) : A (conj z) = conj (A z) :=
    product_symmetric _ (u := values c) (by simp [values])
  have hA : Differentiable ℂ A := differentiableOn_univ.mp
    (product_diff (values_diff _).differentiableOn (values_diff _).differentiableOn)
  have hF : DifferentiableOn ℂ F D := product_diff (values_diff _).differentiableOn hu.diff
  obtain ⟨g,h,hg,hgc,hg0,hh,he⟩ := interpolate_nonzero hP hpc hF
    (fun z hz => product_symmetric (V j) (hu.symm z hz)) (hu.ne j)
  have ht (z) (hz : z ∈ T) : P.eval z ≠ 0 := by
    rw [hp]
    exact hs _ _ hij _ (mem_sphere_zero_iff_norm.mp hz)
  have hid (z) (hz : z ∈ D) :
      g z - A z = P.eval z * (det (values c z) (u z) - h z) := by
    have he' := two_products (rows V i z) (rows V j z) (values c z) (u z) (hc z) (hu.one z hz)
    change F z - A z = _ at he'
    rw [← hp] at he'
    linear_combination he' - he z hz
  obtain ⟨R,hR,f,hf',hf⟩ := extend_quotient (hg.sub hA)
    (fun z => (P.hasDerivAt z).differentiableAt) ht
    ((det_diff (values_diff c).differentiableOn hu.diff).sub hh) hid
  have href (z) (hz : z ∈ E) : g z - A z = P.eval z * DiskBounds.realPart f z := by
    have hz' : conj z ∈ E := by simpa [E,mem_closedBall_zero_iff] using hz
    have h₁ : g z - A z = P.eval z * f z := hf z hz
    have h₂ : g (conj z) - A (conj z) = P.eval (conj z) * f (conj z) := hf _ hz'
    have h₂' := congrArg conj h₂
    simp only [map_sub,map_mul,hgc,hAc,hpc,starRingEnd_self_apply] at h₂'
    unfold DiskBounds.realPart DiskBounds.reflect
    linear_combination h₁ / 2 + h₂' / 2
  let b : PairR := (-(V i).2,(V i).1)
  let v : Row := fun z => values c z + DiskBounds.realPart f z • values b z
  refine ⟨R,hR,v,(values_diff _).differentiableOn.add
    ((DiskBounds.realPart_diff hf').smul (values_diff _).differentiableOn),?_,fun z hz => ?_⟩
  · intro z _
    ext1 <;> simp [v,values,DiskBounds.realPart_symm]
  · have hv' (k) : product (rows V k z) (v z) =
        product (rows V k z) (values c z) + det (rows V i z) (rows V k z) * DiskBounds.realPart f z := by
      simp only [product,rows,det,values,v,b,atC_neg,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    have h₁ : product (rows V i z) (values c z) = 1 := hc z
    have h₂ := href z hz
    rw [hp] at h₂
    rw [hv' i,h₁,det_same,zero_mul,add_zero,hv' j,← h₂]
    change 1 = (1:ℂ) ∧ A z + (g z - A z) ≠ 0
    rw [add_sub_cancel]
    exact ⟨rfl,hg0 _⟩

end Boundary12
