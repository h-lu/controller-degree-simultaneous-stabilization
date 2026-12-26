/-
Adapted from OpenAI, math, 231fff3d, Apache-2.0.
Extract of OAI/Analysis/IntegralMeans/Degree.lean, regular-set area formula only.
Module header and imports for Lean 4.36. See sources/OpenAI.LICENSE and REUSE.md.
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace OAI.Brennan

lemma exists_countable_injective_partition {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, ContDiffAt ℝ 1 f z)
    (hreg : ∀ z ∈ s, LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0) :
    ∃ p : ℕ → Set ℂ, (∀ n, MeasurableSet (p n)) ∧
      Pairwise (Disjoint on p) ∧ (⋃ n, p n) = s ∧ ∀ n, InjOn f (p n) := by
  classical
  have hlocal (z : s) : ∃ U : Set ℂ, IsOpen U ∧ (z : ℂ) ∈ U ∧ InjOn f U := by
    let e : ℂ ≃L[ℝ] ℂ :=
      (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (hreg z z.2))).toContinuousLinearEquiv
    have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := by
      ext v
      exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr (hreg z z.2)) v
    have hd := (hf z z.2).hasStrictFDerivAt_fderiv (by norm_num)
    rw [← he] at hd
    let e' := hd.toOpenPartialHomeomorph f
    exact ⟨e'.source,e'.open_source,hd.mem_toOpenPartialHomeomorph_source,e'.injOn⟩
  choose U hUo hUz hUi using hlocal
  by_cases he : s = ∅
  · subst s
    exact ⟨fun _ => ∅,by simp,by simp [Pairwise],by simp,by simp⟩
  · have : Nonempty s := Set.nonempty_coe_sort.mpr (Set.nonempty_iff_ne_empty.mpr he)
    obtain ⟨j,hj⟩ := (show IsLindelof s from HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
      U hUo (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hUz ⟨z,hz⟩⟩)
    let q : ℕ → Set ℂ := fun n => s ∩ U (j n)
    refine ⟨disjointed q,?_,?_,?_,?_⟩
    · intro n
      exact MeasurableSet.disjointed (fun n => hs.inter (hUo (j n)).measurableSet) n
    · exact disjoint_disjointed q
    · rw [iUnion_disjointed]
      ext z
      simp only [mem_iUnion,mem_inter_iff,q]
      exact ⟨fun ⟨_,hz,_⟩ => hz,fun hz => by obtain ⟨n,hn⟩ := mem_iUnion.mp (hj hz); exact ⟨n,hz,hn⟩⟩
    · intro n
      exact (hUi (j n)).mono ((disjointed_subset q n).trans inter_subset_right)

def fiberMultiplicity (f : ℂ → ℂ) (s : Set ℂ) (w : ℂ) : ℝ≥0∞ :=
  Measure.count {z | z ∈ s ∧ f z = w}

lemma fiber_subsingleton_of_injOn {f : ℂ → ℂ} {s : Set ℂ} (hf : InjOn f s) (w : ℂ) :
    ({z | z ∈ s ∧ f z = w} : Set ℂ).Subsingleton := by
  intro z hz z' hz'
  exact hf hz.1 hz'.1 (hz.2.trans hz'.2.symm)

lemma fiberMultiplicity_of_injOn {f : ℂ → ℂ} {s : Set ℂ} (hf : InjOn f s) (w : ℂ) :
    fiberMultiplicity f s w = (f '' s).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  classical
  by_cases hw : w ∈ f '' s
  · obtain ⟨z,hz,rfl⟩ := hw
    have he : {a | a ∈ s ∧ f a = f z} = {z} := by
      ext a
      exact ⟨fun h => hf h.1 hz h.2,fun h => by rcases h with rfl; exact ⟨hz,rfl⟩⟩
    rw [fiberMultiplicity,he,Measure.count_singleton,indicator_of_mem (mem_image_of_mem f hz)]
  · have he : {a | a ∈ s ∧ f a = w} = ∅ := by
      ext a
      exact ⟨fun h => (hw ⟨a,h.1,h.2⟩).elim,False.elim⟩
    simp [fiberMultiplicity,he,hw]

lemma fiberMultiplicity_partition {f : ℂ → ℂ} {s : Set ℂ} {p : ℕ → Set ℂ}
    (hd : Pairwise (Disjoint on p)) (hu : (⋃ n, p n) = s) (hi : ∀ n, InjOn f (p n))
    (w : ℂ) : fiberMultiplicity f s w =
      ∑' n, (f '' p n).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  have he : {z | z ∈ s ∧ f z = w} = ⋃ n, {z | z ∈ p n ∧ f z = w} := by
    rw [← hu]
    ext z
    simp only [mem_ofPred_eq,mem_iUnion]
    aesop
  rw [fiberMultiplicity,he,measure_iUnion]
  · exact tsum_congr (fun n => fiberMultiplicity_of_injOn (hi n) w)
  · exact pairwise_disjoint_mono hd (fun _ _ hz => hz.1)
  · intro n
    exact (fiber_subsingleton_of_injOn (hi n) w).finite.measurableSet

lemma area_formula_regular {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, ContDiffAt ℝ 1 f z)
    (hreg : ∀ z ∈ s, LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0) :
    Measurable (fiberMultiplicity f s) ∧
      (∫⁻ z in s, ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| ∂volume) =
        ∫⁻ w, fiberMultiplicity f s w ∂volume := by
  obtain ⟨p,hpm,hpd,hpu,hpi⟩ := exists_countable_injective_partition hs hf hreg
  have hps (n) : p n ⊆ s := hpu ▸ subset_iUnion p n
  have hder (n) (z) (hz : z ∈ p n) : HasFDerivWithinAt f (fderiv ℝ f z) (p n) z :=
    ((hf z (hps n hz)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have him (n) : MeasurableSet (f '' p n) :=
    measurable_image_of_fderivWithin (hpm n) (hder n) (hpi n)
  have he := funext (fiberMultiplicity_partition hpd hpu hpi)
  refine ⟨?_,?_⟩
  · rw [he]
    exact Measurable.tsum (fun n => measurable_const.indicator (him n))
  · calc
      (∫⁻ z in s, ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| ∂volume) =
          ∑' n, ∫⁻ z in p n, ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| ∂volume := by
        conv_lhs => rw [← hpu]
        exact lintegral_iUnion hpm hpd _
      _ = ∑' n, volume (f '' p n) := tsum_congr (fun n =>
        lintegral_abs_det_fderiv_eq_addHaar_image volume (hpm n) (hder n) (hpi n))
      _ = ∫⁻ w, fiberMultiplicity f s w ∂volume := by
        rw [he,lintegral_tsum]
        · apply tsum_congr
          intro n
          rw [lintegral_indicator (him n)]
          simp
        · exact fun n => (measurable_const.indicator (him n)).aemeasurable

end OAI.Brennan
