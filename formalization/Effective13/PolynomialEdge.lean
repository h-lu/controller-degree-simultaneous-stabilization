module

public import Effective13.EndpointSign
import Mathlib.Tactic.FieldSimp

/-! A closed-disk zero-free scalar for polynomial targets. The real sign
condition is needed only at the two endpoints that are actual contacts. -/

@[expose] public section
noncomputable section
open Polynomial Filter Set Boundary12 Metric
open scoped Topology ComplexConjugate

namespace EdgeShift

theorem polynomial_factor (P : ℝ[X]) (hp : atC P 0 ≠ 0) (a : ℂ) :
    ∃ m : ℕ, ∃ d : ℂ → ℂ, Continuous d ∧ d a ≠ 0 ∧
      (∀ z, atC P z = facet a z ^ m * d z) ∧ (0 < m → atC P a = 0) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨0,atC P,atC_cont _,hp,by simp,by simp⟩
  let U := P.map (algebraMap ℝ ℂ)
  have hu : U ≠ 0 := fun he => hp (by rw [atC_map]; change U.eval 0 = 0; rw [he,eval_zero])
  obtain ⟨Q,hQ,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd U hu a
  let n := U.rootMultiplicity a
  refine ⟨n,fun z => (-a)^n * Q.eval z,continuous_const.mul Q.continuous,
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ha)) (mt dvd_iff_isRoot.mpr hn),?_,?_⟩
  · intro z
    rw [atC_map]
    change U.eval z = _
    rw [hQ,eval_mul,eval_pow,eval_sub,eval_X,eval_C,← mul_assoc,← mul_pow,facet_eq ha]
    rw [show (z-a) * -a⁻¹ * -a = z-a by field_simp]
  · intro hm
    rw [atC_map]
    exact (rootMultiplicity_pos hu).mp hm

variable {ι : Type} [Finite ι] {q : ℝ} {D A : ι → ℝ[X]}

theorem contact_set (hq : 0 < q) (h : ∀ i, ∀ z : ℂ, ‖z‖ < q → atC (D i) z ≠ 0) :
    ∃ Z, Contacts q Z ∧ ∀ i, ∀ z ∈ disk q, z ∉ Z → atC (D i) z ≠ 0 := by
  let S := fun i => {z : ℂ | ‖z‖ = q ∧ atC (D i) z = 0}
  have hs (i) : (S i).Finite := by
    have hn : (D i).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro he
      apply h i 0 (by simpa)
      rw [atC_map]
      simp [he]
    apply (finite_setOfPred_isRoot hn).subset
    intro z hz
    exact (eval_map ..).trans hz.2
  let Z := (finite_iUnion hs).toFinset
  have hz (z) : z ∈ Z ↔ ∃ i, ‖z‖ = q ∧ atC (D i) z = 0 := by
    rw [Set.Finite.mem_toFinset,mem_iUnion]
    rfl
  refine ⟨Z,⟨hq,fun a ha => ((hz _).mp ha).choose_spec.1,fun a ha => ?_⟩,
    fun i z he hn hzero => ?_⟩
  · obtain ⟨i,hi,hi'⟩ := (hz _).mp ha
    exact (hz _).mpr ⟨i,by rw [Complex.norm_conj,hi],by rw [atC_conj,hi',map_zero]⟩
  · rcases (mem_closedBall_zero_iff.mp he).eq_or_lt with ht|ht
    · exact hn ((hz _).mpr ⟨i,ht,hzero⟩)
    exact h i z ht hzero

theorem polynomial_avoid (hq : 0 < q)
    (h : ∀ i, ∀ z : ℂ, ‖z‖ < q → atC (D i) z ≠ 0)
    (ht : ∀ i, ∀ z : ℂ, ‖z‖ = q → atC (D i) z = 0 → atC (A i) z ≠ 0)
    {b : ℝ} (hb : b ≠ 0)
    (hp : ∀ i, ∀ x : ℝ, |x| = q → (D i).eval x = 0 →
      0 < (D i).eval 0 * (b * (A i).eval x)) :
    ∃ F, RealGerm q F ∧ (∀ z ∈ disk q, F z ≠ 0) ∧
      ∀ i, ∀ z ∈ disk q, atC (D i) z + F z * atC (A i) z ≠ 0 := by
  obtain ⟨Z,hZ,hout⟩ := contact_set hq h
  choose m d hc hn hf hh using fun i => polynomial_factor (D i)
    (h i 0 (by simpa))
  let M : Model ι := {
    q := q
    Z := Z
    D := fun i => atC (D i)
    A := fun i => atC (A i)
    order := m
    unit := d
    contacts := hZ
    contD := fun i => atC_cont _
    contA := fun i => atC_cont _
    away := hout
    factor := fun i a _ => hf i a
    cont := fun i a _ => hc i a
    nonzero := fun i a _ => hn i a
    transverse := fun i a ha hm => ht i a (hZ.radius _ ha) (hh i a hm) }
  apply M.avoid hb
  intro i a ha hm hi
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, (x:ℂ) = a :=
    ⟨a.re,Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)⟩
  have hx : |x| = q := by simpa using hZ.radius _ ha
  have he : (D i).eval x = 0 := by simpa using hh i x hm
  have hr := endpoint_phase hq (h i) hx (hc i x) (hn i x) (hf i x) (hp i x hx he)
  simpa only [M,atC_real,Complex.ofReal_mul] using hr

end EdgeShift
