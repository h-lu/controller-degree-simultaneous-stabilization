module

public import DegreeTools.ShiftLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite products of the displaced factors. The same positive
parameter is used at conjugate points and at all other contacts. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ComplexConjugate

namespace EdgeShift

abbrev disk (q : ℝ) := closedBall (0:ℂ) q

def facet (a z : ℂ) := 1 - z/a
def block (Z : Finset ℂ) (z : ℂ) := ∏ a ∈ Z, facet a z
def shifted (Z : Finset ℂ) (s : ℝ) (z : ℂ) := ∏ a ∈ Z, lift s (facet a z)

structure Contacts (q : ℝ) (Z : Finset ℂ) : Prop where
  pos : 0 < q
  radius : ∀ a ∈ Z, ‖a‖ = q
  symm : ∀ a ∈ Z, conj a ∈ Z

def RealGerm (q : ℝ) (f : ℂ → ℂ) :=
  ∀ x ∈ disk q, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z ∧ f (conj z) = conj (f z)

variable {Z : Finset ℂ} {q s : ℝ} {a z : ℂ} {f g : ℂ → ℂ}

theorem RealGerm.at_point (h : RealGerm q f) (hz : z ∈ disk q) :
    DifferentiableAt ℂ f z ∧ f (conj z) = conj (f z) := (h z hz).self_of_nhds

theorem RealGerm.mul (h : RealGerm q f) (k : RealGerm q g) :
    RealGerm q (fun x => f x * g x) := by
  intro x hx
  filter_upwards [h x hx,k x hx] with w hw hw'
  exact ⟨hw.1.mul hw'.1,by rw [hw.2,hw'.2,map_mul]⟩

theorem RealGerm.scale (h : RealGerm q f) (r : ℝ) :
    RealGerm q (fun x => (r:ℂ) * f x) :=
  RealGerm.mul (fun _ _ => Eventually.of_forall fun _ =>
    ⟨differentiableAt_const _,(Complex.conj_ofReal _).symm⟩) h

theorem Contacts.ne (h : Contacts q Z) (ha : a ∈ Z) : a ≠ 0 :=
  norm_pos_iff.mp ((h.radius a ha).symm ▸ h.pos)

theorem Contacts.on_disk (h : Contacts q Z) (ha : a ∈ Z) : a ∈ disk q :=
  mem_closedBall_zero_iff.mpr (h.radius a ha).le

theorem Contacts.erase (h : Contacts q Z) (ha : conj a = a) : Contacts q (Z.erase a) := by
  refine ⟨h.pos,fun _ hx => h.radius _ (Finset.mem_erase.mp hx).2,fun z hz => ?_⟩
  obtain ⟨hn,hz'⟩ := Finset.mem_erase.mp hz
  exact Finset.mem_erase.mpr ⟨fun he => hn (by rw [← Complex.conj_conj z,he,ha]),h.symm _ hz'⟩

theorem Contacts.facet_re (h : Contacts q Z) (ha : a ∈ Z) (hz : z ∈ disk q) :
    0 ≤ (facet a z).re := by
  rw [facet,Complex.sub_re,Complex.one_re]
  refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_div,h.radius _ ha]
  exact (div_le_one h.pos).mpr (mem_closedBall_zero_iff.mp hz)

theorem facet_eq (ha : a ≠ 0) : facet a z = (z-a)*(-a⁻¹) := by
  unfold facet
  field_simp
  ring

theorem facet_zero (ha : a ≠ 0) : facet a z = 0 ↔ z = a := by
  simp [facet_eq ha,ha,sub_eq_zero]

@[fun_prop] theorem facet_cont (a : ℂ) : Continuous (facet a) := by unfold facet; fun_prop
@[fun_prop] theorem block_cont (Z : Finset ℂ) : Continuous (block Z) := by unfold block; fun_prop

theorem block_split (ha : a ∈ Z) (z : ℂ) :
    block Z z = facet a z * block (Z.erase a) z := (Finset.mul_prod_erase _ _ ha).symm

theorem shifted_split (ha : a ∈ Z) (s : ℝ) (z : ℂ) :
    shifted Z s z = lift s (facet a z) * shifted (Z.erase a) s z :=
  (Finset.mul_prod_erase _ _ ha).symm

theorem Contacts.remainder (h : Contacts q Z) (a : ℂ) : block (Z.erase a) a ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  obtain ⟨hn,hb'⟩ := Finset.mem_erase.mp hb
  exact mt (facet_zero (h.ne hb')).mp (Ne.symm hn)

theorem Contacts.conj_prod (h : Contacts q Z) {F : ℂ → ℂ}
    (he : ∀ a ∈ Z, F (facet (conj a) (conj z)) = conj (F (facet a z))) :
    (∏ a ∈ Z, F (facet a (conj z))) = conj (∏ a ∈ Z, F (facet a z)) := by
  rw [map_prod]
  symm
  exact Finset.prod_bij' (fun a _ => conj a) (fun a _ => conj a)
    h.symm h.symm (fun _ _ => Complex.conj_conj _) (fun _ _ => Complex.conj_conj _)
    (fun a ha => (he _ ha).symm)

theorem facet_conj (a z : ℂ) : facet (conj a) (conj z) = conj (facet a z) := by
  simp [facet]

theorem Contacts.block_conj (h : Contacts q Z) (z : ℂ) : block Z (conj z) = conj (block Z z) :=
  h.conj_prod (F := id) fun _ _ => facet_conj _ _

theorem Contacts.shifted_ne (h : Contacts q Z) (hs : 0 < s) (hz : z ∈ disk q) :
    shifted Z s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ ha => lift_ne hs (h.facet_re ha hz)

theorem lift_local (s : ℝ) (w : ℂ) (hw : 0 ≤ w.re) :
    ∀ᶠ t in 𝓝 w, DifferentiableAt ℂ (lift s) t ∧ lift s (conj t) = conj (lift s t) := by
  have h₁ : ∀ᶠ t in 𝓝 w, t+1 ∈ Complex.slitPlane :=
    (continuousAt_id.add_const _).eventually (Complex.isOpen_slitPlane.eventually_mem
      (by simpa using right_add hw one_pos))
  have h₂ : ∀ᶠ t in 𝓝 w, t+(tiny s:ℂ) ∈ Complex.slitPlane :=
    (continuousAt_id.add_const _).eventually (Complex.isOpen_slitPlane.eventually_mem
      (right_add hw (tiny_pos s)))
  filter_upwards [h₁,h₂] with t ht hu
  constructor
  · unfold lift scale delta
    fun_prop (disch := assumption)
  · have ht' := Complex.log_conj _ (Complex.slitPlane_arg_ne_pi ht)
    have hu' := Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hu)
    simp only [map_add,map_one,Complex.conj_ofReal] at ht' hu'
    simp [lift,scale,delta,ht',hu']

theorem Contacts.shifted_germ (h : Contacts q Z) (s : ℝ) : RealGerm q (shifted Z s) := by
  intro x hx
  have ht : ∀ᶠ z in 𝓝 x, ∀ a ∈ Z, DifferentiableAt ℂ (lift s) (facet a z) ∧
      lift s (conj (facet a z)) = conj (lift s (facet a z)) :=
    (eventually_all_finset Z).mpr fun a ha =>
      (facet_cont a).continuousAt.eventually (lift_local s _ (h.facet_re ha hx))
  filter_upwards [ht] with z hz
  constructor
  · unfold shifted
    exact DifferentiableAt.fun_finsetProd fun a ha =>
      (hz a ha).1.comp z (by unfold facet; fun_prop)
  · exact h.conj_prod (F := lift s) fun a ha => by rw [facet_conj,(hz a ha).2]

variable {α : Type} {l : Filter α} {u : α → ℝ} {v : α → ℂ} {x : ℂ}

theorem Contacts.shifted_limit (h : Contacts q Z) {T : Finset ℂ} (hT : T ⊆ Z)
    (hu : Tendsto u l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 x))
    (hr : ∀ᶠ a in l, v a ∈ disk q) :
    Tendsto (fun a => shifted T (u a) (v a)) l (𝓝 (block T x)) :=
  tendsto_finsetProd T fun b hb =>
    lift_limit hu ((facet_cont b).continuousAt.tendsto.comp hv)
      (hr.mono fun _ ha => h.facet_re (hT hb) ha)

end EdgeShift
