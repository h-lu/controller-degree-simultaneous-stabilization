module

public import DegreeTools.LocalShift
import Mathlib.Tactic.Ring

/-! Simultaneous displacement at a finite set of boundary contacts.
The induction keeps all off-contact values nonzero, together with a
phase condition on every nonconstant local factor. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ComplexConjugate

namespace EdgeShift

structure Model (ι : Type) where
  q : ℝ
  Z : Finset ℂ
  D : ι → ℂ → ℂ
  A : ι → ℂ → ℂ
  order : ι → ℂ → ℕ
  unit : ι → ℂ → ℂ → ℂ
  contacts : Contacts q Z
  contD : ∀ i, Continuous (D i)
  contA : ∀ i, Continuous (A i)
  away : ∀ i, ∀ z ∈ disk q, z ∉ Z → D i z ≠ 0
  factor : ∀ i, ∀ a ∈ Z, ∀ z, D i z = facet a z ^ order i a * unit i a z
  cont : ∀ i, ∀ a ∈ Z, Continuous (unit i a)
  nonzero : ∀ i, ∀ a ∈ Z, unit i a a ≠ 0
  transverse : ∀ i, ∀ a ∈ Z, 0 < order i a → A i a ≠ 0

namespace Model

variable {ι : Type} (M : Model ι)

def Safe (k : ℕ) (H : ℂ → ℂ) : Prop :=
  ∀ i, ∀ a ∈ M.Z, 0 < M.order i a →
    OffRay (-(block (M.Z.erase a) a ^ k * H a * M.A i a) / M.unit i a a)

def Clear (k : ℕ) (H : ℂ → ℂ) : Prop :=
  ∀ i, ∀ z ∈ disk M.q, z ∉ M.Z ∨ k = 0 →
    M.D i z + block M.Z z ^ k * H z * M.A i z ≠ 0

structure Stage (k : ℕ) (H : ℂ → ℂ) : Prop where
  germ : RealGerm M.q H
  live : ∀ z ∈ disk M.q, H z ≠ 0
  safe : M.Safe k H
  clear : M.Clear k H

def next (H : ℂ → ℂ) (s : ℝ) := fun z => H z * shifted M.Z s z

variable {M} {k : ℕ} {H : ℂ → ℂ}

theorem Stage.local_clear (h : M.Stage (k+1) H) (i : ι) (a : ℂ) (ha : a ∈ disk M.q) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[disk M.q] a, p.2 ∉ M.Z ∨ k = 0 →
      M.D i p.2 + block M.Z p.2 ^ k * M.next H p.1 p.2 * M.A i p.2 ≠ 0 := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[disk M.q] a
  have hs : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have hx : Tendsto Prod.snd l (𝓝[disk M.q] a) := tendsto_snd
  have hd : ∀ᶠ p in l, p.2 ∈ disk M.q := hx.eventually self_mem_nhdsWithin
  have hz := hx.mono_right nhdsWithin_le_nhds
  have hh := (h.germ.at_point ha).1.continuousAt.tendsto.comp hz
  have hA := (M.contA i).continuousAt.tendsto.comp hz
  by_cases he : a ∈ M.Z
  · let R := M.Z.erase a
    have hr : ∀ᶠ p in l, 0 ≤ (facet a p.2).re :=
      hd.mono fun _ h' => M.contacts.facet_re he h'
    have ht : Tendsto (fun p => facet a p.2) l (𝓝 0) := by
      simpa only [Function.comp_def,(facet_zero (M.contacts.ne he)).mpr (rfl : a = a)]
        using (facet_cont a).continuousAt.tendsto.comp hz
    have hu := (M.cont i a he).continuousAt.tendsto.comp hz
    let G := fun p : ℝ × ℂ => block R p.2 ^ k * H p.2 * shifted R p.1 p.2 * M.A i p.2
    have hg : Tendsto G l (𝓝 (block R a ^ (k+1) * H a * M.A i a)) := by
      rw [pow_succ,mul_right_comm (block R a ^ k)]
      exact ((((block_cont R).continuousAt.tendsto.comp hz).pow k).mul hh |>.mul
        (M.contacts.shifted_limit (Finset.erase_subset _ _) hs hz hd)).mul hA
    have hn (hm : 0 < M.order i a) : block R a ^ (k+1) * H a * M.A i a ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (M.contacts.remainder a)) (h.live _ ha))
        (M.transverse i _ he hm)
    filter_upwards [local_step hs hr ht hu hg (M.nonzero i a he) hn (h.safe i a he) k]
      with p hp hcond
    have hc : facet a p.2 ≠ 0 ∨ k = 0 :=
      hcond.imp_left fun hnot hzero => hnot ((facet_zero (M.contacts.ne he)).mp hzero ▸ he)
    rw [M.factor i a he,block_split he,next,shifted_split he,mul_pow]
    specialize hp hc
    dsimp only [Function.comp_apply,G,R] at hp
    convert hp using 1
    ring
  · have hn := h.clear i a ha (Or.inl he)
    rw [pow_succ,mul_right_comm (block M.Z a ^ k)] at hn
    have hu := ((M.contD i).continuousAt.tendsto.comp hz).add
      (((((block_cont M.Z).continuousAt.tendsto.comp hz).pow k).mul hh |>.mul
        (M.contacts.shifted_limit (Finset.Subset.refl _) hs hz hd)).mul hA)
    filter_upwards [hu.eventually_ne hn] with p hp _
    unfold next
    simpa only [Function.comp_apply,mul_assoc] using hp

variable [Finite ι]

theorem Stage.next_clear (h : M.Stage (k+1) H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), M.Clear k (M.next H s) :=
  eventually_all.mpr fun i =>
    uniform_on (isCompact_closedBall _ _) (h.local_clear i)

theorem Stage.next_safe (h : M.Stage (k+1) H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), M.Safe k (M.next H s) := by
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset M.Z).mpr
  intro a ha
  by_cases hm : 0 < M.order i a
  swap
  · exact Eventually.of_forall fun _ h' => (hm h').elim
  let R := M.Z.erase a
  let g := fun s => -(block R a ^ k * H a * shifted R s a * M.A i a) / M.unit i a a
  have hg : Tendsto g (𝓝[>] 0)
      (𝓝 (-(block R a ^ (k+1) * H a * M.A i a) / M.unit i a a)) := by
    rw [pow_succ,mul_right_comm (block R a ^ k)]
    have ht := M.contacts.shifted_limit (Finset.erase_subset a M.Z)
      (tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) _) tendsto_const_nhds
      (Eventually.of_forall fun _ => M.contacts.on_disk ha)
    exact ((ht.const_mul _).mul_const _).neg.div_const _
  filter_upwards [(h.safe i a ha hm).eventually hg,self_mem_nhdsWithin] with s hs hs' _
  obtain ⟨b,hb,he⟩ := lift_zero (show 0 < s from hs')
  rw [next,shifted_split ha,(facet_zero (M.contacts.ne ha)).mpr rfl,he]
  have hc := hs.mul hb
  unfold g R at hc
  convert hc using 1
  ring

theorem Stage.down (h : M.Stage (k+1) H) : ∃ F, M.Stage k F := by
  obtain ⟨s,hs,hsafe,hclear⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)
    (h.next_safe.and h.next_clear)).exists
  exact ⟨M.next H s,h.germ.mul (M.contacts.shifted_germ s),
    fun z hz => mul_ne_zero (h.live z hz) (M.contacts.shifted_ne hs hz),hsafe,hclear⟩

theorem Stage.finish (h : M.Stage k H) :
    ∃ F, RealGerm M.q F ∧ (∀ z ∈ disk M.q, F z ≠ 0) ∧
      ∀ i, ∀ z ∈ disk M.q, M.D i z + F z * M.A i z ≠ 0 := by
  induction k generalizing H with
  | zero =>
    exact ⟨H,h.germ,h.live,fun i z hz => by simpa using h.clear i z hz (Or.inr rfl)⟩
  | succ k ih =>
    obtain ⟨F,hF⟩ := h.down
    exact ih hF

end Model
end EdgeShift
