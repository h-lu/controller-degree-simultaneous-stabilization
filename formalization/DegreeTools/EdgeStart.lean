module

public import DegreeTools.EdgeSeed
import Mathlib.Tactic.Ring

/-! The first stage is a sufficiently small multiple of an even power
of the contact polynomial. Uniformity through a contact follows after
factoring out the exact multiplicity of the row determinant. -/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology

namespace EdgeShift.Model

variable {ι : Type} (M : Model ι) {k : ℕ} {H : ℂ → ℂ}

theorem initial_local (hH : RealGerm M.q H) (hk : ∀ i, ∀ a ∈ M.Z, M.order i a ≤ k)
    (i : ι) (a : ℂ) (ha : a ∈ disk M.q) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[disk M.q] a, p.2 ∉ M.Z ∨ k = 0 →
      M.D i p.2 + block M.Z p.2 ^ k * ((p.1:ℂ)*H p.2) * M.A i p.2 ≠ 0 := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[disk M.q] a
  have hs : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hz : Tendsto Prod.snd l (𝓝 a) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₀ := (Complex.continuous_ofReal.continuousAt.tendsto.comp hs).mul
    ((hH.at_point ha).1.continuousAt.tendsto.comp hz)
  have hA := (M.contA i).continuousAt.tendsto.comp hz
  by_cases he : a ∈ M.Z
  · have hm := hk i a he
    have hf := (facet_cont a).continuousAt.tendsto.comp hz
    have hb := (block_cont (M.Z.erase a)).continuousAt.tendsto.comp hz
    have hd := (M.cont i a he).continuousAt.tendsto.comp hz
    have ht := hd.add ((((hf.pow (k-M.order i a)).mul (hb.pow k)).mul h₀).mul hA)
    filter_upwards [ht.eventually_ne (by simpa using M.nonzero i a he)] with p hp hw
    have hc : facet a p.2 ≠ 0 ∨ k = 0 :=
      hw.imp_left fun hnot hzero => hnot ((facet_zero (M.contacts.ne he)).mp hzero ▸ he)
    have hu := mul_ne_zero (keep_power hc hm) hp
    dsimp only [Function.comp_apply] at hu
    rw [mul_add,← mul_assoc (facet a p.2 ^ M.order i a),
      ← mul_assoc (facet a p.2 ^ M.order i a),← mul_assoc (facet a p.2 ^ M.order i a),
      ← pow_add,Nat.add_sub_of_le hm] at hu
    rw [M.factor i a he,block_split he,mul_pow]
    exact hu
  · have ht := ((M.contD i).continuousAt.tendsto.comp hz).add
      ((((block_cont M.Z).continuousAt.tendsto.comp hz).pow k |>.mul h₀).mul hA)
    exact (ht.eventually_ne (by simpa using M.away i a ha he)).mono fun _ hn _ => hn

variable [Finite ι]

theorem initial_clear (hH : RealGerm M.q H) (hk : ∀ i, ∀ a ∈ M.Z, M.order i a ≤ k) :
    ∀ᶠ (s : ℝ) in 𝓝[>] 0, M.Clear k (fun z => (s:ℂ)*H z) :=
  eventually_all.mpr fun i =>
    uniform_on (isCompact_closedBall _ _) (M.initial_local hH hk i)

theorem has_seed {b : ℝ} (hb : b ≠ 0) (h : M.RealPhase b) :
    ∃ k H, M.Stage k H := by
  classical
  let n := (Set.finite_range (fun i => M.Z.sup (M.order i))).bddAbove
  obtain ⟨m,hm⟩ := n
  have hk (i) (a) (ha : a ∈ M.Z) : M.order i a ≤ 2*m :=
    (Finset.le_sup (f := M.order i) ha).trans ((hm (mem_range_self i)).trans (by omega))
  obtain ⟨r,hl,hs⟩ := ((initial_live (q := M.q) hb).and (M.initial_safe hb h m)).exists
  have hg := initial_germ M.q b r
  obtain ⟨s,hp,hc⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)
    (M.initial_clear hg hk)).exists
  exact ⟨2*m,_,hg.scale s,fun z hz => mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (hl z hz),
    M.scale_safe hs hp,hc⟩

theorem avoid {b : ℝ} (hb : b ≠ 0) (h : M.RealPhase b) :
    ∃ F, RealGerm M.q F ∧ (∀ z ∈ disk M.q, F z ≠ 0) ∧
      ∀ i, ∀ z ∈ disk M.q, M.D i z + F z * M.A i z ≠ 0 := by
  obtain ⟨k,H,hH⟩ := M.has_seed hb h
  exact hH.finish

end EdgeShift.Model
