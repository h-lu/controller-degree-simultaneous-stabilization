module

public import DegreeTools.EdgeDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Initial phase choice for the descent. A real linear polynomial
avoids all the finitely many forbidden directions at nonreal contacts.
At real contacts an even initial power preserves the required ray. -/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology ComplexConjugate

namespace EdgeShift

theorem rotate {a c : ℂ} (hc : c ≠ 0) (h : a.im = 0 → OffRay c) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0:ℝ), OffRay ((1+(r:ℂ)*a)*c) := by
  by_cases hg : OffRay c
  · apply hg.eventually
    have hu : Tendsto (fun r : ℝ => (1+(r:ℂ)*a)*c) (𝓝[>] 0) (𝓝 ((1+(0:ℂ)*a)*c)) :=
      (show Continuous (fun r : ℝ => (1+(r:ℂ)*a)*c) by fun_prop).continuousWithinAt
    simpa using hu
  have ha : a.im ≠ 0 := fun he => hg (h he)
  have hi : c.im = 0 := by_contra fun hn => hg (Or.inr hn)
  have hr : c.re ≠ 0 := fun hz => hc (Complex.ext hz hi)
  filter_upwards [self_mem_nhdsWithin] with r hr'
  have hp : 0 < r := hr'
  exact Or.inr (by simp [Complex.mul_im,hi,hp.ne',ha,hr])

theorem even_block {q : ℝ} {Z : Finset ℂ} (h : Contacts q Z)
    {a : ℂ} (ha : a.im = 0) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ block (Z.erase a) a ^ (2*n) = (c:ℂ) := by
  have hc : conj a = a := by apply Complex.ext <;> simp [ha]
  have he := (h.erase hc).block_conj a
  rw [hc] at he
  let x := (block (Z.erase a) a).re
  have hs : (x:ℂ) = block (Z.erase a) a := Complex.conj_eq_iff_re.mp he.symm
  have hx : x ≠ 0 := fun hz => h.remainder a (by rw [← hs,hz,Complex.ofReal_zero])
  exact ⟨(x^2)^n,pow_pos (sq_pos_of_ne_zero hx) _,by rw [← hs,pow_mul]; push_cast; rfl⟩

def initial (b r : ℝ) := fun z : ℂ => (b:ℂ) * (1+(r:ℂ)*z)

theorem initial_germ (q b r : ℝ) : RealGerm q (initial b r) := by
  intro z _
  exact Eventually.of_forall fun _ => ⟨by unfold initial; fun_prop,by simp [initial]⟩

theorem initial_live {q b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ disk q, initial b r z ≠ 0 := by
  apply uniform_on (isCompact_closedBall _ _)
  intro x _
  have h₀ : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝[disk q] x) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hx : Tendsto Prod.snd (𝓝[>] (0:ℝ) ×ˢ 𝓝[disk q] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp h₀).mul hx).const_add 1
    |>.const_mul (b:ℂ)).eventually_ne (by simp [hb])

namespace Model

variable {ι : Type} [Finite ι] (M : Model ι) {b : ℝ}

def RealPhase (b : ℝ) :=
  ∀ i, ∀ a ∈ M.Z, 0 < M.order i a → a.im = 0 →
    OffRay (-((b:ℂ)*M.A i a) / M.unit i a a)

theorem initial_safe (hb : b ≠ 0) (h : M.RealPhase b) (n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), M.Safe (2*n) (initial b r) := by
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset M.Z).mpr
  intro a ha
  by_cases hm : 0 < M.order i a
  swap
  · exact Eventually.of_forall fun _ h' => (hm h').elim
  let B := block (M.Z.erase a) a ^ (2*n)
  let c := -(B * b * M.A i a) / M.unit i a a
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (M.contacts.remainder _)) (Complex.ofReal_ne_zero.mpr hb))
    (M.transverse _ _ ha hm))) (M.nonzero _ _ ha)
  have hh (hi : a.im = 0) : OffRay c := by
    obtain ⟨x,hx,he⟩ := even_block M.contacts hi n
    unfold c B
    rw [he]
    convert (h i a ha hm hi).mul hx using 1
    ring
  filter_upwards [rotate hc hh] with r hr _
  unfold c B at hr
  unfold initial
  convert hr using 1
  ring

omit [Finite ι] in
theorem scale_safe {H : ℂ → ℂ} {k : ℕ} (h : M.Safe k H) {r : ℝ} (hr : 0 < r) :
    M.Safe k (fun z => (r:ℂ) * H z) := by
  intro i a ha hm
  convert (h i a ha hm).mul hr using 1
  ring

end Model
end EdgeShift
