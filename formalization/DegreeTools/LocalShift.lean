module

public import DegreeTools.EdgeProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Local cancellation test in one descent step. A contact of order
m is compared with k unshifted factors and a single logarithmic lift. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace EdgeShift

variable {α : Type} {l : Filter α} {s : α → ℝ} {t d g : α → ℂ} {D G : ℂ} {k m : ℕ}

theorem exclude_equal (hs : Tendsto s l (𝓝[>] 0)) (hr : ∀ᶠ a in l, 0 ≤ (t a).re)
    (hd : Tendsto d l (𝓝 D)) (hg : Tendsto g l (𝓝 G)) (hn : D ≠ 0)
    (h : OffRay (-G/D)) :
    ∀ᶠ a in l, t a / lift (s a) (t a) * d a + g a ≠ 0 := by
  filter_upwards [exclude_ratio hs hr (hg.neg.div hd hn) h,hd.eventually_ne hn]
    with a ha ha' he
  exact ha ((eq_div_iff ha').mpr (eq_neg_of_add_eq_zero_left he))

theorem exclude_high (hs : Tendsto s l (𝓝[>] 0)) (hr : ∀ᶠ a in l, 0 ≤ (t a).re)
    (ht : Tendsto t l (𝓝 0)) (hd : Tendsto d l (𝓝 D)) (hg : Tendsto g l (𝓝 G))
    (hn : D ≠ 0) (hG : G ≠ 0) (hp : OffRay (-G/D)) (j : ℕ) :
    ∀ᶠ a in l, t a ^ j * (t a / lift (s a) (t a)) * d a + g a ≠ 0 := by
  cases j with
  | zero =>
    simpa only [pow_zero,one_mul] using exclude_equal hs hr hd hg hn hp
  | succ j =>
    have h₁ : Tendsto (fun a => t a ^ (j+1)) l (𝓝 0) := by simpa using ht.pow (j+1)
    have h₂ := ((ratio_times_zero hs hr h₁).mul hd).add hg
    exact h₂.eventually_ne (by simpa using hG)

theorem keep_power {w : ℂ} (h : w ≠ 0 ∨ k = 0) (hm : m ≤ k) : w^m ≠ 0 := by
  rcases h with h|rfl
  · exact pow_ne_zero _ h
  · simp [Nat.eq_zero_of_le_zero hm]

theorem local_step (hs : Tendsto s l (𝓝[>] 0)) (hr : ∀ᶠ a in l, 0 ≤ (t a).re)
    (ht : Tendsto t l (𝓝 0)) (hd : Tendsto d l (𝓝 D)) (hg : Tendsto g l (𝓝 G))
    (hn : D ≠ 0) (hG : 0 < m → G ≠ 0) (hp : 0 < m → OffRay (-G/D)) (k : ℕ) :
    ∀ᶠ a in l, t a ≠ 0 ∨ k = 0 →
      t a ^ m * d a + t a ^ k * lift (s a) (t a) * g a ≠ 0 := by
  rcases le_or_gt m k with hm|hm
  · have h₁ := hd.add (((ht.pow (k-m)).mul (lift_limit hs ht hr)).mul hg)
    have h₂ : D + 0^(k-m) * (0:ℂ) * G ≠ 0 := by simpa using hn
    filter_upwards [h₁.eventually_ne h₂] with a ha hw
    have he := mul_ne_zero (keep_power hw hm) ha
    rw [mul_add,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hm] at he
    exact he
  · have hm' := Nat.zero_lt_of_lt hm
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
    filter_upwards [exclude_high hs hr ht hd hg hn (hG hm') (hp hm') j,
      small hs,hr] with a ha hb hc hw
    have hu := lift_ne hb.1 hc
    have he := mul_ne_zero (mul_ne_zero (keep_power hw le_rfl) hu) ha
    rw [hj,pow_add,pow_succ]
    convert he using 1
    field_simp

end EdgeShift
