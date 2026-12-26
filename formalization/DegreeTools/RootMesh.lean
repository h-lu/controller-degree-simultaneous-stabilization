module

public import DegreeTools.IntervalHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A bounded rational mesh detects the zeros of nonnegative integer
polynomials, including multiple zeros. The test is a strict comparison
and does not require a change of sign at the root. -/

@[expose] public section
noncomputable section
open Set Polynomial

namespace RootBounds

def gridSize (n : ℕ) : ℕ := 2*(n+1)*valueCap n*separation n + 1

def point (a b : ℝ) (N i : ℕ) := a + i*(b-a)/N

variable {a b x : ℝ} {n N i : ℕ} {P Q : ℤ[X]}

theorem gridSize_pos (n : ℕ) : 0 < gridSize n := Nat.succ_pos _

theorem point_mem (hab : a ≤ b) (hN : 0 < N) (hi : i ≤ N) :
    point a b N i ∈ Icc a b := by
  have hN' : 0 < (N:ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi)
    (sub_nonneg.mpr hab)
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    hN'.le),?_⟩
  rw [point,add_comm,← le_sub_iff_add_le,div_le_iff₀ hN']
  linarith

theorem near_point (hx : x ∈ Icc a b) (hN : 0 < N) :
    ∃ i ≤ N, |point a b N i - x| * N ≤ b-a := by
  have hN' : 0 < (N:ℝ) := by positivity
  rcases (hx.1.trans hx.2).eq_or_lt with ha|ha
  · refine ⟨0,Nat.zero_le _,?_⟩
    simp [point,show x = a by linarith [hx.1,hx.2],ha]
  let t := (x-a)*N/(b-a)
  have hb := sub_pos.mpr ha
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hN'.le) hb.le
  have ht' : t ≤ N := (div_le_iff₀ hb).mpr (by nlinarith [hx.2])
  refine ⟨⌊t⌋₊,Nat.floor_le_of_le ht',?_⟩
  have h₁ := (le_div_iff₀ hb).mp (Nat.floor_le ht)
  have h₂ := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one t)
  have he : point a b N ⌊t⌋₊ ≤ x := by
    rw [point,add_comm,← le_sub_iff_add_le,div_le_iff₀ hN']
    exact h₁
  rw [abs_of_nonpos (sub_nonpos.mpr he),point,neg_mul,sub_mul,add_mul,div_mul_cancel₀ _ hN'.ne']
  linarith

theorem grid_criterion (ha : Named n a) (hb : Named n b) (h : Fits P n)
    (hd : Fits (derivative P) n) (hp : ∀ x, 0 ≤ realEval P x) :
    (∃ x ∈ Icc a b, realEval P x = 0) ↔
      a ≤ b ∧ ∃ i ≤ gridSize n, (separation n:ℝ) * realEval P (point a b (gridSize n) i) < 1 := by
  have hn := gridSize_pos n
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,hi,hl⟩ := near_point hx hn
    have hab := hx.1.trans hx.2
    refine ⟨hab,i,hi,?_⟩
    let y := point a b (gridSize n) i
    have hy : y ∈ Icc a b := point_mem hab hn hi
    have h₁ := interval_lipschitz ha hb hd hx hy
    rw [he,sub_zero,abs_of_nonneg (hp _)] at h₁
    have h₂ : |y-x| * gridSize n ≤ 2*((n:ℝ)+1) := hl.trans
      (by linarith [(abs_le.mp ha.abs).1,(abs_le.mp hb.abs).2])
    have h₃ : (gridSize n:ℝ) = 2*((n:ℝ)+1)*valueCap n*separation n + 1 := by
      rw [gridSize]; push_cast; rfl
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ gridSize n)
    linarith [mul_le_mul_of_nonneg_left h₁
      (by positivity : (0:ℝ) ≤ (separation n:ℝ)*gridSize n),
      mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (separation n:ℝ)*valueCap n)]
  · rintro ⟨hab,i,hi,hl⟩
    by_contra! hne
    exact hl.not_ge (lower_interval ha hb h hd
      (fun z hz => lt_of_le_of_ne (hp z) (hne z hz).symm) (point_mem hab hn hi))

def residual (P Q : ℤ[X]) := P*P + Q*Q

theorem residual_eval (P Q : ℤ[X]) (x : ℝ) :
    realEval (residual P Q) x = (realEval P x)^2 + (realEval Q x)^2 := by
  simp only [realEval,residual,eval₂_add,eval₂_mul,sq]

theorem residual_zero (P Q : ℤ[X]) (x : ℝ) :
    realEval (residual P Q) x = 0 ↔ realEval P x = 0 ∧ realEval Q x = 0 := by
  rw [residual_eval,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,
    sq_eq_zero_iff]

end RootBounds
