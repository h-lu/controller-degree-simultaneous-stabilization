module

public import Boundary12.Spherical
public import Boundary12.RateTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The compactness and area parts of the contradiction in §7.2.
The very same polynomial column is used for normalization and speed. -/

@[expose] public section
noncomputable section
open DiskIndex ControllerArea Metric Set Filter
open scoped ComplexConjugate Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : Fin p → Row} {i : Fin p}
  {e : ℝ} {u : PairR}

def divideColumn (w : Row) (u : PairR) : Row :=
  fun z => (product (w z) (values u z))⁻¹ • values u z

theorem Works.divide (h : Works e W u) (ha : Ambient e W) (i : Fin p) :
    Normalized W (divideColumn (W i) u) i := by
  have hn (j) (z) (hz : z ∈ D) := h.2 j z (zero_disk.mp hz).le
  have he (j) (z) : product (W j z) (divideColumn (W i) u z) =
      (product (W i z) (values u z))⁻¹ * product (W j z) (values u z) := by
    simp only [divideColumn,product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  refine ⟨((product_diff ((ha i).diff.mono ball_subset_closedBall)
    (values_diff u).differentiableOn).inv (hn i)).smul (values_diff u).differentiableOn,
    fun z hz => ?_,fun z hz => ?_,fun j z hz => ?_⟩
  · ext1 <;> simp [divideColumn,product,values,(ha i).conj_eq hz]
  · rw [he,inv_mul_cancel₀ (hn i z hz)]
  · rw [he]
    exact mul_ne_zero (inv_ne_zero (hn i z hz)) (hn j z hz)

theorem slow_of_degree {ε : ℕ → ℝ} {U : ℕ → PairR}
    (hε : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0))
    (h : Tendsto (fun j => ε j * (1+ (max (U j).1.natDegree (U j).2.natDegree:ℕ) : ℝ))
      atTop (𝓝 0)) (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ j in atTop, ¬ FastOnAnnulus (controllerSpeed (U j)) (A * ε j) c := by
  have h₁ : 0 < c^2 / (8*A) := by positivity
  have h₂ : Tendsto (fun j => A*ε j) atTop (𝓝 0) := by simpa using he.const_mul A
  filter_upwards [h.eventually (gt_mem_nhds h₁),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with j hj hs
  intro hf
  have hh := (div_le_iff₀ (hε j)).mp (column_degree_lower _ hA (hε j) hc hs.le hf)
  linarith [hε j]

theorem Critical.slow_sequence [NeZero p] (h : Critical e V) (hp : 3 ≤ p)
    (hv : ProperRows e V) (hd : DistinctPlants V) (hs : Separated V) (i : Fin p)
    (hl : ¬ ∃ c : ℝ, 0 < c ∧ ∀ W, Ambient e W → ∀ u : PairR, Works e W u →
      c ≤ maxDist factorDist (rows V) W * (1+(max u.1.natDegree u.2.natDegree:ℕ) : ℝ)) :
    ∃ (W : ℕ → Fin p → Row) (U : ℕ → PairR) (ε : ℕ → ℝ) (g : Row),
      (∀ j, Ambient e (W j) ∧ Works e (W j) (U j) ∧
        ε j = maxDist factorDist (rows V) (W j) ∧ 0 < ε j) ∧
      Tendsto ε atTop (𝓝 0) ∧ Normalized (rows V) g i ∧
      TendstoLocallyUniformlyOn (fun j => divideColumn (W j i) (U j)) g atTop D ∧
      ∀ A c : ℝ, 0 < A → 0 < c →
        ∀ᶠ j in atTop, ¬ FastOnAnnulus (controllerSpeed (U j)) (A * ε j) c := by
  push Not at hl
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose W ha U hu hU using fun j => hl (t j) (ht j)
  let ε := fun j => maxDist factorDist (rows V) (W j)
  have h₁ (j) : 0 < ε j := by
    obtain ⟨b,hb,hb'⟩ := h.factor_floor hv hd hs (max (U j).1.natDegree (U j).2.natDegree)
    exact hb.trans_le (hb' _ (ha j) (hu j).nu_le)
  have he (j) : ε j < t j := lt_of_le_of_lt (le_mul_of_one_le_right (h₁ j).le
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) (hU j)
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun j => (h₁ j).le) (fun j => (he j).le)
  have h₂ : Tendsto (fun j => ε j * (1+ (max (U j).1.natDegree (U j).2.natDegree:ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun j => mul_nonneg (h₁ j).le (by positivity)) (fun j => (hU j).le)
  have hm := moving_of_factor hv ha ht' he
  obtain ⟨g,hg,φ,hφ,hg'⟩ := hm.compactness hp hv hd (h.partner hv hs)
    (fun j => (hu j).divide (ha j) i)
  exact ⟨W ∘ φ,U ∘ φ,ε ∘ φ,g,fun j =>
    ⟨ha _,hu _,rfl,h₁ _⟩,hε.comp hφ.tendsto_atTop,hg,hg',
    fun A c hA hc => hφ.tendsto_atTop.eventually (slow_of_degree h₁ hε h₂ A c hA hc)⟩

end Boundary12
