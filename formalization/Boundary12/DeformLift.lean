module

public import Boundary12.PhaseFixedPoint
public import Boundary12.InverseBranch
public import Boundary12.CriticalLift
public import DegreeTools.WienerMatching
public import DegreeTools.WienerAlgebra
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs WienerAlgebra
open scoped ComplexConjugate Topology

noncomputable section

namespace Boundary12

/-! ### 1. The auxiliary density `M₀` and growth function `H = B · M₀` (eq. 8.2) -/

/-- The density `M₀(t) = η⁻¹ + ∑_j a_j / D_j(t)²` from eq. (8.2). -/
def herglotzM0 {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) : ℝ :=
  1 / η + ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist t (t_vec j)) ^ 2

/-- The growth function `H(t) = B(t) · M₀(t)` from eq. (8.2). -/
def herglotzH {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ}
    (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) : ℝ :=
  herglotzB W t_vec t * herglotzM0 W t_vec t

private theorem ell_pos_dl {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (j : Fin W.n_c) :
    0 < W.ℓ j ∧ η ≤ W.ℓ j := by
  have hT_ge1 : 1 ≤ W.T_val j := by
    rw [W.hT_def j, Real.le_sqrt (by norm_num) (div_nonneg (hη.le.trans (W.ha0_ge j)) hη.le), one_pow]
    exact (one_le_div hη).mpr (W.ha0_ge j)
  rw [W.hℓ_def j]
  exact ⟨mul_pos hη (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hT_ge1)),
    le_mul_of_one_le_right hη.le (Real.one_le_sqrt.mpr hT_ge1)⟩

theorem herglotzB_nonneg {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) :
    η ≤ herglotzB W t_vec t := by
  dsimp only [herglotzB]
  have hnn : 0 ≤ ∑ j : Fin W.n_c, (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (ell_pos_dl hη W j).1.le 3) (sq_nonneg _)
  linarith

theorem herglotzM0_ge {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) :
    1 / η ≤ herglotzM0 W t_vec t := by
  dsimp only [herglotzM0]
  have hnn : 0 ≤ ∑ j : Fin W.n_c, W.a0 j / (W.ℓ j + circDist t (t_vec j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (hη.le.trans (W.ha0_ge j)) (sq_nonneg _)
  linarith

theorem one_le_herglotzH {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) (t : ℝ) :
    1 ≤ herglotzH W t_vec t := by
  have hB := herglotzB_nonneg hη W t_vec t
  have hM := herglotzM0_ge hη W t_vec t
  dsimp only [herglotzH]
  calc (1 : ℝ) = η * (1 / η) := by field_simp [hη.ne']
    _ ≤ herglotzB W t_vec t * herglotzM0 W t_vec t :=
        mul_le_mul hB hM (by positivity) (hη.le.trans hB)

private theorem circDist_per_left (t s : ℝ) : circDist (t + 2 * Real.pi) s = circDist t s := by
  dsimp only [circDist]
  rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem circDist_neg_of_conj {t s₁ s₂ : ℝ}
    (h : Complex.exp (Complex.I * (s₂ : ℂ)) = conj (Complex.exp (Complex.I * (s₁ : ℂ)))) :
    circDist (-t) s₂ = circDist t s₁ := by
  dsimp only [circDist]
  rw [show Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (t : ℂ))) by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I], h, ← map_sub, Complex.norm_conj]

theorem herglotzB_per {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Function.Periodic (herglotzB W t_vec) (2 * Real.pi) := fun t => by
  dsimp only [herglotzB]; simp_rw [circDist_per_left]

theorem herglotzM0_per {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Function.Periodic (herglotzM0 W t_vec) (2 * Real.pi) := fun t => by
  dsimp only [herglotzM0]; simp_rw [circDist_per_left]

theorem herglotzH_per {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Function.Periodic (herglotzH W t_vec) (2 * Real.pi) := fun t => by
  dsimp only [herglotzH]; rw [herglotzB_per W t_vec t, herglotzM0_per W t_vec t]

theorem herglotzB_even {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) {t_vec : Fin W.n_c → ℝ}
    (hconj : ∀ j, Complex.exp (Complex.I * (t_vec (W.conj_perm j) : ℂ)) =
      conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) (t : ℝ) :
    herglotzB W t_vec (-t) = herglotzB W t_vec t := by
  dsimp only [herglotzB]; congr 1
  refine (Equiv.sum_comp W.conj_perm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hℓ : W.ℓ (W.conj_perm j) = W.ℓ j := by rw [W.hℓ_def, W.hℓ_def, W.hT_def, W.hT_def, W.hconj_a]
  rw [hℓ, circDist_neg_of_conj (hconj j)]

theorem herglotzM0_even {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) {t_vec : Fin W.n_c → ℝ}
    (hconj : ∀ j, Complex.exp (Complex.I * (t_vec (W.conj_perm j) : ℂ)) =
      conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) (t : ℝ) :
    herglotzM0 W t_vec (-t) = herglotzM0 W t_vec t := by
  dsimp only [herglotzM0]; congr 1
  refine (Equiv.sum_comp W.conj_perm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hℓ : W.ℓ (W.conj_perm j) = W.ℓ j := by rw [W.hℓ_def, W.hℓ_def, W.hT_def, W.hT_def, W.hconj_a]
  rw [W.hconj_a j, hℓ, circDist_neg_of_conj (hconj j)]

theorem herglotzH_even {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (W : WidthData A P η) {t_vec : Fin W.n_c → ℝ}
    (hconj : ∀ j, Complex.exp (Complex.I * (t_vec (W.conj_perm j) : ℂ)) =
      conj (Complex.exp (Complex.I * (t_vec j : ℂ)))) (t : ℝ) :
    herglotzH W t_vec (-t) = herglotzH W t_vec t := by
  dsimp only [herglotzH]; rw [herglotzB_even W hconj t, herglotzM0_even W hconj t]

private theorem continuous_circDist_left (s : ℝ) : Continuous (fun t : ℝ => circDist t s) :=
  ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm

theorem herglotzB_cont {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Continuous (herglotzB W t_vec) :=
  continuous_const.add (by
    suffices h : ∀ s : Finset (Fin W.n_c), Continuous (fun t : ℝ => ∑ j ∈ s, (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2) from h Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s hj ih =>
      simp_rw [Finset.sum_cons]
      have hc_term : Continuous (fun t : ℝ => (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (t_vec j)) ^ 2) :=
        continuous_const.div ((continuous_const.add (continuous_circDist_left (t_vec j))).pow 2) fun t =>
          pow_ne_zero 2 (by linarith [(ell_pos_dl hη W j).1, circDist_nonneg t (t_vec j)])
      exact hc_term.add ih)

theorem herglotzM0_cont {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Continuous (herglotzM0 W t_vec) :=
  continuous_const.add (by
    suffices h : ∀ s : Finset (Fin W.n_c), Continuous (fun t : ℝ => ∑ j ∈ s, W.a0 j / (W.ℓ j + circDist t (t_vec j)) ^ 2) from h Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s hj ih =>
      simp_rw [Finset.sum_cons]
      have hc_term : Continuous (fun t : ℝ => W.a0 j / (W.ℓ j + circDist t (t_vec j)) ^ 2) :=
        continuous_const.div ((continuous_const.add (continuous_circDist_left (t_vec j))).pow 2) fun t =>
          pow_ne_zero 2 (by linarith [(ell_pos_dl hη W j).1, circDist_nonneg t (t_vec j)])
      exact hc_term.add ih)

theorem herglotzH_cont {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    {A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R}
    {P : CrossingParams A} {η : ℝ} (hη : 0 < η) (W : WidthData A P η) (t_vec : Fin W.n_c → ℝ) :
    Continuous (herglotzH W t_vec) :=
  (herglotzB_cont hη W t_vec).mul (herglotzM0_cont hη W t_vec)

/-! ### 2. Private Hardy-series, elementary Taylor, and covering-map helpers -/

private theorem holo_pos_of_projNeg_zero_dl {r : ℝ} (hr : 0 < r) {c : WienerSeq}
    (hc : projNeg c = 0) :
    let g : ℂ → ℂ := fun z => ∑' n : ℕ, c n * (z / (r : ℂ)) ^ n
    ContinuousOn g (closedBall 0 r) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧
    (∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ ‖c‖) ∧
    (∀ z : ℂ, ‖z‖ = r → g z = evalA r c z) ∧
    (IsReal c → ∀ z ∈ closedBall (0 : ℂ) r, g (conj z) = conj (g z)) := by
  intro g
  have hsum_c : Summable (fun n : ℕ => ‖c n‖) :=
    (summable_norm c).comp_injective Int.ofNat_injective
  have hbd_term : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) r, ‖c n * (z / (r : ℂ)) ^ n‖ ≤ ‖c n‖ := fun n z hz => by
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hle : ‖z‖ / r ≤ 1 := (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hz)
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (div_nonneg (norm_nonneg _) hr.le) hle)
  have hg_cont : ContinuousOn g (closedBall 0 r) :=
    continuousOn_tsum (fun n => by fun_prop) hsum_c hbd_term
  have hg_diff : DifferentiableOn ℂ g (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul ((differentiableOn_id.div_const (r : ℂ)).pow n))
      isOpen_ball (fun n z hz => hbd_term n z (ball_subset_closedBall hz))
  have hg_bd : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ ‖c‖ := fun z hz => by
    have hs : Summable (fun n : ℕ => ‖c n * (z / (r : ℂ)) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd_term n z hz) hsum_c
    calc ‖g z‖ ≤ ∑' n : ℕ, ‖c n * (z / (r : ℂ)) ^ n‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖c n‖ := hs.tsum_le_tsum (fun n => hbd_term n z hz) hsum_c
      _ ≤ ∑' k : ℤ, ‖c k‖ := hsum_c.tsum_le_tsum_of_inj Int.ofNat Int.ofNat_injective
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (summable_norm c)
      _ = ‖c‖ := (norm_eq_tsum c).symm
  have hg_eval : ∀ z : ℂ, ‖z‖ = r → g z = evalA r c z := fun z hz => by
    have hsum_z : Summable (fun k : ℤ => c k * (z / (r : ℂ)) ^ k) :=
      Summable.of_norm ((summable_norm c).congr fun k => by
        rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne', one_zpow, mul_one])
    have hneg0 : ∀ n : ℕ, c (-((n : ℤ) + 1)) = 0 := fun n => by
      have h : (projNeg c) (-((n : ℤ) + 1)) = 0 := by rw [hc]; rfl
      rw [projNeg, projSet_apply] at h
      simp only [Set.mem_setOf_eq, show -((n : ℤ) + 1) < 0 by omega, ↓reduceIte] at h
      exact h
    dsimp only [evalA, g]
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => c k * (z / (r : ℂ)) ^ k)
      (hsum_z.comp_injective Int.ofNat_injective)
      (by simp_rw [hneg0, zero_mul]; exact summable_zero)]
    simp_rw [hneg0, zero_mul, tsum_zero, add_zero, zpow_natCast]
  have hg_real : IsReal c → ∀ z ∈ closedBall (0 : ℂ) r, g (conj z) = conj (g z) := fun hcr z _ => by
    dsimp only [g]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hcr n)]
  exact ⟨hg_cont, hg_diff, hg_bd, hg_eval, hg_real⟩

private theorem holo_neg_of_projNonneg_zero_dl {r : ℝ} (hr : 0 < r) {c : WienerSeq}
    (hc : projNonneg c = 0) :
    let g : ℂ → ℂ := fun z => ∑' n : ℕ, c (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1)
    ContinuousOn g {z : ℂ | r ≤ ‖z‖} ∧
    DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} ∧
    (∀ z : ℂ, r ≤ ‖z‖ → ‖g z‖ ≤ ‖c‖) ∧
    (∀ z : ℂ, ‖z‖ = r → g z = evalA r c z) ∧
    (IsReal c → ∀ z : ℂ, r ≤ ‖z‖ → g (conj z) = conj (g z)) := by
  intro g
  let idx : ℕ → ℤ := fun n => -(n : ℤ) - 1
  have hidx_inj : Function.Injective idx := fun a b hab => by dsimp only [idx] at hab; omega
  have hsum_c : Summable (fun n : ℕ => ‖c (idx n)‖) :=
    (summable_norm c).comp_injective hidx_inj
  have hbd_term : ∀ n : ℕ, ∀ z : ℂ, r ≤ ‖z‖ → ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖ ≤ ‖c (idx n)‖ := fun n z hz => by
    have hz_pos : 0 < ‖z‖ := hr.trans_le hz
    rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show idx n = -((n + 1 : ℕ) : ℤ) by dsimp only [idx]; push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (div_nonneg hr.le hz_pos.le) ((div_le_one hz_pos).mpr hz))
  have hg_cont : ContinuousOn g {z : ℂ | r ≤ ‖z‖} :=
    continuousOn_tsum (fun n => continuousOn_const.mul
      ((continuousOn_id.div_const (r : ℂ)).zpow₀ (idx n) fun z hz =>
        Or.inl (div_ne_zero (norm_pos_iff.mp (hr.trans_le hz)) (Complex.ofReal_ne_zero.mpr hr.ne'))))
      hsum_c hbd_term
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} :=
    Complex.differentiableOn_tsum_of_summable_norm hsum_c
      (fun n => (differentiableOn_const _).mul (fun z hz => by
        have hne : z / (r : ℂ) ≠ 0 := div_ne_zero (norm_pos_iff.mp (hr.trans hz)) (Complex.ofReal_ne_zero.mpr hr.ne')
        have h1 : DifferentiableAt ℂ (fun x : ℂ => x ^ idx n) (z / (r : ℂ)) :=
          (hasDerivAt_zpow (idx n) (z / (r : ℂ)) (Or.inl hne)).differentiableAt
        exact (h1.comp z (differentiableAt_id.div_const (r : ℂ))).differentiableWithinAt))
      (isOpen_lt continuous_const continuous_norm) (fun n z hz => hbd_term n z hz.le)
  have hg_bd : ∀ z : ℂ, r ≤ ‖z‖ → ‖g z‖ ≤ ‖c‖ := fun z hz => by
    have hs : Summable (fun n : ℕ => ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd_term n z hz) hsum_c
    calc ‖g z‖ ≤ ∑' n : ℕ, ‖c (idx n) * (z / (r : ℂ)) ^ (idx n)‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖c (idx n)‖ := hs.tsum_le_tsum (fun n => hbd_term n z hz) hsum_c
      _ ≤ ∑' k : ℤ, ‖c k‖ := hsum_c.tsum_le_tsum_of_inj idx hidx_inj
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (summable_norm c)
      _ = ‖c‖ := (norm_eq_tsum c).symm
  have hg_eval : ∀ z : ℂ, ‖z‖ = r → g z = evalA r c z := fun z hz => by
    have hsum_z : Summable (fun k : ℤ => c k * (z / (r : ℂ)) ^ k) :=
      Summable.of_norm ((summable_norm c).congr fun k => by
        rw [norm_mul, norm_zpow, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne', one_zpow, mul_one])
    have hpos0 : ∀ n : ℕ, c n = 0 := fun n => by
      have h : (projNonneg c) n = 0 := by rw [hc]; rfl
      rw [projNonneg, projSet_apply] at h
      simp only [Set.mem_setOf_eq, Int.natCast_nonneg n, ↓reduceIte] at h
      exact h
    dsimp only [evalA, g]
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => c k * (z / (r : ℂ)) ^ k)
      (by simp_rw [hpos0, zero_mul]; exact summable_zero)
      (hsum_z.comp_injective fun a b hab => by omega)]
    simp_rw [hpos0, zero_mul, tsum_zero, zero_add]
    refine tsum_congr fun n => by
      have : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by ring
      rw [this]
  have hg_real : IsReal c → ∀ z : ℂ, r ≤ ‖z‖ → g (conj z) = conj (g z) := fun hcr z _ => by
    dsimp only [g]; rw [Complex.conj_tsum]; congr 1; ext n
    rw [map_mul, map_zpow₀, map_div₀, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hcr _)]
  exact ⟨hg_cont, hg_diff, hg_bd, hg_eval, hg_real⟩

private theorem abs_log_one_sub_add_le {d : ℝ} (hd : |d| ≤ 1 / 2) :
    |Real.log (1 - d) + d| ≤ 2 * d ^ 2 := by
  have hd' := abs_le.mp hd
  have h1md : 0 < 1 - d := by linarith
  have hup : Real.log (1 - d) ≤ -d := by linarith [Real.log_le_sub_one_of_pos h1md]
  have hlo : -d - 2 * d ^ 2 ≤ Real.log (1 - d) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1md)
    rw [Real.log_inv] at h1
    have heq : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp [h1md.ne']; ring
    rw [heq] at h1
    have h2 : d / (1 - d) ≤ d + 2 * d ^ 2 := by
      rw [div_le_iff₀ h1md]; nlinarith [sq_nonneg d]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem norm_exp_neg_sub_linear_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp (-u) - (1 - u)‖ ≤ 2 * ‖u‖ ^ 2 := by
  have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖-u‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (by rwa [norm_neg])
  rw [norm_neg] at h1
  rw [show Complex.exp (-u) - (1 - u) = Complex.exp (-u) - 1 - (-u) by ring]
  nlinarith [sq_nonneg ‖u‖]

/-- For any `ξ ∈ T`, the angular velocity `I * angleDeriv F 0 ξ / ξ` is real. -/
private theorem angleDeriv_im_eq_zero {p : ℕ} {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {ξ : ℂ} (hξ : ξ ∈ T) :
    (Complex.I * angleDeriv F 0 ξ / ξ).im = 0 := by
  have hs : 0 < s := by linarith [hF.pos]
  let g : ℝ → ℂ := fun σ => F (angleParam (σ : ℂ)) ξ
  have hg_T : ∀ σ : ℝ, |σ| ≤ s / 2 → ‖g σ‖ = 1 := fun σ hσ => by
    have hnorm : ‖angleParam (p := p) (σ : ℂ)‖ ≤ s / 2 := by
      rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; exact hσ
    have hstar : star (angleParam (p := p) (σ : ℂ)) = angleParam (σ : ℂ) := by
      ext k; by_cases hk : k = 0 <;> simp [angleParam, hk]
    have himg := (bounded_real_image_eq hF hnorm hstar).2.2
    exact mem_sphere_zero_iff_norm.mp (show g σ ∈ T by rw [← himg]; exact ⟨ξ, hξ, rfl⟩)
  have hg_hd : HasDerivAt g (angleDeriv F 0 ξ) 0 := by
    have hdiff_τ := (angleDeriv_props hF).2.2.2 0 (mem_closedBall_self (half_pos hs).le) ξ
      (sphere_subset_closedBall hξ)
    have h1 : HasDerivAt (fun τ : ℂ => F (0 + angleParam τ) ξ) (angleDeriv F 0 ξ) 0 := by
      simpa only [angleDeriv] using hdiff_τ.hasDerivAt (isOpen_ball.mem_nhds (mem_ball_self hs))
    have h3 : HasDerivAt (fun σ : ℝ => F (0 + angleParam (σ : ℂ)) ξ) (angleDeriv F 0 ξ) 0 :=
      h1.comp_ofReal
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun σ => by simp [g])
  have hg0 : g 0 = ξ := by simp [g, angleParam_zero, hF.base ξ (sphere_subset_closedBall hξ)]
  have hns_hd : HasDerivAt (fun σ : ℝ => (g σ).re ^ 2 + (g σ).im ^ 2)
      (2 * (g 0).re * (angleDeriv F 0 ξ).re + 2 * (g 0).im * (angleDeriv F 0 ξ).im) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg_hd
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg_hd
    exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by simp)
  have hconst : (fun σ : ℝ => (g σ).re ^ 2 + (g σ).im ^ 2) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) (half_pos hs)] with σ hσ
    have h1 := hg_T σ (by simpa [Real.dist_eq] using hσ)
    have h2 := congrArg (fun r : ℝ => r ^ 2) h1
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h2
    linarith
  have hzero := hns_hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
  rw [hg0] at hzero
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξ]; norm_num)
  rw [show Complex.I * angleDeriv F 0 ξ / ξ = (Complex.I * angleDeriv F 0 ξ * conj ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) by
    rw [div_eq_div_iff hξ_ne (by rw [mem_sphere_zero_iff_norm.mp hξ]; norm_num)]
    have hns : ξ * conj ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc (Complex.I * angleDeriv F 0 ξ), mul_comm (conj ξ) ξ, hns],
    mem_sphere_zero_iff_norm.mp hξ]
  simp only [one_pow, Complex.ofReal_one, div_one, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  linarith

/-- Covering map over a preconnected set with nonempty image is surjective onto that set. -/
private theorem isCoveringMapOn_surj_of_preconnected {f : ℂ → ℂ} {D S : Set ℂ}
    (hS_conn : IsPreconnected S)
    (hcov : IsCoveringMapOn (fun x : D => f x.1) S)
    (hne : ∃ x ∈ D, f x ∈ S) :
    S ⊆ f '' D := by
  let g : D → ℂ := fun x => f x.1
  have hrange_eq : Set.range g = f '' D := by
    ext y; simp only [g, mem_range, mem_image, Subtype.exists, exists_prop]
  rw [← hrange_eq]
  let U_in : Set ℂ := {y : ℂ | ∃ U : Set ℂ, y ∈ U ∧ IsOpen U ∧ U ⊆ Set.range g}
  let U_out : Set ℂ := {y : ℂ | ∃ U : Set ℂ, y ∈ U ∧ IsOpen U ∧ Disjoint U (Set.range g)}
  have hopen_in : IsOpen U_in := isOpen_iff_forall_mem_open.mpr fun y ⟨U, hyU, hUo, hsub⟩ =>
    ⟨U, fun z hz => ⟨U, hz, hUo, hsub⟩, hUo, hyU⟩
  have hopen_out : IsOpen U_out := isOpen_iff_forall_mem_open.mpr fun y ⟨U, hyU, hUo, hdis⟩ =>
    ⟨U, fun z hz => ⟨U, hz, hUo, hdis⟩, hUo, hyU⟩
  have hcover : S ⊆ U_in ∪ U_out := fun y hyS => by
    obtain ⟨_, U, hyU, hUo, _, H, hH⟩ := hcov y hyS
    by_cases hfib : Nonempty (g ⁻¹' {y})
    · left; refine ⟨U, hyU, hUo, fun z hz => ?_⟩
      obtain ⟨x₀⟩ := hfib
      let x := (H.symm (⟨z, hz⟩, x₀)).1
      refine ⟨x, ?_⟩
      have := hH (H.symm (⟨z, hz⟩, x₀))
      rw [H.apply_symm_apply] at this
      exact this.symm
    · right; refine ⟨U, hyU, hUo, Set.disjoint_left.mpr fun z hz ⟨x, hx⟩ => hfib ?_⟩
      have hxz : x ∈ g ⁻¹' U := by change g x ∈ U; rwa [hx]
      let p := (H ⟨x, hxz⟩).2
      exact ⟨p.1, p.2⟩
  have hdisj : S ∩ (U_in ∩ U_out) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨U₁, hy₁, _, hsub⟩ ⟨U₂, hy₂, _, hdis⟩
    exact Set.disjoint_left.mp hdis hy₂ (hsub hy₁)
  have hne_in : (S ∩ U_in).Nonempty := by
    obtain ⟨x, hxD, hxS⟩ := hne
    obtain ⟨_, U, hyU, hUo, _, H, hH⟩ := hcov (f x) hxS
    refine ⟨f x, hxS, U, hyU, hUo, fun z hz => ?_⟩
    let y := (H.symm (⟨z, hz⟩, ⟨⟨x, hxD⟩, rfl⟩)).1
    refine ⟨y, ?_⟩
    have := hH (H.symm (⟨z, hz⟩, ⟨⟨x, hxD⟩, rfl⟩))
    rw [H.apply_symm_apply] at this
    exact this.symm
  have hsub := hS_conn.subset_left_of_subset_union hopen_in hopen_out
    (Set.disjoint_left.mpr fun y ⟨U₁, hy₁, _, hsub₁⟩ ⟨U₂, hy₂, _, hdis₂⟩ =>
      Set.disjoint_left.mp hdis₂ hy₂ (hsub₁ hy₁)) hcover hne_in
  intro y hyS
  obtain ⟨U, hyU, _, hUsub⟩ := hsub hyS
  exact hUsub hyU

/-- Complement of a finite set in `ℂ` is preconnected. -/
private theorem isPreconnected_compl_finite {S : Set ℂ} (hS : S.Finite) : IsPreconnected Sᶜ := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (hS.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected

private theorem product_bDir_eq_det {p : ℕ} (V : Fin p → PairR) (i₀ i : Fin p) (z : ℂ) :
    product (values (V i) z) (bDir V i₀ z 0) = det (values (V i₀) z) (values (V i) z) := by
  unfold product bDir vRow det rows
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
  ring

private theorem product_affine_eq_det_sub_puncture {p : ℕ} {V : Fin p → PairR} {c₀ : PairR}
    {i₀ i : Fin p} {z y : ℂ} (hdet : det (values (V i₀) z) (values (V i) z) ≠ 0) :
    product (values (V i) z) (cCol V c₀ i₀ z 0 + y • bDir V i₀ z 0) =
      det (values (V i₀) z) (values (V i) z) * (y - puncture V c₀ i₀ z 0 i) := by
  have hlin : product (values (V i) z) (cCol V c₀ i₀ z 0 + y • bDir V i₀ z 0) =
      product (values (V i) z) (cCol V c₀ i₀ z 0) + y * det (values (V i₀) z) (values (V i) z) := by
    unfold product bDir vRow det rows
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hlin]; unfold puncture vRow rows
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
  field_simp [hdet]; ring

private theorem punctureSet_image_h_rc {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (4 * A.s₂))
    (hE0 : paramE t = 0)
    (hz_ne : paramZ (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) t ≠ 0)
    (hlog : |Real.log ‖paramZ (ζ_m * Complex.exp (Complex.I * (θ : ℂ))) t‖| < C.s₀) :
    let ζ := ζ_m * Complex.exp (Complex.I * (θ : ℂ))
    let z := paramZ ζ t
    A.h_rc ζ_m θ t '' punctureSet V c₀ i₀ ζ 0 = punctureSet V c₀ i₀ z 0 := by
  intro ζ z
  have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ζ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (A.hcenters_T ζ_m hζ_m), one_mul,
      mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have hζ_log : |Real.log ‖ζ‖| < C.s₀ := by rw [hζ_n, Real.log_one, abs_zero]; exact C.hs₀
  have hE0_lt : ∀ i : Fin p, ‖(0 : Fin p → ℂ × ℂ) i‖ < C.s₀ := fun _ => by simp [C.hs₀]
  have hG_ζ : C.G ζ 0 = U := C.hG_unit ζ 0 hζ_n hE0_lt (fun _ => by simp)
  have hG_z : C.G z 0 = A.F_rc ζ_m θ t '' U := by
    have h := A.hG_rc ζ_m hζ_m θ hθ t ht; rwa [hE0] at h
  have hsurj_ζ : C.π ζ 0 '' U = (punctureSet V c₀ i₀ ζ 0)ᶜ := by
    refine Subset.antisymm (fun _ ⟨x, hx, heq⟩ => heq ▸ C.hπ_avoids ζ 0 hζ_ne hζ_log hE0_lt x (hG_ζ ▸ hx)) ?_
    have hcov_ζ : IsCoveringMapOn (fun x : C.G ζ 0 => C.π ζ 0 x.1) (punctureSet V c₀ i₀ ζ 0)ᶜ :=
      C.hπ_cov ζ 0 hζ_ne hζ_log hE0_lt
    have hsub := isCoveringMapOn_surj_of_preconnected
      (isPreconnected_compl_finite (punctureSet_finite V c₀ i₀ ζ 0)) hcov_ζ
      ⟨0, C.hG_zero ζ 0 hζ_ne hζ_log hE0_lt,
        C.hπ_avoids ζ 0 hζ_ne hζ_log hE0_lt 0 (C.hG_zero ζ 0 hζ_ne hζ_log hE0_lt)⟩
    rwa [hG_ζ] at hsub
  have hsurj_z : C.π z 0 '' C.G z 0 = (punctureSet V c₀ i₀ z 0)ᶜ := by
    refine Subset.antisymm (fun _ ⟨x, hx, heq⟩ => heq ▸ C.hπ_avoids z 0 hz_ne hlog hE0_lt x hx) ?_
    exact isCoveringMapOn_surj_of_preconnected (isPreconnected_compl_finite (punctureSet_finite V c₀ i₀ z 0))
      (C.hπ_cov z 0 hz_ne hlog hE0_lt)
      ⟨0, C.hG_zero z 0 hz_ne hlog hE0_lt,
        C.hπ_avoids z 0 hz_ne hlog hE0_lt 0 (C.hG_zero z 0 hz_ne hlog hE0_lt)⟩
  have himg_compl : A.h_rc ζ_m θ t '' (punctureSet V c₀ i₀ ζ 0)ᶜ = (punctureSet V c₀ i₀ z 0)ᶜ := by
    rw [← hsurj_ζ, ← hsurj_z, hG_z, ← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr fun x hx => ?_
    have hcomm := A.hh_comm_rc ζ_m hζ_m θ hθ t ht x hx
    rw [hE0] at hcomm
    exact hcomm.symm
  have hbij := A.hh_bij_rc ζ_m hζ_m θ hθ t ht
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩
    by_contra hnot
    have hmem : A.h_rc ζ_m θ t s ∈ (punctureSet V c₀ i₀ z 0)ᶜ := hnot
    rw [← himg_compl] at hmem
    obtain ⟨s', hs', heq⟩ := hmem
    exact hs' (hbij.1 heq ▸ hs)
  · intro hy
    obtain ⟨s, rfl⟩ := hbij.2 y
    refine ⟨s, ?_, rfl⟩
    by_contra hnot
    have hmem : A.h_rc ζ_m θ t s ∈ A.h_rc ζ_m θ t '' (punctureSet V c₀ i₀ ζ 0)ᶜ := ⟨s, hnot, rfl⟩
    rw [himg_compl] at hmem
    exact hmem hy

/-- Uniform row-separation and puncture bounds on a closed collar around `T`. -/
private theorem exists_collar_sep_bounds {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    (hp : 3 ≤ p) (hsep : Separated V)
    (hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1) :
    ∃ (d_sep c_det M_punc M_row : ℝ),
      0 < d_sep ∧ d_sep ≤ 1 / 2 ∧ 0 < c_det ∧ 0 < M_punc ∧ 0 < M_row ∧
      ∀ z : ℂ, 1 - d_sep ≤ ‖z‖ → ‖z‖ ≤ 1 + d_sep →
        (∀ i j : Fin p, i ≠ j → c_det ≤ ‖det (values (V i) z) (values (V j) z)‖) ∧
        (∀ i : Fin p, i ≠ i₀ → ‖puncture V c₀ i₀ z 0 i‖ ≤ M_punc) ∧
        (∀ i : Fin p, ‖values (V i) z‖ ≤ M_row) := by
  have hT_comp : IsCompact T := isCompact_sphere (0 : ℂ) 1
  have hdet_cont : ∀ i j : Fin p, Continuous (fun z : ℂ => det (values (V i) z) (values (V j) z)) := fun i j => by
    unfold det
    exact ((values_diff (V i)).continuous.fst.mul (values_diff (V j)).continuous.snd).sub
      ((values_diff (V i)).continuous.snd.mul (values_diff (V j)).continuous.fst)
  have hS_ne : (Finset.univ.filter (fun q : Fin p × Fin p => q.1 ≠ q.2)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  have hloc : ∀ q : Fin p × Fin p, q.1 ≠ q.2 → ∃ δ > 0, ∃ c > 0,
      ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 + δ → c ≤ ‖det (values (V q.1) z) (values (V q.2) z)‖ := by
    intro q hq
    have hpos : ∀ ζ ∈ T, 0 < ‖det (values (V q.1) ζ) (values (V q.2) ζ)‖ := fun ζ hζ =>
      norm_pos_iff.mpr (hsep q.1 q.2 hq ζ (mem_sphere_zero_iff_norm.mp hζ))
    obtain ⟨ζ₀, hζ₀, hmin⟩ := hT_comp.exists_isMinOn ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
      (hdet_cont q.1 q.2).norm.continuousOn
    let c₀_d : ℝ := ‖det (values (V q.1) ζ₀) (values (V q.2) ζ₀)‖ / 2
    have hc₀_pos : 0 < c₀_d := half_pos (hpos ζ₀ hζ₀)
    have hopen : IsOpen {z : ℂ | c₀_d < ‖det (values (V q.1) z) (values (V q.2) z)‖} :=
      isOpen_lt continuous_const (hdet_cont q.1 q.2).norm
    have hsub : T ⊆ {z : ℂ | c₀_d < ‖det (values (V q.1) z) (values (V q.2) z)‖} := fun ζ hζ =>
      lt_of_lt_of_le (half_lt_self (hpos ζ₀ hζ₀)) (hmin hζ)
    obtain ⟨δ, hδ, hδ_sub⟩ := hT_comp.exists_thickening_subset_open hopen hsub
    refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num), c₀_d, hc₀_pos, fun z h1 h2 => ?_⟩
    have h1' : 1 - δ / 2 ≤ ‖z‖ := by linarith [min_le_left (δ / 2) (1 / 2)]
    have h2' : ‖z‖ ≤ 1 + δ / 2 := by linarith [min_le_left (δ / 2) (1 / 2)]
    have hz_pos : 0 < ‖z‖ := by linarith [min_le_right (δ / 2) (1 / 2)]
    let ζ : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hζ_T : ζ ∈ T := mem_sphere_zero_iff_norm.mpr (by
      dsimp only [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne'])
    have hd : dist z ζ < δ := by
      rw [dist_eq_norm, show z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ by
        dsimp only [ζ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne'],
        norm_mul, mem_sphere_zero_iff_norm.mp hζ_T, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (hδ_sub (mem_thickening_iff.mpr ⟨ζ, hζ_T, hd⟩)).le
  let d_raw : Fin p × Fin p → ℝ := fun q => if hq : q.1 ≠ q.2 then (hloc q hq).choose else 1
  let c_raw : Fin p × Fin p → ℝ := fun q => if hq : q.1 ≠ q.2 then (hloc q hq).choose_spec.2.choose else 1
  let pairs := Finset.univ.filter (fun q : Fin p × Fin p => q.1 ≠ q.2)
  let d_sep : ℝ := min (1 / 2) ((pairs.image d_raw).min' (hS_ne.image _))
  let c_det : ℝ := (pairs.image c_raw).min' (hS_ne.image _)
  have hd_sep : 0 < d_sep := lt_min (by norm_num) (by
    rw [Finset.lt_min'_iff]; intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    simpa [d_raw, hne] using (hloc q hne).choose_spec.1)
  have hc_det : 0 < c_det := by
    rw [Finset.lt_min'_iff]; intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    simpa [c_raw, hne] using (hloc q hne).choose_spec.2.choose_spec.1
  have hdet_bd : ∀ z : ℂ, 1 - d_sep ≤ ‖z‖ → ‖z‖ ≤ 1 + d_sep →
      ∀ i j : Fin p, i ≠ j → c_det ≤ ‖det (values (V i) z) (values (V j) z)‖ := fun z h1 h2 i j hij => by
    have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hd_le : d_sep ≤ d_raw (i, j) := (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))
    have hc_le : c_det ≤ c_raw (i, j) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    simp only [d_raw, c_raw, dif_pos hij] at hd_le hc_le
    exact hc_le.trans ((hloc (i, j) hij).choose_spec.2.choose_spec.2 z (by linarith) (by linarith))
  let K_sep : Set ℂ := {z : ℂ | 1 - d_sep ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d_sep}
  have hK_comp : IsCompact K_sep :=
    (isCompact_closedBall (0 : ℂ) (1 + d_sep)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hrow_ex : ∀ i : Fin p, ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K_sep, ‖values (V i) z‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (values_diff (V i)).continuous.continuousOn
    exact ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right M 1), fun z hz => (hM z hz).trans (le_max_left M 1)⟩
  obtain ⟨Mc0, hMc0⟩ := hK_comp.exists_bound_of_continuousOn (values_diff c₀).continuous.continuousOn
  let M_c0 : ℝ := max Mc0 1
  have hMc0_pos : 0 < M_c0 := lt_of_lt_of_le one_pos (le_max_right Mc0 1)
  let rowB : Fin p → ℝ := fun i => (hrow_ex i).choose
  have hne_row : (Finset.univ.image rowB).Nonempty :=
    ⟨rowB i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
  let M_row : ℝ := (Finset.univ.image rowB).max' hne_row
  have hM_row_pos : 0 < M_row := lt_of_lt_of_le (hrow_ex i₀).choose_spec.1
    (Finset.le_max' (Finset.univ.image rowB) (rowB i₀) (Finset.mem_image_of_mem rowB (Finset.mem_univ i₀)))
  let M_punc : ℝ := 2 * M_row * M_c0 / c_det
  refine ⟨d_sep, c_det, M_punc, M_row, hd_sep, min_le_left _ _, hc_det, by positivity, hM_row_pos,
    fun z h1 h2 => ⟨hdet_bd z h1 h2, fun i hi => ?_, fun i => ?_⟩⟩
  · have hri : ‖values (V i) z‖ ≤ M_row :=
      ((hrow_ex i).choose_spec.2 z ⟨h1, h2⟩).trans
        (Finset.le_max' (Finset.univ.image rowB) (rowB i) (Finset.mem_image_of_mem rowB (Finset.mem_univ i)))
    have hc0_b : ‖values c₀ z‖ ≤ M_c0 := (hMc0 z ⟨h1, h2⟩).trans (le_max_left Mc0 1)
    unfold puncture cCol vRow rows
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero, hc z,
      inv_one, one_smul, norm_div, norm_neg]
    have hprod_bd : ‖product (values (V i) z) (values c₀ z)‖ ≤ 2 * M_row * M_c0 := by
      unfold product
      have h1a : ‖(values (V i) z).1‖ ≤ M_row := (le_max_left _ _).trans hri
      have h1b : ‖(values (V i) z).2‖ ≤ M_row := (le_max_right _ _).trans hri
      have h2a : ‖(values c₀ z).1‖ ≤ M_c0 := (le_max_left _ _).trans hc0_b
      have h2b : ‖(values c₀ z).2‖ ≤ M_c0 := (le_max_right _ _).trans hc0_b
      calc ‖(values (V i) z).1 * (values c₀ z).1 + (values (V i) z).2 * (values c₀ z).2‖
          ≤ ‖(values (V i) z).1 * (values c₀ z).1‖ + ‖(values (V i) z).2 * (values c₀ z).2‖ := norm_add_le _ _
        _ = ‖(values (V i) z).1‖ * ‖(values c₀ z).1‖ + ‖(values (V i) z).2‖ * ‖(values c₀ z).2‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ M_row * M_c0 + M_row * M_c0 :=
            add_le_add (mul_le_mul h1a h2a (norm_nonneg _) hM_row_pos.le)
              (mul_le_mul h1b h2b (norm_nonneg _) hM_row_pos.le)
        _ = 2 * M_row * M_c0 := by ring
    exact div_le_div₀ (by positivity) hprod_bd hc_det (hdet_bd z h1 h2 i₀ i hi.symm)
  · exact ((hrow_ex i).choose_spec.2 z ⟨h1, h2⟩).trans
      (Finset.le_max' (Finset.univ.image rowB) (rowB i) (Finset.mem_image_of_mem rowB (Finset.mem_univ i)))

/-! ### 3. Deformed solution bundle and Proposition 8.3 (eqs. 8.8–8.9) -/

/-- Output data of Proposition 8.3: a real holomorphic solution `c₁ + b₁ f_*` on an open
conjugation-symmetric neighborhood of `{s e^{it} | 0 ≤ s ≤ (1 - η) + β B(t)}` satisfying
eq. (8.8) on the ENTIRE closed collar `[1 - η, (1 - η) + β B(t)]`. -/
structure DeformSolution {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A) (η : ℝ) (W : WidthData A P η) (τ : ℝ)
    (PD : PhaseData A P η W τ) (β C_88 : ℝ) where
  Ω_sol : Set ℂ
  f_star : ℂ → ℂ
  hΩ_open : IsOpen Ω_sol
  hΩ_conj : ∀ z ∈ Ω_sol, conj z ∈ Ω_sol
  hΩ_collar : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) ((1 - η) + β * herglotzB W (W.t_phi PD.ϕ_star) t),
    (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Ω_sol
  hf_diff : DifferentiableOn ℂ f_star Ω_sol
  hf_real : ∀ z ∈ Ω_sol, f_star (conj z) = conj (f_star z)
  havoid : ∀ z ∈ Ω_sol, ∀ i : Fin p, i ≠ i₀ →
    product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0) ≠ 0
  h88 : ∀ t : ℝ, ∀ s ∈ Icc (1 - η) ((1 - η) + β * herglotzB W (W.t_phi PD.ϕ_star) t),
    let z := (s : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    ‖f_star z‖ + ∑ i ∈ Finset.univ.erase i₀,
      ‖product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0)‖⁻¹ ≤
    Real.exp (C_88 * herglotzH W (W.t_phi PD.ϕ_star) t)

/-- **Step 2 of Proposition 8.3 (eq. 8.9)**: on the collar `η - β B(t) ≤ d ≤ d₀`, the
corrected lift `w_star z` lies in `C.G z 0 = F_z '' U` with depth `1 - ‖x‖ ≍ S = d + (β + τ) B(t)`
and displacement `‖x - ξ‖ ≲ S`. Uses `InverseBranch.motion_diff_linear_error` and
connectedness of the segment `[F_z x₀, w_star z]` (zero Brouwer, zero `rpow`). -/
private theorem collar_depth_via_linear_error {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    {M_w1 M_w2 d_w : ℝ} (hM_w1 : 0 < M_w1) (hM_w2 : 0 < M_w2) (hd_w : 0 < d_w)
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    (hw_d1 : ∀ ζ ∈ T, ‖deriv w_ext ζ‖ ≤ M_w1)
    (hw_tay : ∀ ζ ∈ T, ∀ z : ℂ, ‖z - ζ‖ ≤ d_w →
      ‖w_ext z - w_ext ζ - deriv w_ext ζ * (z - ζ)‖ ≤ M_w2 * ‖z - ζ‖ ^ 2)
    {τ β C_P C_corr C_B d₀ η S_max : ℝ}
    (hτ : 0 < τ) (hτ_le_one : τ ≤ 1)
    (hβ : 0 < β) (hβ_le : β ≤ τ) (hβ_abs : 2 * A.C_65 * β ≤ τ / 2)
    (hC_P : 0 < C_P) (hC_corr : 0 < C_corr) (hC_B : 0 < C_B)
    (hη : 0 < η) (hsqrt_η : Real.sqrt η ≤ A.δ_ang)
    (hd₀_pos : 0 < d₀) (hd₀_half : d₀ ≤ 1 / 2) (hd₀_dw : d₀ ≤ d_w)
    (hd₀_s2 : 2 * S_max ≤ A.s₂ / 4)
    (hS_max_def : d₀ + (β + τ) * (C_B * η ^ ((3 : ℝ) / 4)) ≤ S_max)
    (hS_max_le1 : S_max ≤ 1)
    (hβB_half : β * (C_B * η ^ ((3 : ℝ) / 4)) ≤ 1 / 2)
    (hβB_dw : β * (C_B * η ^ ((3 : ℝ) / 4)) ≤ d_w)
    (hS_small_re :
      let c_min := min (1 / 2 : ℝ) (A.c_65 / 2)
      let C_e := 2 * (8 + C_P) ^ 2 + C_P
      let C_f := 16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂
      let C_w := M_w2
      let C_err := C_w + C_f + C_e + (M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e + C_w * 8 + C_f * 8 + 8 * M_w1
      C_err * S_max + (M_w1 * C_P + C_P + C_corr) * τ ≤ c_min / 2)
    (hS_small_lin :
      let c_min := min (1 / 2 : ℝ) (A.c_65 / 2)
      let C_1 := max (8 : ℝ) (2 * A.C_65) + c_min / 2
      let M_lin := 4 * Real.sqrt (2 * A.K₂) / A.s₂
      2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max < c_min / 8 ∧
      2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max ≤ 1 / 2)
    (hS_c1 : max (8 : ℝ) (2 * A.C_65) * S_max ≤ 1)
    (hu_e_le1 : (8 + C_P) * S_max ≤ 1)
    {t d : ℝ} {B_t ϕ_t : ℝ} {P_ζ P_z w_star_z : ℂ}
    {ζ_m : ℂ} (hζ_m : ζ_m ∈ A.centers) {θ : ℝ} (hθ : θ ∈ Icc (-A.r_arc) A.r_arc)
    (hζ_eq : ζ_m * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (t : ℂ)))
    (hB_lo : η ≤ B_t) (hB_hi : B_t ≤ C_B * η ^ ((3 : ℝ) / 4))
    (hϕ_bd : |ϕ_t| ≤ Real.sqrt η)
    (hP_re_lo : τ * B_t ≤ P_ζ.re) (hP_re_hi : P_ζ.re ≤ 8 * τ * B_t)
    (hP_im : P_ζ.im = ϕ_t)
    (hP_diff : ‖P_z - P_ζ‖ ≤ C_P * τ * |d|)
    (hcorr : ‖w_star_z - w_ext (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (-P_z)‖ ≤
      C_corr * τ * η)
    (hd_lo : η - β * B_t ≤ d) (hd_hi : d ≤ d₀)
    (hG_eq : C.G (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) 0 =
      A.F_rc ζ_m θ (angleParam (angleOf (Complex.exp (Complex.I * (t : ℂ)))
        (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) '' U)
    (hG_open : IsOpen (C.G (((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) 0)) :
    let ζ := Complex.exp (Complex.I * (t : ℂ))
    let z := ((1 - d : ℝ) : ℂ) * ζ
    let ξ := Complex.exp (-Complex.I * (ϕ_t : ℂ)) * w_ext ζ
    let S := d + (β + τ) * B_t
    let c_min := min (1 / 2 : ℝ) (A.c_65 / 2)
    let C_1 := max (8 : ℝ) (2 * A.C_65) + c_min / 2
    ∃ x ∈ U,
      A.F_rc ζ_m θ (angleParam (angleOf ζ z)) x = w_star_z ∧
      (3 * c_min / 16) * S ≤ 1 - ‖x‖ ∧
      1 - ‖x‖ ≤ (C_1 + c_min / 4) * S ∧
      ‖x - ξ‖ ≤ (C_1 + c_min / 4) * S := by
  intro ζ z ξ S c_min C_1
  have hD_ge_η : η ≤ d + β * B_t := by linarith
  have hD_pos : 0 < d + β * B_t := hη.trans_le hD_ge_η
  have hB_pos : 0 < B_t := hη.trans_le hB_lo
  have hS_pos : 0 < S := by dsimp only [S]; linarith [mul_pos hτ hB_pos]
  have hS_le : S ≤ S_max := by
    dsimp only [S]
    have h1 : β * B_t + τ * B_t = (β + τ) * B_t := by ring
    have h2 : (β + τ) * B_t ≤ (β + τ) * (C_B * η ^ ((3 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hB_hi (by linarith)
    linarith [hd_hi, hS_max_def]
  have hS_le1 : S ≤ 1 := hS_le.trans hS_max_le1
  have hτB_le_S : τ * B_t ≤ S := by dsimp only [S]; linarith
  have hd_abs_le_S : |d| ≤ S := by
    have hlo' : -S ≤ d := by
      dsimp only [S]
      have htb : 0 ≤ (τ - β) * B_t := mul_nonneg (sub_nonneg.mpr hβ_le) hB_pos.le
      linarith only [hd_lo, hη, htb]
    have hhi' : d ≤ S := by
      dsimp only [S]
      linarith only [mul_nonneg hβ.le hB_pos.le, mul_nonneg hτ.le hB_pos.le]
    exact abs_le.mpr ⟨hlo', hhi'⟩
  have hd_abs_half : |d| ≤ 1 / 2 := by
    have hB_le_half : β * B_t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hB_hi hβ.le).trans hβB_half
    exact abs_le.mpr ⟨by linarith [hd_lo, hη, hB_le_half], by linarith [hd_hi, hd₀_half]⟩
  have hd_abs_dw : |d| ≤ d_w := by
    have hB_le_dw : β * B_t ≤ d_w :=
      (mul_le_mul_of_nonneg_left hB_hi hβ.le).trans hβB_dw
    exact abs_le.mpr ⟨by linarith [hd_lo, hη, hB_le_dw], by linarith [hd_hi, hd₀_dw]⟩
  have hζ_T : ζ ∈ T := exp_I_mul_mem_T t
  have hζ_n : ‖ζ‖ = 1 := norm_exp_I_mul t
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_n]; norm_num)
  have h1md : 0 < 1 - d := by linarith [(abs_le.mp hd_abs_half).2]
  have hξ_T : ξ ∈ T := mem_sphere_zero_iff_norm.mpr (by
    dsimp only [ξ]; rw [norm_mul, mem_sphere_zero_iff_norm.mp (hw_T ζ hζ_T), mul_one,
      show -Complex.I * (ϕ_t : ℂ) = ((-ϕ_t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])
  have hξ_n : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ_T
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_n]; norm_num)
  have hξ_E : ξ ∈ E := sphere_subset_closedBall hξ_T
  have hwζ_n : ‖w_ext ζ‖ = 1 := mem_sphere_zero_iff_norm.mp (hw_T ζ hζ_T)
  have hwζ_ne : w_ext ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hwζ_n]; norm_num)
  have hξ_dist : ‖ξ - w_ext ζ‖ ≤ A.δ_ang := by
    have h1 : ‖ξ - w_ext ζ‖ ≤ |ϕ_t| := by
      dsimp only [ξ]
      rw [show Complex.exp (-Complex.I * (ϕ_t : ℂ)) * w_ext ζ - w_ext ζ =
        (Complex.exp (((-ϕ_t : ℝ) : ℂ) * Complex.I) - 1) * w_ext ζ by push_cast; ring,
        norm_mul, hwζ_n, mul_one]
      have hcd := circDist_le_abs (-ϕ_t) 0
      dsimp only [circDist] at hcd
      rw [show Complex.I * ((-ϕ_t : ℝ) : ℂ) = ((-ϕ_t : ℝ) : ℂ) * Complex.I by ring,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, abs_neg] at hcd
      exact hcd
    exact h1.trans (hϕ_bd.trans hsqrt_η)
  have hq_im_w : (ζ * deriv w_ext ζ / w_ext ζ).im = 0 := by
    have h65 := A.h65 ζ_m hζ_m θ hθ; rw [hζ_eq] at h65
    have hF_im := angleDeriv_im_eq_zero (A.hF_rc ζ_m hζ_m θ hθ) (hw_T ζ hζ_T)
    have h1 := h65.1; rw [Complex.add_im, hF_im, add_zero] at h1; exact h1
  have hq_im_F : (Complex.I * angleDeriv (A.F_rc ζ_m θ) 0 ξ / ξ).im = 0 :=
    angleDeriv_im_eq_zero (A.hF_rc ζ_m hζ_m θ hθ) hξ_T
  let q_ξ : ℂ := ζ * deriv w_ext ζ / w_ext ζ + Complex.I * angleDeriv (A.F_rc ζ_m θ) 0 ξ / ξ
  have hq_im : q_ξ.im = 0 := by dsimp only [q_ξ]; rw [Complex.add_im, hq_im_w, hq_im_F, add_zero]
  have hq_bds : A.c_65 / 2 ≤ q_ξ.re ∧ q_ξ.re ≤ 2 * A.C_65 := by
    have h := A.h65_perturb ζ_m hζ_m θ hθ ξ hξ_T (by rwa [hζ_eq]); rwa [hζ_eq] at h
  have hq_eq : q_ξ = (q_ξ.re : ℂ) := Complex.ext rfl hq_im
  -- Bound `t_z = angleParam (angleOf ζ z)`.
  let t_z : Param p := angleParam (angleOf ζ z)
  have hτ_eq : angleOf ζ z = -Complex.I * (Real.log (1 - d) : ℂ) := by
    dsimp only [angleOf, z]; rw [mul_div_cancel_right₀ _ hζ_ne, Complex.ofReal_log h1md.le]
  have hlog_err := abs_log_one_sub_add_le hd_abs_half
  have hτ_norm : ‖angleOf ζ z‖ ≤ 2 * |d| := by
    rw [hτ_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hl := abs_le.mp hlog_err
    have hsq : d ^ 2 ≤ |d| / 2 := by
      have h1 : d ^ 2 = |d| * |d| := by rw [← sq, sq_abs]
      nlinarith [abs_nonneg d, hd_abs_half]
    rw [abs_le]; constructor <;> linarith [le_abs_self d, neg_le_abs d]
  have htz_norm : ‖t_z‖ ≤ 2 * S := by
    rw [norm_angleParam]; exact hτ_norm.trans (mul_le_mul_of_nonneg_left hd_abs_le_S (by norm_num))
  have htz_s4 : ‖t_z‖ ≤ A.s₂ / 4 := by linarith [hd₀_s2, hS_le]
  have htz_s2 : ‖t_z‖ ≤ A.s₂ / 2 := by linarith [htz_s4, A.hs₂]
  have hlog_diff : ‖angleOf ζ z - Complex.I * (d : ℂ)‖ ≤ 2 * d ^ 2 := by
    rw [hτ_eq, show -Complex.I * (Real.log (1 - d) : ℂ) - Complex.I * (d : ℂ) =
      -Complex.I * (((Real.log (1 - d) + d) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hlog_err
  -- Taylor expansion (eq. 8.9) for `(w_star_z - F_z ξ) / ξ`.
  let F_z : ℂ → ℂ := A.F_rc ζ_m θ t_z
  have hF_rc := A.hF_rc ζ_m hζ_m θ hθ
  have hF_K2 : 0 < A.K₂ := by linarith [A.hK₂]
  let w_rat : ℂ := w_ext z / w_ext ζ
  let e_rat : ℂ := Complex.exp (-P_z) / Complex.exp (-Complex.I * (ϕ_t : ℂ))
  let f_rat : ℂ := F_z ξ / ξ
  let α_w : ℂ := ζ * deriv w_ext ζ / w_ext ζ
  let α_f : ℂ := Complex.I * angleDeriv (A.F_rc ζ_m θ) 0 ξ / ξ
  let δ_w : ℂ := w_rat - (1 - (d : ℂ) * α_w)
  let δ_e : ℂ := e_rat - (1 - (P_ζ.re : ℂ))
  let δ_f : ℂ := f_rat - (1 + (d : ℂ) * α_f)
  have hz_sub : z - ζ = -(d : ℂ) * ζ := by dsimp only [z]; push_cast; ring
  have hαw_bd : ‖α_w‖ ≤ M_w1 := by
    dsimp only [α_w]; rw [norm_div, norm_mul, hζ_n, one_mul, hwζ_n, div_one]; exact hw_d1 ζ hζ_T
  have hδw_bd : ‖δ_w‖ ≤ M_w2 * S ^ 2 := by
    have ht := hw_tay ζ hζ_T z (by
      rw [hz_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hζ_n, mul_one]; exact hd_abs_dw)
    have hmul : δ_w = (w_ext z - w_ext ζ - deriv w_ext ζ * (z - ζ)) / w_ext ζ := by
      dsimp only [δ_w, w_rat, α_w]; rw [hz_sub]; field_simp [hwζ_ne]; ring
    rw [hmul, norm_div, hwζ_n, div_one]
    have ht_eq : ‖z - ζ‖ = |d| := by
      rw [hz_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hζ_n, mul_one]
    rw [ht_eq, sq_abs] at ht
    have hdsq : d ^ 2 ≤ S ^ 2 := by
      have : |d| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hd_abs_le_S 2
      rwa [sq_abs] at this
    exact ht.trans (mul_le_mul_of_nonneg_left hdsq hM_w2.le)
  have hdw_sub1 : ‖w_rat - 1‖ ≤ (M_w1 + M_w2) * S := by
    have heq : w_rat - 1 = -(d : ℂ) * α_w + δ_w := by dsimp only [δ_w]; ring
    rw [heq]
    have h1 : ‖-(d : ℂ) * α_w‖ = |d| * ‖α_w‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |d| * ‖α_w‖ ≤ S * M_w1 := mul_le_mul hd_abs_le_S hαw_bd (norm_nonneg _) hS_pos.le
    have h3 : S ^ 2 ≤ S := by
      have := mul_le_mul_of_nonneg_left hS_le1 hS_pos.le; linarith
    have h4 : M_w2 * S ^ 2 ≤ M_w2 * S := mul_le_mul_of_nonneg_left h3 hM_w2.le
    calc ‖-(d : ℂ) * α_w + δ_w‖ ≤ ‖-(d : ℂ) * α_w‖ + ‖δ_w‖ := norm_add_le _ _
      _ = |d| * ‖α_w‖ + ‖δ_w‖ := by rw [h1]
      _ ≤ S * M_w1 + M_w2 * S ^ 2 := add_le_add h2 hδw_bd
      _ ≤ (M_w1 + M_w2) * S := by linarith
  have he_eq : e_rat = Complex.exp (-((P_ζ.re : ℂ) + (P_z - P_ζ))) := by
    dsimp only [e_rat]; rw [← Complex.exp_sub]; congr 1
    have hPζ_split : P_ζ - (P_ζ.re : ℂ) = Complex.I * (ϕ_t : ℂ) := by
      rw [← hP_im]
      exact sub_eq_iff_eq_add'.mpr ((Complex.re_add_im P_ζ).symm.trans (by ring))
    linear_combination -hPζ_split
  let u_e : ℂ := (P_ζ.re : ℂ) + (P_z - P_ζ)
  have hPζ_re_nn : 0 ≤ P_ζ.re := (mul_pos hτ hB_pos).le.trans hP_re_lo
  have hPζ_re_S : P_ζ.re ≤ 8 * S := by linarith [hP_re_hi, hτB_le_S]
  have hu_e_bd : ‖u_e‖ ≤ (8 + C_P) * S := by
    have htd : τ * |d| ≤ S := by
      calc τ * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right hτ_le_one (abs_nonneg d)
        _ = |d| := one_mul _
        _ ≤ S := hd_abs_le_S
    have hCP_td : C_P * τ * |d| ≤ C_P * S := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htd hC_P.le
    calc ‖u_e‖ ≤ ‖(P_ζ.re : ℂ)‖ + ‖P_z - P_ζ‖ := norm_add_le _ _
      _ = P_ζ.re + ‖P_z - P_ζ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hPζ_re_nn]
      _ ≤ 8 * S + C_P * τ * |d| := add_le_add hPζ_re_S hP_diff
      _ ≤ 8 * S + C_P * S := by linarith
      _ = (8 + C_P) * S := by ring
  have hδe_bd : ‖δ_e‖ ≤ 2 * (8 + C_P) ^ 2 * S ^ 2 + C_P * τ * S := by
    have he1 : δ_e = (Complex.exp (-u_e) - (1 - u_e)) - (P_z - P_ζ) := by
      dsimp only [δ_e, u_e]; rw [he_eq]; ring
    rw [he1]
    have hu1 : ‖u_e‖ ≤ 1 :=
      hu_e_bd.trans ((mul_le_mul_of_nonneg_left hS_le (by linarith only [hC_P])).trans hu_e_le1)
    have h1 := norm_exp_neg_sub_linear_le hu1
    have h2 : 2 * ‖u_e‖ ^ 2 ≤ 2 * (8 + C_P) ^ 2 * S ^ 2 := by
      have hsq : ‖u_e‖ ^ 2 ≤ ((8 + C_P) * S) ^ 2 := pow_le_pow_left₀ (norm_nonneg u_e) hu_e_bd 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hmul, show ((8 + C_P) * S) ^ 2 = (8 + C_P) ^ 2 * S ^ 2 by ring]
    have h3 : ‖P_z - P_ζ‖ ≤ C_P * τ * S :=
      hP_diff.trans (mul_le_mul_of_nonneg_left hd_abs_le_S (mul_nonneg hC_P.le hτ.le))
    exact (norm_sub_le _ _).trans (add_le_add (h1.trans h2) h3)
  have hδf_bd : ‖δ_f‖ ≤ (16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂) * S ^ 2 := by
    have h1 := (angleDeriv_props hF_rc).2.2.1 0 (mem_closedBall_self (half_pos A.hs₂).le) ξ hξ_E
      (angleOf ζ z) (by linarith only [norm_angleParam (p := p) (angleOf ζ z), htz_s4])
    rw [zero_add, hF_rc.base ξ hξ_E] at h1
    have h2 := (angleDeriv_props hF_rc).2.1 0 (mem_closedBall_self (half_pos A.hs₂).le) ξ hξ_E
    have hmul : δ_f = ((F_z ξ - ξ - angleDeriv (A.F_rc ζ_m θ) 0 ξ * angleOf ζ z) +
        angleDeriv (A.F_rc ζ_m θ) 0 ξ * (angleOf ζ z - Complex.I * (d : ℂ))) / ξ := by
      dsimp only [δ_f, f_rat, α_f]; field_simp [hξ_ne]; ring
    rw [hmul, norm_div, hξ_n, div_one]
    have hd_sq : d ^ 2 ≤ S ^ 2 := by
      have : |d| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hd_abs_le_S 2
      rwa [sq_abs] at this
    calc _ ≤ ‖F_z ξ - ξ - angleDeriv (A.F_rc ζ_m θ) 0 ξ * angleOf ζ z‖ +
            ‖angleDeriv (A.F_rc ζ_m θ) 0 ξ‖ * ‖angleOf ζ z - Complex.I * (d : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le)
      _ ≤ (4 * A.K₂ / A.s₂ ^ 2) * (2 * |d|) ^ 2 + (A.K₂ / A.s₂) * (2 * d ^ 2) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hτ_norm 2)
            (div_nonneg (mul_nonneg (by norm_num) hF_K2.le) (sq_nonneg _))))
            (mul_le_mul h2 hlog_diff (norm_nonneg _) (div_nonneg hF_K2.le A.hs₂.le))
      _ = (16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂) * d ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂) * S ^ 2 :=
          mul_le_mul_of_nonneg_left hd_sq (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hF_K2.le) (sq_nonneg _))
            (div_nonneg (mul_nonneg (by norm_num) hF_K2.le) A.hs₂.le))
  -- Combine product `w_rat * e_rat - f_rat` and correction term.
  let main_re : ℝ := -P_ζ.re - q_ξ.re * d
  let err_tot : ℂ := (w_star_z - F_z ξ) / ξ - (main_re : ℂ)
  have hmain_eq : (main_re : ℂ) = -(P_ζ.re : ℂ) - (d : ℂ) * q_ξ := by
    rw [hq_eq]; dsimp only [main_re]; push_cast; ring
  have herr_id : err_tot =
      (w_star_z - w_ext z * Complex.exp (-P_z)) / ξ +
      (w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e) +
      δ_w + δ_e - δ_f := by
    have hwe : w_ext z * Complex.exp (-P_z) / ξ = w_rat * e_rat := by
      dsimp only [w_rat, e_rat, ξ]; field_simp [hwζ_ne, hξ_ne, Complex.exp_ne_zero]
    dsimp only [err_tot]; rw [hmain_eq]
    have h1 : (w_star_z - F_z ξ) / ξ =
        (w_star_z - w_ext z * Complex.exp (-P_z)) / ξ + (w_rat * e_rat - f_rat) := by
      rw [← hwe]; dsimp only [f_rat]; field_simp [hξ_ne]; ring
    rw [h1]
    have hdw_eq : w_rat = 1 - (d : ℂ) * α_w + δ_w := by dsimp only [δ_w]; ring
    have hde_eq : e_rat = 1 - (P_ζ.re : ℂ) + δ_e := by dsimp only [δ_e]; ring
    have hdf_eq : f_rat = 1 + (d : ℂ) * α_f + δ_f := by dsimp only [δ_f]; ring
    have hq_sp : q_ξ = α_w + α_f := rfl
    rw [hq_sp, hdw_eq, hde_eq, hdf_eq]
    ring
  have herr_bd : ‖err_tot‖ ≤ (c_min / 2) * S := by
    rw [herr_id]
    let C_e : ℝ := 2 * (8 + C_P) ^ 2 + C_P
    let C_f : ℝ := 16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂
    have h1 : ‖(w_star_z - w_ext z * Complex.exp (-P_z)) / ξ‖ ≤ C_corr * τ * S := by
      rw [norm_div, hξ_n, div_one]
      have hη_S : η ≤ S := hD_ge_η.trans (by dsimp only [S]; linarith only [mul_pos hτ hB_pos])
      exact hcorr.trans (mul_le_mul_of_nonneg_left hη_S (mul_nonneg hC_corr.le hτ.le))
    have h2 : ‖(w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e)‖ ≤
        ((M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e) * S ^ 2 := by
      rw [norm_mul]
      have hde_s : ‖δ_e‖ ≤ C_e * S := by
        have hS2 : S ^ 2 ≤ S := by have := mul_le_mul_of_nonneg_left hS_le1 hS_pos.le; linarith only [this]
        have hτS : C_P * τ * S ≤ C_P * S := by
          have := mul_le_mul_of_nonneg_right hτ_le_one hS_pos.le
          have := mul_le_mul_of_nonneg_left this hC_P.le
          linarith only [this]
        have hsqS : 2 * (8 + C_P) ^ 2 * S ^ 2 ≤ 2 * (8 + C_P) ^ 2 * S :=
          mul_le_mul_of_nonneg_left hS2 (mul_nonneg (by norm_num) (sq_nonneg _))
        dsimp only [C_e]; linarith only [hδe_bd, hτS, hsqS]
      have hp_s : ‖-(P_ζ.re : ℂ) + δ_e‖ ≤ (8 + C_e) * S := by
        calc _ ≤ ‖(P_ζ.re : ℂ)‖ + ‖δ_e‖ := (norm_add_le _ _).trans (by rw [norm_neg])
          _ = P_ζ.re + ‖δ_e‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hPζ_re_nn]
          _ ≤ 8 * S + C_e * S := add_le_add hPζ_re_S hde_s
          _ = (8 + C_e) * S := by ring
      have hCe_nn : 0 ≤ C_e := by dsimp only [C_e]; linarith only [sq_nonneg (8 + C_P), hC_P]
      have hprod := mul_le_mul hdw_sub1 hp_s (norm_nonneg _)
        (mul_nonneg (add_nonneg hM_w1.le hM_w2.le) hS_pos.le)
      have h8_le : (M_w1 + M_w2) * 8 ≤ (M_w1 + M_w2) * (8 + C_P) :=
        mul_le_mul_of_nonneg_left (by linarith only [hC_P]) (by linarith only [hM_w1, hM_w2])
      have heq_mul : (M_w1 + M_w2) * S * ((8 + C_e) * S) = ((M_w1 + M_w2) * 8 + (M_w1 + M_w2) * C_e) * S ^ 2 := by ring
      rw [heq_mul] at hprod
      exact hprod.trans (mul_le_mul_of_nonneg_right (by linarith only [h8_le]) (sq_nonneg S))
    have h4 : ‖δ_w‖ ≤ M_w2 * S ^ 2 := hδw_bd
    have h5 : ‖δ_e‖ ≤ 2 * (8 + C_P) ^ 2 * S ^ 2 + C_P * τ * S := hδe_bd
    have h6 : ‖δ_f‖ ≤ C_f * S ^ 2 := hδf_bd
    have htri : ‖(w_star_z - w_ext z * Complex.exp (-P_z)) / ξ +
        (w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e) + δ_w + δ_e - δ_f‖ ≤
        ‖(w_star_z - w_ext z * Complex.exp (-P_z)) / ξ‖ +
        ‖(w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e)‖ +
        ‖δ_w‖ + ‖δ_e‖ + ‖δ_f‖ := by
      have a := norm_sub_le ((w_star_z - w_ext z * Complex.exp (-P_z)) / ξ +
        (w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e) + δ_w + δ_e) δ_f
      have b := norm_add_le ((w_star_z - w_ext z * Complex.exp (-P_z)) / ξ +
        (w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e) + δ_w) δ_e
      have c := norm_add_le ((w_star_z - w_ext z * Complex.exp (-P_z)) / ξ +
        (w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e)) δ_w
      have e := norm_add_le ((w_star_z - w_ext z * Complex.exp (-P_z)) / ξ)
        ((w_rat - 1) * (-(P_ζ.re : ℂ) + δ_e))
      linarith only [a, b, c, e]
    have hsum_le : C_corr * τ * S + ((M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e) * S ^ 2 +
        M_w2 * S ^ 2 + (2 * (8 + C_P) ^ 2 * S ^ 2 + C_P * τ * S) + C_f * S ^ 2 ≤
        (c_min / 2) * S := by
      have hss : S ^ 2 ≤ S_max * S := by
        have := mul_le_mul_of_nonneg_right hS_le hS_pos.le
        simpa only [sq] using this
      have hK2_p : 0 < A.K₂ := by linarith only [A.hK₂]
      have hCe_nn : 0 ≤ C_e := by dsimp only [C_e]; linarith only [sq_nonneg (8 + C_P), hC_P]
      have hCf_nn : 0 ≤ C_f := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hK2_p.le) (sq_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num) hK2_p.le) A.hs₂.le)
      have h2cp : 2 * (8 + C_P) ^ 2 ≤ C_e := by dsimp only [C_e]; linarith only [hC_P]
      let C_err : ℝ := M_w2 + C_f + C_e + (M_w1 + M_w2) * (8 + C_P) +
        (M_w1 + M_w2) * C_e + M_w2 * 8 + C_f * 8 + 8 * M_w1
      have hsq_coeff : (M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e + M_w2 +
          2 * (8 + C_P) ^ 2 + C_f ≤ C_err := by
        dsimp only [C_err]; linarith only [h2cp, hM_w1, hM_w2, hCf_nn]
      have hCerr_nn : 0 ≤ C_err := by
        dsimp only [C_err]
        have h1' : 0 ≤ (M_w1 + M_w2) * (8 + C_P) := mul_nonneg (by linarith only [hM_w1, hM_w2]) (by linarith only [hC_P])
        have h2' : 0 ≤ (M_w1 + M_w2) * C_e := mul_nonneg (by linarith only [hM_w1, hM_w2]) hCe_nn
        linarith only [hM_w1, hM_w2, hCe_nn, hCf_nn, h1', h2']
      have hstep1 : ((M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e + M_w2 +
          2 * (8 + C_P) ^ 2 + C_f) * S ^ 2 ≤ C_err * (S_max * S) :=
        (mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg S)).trans
          (mul_le_mul_of_nonneg_left hss hCerr_nn)
      have hstep2 : (C_err * S_max + (M_w1 * C_P + C_P + C_corr) * τ) * S ≤ (c_min / 2) * S :=
        mul_le_mul_of_nonneg_right hS_small_re hS_pos.le
      have hτ_extra : (C_corr + C_P) * τ * S ≤ (M_w1 * C_P + C_P + C_corr) * τ * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [mul_pos hM_w1 hC_P]) hτ.le) hS_pos.le
      linarith only [hstep1, hstep2, hτ_extra]
    linarith only [htri, h1, h2, h4, h5, h6, hsum_le]
  -- Bounds on `main_re`: `-max(8, 2 C_65) * S ≤ main_re ≤ -c_min * S`.
  have hmain_hi : main_re ≤ -c_min * S := by
    dsimp only [main_re]
    have h1 : q_ξ.re * d = q_ξ.re * (d + β * B_t) - q_ξ.re * β * B_t := by ring
    have h2 : (1 / 2 : ℝ) * (τ * B_t) ≤ P_ζ.re - q_ξ.re * β * B_t := by
      have hqβ : q_ξ.re * β ≤ 2 * A.C_65 * β := mul_le_mul_of_nonneg_right hq_bds.2 hβ.le
      have hqβB : q_ξ.re * β * B_t ≤ (τ / 2) * B_t :=
        mul_le_mul_of_nonneg_right (hqβ.trans hβ_abs) hB_pos.le
      linarith only [hP_re_lo, hqβB]
    have h3 : (A.c_65 / 2) * (d + β * B_t) ≤ q_ξ.re * (d + β * B_t) :=
      mul_le_mul_of_nonneg_right hq_bds.1 hD_pos.le
    have hc1 : c_min * (τ * B_t) ≤ (1 / 2 : ℝ) * (τ * B_t) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hτ hB_pos).le
    have hc2 : c_min * (d + β * B_t) ≤ (A.c_65 / 2) * (d + β * B_t) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
    dsimp only [S]; linarith only [h1, h2, h3, hc1, hc2]
  have hmain_lo : -max (8 : ℝ) (2 * A.C_65) * S ≤ main_re := by
    dsimp only [main_re]
    have h1 : P_ζ.re ≤ 8 * (τ * B_t) := by linarith only [hP_re_hi]
    have hq_nn : 0 ≤ q_ξ.re := by linarith only [hq_bds.1, A.hc_65]
    have h2 : q_ξ.re * d ≤ 2 * A.C_65 * (d + β * B_t) :=
      (mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hβ.le hB_pos.le]) hq_nn).trans
        (mul_le_mul_of_nonneg_right hq_bds.2 hD_pos.le)
    have h3 : 8 * (τ * B_t) ≤ max (8 : ℝ) (2 * A.C_65) * (τ * B_t) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hτ hB_pos).le
    have h4 : 2 * A.C_65 * (d + β * B_t) ≤ max (8 : ℝ) (2 * A.C_65) * (d + β * B_t) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hD_pos.le
    dsimp only [S]; linarith only [h1, h2, h3, h4]
  -- Define `x₀ = ξ + (w_star_z - F_z ξ)`.
  let x₀ : ℂ := ξ + (w_star_z - F_z ξ)
  have hx0_sub : x₀ - ξ = (main_re : ℂ) * ξ + err_tot * ξ := by
    dsimp only [x₀, err_tot]; field_simp [hξ_ne]; ring
  have hc_min_pos : 0 < c_min := lt_min (by norm_num) (half_pos A.hc_65)
  have hx0_norm_hi : ‖x₀‖ ≤ 1 - (c_min / 2) * S := by
    have h1 : x₀ = ((1 + main_re : ℝ) : ℂ) * ξ + err_tot * ξ := by
      dsimp only [x₀]; rw [show (w_star_z - F_z ξ) = (main_re : ℂ) * ξ + err_tot * ξ by
        dsimp only [err_tot]; field_simp [hξ_ne]; ring]; push_cast; ring
    have h1mr_nn : 0 ≤ 1 + main_re := by
      have hs : max (8 : ℝ) (2 * A.C_65) * S ≤ max (8 : ℝ) (2 * A.C_65) * S_max :=
        mul_le_mul_of_nonneg_left hS_le (by linarith only [le_max_left (8 : ℝ) (2 * A.C_65)])
      linarith only [hmain_lo, hs, hS_c1]
    rw [h1]
    calc ‖((1 + main_re : ℝ) : ℂ) * ξ + err_tot * ξ‖
        ≤ ‖((1 + main_re : ℝ) : ℂ) * ξ‖ + ‖err_tot * ξ‖ := norm_add_le _ _
      _ = |1 + main_re| + ‖err_tot‖ := by
          rw [norm_mul _ ξ, norm_mul _ ξ, hξ_n, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ = 1 + main_re + ‖err_tot‖ := by rw [abs_of_nonneg h1mr_nn]
      _ ≤ 1 - (c_min / 2) * S := by linarith only [hmain_hi, herr_bd]
  have hx0_norm_lo : 1 - C_1 * S ≤ ‖x₀‖ := by
    have h1 : x₀ = ((1 + main_re : ℝ) : ℂ) * ξ + err_tot * ξ := by
      dsimp only [x₀]; rw [show (w_star_z - F_z ξ) = (main_re : ℂ) * ξ + err_tot * ξ by
        dsimp only [err_tot]; field_simp [hξ_ne]; ring]; push_cast; ring
    rw [h1]
    have htri := norm_sub_norm_le (((1 + main_re : ℝ) : ℂ) * ξ) (-(err_tot * ξ))
    rw [sub_neg_eq_add, norm_neg, norm_mul _ ξ, norm_mul _ ξ, hξ_n, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at htri
    have habs : 1 + main_re ≤ |1 + main_re| := le_abs_self _
    dsimp only [C_1]; linarith only [htri, habs, hmain_lo, herr_bd]
  have hx0_disp : ‖x₀ - ξ‖ ≤ C_1 * S := by
    rw [hx0_sub]
    calc ‖(main_re : ℂ) * ξ + err_tot * ξ‖
        ≤ |main_re| + ‖err_tot‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul _ ξ, norm_mul _ ξ, hξ_n, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ = -main_re + ‖err_tot‖ := by
          rw [abs_of_nonpos (by linarith only [hmain_hi, mul_pos hc_min_pos hS_pos])]
      _ ≤ C_1 * S := by dsimp only [C_1]; linarith only [hmain_lo, herr_bd]
  have hx0_U : x₀ ∈ U := mem_ball_zero_iff.mpr (by linarith only [hx0_norm_hi, mul_pos hc_min_pos hS_pos])
  have hx0_E : x₀ ∈ E := ball_subset_closedBall hx0_U
  -- Apply `motion_diff_linear_error` to `F_z`!
  let M_lin : ℝ := 4 * Real.sqrt (2 * A.K₂) / A.s₂
  have hM_lin_pos : 0 < M_lin := by have := A.hs₂; positivity
  have hFx0_err : ‖w_star_z - F_z x₀‖ < (c_min / 8) * S := by
    have hlin := motion_diff_linear_error hF_rc htz_s4 hx0_E hξ_E
    have hsub : w_star_z - F_z x₀ = -((F_z x₀ - F_z ξ) - (x₀ - ξ)) := by dsimp only [x₀]; ring
    rw [hsub, norm_neg]
    have h1 : M_lin * ‖t_z‖ * Real.sqrt ‖x₀ - ξ‖ ≤
        (2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max) * S := by
      have hsq : Real.sqrt ‖x₀ - ξ‖ ≤ Real.sqrt C_1 * Real.sqrt S := by
        calc Real.sqrt ‖x₀ - ξ‖ ≤ Real.sqrt (C_1 * S) := Real.sqrt_le_sqrt hx0_disp
          _ = Real.sqrt C_1 * Real.sqrt S := Real.sqrt_mul (by dsimp only [C_1]; positivity) S
      calc M_lin * ‖t_z‖ * Real.sqrt ‖x₀ - ξ‖
          ≤ M_lin * (2 * S) * (Real.sqrt C_1 * Real.sqrt S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htz_norm hM_lin_pos.le) hsq (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * M_lin * Real.sqrt C_1 * Real.sqrt S) * S := by ring
        _ ≤ (2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max) * S :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_le) (by positivity)) hS_pos.le
    exact (hlin.trans h1).trans_lt (mul_lt_mul_of_pos_right hS_small_lin.1 hS_pos)
  have hlower_lip : ∀ y ∈ E, (c_min / 16) * S ≤ ‖y - x₀‖ →
      (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖F_z y - F_z x₀‖ := fun y hyE hge => by
    have hlin := motion_diff_linear_error hF_rc htz_s4 hyE hx0_E
    have htri := norm_sub_norm_le (y - x₀) ((F_z y - F_z x₀) - (y - x₀))
    rw [show (y - x₀) - ((F_z y - F_z x₀) - (y - x₀)) = 2 * (y - x₀) - (F_z y - F_z x₀) by ring] at htri
    have htri' := norm_sub_norm_le (y - x₀) (-((F_z y - F_z x₀) - (y - x₀)))
    rw [sub_neg_eq_add, show (y - x₀) + ((F_z y - F_z x₀) - (y - x₀)) = F_z y - F_z x₀ by ring, norm_neg] at htri'
    have herr_y : M_lin * ‖t_z‖ * Real.sqrt ‖y - x₀‖ ≤ (1 / 2 : ℝ) * ‖y - x₀‖ := by
      have hrt_pos : 0 < Real.sqrt (c_min / 16) := Real.sqrt_pos.mpr (by positivity)
      have hrt_y : Real.sqrt (c_min / 16) * Real.sqrt S ≤ Real.sqrt ‖y - x₀‖ := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hge
      have hsqrt_div : Real.sqrt ‖y - x₀‖ ≤ ‖y - x₀‖ / (Real.sqrt (c_min / 16) * Real.sqrt S) := by
        rw [le_div_iff₀ (mul_pos hrt_pos (Real.sqrt_pos.mpr hS_pos))]
        calc Real.sqrt ‖y - x₀‖ * (Real.sqrt (c_min / 16) * Real.sqrt S)
            ≤ Real.sqrt ‖y - x₀‖ * Real.sqrt ‖y - x₀‖ :=
              mul_le_mul_of_nonneg_left hrt_y (Real.sqrt_nonneg _)
          _ = ‖y - x₀‖ := Real.mul_self_sqrt (norm_nonneg _)
      calc M_lin * ‖t_z‖ * Real.sqrt ‖y - x₀‖
          ≤ M_lin * (2 * S) * (‖y - x₀‖ / (Real.sqrt (c_min / 16) * Real.sqrt S)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htz_norm hM_lin_pos.le) hsqrt_div (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S) * ‖y - x₀‖ := by
            field_simp [hrt_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
            rw [Real.sq_sqrt hS_pos.le, mul_comm]
        _ ≤ (2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max) * ‖y - x₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_le) (by positivity)) (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖y - x₀‖ := mul_le_mul_of_nonneg_right hS_small_lin.2 (norm_nonneg _)
    linarith
  -- Inclusion `w_star_z ∈ F_z '' U` by connectedness of `segment ℝ (F_z x₀) w_star_z`.
  have hFz_open : IsOpen (F_z '' U) := hG_eq ▸ hG_open
  have hfront_sub : frontier (F_z '' U) ⊆ F_z '' T := by
    have hFz_cont : ContinuousOn F_z E :=
      (bounded_joint_cont hF_rc).comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨mem_closedBall_zero_iff.mpr htz_s2, hy⟩
    have hFz_cl : IsClosed (F_z '' E) := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hFz_cont).isClosed
    have hinj := hF_rc.inj t_z (mem_ball_zero_iff.mpr (by linarith [htz_s2, A.hs₂]))
    intro q ⟨hq_cl, hq_not_int⟩
    have hq_E : q ∈ F_z '' E := (hFz_cl.closure_subset_iff.mpr (image_mono ball_subset_closedBall)) hq_cl
    obtain ⟨y, hyE, rfl⟩ := hq_E
    have hq_not_U : F_z y ∉ F_z '' U := fun h => hq_not_int (hFz_open.interior_eq.symm ▸ h)
    refine ⟨y, mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hyE) ?_), rfl⟩
    by_contra hlt; push Not at hlt
    exact hq_not_U ⟨y, mem_ball_zero_iff.mpr hlt, rfl⟩
  have hseg_disj : ∀ q ∈ segment ℝ (F_z x₀) w_star_z, q ∉ frontier (F_z '' U) := fun q hq hf => by
    obtain ⟨y, hyT, rfl⟩ := hfront_sub hf
    have hy_dist : (c_min / 2) * S ≤ ‖y - x₀‖ := by
      have htri := norm_sub_norm_le y x₀
      rw [mem_sphere_zero_iff_norm.mp hyT] at htri; linarith only [htri, hx0_norm_hi]
    have hFy_lo : (c_min / 4) * S ≤ ‖F_z y - F_z x₀‖ := by
      have := hlower_lip y (sphere_subset_closedBall hyT) (by linarith only [hy_dist, mul_pos hc_min_pos hS_pos])
      linarith only [this, hy_dist]
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hq
    have hq_hi : ‖F_z y - F_z x₀‖ < (c_min / 8) * S := by
      rw [← heq, show a • F_z x₀ + b • w_star_z - F_z x₀ = b • (w_star_z - F_z x₀) by
        rw [show a = 1 - b by linarith only [hab], sub_smul, one_smul]; module,
        norm_smul, Real.norm_of_nonneg hb]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ha, hab])).trans_lt hFx0_err
    linarith only [hFy_lo, hq_hi, mul_pos hc_min_pos hS_pos]
  have hw_mem_U : w_star_z ∈ F_z '' U := by
    have hconn : IsPreconnected (segment ℝ (F_z x₀) w_star_z) := (convex_segment _ _).isPreconnected
    have hcov : segment ℝ (F_z x₀) w_star_z ⊆ F_z '' U ∪ (closure (F_z '' U))ᶜ := fun q hq => by
      by_cases h1 : q ∈ F_z '' U
      · exact Or.inl h1
      · refine Or.inr fun hcl => hseg_disj q hq ⟨hcl, ?_⟩
        rw [hFz_open.interior_eq]; exact h1
    have hdisj : Disjoint (F_z '' U) (closure (F_z '' U))ᶜ :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2 (subset_closure h1)
    have hne : (segment ℝ (F_z x₀) w_star_z ∩ F_z '' U).Nonempty :=
      ⟨F_z x₀, left_mem_segment ℝ _ _, x₀, hx0_U, rfl⟩
    exact (hconn.subset_left_of_subset_union hFz_open isClosed_closure.isOpen_compl
      hdisj hcov hne) (right_mem_segment ℝ _ _)
  obtain ⟨x, hxU, hFx_eq⟩ := hw_mem_U
  -- Bound `‖x - x₀‖` from `hlower_lip`!
  have hx_near : ‖x - x₀‖ < (c_min / 4) * S := by
    by_contra hge; push Not at hge
    have hlo := hlower_lip x (ball_subset_closedBall hxU) (by linarith only [hge, mul_pos hc_min_pos hS_pos])
    rw [hFx_eq] at hlo
    linarith only [hlo, hge, hFx0_err]
  refine ⟨x, hxU, hFx_eq, ?_, ?_, ?_⟩
  · have htri := norm_sub_norm_le x x₀
    linarith only [htri, hx0_norm_hi, hx_near, mul_pos hc_min_pos hS_pos]
  · have htri := norm_sub_norm_le x₀ x
    rw [norm_sub_rev] at htri
    linarith only [htri, hx0_norm_lo, hx_near, mul_pos hc_min_pos hS_pos]
  · have htri := norm_sub_le_norm_sub_add_norm_sub x x₀ ξ
    linarith only [htri, hx0_disp, hx_near]

/-- Uniform first-derivative and quadratic Taylor bounds for `w_ext` around `T`. -/
private theorem exists_w_ext_taylor {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R}) :
    ∃ (M_w1 M_w2 d_w : ℝ), 0 < M_w1 ∧ 0 < M_w2 ∧ 0 < d_w ∧ d_w ≤ 1 / 2 ∧
      r₁ < 1 - 2 * d_w ∧ 1 + 2 * d_w < R ∧
      (∀ ζ ∈ T, ‖deriv w_ext ζ‖ ≤ M_w1) ∧
      (∀ ζ ∈ T, ∀ z : ℂ, ‖z - ζ‖ ≤ d_w →
        ‖w_ext z - w_ext ζ - deriv w_ext ζ * (z - ζ)‖ ≤ M_w2 * ‖z - ζ‖ ^ 2) := by
  let d_w : ℝ := min (1 / 2) (min ((1 - r₁) / 4) ((R - 1) / 4))
  have hd_w : 0 < d_w := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hlo : r₁ < 1 - 2 * d_w := by
    have : d_w ≤ (1 - r₁) / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hhi : 1 + 2 * d_w < R := by
    have : d_w ≤ (R - 1) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let Ω_w : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R}
  have hΩ_open : IsOpen Ω_w := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let K_w : Set ℂ := {z : ℂ | 1 - 2 * d_w ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 2 * d_w}
  have hKw_comp : IsCompact K_w :=
    (isCompact_closedBall (0 : ℂ) (1 + 2 * d_w)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hKw_sub : K_w ⊆ Ω_w := fun z hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩
  have hd1_an := (hw_d.analyticOnNhd hΩ_open).deriv
  have hd2_an := hd1_an.deriv
  obtain ⟨M1, hM1⟩ := hKw_comp.exists_bound_of_continuousOn (hd1_an.differentiableOn.continuousOn.mono hKw_sub)
  obtain ⟨M2, hM2⟩ := hKw_comp.exists_bound_of_continuousOn (hd2_an.differentiableOn.continuousOn.mono hKw_sub)
  let M_w1 : ℝ := max M1 1
  let M_w2 : ℝ := max M2 1
  refine ⟨M_w1, M_w2, d_w, by positivity, by positivity, hd_w, min_le_left _ _, hlo, hhi,
    fun ζ hζ => (hM1 ζ ⟨by rw [mem_sphere_zero_iff_norm.mp hζ]; linarith,
      by rw [mem_sphere_zero_iff_norm.mp hζ]; linarith⟩).trans (le_max_left _ _), ?_⟩
  intro ζ hζ z hz
  have hball_sub : closedBall ζ d_w ⊆ K_w := fun w hw => by
    have hwn : ‖w - ζ‖ ≤ d_w := by simpa [mem_closedBall, dist_eq_norm] using hw
    have htri1 := norm_sub_norm_le ζ w
    have htri2 := norm_add_le ζ (w - ζ)
    rw [mem_sphere_zero_iff_norm.mp hζ] at htri1 htri2
    have hrev : ‖ζ - w‖ = ‖w - ζ‖ := norm_sub_rev _ _
    rw [show ζ + (w - ζ) = w by ring] at htri2
    exact ⟨by linarith, by linarith⟩
  let φ : ℂ → ℂ := fun w => w_ext w - w_ext ζ - deriv w_ext ζ * (w - ζ)
  have hφ_d : ∀ w ∈ closedBall ζ d_w, HasDerivAt φ (deriv w_ext w - deriv w_ext ζ) w := fun w hw => by
    have hwΩ : w ∈ Ω_w := hKw_sub (hball_sub hw)
    have h1 := (hw_d.differentiableAt (hΩ_open.mem_nhds hwΩ)).hasDerivAt
    have h2 := ((hasDerivAt_id w).sub_const ζ).const_mul (deriv w_ext ζ)
    exact ((h1.sub_const (w_ext ζ)).sub h2).congr_deriv (by ring)
  have hcb_z : closedBall ζ ‖z - ζ‖ ⊆ closedBall ζ d_w := closedBall_subset_closedBall hz
  have hφ_bd := (convex_closedBall ζ ‖z - ζ‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun w => deriv w_ext w - deriv w_ext ζ) (C := M_w2 * ‖z - ζ‖)
    (fun y hy => (hφ_d y (hcb_z hy)).hasDerivWithinAt)
    (fun y hy => by
      have h := (convex_closedBall ζ d_w).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv w_ext) (f' := deriv (deriv w_ext)) (C := M_w2)
        (fun y' hy' => ((hd1_an y' (hKw_sub (hball_sub hy'))).differentiableAt).hasDerivAt.hasDerivWithinAt)
        (fun y' hy' => (hM2 y' (hball_sub hy')).trans (le_max_left _ _))
        (mem_closedBall_self hd_w.le) (hcb_z hy)
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hy) (by positivity)))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hφ0 : φ ζ = 0 := by simp [φ]
  rw [hφ0, sub_zero] at hφ_bd
  exact hφ_bd.trans_eq (by ring)

/-- **Proposition 8.3 (eqs. 8.8–8.9)**: Fix a sufficiently small `τ > 0` (for Lemma 8.2)
and then `β > 0` small compared to `τ`, both independently of `η`. For all small `η > 0`,
given `W : WidthData A P η` and `PD : PhaseData A P η W τ`, there exists a real holomorphic
solution `c₁ + b₁ f_*` on an open conjugation-symmetric neighborhood of
`{s e^{it} | 0 ≤ s ≤ (1 - η) + β B(t)}` satisfying eq. (8.8) on the whole closed collar
`[1 - η, (1 - η) + β B(t)]`. -/
private structure DeformParams1 (s₂ C_65 c_min C_1 M_lin M_w1 C_P C_corr C_err τ₀ δ₀_m ρ_W δ_f C_m C_lau c_D R d_sep d_w r_b r_in : ℝ) where
  S_max : ℝ
  τ_def : ℝ
  β_def : ℝ
  d₀ : ℝ
  hS_max_pos : 0 < S_max
  hS_max_le1 : S_max ≤ 1
  hS_s2 : S_max ≤ s₂ / 8
  hS_inv : S_max ≤ 1 / (max (8 : ℝ) (2 * C_65) + C_P)
  hS_err : S_max ≤ c_min / (8 * C_err)
  hS_lin1 : 2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max < c_min / 8
  hS_lin2 : 2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max ≤ 1 / 2
  hτ_def_pos : 0 < τ_def
  hτ_le_τ₀ : τ_def ≤ τ₀
  hτ_le_1 : τ_def ≤ 1
  hτ_err : τ_def ≤ c_min / (4 * (M_w1 * C_P + C_P + C_corr))
  hτ_δ₀ : τ_def ≤ δ₀_m / (2 * (C_lau + 1))
  hτ_ρ : τ_def ≤ ρ_W / (2 * (C_m * C_lau + 1))
  hτ_f : τ_def ≤ δ_f / (2 * (C_m * C_lau + 1))
  hβ_def_pos : 0 < β_def
  hβ_le_τ : β_def ≤ τ_def
  hβ_abs : 2 * C_65 * β_def ≤ τ_def / 2
  hβ_cD : β_def ≤ c_D / 16
  hβ_half : β_def ≤ 1 / 2
  hd₀_pos : 0 < d₀
  hd₀_S : d₀ ≤ S_max / 2
  hd₀_half : d₀ ≤ 1 / 2
  hd₀_dw : d₀ ≤ d_w
  hd₀_dsep : d₀ ≤ d_sep
  hd₀_rb : d₀ ≤ 1 - r_b
  hd₀_rin : d₀ ≤ (1 - r_in) / 2

private theorem exists_deformParams1 {s₂ C_65 c_min C_1 M_lin M_w1 C_P C_corr C_err τ₀ δ₀_m ρ_W δ_f C_m C_lau c_D R d_sep d_w r_b r_in s₀ : ℝ}
    (hs₂ : 0 < s₂) (hC_65 : 0 < C_65) (hc_min : 0 < c_min) (hC_1 : 0 < C_1) (hM_lin : 0 < M_lin)
    (hM_w1 : 0 < M_w1) (hC_P : 0 < C_P) (hC_corr : 0 < C_corr) (hC_err : 0 < C_err)
    (hτ₀ : 0 < τ₀) (hδ₀_m : 0 < δ₀_m) (hρ_W : 0 < ρ_W) (hδ_f : 0 < δ_f) (hC_m : 0 < C_m) (hC_lau : 0 < C_lau)
    (hc_D : 0 < c_D) (hR : 1 < R) (hd_sep : 0 < d_sep) (hd_w : 0 < d_w)
    (hr_b : r_b < 1) (hr_in : r_in < 1) (hs₀ : 0 < s₀) :
    Nonempty (DeformParams1 s₂ C_65 c_min C_1 M_lin M_w1 C_P C_corr C_err τ₀ δ₀_m ρ_W δ_f C_m C_lau c_D R d_sep d_w r_b r_in) := by
  let S_max : ℝ := min 1 (min (s₂ / 8) (min (1 / (max (8 : ℝ) (2 * C_65) + C_P)) (min (c_min / (8 * C_err))
    (min ((c_min / (16 * (2 * M_lin * Real.sqrt C_1 + 1))) ^ 2)
      ((Real.sqrt (c_min / 16) / (4 * M_lin + 1)) ^ 2)))))
  have hS_max_pos : 0 < S_max :=
    lt_min one_pos (lt_min (div_pos hs₂ (by norm_num))
      (lt_min (div_pos one_pos (by positivity))
        (lt_min (div_pos hc_min (mul_pos (by norm_num) hC_err))
          (lt_min (sq_pos_of_pos (div_pos hc_min (mul_pos (by norm_num) (by positivity))))
            (sq_pos_of_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)))))))
  have hS_lin1 : 2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max < c_min / 8 := by
    have h1 : S_max ≤ (c_min / (16 * (2 * M_lin * Real.sqrt C_1 + 1))) ^ 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hsq : Real.sqrt S_max ≤ c_min / (16 * (2 * M_lin * Real.sqrt C_1 + 1)) := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hden : 0 < 16 * (2 * M_lin * Real.sqrt C_1 + 1) := by positivity
    calc 2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max
        ≤ 2 * M_lin * Real.sqrt C_1 * (c_min / (16 * (2 * M_lin * Real.sqrt C_1 + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < c_min / 8 := by
          rw [← mul_div_assoc, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
          nlinarith [hc_min, hM_lin, Real.sqrt_nonneg C_1]
  have hS_lin2 : 2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max ≤ 1 / 2 := by
    have h1 : S_max ≤ (Real.sqrt (c_min / 16) / (4 * M_lin + 1)) ^ 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hsq : Real.sqrt S_max ≤ Real.sqrt (c_min / 16) / (4 * M_lin + 1) := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hrt_p : 0 < Real.sqrt (c_min / 16) := Real.sqrt_pos.mpr (by positivity)
    calc 2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max
        ≤ 2 * M_lin / Real.sqrt (c_min / 16) * (Real.sqrt (c_min / 16) / (4 * M_lin + 1)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * M_lin / (4 * M_lin + 1) := by field_simp [hrt_p.ne']
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let τ_def : ℝ := min (min τ₀ 1) (min (c_min / (4 * (M_w1 * C_P + C_P + C_corr)))
    (min (δ₀_m / (2 * (C_lau + 1))) (min (ρ_W / (2 * (C_m * C_lau + 1))) (δ_f / (2 * (C_m * C_lau + 1))))))
  have hτ_def_pos : 0 < τ_def :=
    lt_min (lt_min hτ₀ one_pos)
      (lt_min (div_pos hc_min (by positivity))
        (lt_min (div_pos hδ₀_m (by positivity))
          (lt_min (div_pos hρ_W (by positivity)) (div_pos hδ_f (by positivity)))))
  let β_def : ℝ := min (min (τ_def / (4 * C_65 + 1)) (c_D / 16))
    (min (min (1 / 2) ((R - 1) / 4)) (min (d_sep / 4) (d_w / 4)))
  have hβ_def_pos : 0 < β_def :=
    lt_min (lt_min (div_pos hτ_def_pos (by linarith)) (div_pos hc_D (by norm_num)))
      (lt_min (lt_min (by norm_num) (div_pos (by linarith) (by norm_num)))
        (lt_min (div_pos hd_sep (by norm_num)) (div_pos hd_w (by norm_num))))
  have hβ_abs : 2 * C_65 * β_def ≤ τ_def / 2 := by
    have h1 : β_def ≤ τ_def / (4 * C_65 + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by linarith : 0 < 4 * C_65 + 1)).mp h1
    linarith only [h2, hβ_def_pos]
  let d₀ : ℝ := min (S_max / 2) (min (1 / 2) (min d_w (min d_sep (min (1 - r_b) (min (Real.exp s₀ - 1) ((1 - r_in) / 2))))))
  have hd₀_pos : 0 < d₀ :=
    lt_min (half_pos hS_max_pos)
      (lt_min (by norm_num) (lt_min hd_w (lt_min hd_sep
        (lt_min (sub_pos.mpr hr_b)
          (lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs₀)) (half_pos (sub_pos.mpr hr_in)))))))
  exact Nonempty.intro {
    S_max := S_max
    τ_def := τ_def
    β_def := β_def
    d₀ := d₀
    hS_max_pos := hS_max_pos
    hS_max_le1 := min_le_left _ _
    hS_s2 := (min_le_right _ _).trans (min_le_left _ _)
    hS_inv := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hS_err := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hS_lin1 := hS_lin1
    hS_lin2 := hS_lin2
    hτ_def_pos := hτ_def_pos
    hτ_le_τ₀ := (min_le_left _ _).trans (min_le_left _ _)
    hτ_le_1 := (min_le_left _ _).trans (min_le_right _ _)
    hτ_err := (min_le_right _ _).trans (min_le_left _ _)
    hτ_δ₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hτ_ρ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hτ_f := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hβ_def_pos := hβ_def_pos
    hβ_le_τ := ((min_le_left _ _).trans (min_le_left _ _)).trans (div_le_self hτ_def_pos.le (by linarith))
    hβ_abs := hβ_abs
    hβ_cD := (min_le_left _ _).trans (min_le_right _ _)
    hβ_half := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hd₀_pos := hd₀_pos
    hd₀_S := min_le_left _ _
    hd₀_half := (min_le_right _ _).trans (min_le_left _ _)
    hd₀_dw := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hd₀_dsep := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hd₀_rb := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    hd₀_rin := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  }

private structure DeformParams2 (S_max τ_def β_def d₀ d_w d_sep b₀_h C_B R s₀ δ_ang C_in H_max ε_ann M_w_ann C_corr : ℝ) where
  B_cap : ℝ
  η₂ : ℝ
  hB_cap_pos : 0 < B_cap
  hη₂_pos : 0 < η₂
  hB_S : B_cap ≤ S_max / (2 * (β_def + τ_def))
  hB_half : B_cap ≤ 1 / (2 * β_def)
  hB_dw : B_cap ≤ d_w / β_def
  hB_b0 : B_cap ≤ b₀_h
  hB_dsep : B_cap ≤ d_sep
  hB_R : B_cap ≤ (R - 1) / 2 / β_def
  hB_exps : B_cap ≤ (Real.exp s₀ - 1) / β_def
  hη₂_1 : η₂ ≤ 1
  hη₂_d0 : η₂ ≤ d₀ / 2
  hη₂_δ : η₂ ≤ δ_ang ^ 2
  hη₂_B : η₂ ≤ (B_cap / C_B) ^ 2
  hη₂_Cin : η₂ ≤ 1 / (τ_def * C_in + 1)
  hη₂_h : η₂ ≤ (2 * (H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ ^ 2
  hη₂_ε : η₂ ≤ ε_ann / (2 * (2 * M_w_ann * τ_def * C_in + C_corr * τ_def + 1))
  hη₂_exps : η₂ ≤ (1 - Real.exp (-s₀)) / 2

private theorem exists_deformParams2 {S_max τ_def β_def d₀ d_w d_sep b₀_h C_B R s₀ δ_ang C_in H_max ε_ann M_w_ann C_corr : ℝ}
    (hS_max : 0 < S_max) (hτ_def : 0 < τ_def) (hβ_def : 0 < β_def) (hd₀ : 0 < d₀)
    (hd_w : 0 < d_w) (hd_sep : 0 < d_sep) (hb₀_h : 0 < b₀_h) (hC_B : 0 < C_B)
    (hR : 1 < R) (hs₀ : 0 < s₀) (hδ_ang : 0 < δ_ang) (hC_in : 0 < C_in) (hH_max : 0 < H_max)
    (hε_ann : 0 < ε_ann) (hM_w_ann : 0 < M_w_ann) (hC_corr : 0 < C_corr) :
    Nonempty (DeformParams2 S_max τ_def β_def d₀ d_w d_sep b₀_h C_B R s₀ δ_ang C_in H_max ε_ann M_w_ann C_corr) := by
  let B_cap : ℝ := min (min (S_max / (2 * (β_def + τ_def))) (1 / (2 * β_def)))
    (min (d_w / β_def) (min b₀_h (min d_sep (min (Real.exp s₀ - 1) (min (1 - Real.exp (-s₀)) ((R - 1) / 2)) / β_def))))
  have h1 : 0 < Real.exp s₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs₀)
  have h2 : 0 < 1 - Real.exp (-s₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h3 : 0 < (R - 1) / 2 := by linarith
  have hB_cap_pos : 0 < B_cap :=
    lt_min
      (lt_min (div_pos hS_max (mul_pos (by norm_num) (add_pos hβ_def hτ_def)))
              (div_pos one_pos (mul_pos (by norm_num) hβ_def)))
      (lt_min (div_pos hd_w hβ_def)
        (lt_min hb₀_h (lt_min hd_sep (div_pos (lt_min h1 (lt_min h2 h3)) hβ_def))))
  let η₂ : ℝ := min (min (min 1 (d₀ / 2)) (min (δ_ang ^ 2) ((B_cap / C_B) ^ 2)))
    (min (min (1 / (τ_def * C_in + 1)) ((2 * (H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ ^ 2))
      (min (ε_ann / (2 * (2 * M_w_ann * τ_def * C_in + C_corr * τ_def + 1)))
        ((1 - Real.exp (-s₀)) / 2)))
  have hH_rt : 0 < H_max ^ ((1 : ℝ) / 4) + 1 := add_pos (Real.rpow_pos_of_pos hH_max _) one_pos
  have hη₂_pos : 0 < η₂ :=
    lt_min
      (lt_min (lt_min one_pos (half_pos hd₀))
              (lt_min (sq_pos_of_pos hδ_ang) (sq_pos_of_pos (div_pos hB_cap_pos hC_B))))
      (lt_min (lt_min (div_pos one_pos (add_pos (mul_pos hτ_def hC_in) one_pos))
                      (sq_pos_of_pos (inv_pos.mpr (mul_pos (by norm_num) hH_rt))))
              (lt_min (div_pos hε_ann (mul_pos (by norm_num)
                        (add_pos (add_pos (mul_pos (mul_pos (mul_pos (by norm_num) hM_w_ann) hτ_def) hC_in)
                          (mul_pos hC_corr hτ_def)) one_pos)))
                      (half_pos h2)))
  exact Nonempty.intro {
    B_cap := B_cap
    η₂ := η₂
    hB_cap_pos := hB_cap_pos
    hη₂_pos := hη₂_pos
    hB_S := (min_le_left _ _).trans (min_le_left _ _)
    hB_half := (min_le_left _ _).trans (min_le_right _ _)
    hB_dw := (min_le_right _ _).trans (min_le_left _ _)
    hB_b0 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hB_dsep := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hB_R := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((div_le_div_iff_of_pos_right hβ_def).mpr ((min_le_right _ _).trans (min_le_right _ _))))))
    hB_exps := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((div_le_div_iff_of_pos_right hβ_def).mpr (min_le_left _ _)))))
    hη₂_1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hη₂_d0 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hη₂_δ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hη₂_B := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hη₂_Cin := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hη₂_h := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hη₂_ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hη₂_exps := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  }

theorem exists_deformSolution {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hsep : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R : ℝ}
    (A : CuspAtlas hp hsep hc C T_cov w_ext r₁ R)
    (P : CrossingParams A)
    (hr₁_gt : C.r₀ < r₁) (hr₁_lt : r₁ < 1) (hR : 1 < R)
    (hw_d : DifferentiableOn ℂ w_ext {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < R})
    (hw_eq : ∀ z, r₁ < ‖z‖ → ‖z‖ < 1 → w_ext z = C.w z)
    (hw_sym : ∀ z, r₁ < ‖z‖ → ‖z‖ < R → w_ext (conj z) = conj (w_ext z))
    (hw_T : ∀ ζ ∈ T, w_ext ζ ∈ T)
    (hu : Normalized (rows V) u i₀)
    {τ₀ η₀ η₁ c_sep_T C_sum0 C_sum1 C_sum2 L_B C_B c_D C_84 : ℝ}
    (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁)
    (hC_sum0 : 0 < C_sum0) (hC_sum1 : 0 < C_sum1) (hC_sum2 : 0 < C_sum2)
    (hC_B : 0 < C_B) (hc_D : 0 < c_D) :
    ∃ (τ_def β_def η₂ C_88 : ℝ),
      0 < τ_def ∧ τ_def ≤ τ₀ ∧ 0 < β_def ∧ 0 < η₂ ∧ 0 < C_88 ∧
      ∀ η : ℝ, 0 < η → η ≤ min (min η₀ η₁) η₂ →
      ∀ W : WidthData A P η,
        W.C_sum0 = C_sum0 → W.C_sum1 = C_sum1 → W.C_sum2 = C_sum2 →
        W.C_B = C_B → W.c_D = c_D →
      ∀ PD : PhaseData A P η W τ_def,
        Nonempty (DeformSolution A P η W τ_def PD β_def C_88) := by
  -- Uniform separation/puncture bounds and `w_ext` Taylor bounds (computed first so `r_a > 1 - d_sep`).
  obtain ⟨d_sep, c_det, M_punc, M_row, hd_sep, _, hc_det, hM_punc, hM_row, hsep_bd⟩ :=
    exists_collar_sep_bounds hp hsep hc
  obtain ⟨M_w1, M_w2, d_w, hM_w1, hM_w2, hd_w, _, hd_w_r₁, hd_w_R, hw_d1, hw_tay⟩ :=
    exists_w_ext_taylor hr₁_lt hR hw_d
  -- Fixed matching radii inside `(max r₁ (1 - d_sep), 1)`.
  let r_a : ℝ := max ((r₁ + 1) / 2) (1 - d_sep / 2)
  let r_in : ℝ := (r_a + 1) / 2
  let r_b : ℝ := (r_in + 1) / 2
  let r_mid : ℝ := (r_in + r_b) / 2
  have hr_a_gt : C.r₀ < r_a := (hr₁_gt.trans (by linarith : r₁ < (r₁ + 1) / 2)).trans_le (le_max_left _ _)
  have hr_a_r₁ : r₁ < r_a := (by linarith : r₁ < (r₁ + 1) / 2).trans_le (le_max_left _ _)
  have hr_a_sep : 1 - d_sep < r_a := (by linarith : 1 - d_sep < 1 - d_sep / 2).trans_le (le_max_right _ _)
  have hr_a_1 : r_a < 1 := max_lt (by linarith) (by linarith)
  have hr_ab : r_a < r_b := by dsimp only [r_in, r_b]; linarith
  have hr_b_1 : r_b < 1 := by dsimp only [r_in, r_b]; linarith
  have hr_in_pos : 0 < r_in := by dsimp only [r_in]; linarith [C.hr₀, hr_a_gt]
  have hr_in_1 : r_in < 1 := by dsimp only [r_in]; linarith
  have hr_in_r₁ : r₁ < r_in := hr_a_r₁.trans (by dsimp only [r_in]; linarith)
  have hr_in_sep : 1 - d_sep < r_in := hr_a_sep.trans (by dsimp only [r_in]; linarith)
  have hr_mid_gt : r_in < r_mid := by dsimp only [r_mid, r_b]; linarith
  have hr_mid_lt : r_mid < r_b := by dsimp only [r_mid, r_b]; linarith
  -- Global inverse branch and Wiener matching at `r_in`.
  let f : ℂ → ℂ := fun z => det (values c₀ z) (u z)
  obtain ⟨r₁W, r₂W, ρ_W, B_W, W_inv, hr₁W_gt, hr₁W_lt, hr₂W_gt, hr₂W_lt, hρ_W, hBW_nn,
    hfW_d, hW_d, hW_bd, hW_mem, hW_base, hW_der, hW_real, hfW_real⟩ :=
    CoverFamily.global_inverse_branch C hu hr_a_gt hr_ab hr_b_1
  have hr₁W_lt_in : r₁W < r_in := hr₁W_lt.trans (by dsimp only [r_in]; linarith)
  have hr_in_lt_r₂W : r_in < r₂W := (show r_in < r_b by dsimp only [r_b]; linarith).trans hr₂W_gt
  have hr₁W_pos : 0 < r₁W := C.hr₀.trans hr₁W_gt
  have hM_ne0 : ∀ z, r₁W < ‖z‖ → ‖z‖ < r₂W → deriv (fun y => W_inv (z, y)) (f z) ≠ 0 := fun z h1 h2 => by
    rw [hW_der z h1 h2]; exact inv_ne_zero (C.hπ_deriv z 0 (norm_ne_zero_iff.mp (by linarith))
      (C.hr₀_log z (hr₁W_gt.trans h1) (h2.trans hr₂W_lt)).2 (fun _ => by simp [C.hs₀])
      (C.w z) (C.hw_mem z (hr₁W_gt.trans h1) (h2.trans hr₂W_lt)))
  obtain ⟨kW, MW_neg, MW_pos, _, _, _, _, δ₀_m, C_m, C₂_m,
    hδ₀_m, hC_m, _, _, _, _, hMWn_d, hMWn_ne, hMWn_sym, hMWn_lim,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hmatch_fn⟩ :=
    wiener_matching (hr₁ := hr₁W_pos) (h1 := hr₁W_lt_in) (h2 := hr_in_lt_r₂W)
      hρ_W hBW_nn hfW_d hW_d hW_bd hW_base hM_ne0 hW_real hfW_real
  -- Bounds for `C.w`, `a(z) = z^kW * MW_neg z`, and nonvanishing tube of `f` on `closedBall 0 r_in`.
  let s₁ : ℝ := (max r₁W r₁ + r_in) / 2
  let s₂ : ℝ := (r_in + r₂W) / 2
  have hs₁_lo : max r₁W r₁ < s₁ := by
    have hlt : max r₁W r₁ < r_in := max_lt hr₁W_lt_in hr_in_r₁
    dsimp only [s₁]; linarith
  have hs₁_in : s₁ < r_in := by
    have hlt : max r₁W r₁ < r_in := max_lt hr₁W_lt_in hr_in_r₁
    dsimp only [s₁]; linarith
  have hs₂_in : r_in < s₂ := by dsimp only [s₂]; linarith
  have hs₂_hi : s₂ < r₂W := by dsimp only [s₂]; linarith
  let K_s : Set ℂ := {z : ℂ | s₁ ≤ ‖z‖ ∧ ‖z‖ ≤ s₂}
  have hKs_comp : IsCompact K_s :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  obtain ⟨Mw0, hMw0⟩ := hKs_comp.exists_bound_of_continuousOn
    (C.hw_diff.continuousOn.mono fun z hz =>
      ⟨(hr₁W_gt.trans ((le_max_left _ _).trans_lt hs₁_lo)).trans_le hz.1, (hz.2.trans_lt hs₂_hi).trans hr₂W_lt⟩)
  let M_w : ℝ := max Mw0 1
  have hM_w_pos : 0 < M_w := by positivity
  let a_fn : ℂ → ℂ := fun z => z ^ kW * MW_neg z
  have ha_d : DifferentiableOn ℂ a_fn {z : ℂ | r₁W < ‖z‖} := fun z hz =>
    (((hasDerivAt_zpow kW z (Or.inl (norm_ne_zero_iff.mp (ne_of_gt (hr₁W_pos.trans hz))))).differentiableAt).mul
      (hMWn_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz))).differentiableWithinAt
  have ha_sym : ∀ z : ℂ, r₁W < ‖z‖ → a_fn (conj z) = conj (a_fn z) := fun z hz => by
    dsimp only [a_fn]; rw [map_mul, map_zpow₀, hMWn_sym z hz]
  let K_a : Set ℂ := {z : ℂ | r_in ≤ ‖z‖ ∧ ‖z‖ ≤ min R 2}
  have hKa_comp : IsCompact K_a :=
    (isCompact_closedBall (0 : ℂ) (min R 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  obtain ⟨Ma0, hMa0⟩ := hKa_comp.exists_bound_of_continuousOn
    (ha_d.continuousOn.mono fun z hz => show r₁W < ‖z‖ from hr₁W_lt_in.trans_le hz.1)
  let M_a : ℝ := max Ma0 1
  have hM_a_pos : 0 < M_a := by positivity
  -- Nonvanishing tube of `f` on `closedBall 0 r_in`.
  have htube_in : ∃ δ_f : ℝ, 0 < δ_f ∧ ∀ z ∈ closedBall (0 : ℂ) r_in, ∀ y : ℂ, ‖y - f z‖ < δ_f →
      ∀ i : Fin p, product (values (V i) z) (cCol V c₀ i₀ z 0 + y • bDir V i₀ z 0) ≠ 0 := by
    let S_av : Set (ℂ × ℂ) := ⋂ i : Fin p,
      {q : ℂ × ℂ | product (values (V i) q.1) (cCol V c₀ i₀ q.1 0 + q.2 • bDir V i₀ q.1 0) ≠ 0}
    have hSav_open : IsOpen S_av := isOpen_iInter_of_finite fun i => by
      refine isOpen_ne_fun ?_ continuous_const
      have heq_fn : (fun q : ℂ × ℂ => product (values (V i) q.1) (cCol V c₀ i₀ q.1 0 + q.2 • bDir V i₀ q.1 0)) =
          fun q => (values (V i) q.1).1 * ((values c₀ q.1).1 + q.2 * -(values (V i₀) q.1).2) +
            (values (V i) q.1).2 * ((values c₀ q.1).2 + q.2 * (values (V i₀) q.1).1) := by
        funext q; unfold product cCol bDir vRow rows
        simp [hc q.1]
      rw [heq_fn]
      exact (((values_diff (V i)).continuous.fst.comp continuous_fst).mul
        (((values_diff c₀).continuous.fst.comp continuous_fst).add
          (continuous_snd.mul ((values_diff (V i₀)).continuous.snd.comp continuous_fst).neg))).add
        (((values_diff (V i)).continuous.snd.comp continuous_fst).mul
          (((values_diff c₀).continuous.snd.comp continuous_fst).add
            (continuous_snd.mul ((values_diff (V i₀)).continuous.fst.comp continuous_fst))))
    have hf_ball_d : DifferentiableOn ℂ f (ball 0 1) :=
      ((values_diff c₀).differentiableOn.fst.mul hu.diff.snd).sub
        ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
    have hGr_comp : IsCompact ((fun z : ℂ => (z, f z)) '' closedBall (0 : ℂ) r_in) :=
      (isCompact_closedBall (0 : ℂ) r_in).image_of_continuousOn
        (continuousOn_id.prodMk (hf_ball_d.continuousOn.mono (closedBall_subset_ball hr_in_1)))
    have hGr_sub : (fun z : ℂ => (z, f z)) '' closedBall (0 : ℂ) r_in ⊆ S_av := by
      rintro _ ⟨z, hz, rfl⟩
      refine mem_iInter.mpr fun i => ?_
      have hzD : z ∈ D := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr_in_1)
      have heq : cCol V c₀ i₀ z 0 + f z • bDir V i₀ z 0 = u z := by
        have hv0 : vRow V z 0 i₀ = rows V i₀ z := by apply Prod.ext <;> simp [vRow, rows]
        have hc0 : product (vRow V z 0 i₀) (cCol V c₀ i₀ z 0) = 1 :=
          product_cCol_self (by rw [hv0]; exact fun h0 => by have := hc z; simp [rows] at h0; rw [h0] at this; exact zero_ne_one this)
        have hrec := coord_recon hc0 (by rw [hv0]; exact hu.one z hzD)
        have hfz : det (values c₀ z) (u z) = det (cCol V c₀ i₀ z 0) (u z) := by
          unfold cCol vRow rows; simp [hc z]
        rw [← hfz] at hrec; exact hrec.symm
      change product (values (V i) z) (cCol V c₀ i₀ z 0 + f z • bDir V i₀ z 0) ≠ 0
      rw [heq]; exact hu.ne i z hzD
    obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := hGr_comp.exists_thickening_subset_open hSav_open hGr_sub
    refine ⟨δ_f, hδ_f, fun z hz y hy i => ?_⟩
    have hd_lt : dist (z, y) (z, f z) < δ_f := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_self] using hδ_f, by simpa [dist_eq_norm] using hy⟩
    exact mem_iInter.mp (hδ_f_sub (mem_thickening_iff.mpr ⟨(z, f z), ⟨z, hz, rfl⟩, hd_lt⟩)) i
  obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := htube_in
  -- Uniform separation bounds are already obtained above.
  -- Constants for `w₀`, `q_neg`, and `P_z - P_ζ`.
  let r_in_b : ℝ := (r₂W + 1) / 2
  have hr_in_b_1 : r_in_b < 1 := by dsimp only [r_in_b]; linarith
  have hs₂_rb : s₂ ≤ r_in_b := by dsimp only [s₂, r_in_b]; linarith
  let C_in : ℝ := 1 + 2 * C_sum0 / (1 - r_in_b)
  have hC_in_pos : 0 < C_in := add_pos one_pos (div_pos (mul_pos (by norm_num) hC_sum0) (by linarith))
  let C_lau : ℝ := 2 * M_w * C_in * (s₂ / (s₂ - r_in) + s₁ / (r_in - s₁))
  have hC_lau_pos : 0 < C_lau := by
    have h1 : 0 < s₂ - r_in := by linarith
    have h2 : 0 < r_in - s₁ := by linarith
    have hs1_p : 0 < s₁ := by linarith [hr₁W_pos, le_max_left r₁W r₁]
    have hs2_p : 0 < s₂ := by linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) hM_w_pos) hC_in_pos)
      (add_pos (div_pos hs2_p h1) (div_pos hs1_p h2))
  let C_corr : ℝ := M_a * C_m * C_lau + 1
  have hC_corr_pos : 0 < C_corr := add_pos (mul_pos (mul_pos hM_a_pos hC_m) hC_lau_pos) one_pos
  let C_P : ℝ := 32 * C_sum2
  have hC_P_pos : 0 < C_P := mul_pos (by norm_num) hC_sum2
  -- Choose `c_min`, `C_1`, `M_lin`, `C_err` (all independent of `τ, β, η`).
  let c_min : ℝ := min (1 / 2 : ℝ) (A.c_65 / 2)
  have hc_min_pos : 0 < c_min := lt_min (by norm_num) (half_pos A.hc_65)
  let C_1 : ℝ := max (8 : ℝ) (2 * A.C_65) + c_min / 2
  have hC_1_pos : 0 < C_1 := add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) (le_max_left (8 : ℝ) (2 * A.C_65))) (half_pos hc_min_pos).le
  let M_lin : ℝ := 4 * Real.sqrt (2 * A.K₂) / A.s₂
  have hM_lin_pos : 0 < M_lin := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [A.hK₂]))) A.hs₂
  let C_e : ℝ := 2 * (8 + C_P) ^ 2 + C_P
  let C_f : ℝ := 16 * A.K₂ / A.s₂ ^ 2 + 2 * A.K₂ / A.s₂
  let C_err : ℝ := M_w2 + C_f + C_e + (M_w1 + M_w2) * (8 + C_P) + (M_w1 + M_w2) * C_e + M_w2 * 8 + C_f * 8 + 8 * M_w1
  have hC_err_pos : 0 < C_err := by
    have hK2_p : 0 < A.K₂ := by linarith [A.hK₂]
    have hCe_nn : 0 ≤ C_e := by dsimp only [C_e]; linarith [sq_nonneg (8 + C_P), hC_P_pos]
    have hCf_nn : 0 ≤ C_f := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hK2_p.le) (sq_nonneg A.s₂))
      (div_nonneg (mul_nonneg (by norm_num) hK2_p.le) A.hs₂.le)
    have h1 : 0 ≤ (M_w1 + M_w2) * (8 + C_P) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (M_w1 + M_w2) * C_e := mul_nonneg (by linarith) hCe_nn
    dsimp only [C_err]; linarith
  let c_b : ℝ := 3 * c_min / 16
  let C_b : ℝ := C_1 + c_min / 4
  have hc_b_pos : 0 < c_b := by positivity
  have hc_b_le : c_b ≤ C_b := by dsimp only [c_b, C_b, C_1]; linarith [le_max_left (8 : ℝ) (2 * A.C_65)]
  obtain ⟨P1⟩ := exists_deformParams1 A.hs₂ (A.hc_65.trans_le A.hC_65) hc_min_pos hC_1_pos hM_lin_pos
    hM_w1 hC_P_pos hC_corr_pos hC_err_pos hτ₀ hδ₀_m hρ_W hδ_f hC_m hC_lau_pos hc_D hR hd_sep hd_w hr_b_1 hr_in_1 C.hs₀
  let S_max : ℝ := P1.S_max
  let τ_def : ℝ := P1.τ_def
  let β_def : ℝ := P1.β_def
  let d₀ : ℝ := P1.d₀
  have hS_max_pos : 0 < S_max := P1.hS_max_pos
  have hτ_def_pos : 0 < τ_def := P1.hτ_def_pos
  have hτ_le_τ₀ : τ_def ≤ τ₀ := P1.hτ_le_τ₀
  have hτ_le_1 : τ_def ≤ 1 := P1.hτ_le_1
  have hβ_def_pos : 0 < β_def := P1.hβ_def_pos
  have hβ_le_τ : β_def ≤ τ_def := P1.hβ_le_τ
  have hβ_abs : 2 * A.C_65 * β_def ≤ τ_def / 2 := P1.hβ_abs
  have hd₀_pos : 0 < d₀ := P1.hd₀_pos
  -- Call `Centers.height_near_center` with fixed constants `c_b_h := c_b * τ_def` and `C_b_h := C_b * (1 + β_def + τ_def)`!
  let c_b_h : ℝ := c_b * τ_def
  let C_b_h : ℝ := C_b * (1 + β_def + τ_def)
  have hc_bh_pos : 0 < c_b_h := by positivity
  have hc_bh_le : c_b_h ≤ C_b_h := by
    dsimp only [c_b_h, C_b_h]
    have h1 : τ_def ≤ 1 + β_def + τ_def := by linarith only [hβ_def_pos]
    calc c_b * τ_def ≤ C_b * τ_def := mul_le_mul_of_nonneg_right hc_b_le hτ_def_pos.le
      _ ≤ C_b * (1 + β_def + τ_def) := mul_le_mul_of_nonneg_left h1 (hc_b_pos.le.trans hc_b_le)
  obtain ⟨b₀_h, _, _, C_h, _, hb₀_h, _, _, hC_h, _, hheight⟩ :=
    height_near_center A P hr₁_lt hR hw_d hw_T hc_bh_pos hc_bh_le
  -- Openness compactness margin on `{r_in ≤ ‖z‖ ≤ 1 - d₀}`!
  have hcomp_ann : ∃ ε_ann > 0, ∀ z : ℂ, r_in ≤ ‖z‖ → ‖z‖ ≤ 1 - d₀ →
      ∀ w : ℂ, ‖w - C.w z‖ < ε_ann → w ∈ C.G z 0 := by
    let Ω_dom : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ q.2 ∈ C.G q.1 0}
    let K_ann : Set ℂ := {z : ℂ | r_in ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - d₀}
    have hKann_comp : IsCompact K_ann :=
      (isCompact_closedBall (0 : ℂ) (1 - d₀)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hGr_comp : IsCompact ((fun z : ℂ => (z, C.w z)) '' K_ann) :=
      hKann_comp.image_of_continuousOn (continuousOn_id.prodMk (C.hw_diff.continuousOn.mono fun z hz =>
        ⟨(hr₁_gt.trans (by dsimp only [r_a, r_in]; linarith)).trans_le hz.1, by linarith [hz.2]⟩))
    have hGr_sub : (fun z : ℂ => (z, C.w z)) '' K_ann ⊆ Ω_dom := by
      rintro _ ⟨z, hz, rfl⟩
      have hlog := C.hr₀_log z ((hr₁_gt.trans (by dsimp only [r_a, r_in]; linarith)).trans_le hz.1) (by linarith [hz.2])
      exact ⟨hlog.1, hlog.2, C.hw_mem z ((hr₁_gt.trans (by dsimp only [r_a, r_in]; linarith)).trans_le hz.1) (by linarith [hz.2])⟩
    obtain ⟨ε_ann, hε_ann, hε_sub⟩ := hGr_comp.exists_thickening_subset_open C.hdom_z_open hGr_sub
    refine ⟨ε_ann, hε_ann, fun z h1 h2 w hw => ?_⟩
    have hd_lt : dist (z, w) (z, C.w z) < ε_ann := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_self] using hε_ann, by simpa [dist_eq_norm] using hw⟩
    exact (hε_sub (mem_thickening_iff.mpr ⟨(z, C.w z), ⟨z, ⟨h1, h2⟩, rfl⟩, hd_lt⟩)).2.2
  obtain ⟨ε_ann, hε_ann, hε_ann_sub⟩ := hcomp_ann
  let K_ann2 : Set ℂ := {z : ℂ | r_in ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - d₀}
  have hKann2_comp : IsCompact K_ann2 :=
    (isCompact_closedBall (0 : ℂ) (1 - d₀)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  obtain ⟨Mwa0, hMwa0⟩ := hKann2_comp.exists_bound_of_continuousOn
    (C.hw_diff.continuousOn.mono fun z hz =>
      ⟨(hr₁_gt.trans (by dsimp only [r_a, r_in]; linarith)).trans_le hz.1, by linarith [hz.2]⟩)
  let M_w_ann : ℝ := max Mwa0 1
  have hM_w_ann_pos : 0 < M_w_ann := by positivity
  let C_in_ann : ℝ := max C_in (1 + 2 * C_sum0 / d₀)
  have hC_in_ann_pos : 0 < C_in_ann := lt_of_lt_of_le hC_in_pos (le_max_left _ _)
  obtain ⟨P2⟩ := exists_deformParams2 hS_max_pos hτ_def_pos hβ_def_pos hd₀_pos hd_w hd_sep hb₀_h hC_B hR C.hs₀
    A.hδ_ang hC_in_ann_pos A.hH_max hε_ann hM_w_ann_pos hC_corr_pos
  let B_cap : ℝ := P2.B_cap
  let η₂ : ℝ := P2.η₂
  have hB_cap_pos : 0 < B_cap := P2.hB_cap_pos
  have hη₂_pos : 0 < η₂ := P2.hη₂_pos
  -- Fix `C_88` explicitly in terms of `A.C_63, C_h, c_det, M_punc, c_b_h` (completely independent of `η`).
  let C_h_tot : ℝ := max (max (Real.exp 1 * C_h * 25 / c_b_h) (Real.exp 1 * C_h)) 1
  have hC_h_tot_ge1 : 1 ≤ C_h_tot := le_max_right _ _
  have hC_h_tot_pos : 0 < C_h_tot := lt_of_lt_of_le one_pos hC_h_tot_ge1
  let C_88 : ℝ := A.C_63 * (1 + C_h_tot) + Real.log (9 * (1 + M_punc + 1 / c_det) + 1) + 1
  have hC_88_pos : 0 < C_88 := by
    have hlog_nn : 0 ≤ Real.log (9 * (1 + M_punc + 1 / c_det) + 1) :=
      Real.log_nonneg (by linarith [hM_punc, div_pos one_pos hc_det])
    linarith [mul_pos A.hC_63 (show 0 < 1 + C_h_tot by linarith)]
  -- Main proof for any `η, W, PD`!
  refine ⟨τ_def, β_def, η₂, C_88, hτ_def_pos, hτ_le_τ₀, hβ_def_pos, hη₂_pos, hC_88_pos, ?_⟩
  intro η hη hη_le W hWC0 hWC1 hWC2 hWCB hWcD PD
  have hη_le2 : η ≤ η₂ := hη_le.trans (min_le_right _ _)
  have hη_le1 : η ≤ 1 := hη_le2.trans P2.hη₂_1
  have hη_le_d0 : η ≤ d₀ / 2 := hη_le2.trans P2.hη₂_d0
  have hsqrt_η_δ : Real.sqrt η ≤ A.δ_ang := by
    have h := hη_le2.trans P2.hη₂_δ
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq A.hδ_ang.le] at this
  have hB_le_cap : C_B * η ^ ((3 : ℝ) / 4) ≤ B_cap := by
    have h := hη_le2.trans P2.hη₂_B
    have hs : Real.sqrt η ≤ B_cap / C_B := by
      have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (div_pos hB_cap_pos hC_B).le] at this
    have h34 : η ^ ((3 : ℝ) / 4) ≤ Real.sqrt η := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hη hη_le1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left (h34.trans hs) hC_B.le).trans_eq (mul_div_cancel₀ B_cap hC_B.ne')
  have hτ_Cin_η : τ_def * C_in_ann * η ≤ 1 := by
    have h := hη_le2.trans P2.hη₂_Cin
    have h1 := (le_div_iff₀ (add_pos (mul_pos hτ_def_pos hC_in_ann_pos) one_pos)).mp h
    rw [mul_comm (τ_def * C_in_ann) η]
    linarith [h1, hη]
  have hη_exp_s0 : η ≤ (1 - Real.exp (-C.s₀)) / 2 := hη_le2.trans P2.hη₂_exps
  have hε_ann_ctrl : (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def) * η < ε_ann := by
    have h := hη_le2.trans P2.hη₂_ε
    have hA_nn : 0 ≤ 2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_w_ann_pos.le) hτ_def_pos.le) hC_in_ann_pos.le)
        (mul_nonneg hC_corr_pos.le hτ_def_pos.le)
    have hden : 0 < 2 * (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def + 1) := by linarith only [hA_nn]
    have h1 := (le_div_iff₀ hden).mp h
    have hlt : 2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def <
        2 * (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def + 1) := by linarith only [hA_nn]
    calc (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def) * η
        = η * (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def) := mul_comm _ _
      _ < η * (2 * (2 * M_w_ann * τ_def * C_in_ann + C_corr * τ_def + 1)) := mul_lt_mul_of_pos_left hlt hη
      _ ≤ ε_ann := h1
  let ρ : ℝ := 1 - η
  let B : ℝ → ℝ := herglotzB W (W.t_phi PD.ϕ_star)
  have hB_spec := W.hB_bounds PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound
  have hB_lo : ∀ t : ℝ, η ≤ B t := fun t => (hB_spec.1 t).1
  have hB_hi : ∀ t : ℝ, B t ≤ C_B * η ^ ((3 : ℝ) / 4) := fun t => by rw [← hWCB]; exact (hB_spec.1 t).2
  have hB_even : ∀ t : ℝ, B (-t) = B t :=
    herglotzB_even W (W.hconj_phi PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound PD.hϕ_odd)
  have hB_per : Function.Periodic B (2 * Real.pi) := herglotzB_per W (W.t_phi PD.ϕ_star)
  have hB_cont : Continuous B := herglotzB_cont hη W (W.t_phi PD.ϕ_star)
  -- Re-invoke `herglotzP_bounds` to get explicit `c_ext = c_D / 8` independently of `PD.c_ext`.
  have hℓ_half : ∀ j : Fin W.n_c, W.ℓ j ≤ 1 / 2 := fun j => by
    have hη_h : η ≤ (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ ^ 2 := hη_le2.trans P2.hη₂_h
    have hT_hi : W.T_val j ≤ Real.sqrt (A.H_max / η) := by
      rw [W.hT_def j]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (W.ha0_le j) hη.le)
    have hrt : Real.sqrt (W.T_val j) ≤ (A.H_max / η) ^ ((1 : ℝ) / 4) := by
      have heq : Real.sqrt (Real.sqrt (A.H_max / η)) = (A.H_max / η) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg A.hH_max.le hη.le)]; norm_num
      exact (Real.sqrt_le_sqrt hT_hi).trans_eq heq
    have hℓ_b : W.ℓ j ≤ A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
      rw [W.hℓ_def j]
      calc η * Real.sqrt (W.T_val j) ≤ η * (A.H_max / η) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hrt hη.le
        _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by
            rw [Real.div_rpow A.hH_max.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le]
            have hp : η * η ^ (-((1 : ℝ) / 4)) = η ^ ((3 : ℝ) / 4) := by
              calc η * η ^ (-((1 : ℝ) / 4)) = η ^ (1 : ℝ) * η ^ (-((1 : ℝ) / 4)) := by rw [Real.rpow_one]
                _ = η ^ ((1 : ℝ) + -((1 : ℝ) / 4)) := (Real.rpow_add hη _ _).symm
                _ = η ^ ((3 : ℝ) / 4) := by norm_num
            calc η * (A.H_max ^ ((1 : ℝ) / 4) * η ^ (-((1 : ℝ) / 4)))
                = A.H_max ^ ((1 : ℝ) / 4) * (η * η ^ (-((1 : ℝ) / 4))) := by ring
              _ = A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := by rw [hp]
    have h34 : η ^ ((3 : ℝ) / 4) ≤ Real.sqrt η := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hη hη_le1 (by norm_num)
    have hsq : Real.sqrt η ≤ (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ := by
      have := Real.sqrt_le_sqrt hη_h; rwa [Real.sqrt_sq (by have := A.hH_max; positivity)] at this
    calc W.ℓ j ≤ A.H_max ^ ((1 : ℝ) / 4) * η ^ ((3 : ℝ) / 4) := hℓ_b
      _ ≤ (A.H_max ^ ((1 : ℝ) / 4) + 1) * (2 * (A.H_max ^ ((1 : ℝ) / 4) + 1))⁻¹ :=
          mul_le_mul (by linarith) (h34.trans hsq) (Real.rpow_nonneg hη.le _) (by have := A.hH_max; positivity)
      _ = 1 / 2 := by
          have hne : A.H_max ^ ((1 : ℝ) / 4) + 1 ≠ 0 := by have := A.hH_max; positivity
          rw [mul_inv, show (A.H_max ^ ((1 : ℝ) / 4) + 1) * (2⁻¹ * (A.H_max ^ ((1 : ℝ) / 4) + 1)⁻¹) =
            2⁻¹ * ((A.H_max ^ ((1 : ℝ) / 4) + 1) * (A.H_max ^ ((1 : ℝ) / 4) + 1)⁻¹) by ring,
            mul_inv_cancel₀ hne]; norm_num
  have hP_explicit := herglotzP_bounds hη hη_le1 W hℓ_half hτ_def_pos PD.hϕ_allowed PD.hϕ_bound
  let Ω_P : Set ℂ := ball 0 1 ∪ ⋃ (t : ℝ) (s ∈ Icc (0 : ℝ) (1 + W.c_D / 8 * B t)),
    ball ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) (W.c_D * η / 16)
  have hΩP_open : IsOpen Ω_P := hP_explicit.1
  have hΩP_diff : DifferentiableOn ℂ PD.P_fn Ω_P := by rw [PD.hP_eq]; exact hP_explicit.2.1
  have hΩP_deriv : ∀ z ∈ Ω_P, ‖deriv PD.P_fn z‖ ≤ C_P * τ_def := fun z hz => by
    rw [PD.hP_eq]; have h := hP_explicit.2.2.2.2.1 z hz
    rw [hWC2] at h; dsimp only [C_P]; linarith
  have hΩP_D : closedBall (0 : ℂ) 1 ⊆ Ω_P := fun z hz => by
    by_cases hlt : ‖z‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · have h1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt hlt)
      refine Or.inr (mem_iUnion.mpr ⟨z.arg, mem_iUnion.mpr ⟨1, mem_iUnion.mpr
        ⟨⟨by norm_num, by linarith [mul_nonneg (div_nonneg W.hc_D.le (by norm_num : (0 : ℝ) ≤ 8)) (hη.le.trans (hB_lo z.arg))]⟩, ?_⟩⟩⟩)
      have hze : ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        rw [h1, Complex.ofReal_one, one_mul, mul_comm (z.arg : ℂ) Complex.I] at h
        rw [Complex.ofReal_one, one_mul]; exact h
      rw [hze]; exact mem_ball_self (div_pos (mul_pos W.hc_D hη) (by norm_num))
  have hΩP_ray : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 + β_def * B t),
      ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈ Ω_P := fun t s ⟨hs0, hs1⟩ => by
    have hβ_c : β_def ≤ W.c_D / 8 := by
      rw [hWcD]
      linarith only [P1.hβ_cD, hc_D]
    have hmul : β_def * B t ≤ W.c_D / 8 * B t :=
      mul_le_mul_of_nonneg_right hβ_c (hη.le.trans (hB_lo t))
    refine Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨s, mem_iUnion.mpr
      ⟨⟨hs0, by linarith only [hs1, hmul]⟩, mem_ball_self (div_pos (mul_pos W.hc_D hη) (by norm_num))⟩⟩⟩)
  -- Step 1: Wiener matching at `r_in` for `w₀ z := C.w z * exp (-PD.P_fn z)`.
  let w₀_fn : ℂ → ℂ := fun z => C.w z * Complex.exp (-PD.P_fn z)
  have hw₀_diff : DifferentiableOn ℂ w₀_fn {z : ℂ | r₁W < ‖z‖ ∧ ‖z‖ < r₂W} := fun z hz => by
    have h1 : DifferentiableAt ℂ C.w z := C.hw_diff.differentiableAt
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨hr₁W_gt.trans hz.1, hz.2.trans hr₂W_lt⟩)
    have hzD : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (hz.2.trans hr₂W_lt).le
    have h2 : DifferentiableAt ℂ (fun w => Complex.exp (-PD.P_fn w)) z :=
      (PD.hP_diff.differentiableAt (PD.hΩ_open.mem_nhds (PD.hD_sub hzD))).neg.cexp
    exact (h1.mul h2).differentiableWithinAt
  have hdw₀_bd : ∀ z : ℂ, s₁ ≤ ‖z‖ → ‖z‖ ≤ s₂ → ‖w₀_fn z - C.w z‖ ≤ 2 * M_w * τ_def * C_in * η := by
    intro z h1 h2
    have hPz : ‖PD.P_fn z‖ ≤ τ_def * C_in * η := by
      have h := PD.hP_inner_bound r_in_b (by linarith [hr_in_pos, hs₂_in, hs₂_rb]) hr_in_b_1 z
        (mem_closedBall_zero_iff.mpr (h2.trans hs₂_rb))
      rwa [hWC0] at h
    have hexp_bd : ‖Complex.exp (-PD.P_fn z) - 1‖ ≤ 2 * ‖PD.P_fn z‖ := by
      have hCin_le : τ_def * C_in * η ≤ τ_def * C_in_ann * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ_def_pos.le) hη.le
      have h := Complex.norm_exp_sub_one_le (x := -PD.P_fn z) (by rw [norm_neg]; exact hPz.trans (hCin_le.trans hτ_Cin_η))
      rwa [norm_neg] at h
    have hcw_bd : ‖C.w z‖ ≤ M_w := (hMw0 z ⟨h1, h2⟩).trans (le_max_left _ _)
    calc ‖w₀_fn z - C.w z‖ = ‖C.w z‖ * ‖Complex.exp (-PD.P_fn z) - 1‖ := by
          dsimp only [w₀_fn]; rw [show C.w z * Complex.exp (-PD.P_fn z) - C.w z =
            C.w z * (Complex.exp (-PD.P_fn z) - 1) by ring, norm_mul]
      _ ≤ M_w * (2 * (τ_def * C_in * η)) :=
          mul_le_mul hcw_bd (hexp_bd.trans (mul_le_mul_of_nonneg_left hPz (by norm_num))) (norm_nonneg _) hM_w_pos.le
      _ = 2 * M_w * τ_def * C_in * η := by ring
  let wSeq_r : WienerSeq := laurentSeq r_in C.w (hr₁W_pos.trans hr₁W_lt_in)
    ⟨r₁W, r₂W, hr₁W_pos, hr₁W_lt_in, hr_in_lt_r₂W,
      C.hw_diff.mono fun z hz => ⟨hr₁W_gt.trans hz.1, hz.2.trans hr₂W_lt⟩⟩
  let w₀Seq : WienerSeq := laurentSeq r_in w₀_fn (hr₁W_pos.trans hr₁W_lt_in)
    ⟨r₁W, r₂W, hr₁W_pos, hr₁W_lt_in, hr_in_lt_r₂W, hw₀_diff⟩
  let fSeq_r : WienerSeq := laurentSeq r_in f (hr₁W_pos.trans hr₁W_lt_in)
    ⟨r₁W, r₂W, hr₁W_pos, hr₁W_lt_in, hr_in_lt_r₂W, hfW_d⟩
  have hw₀_diff_seq : w₀Seq - wSeq_r = laurentSeq r_in (fun z => w₀_fn z - C.w z) (hr₁W_pos.trans hr₁W_lt_in)
      ⟨r₁W, r₂W, hr₁W_pos, hr₁W_lt_in, hr_in_lt_r₂W,
        hw₀_diff.sub (C.hw_diff.mono fun z hz => ⟨hr₁W_gt.trans hz.1, hz.2.trans hr₂W_lt⟩)⟩ := by
    ext k; change laurentCoeff r_in w₀_fn k - laurentCoeff r_in C.w k = laurentCoeff r_in (fun z => w₀_fn z - C.w z) k
    dsimp only [laurentCoeff]
    rw [← sub_mul, ← mul_sub, ← circleIntegral.integral_sub]
    · congr 1; congr 1; congr 1; ext w; ring
    · exact ((continuousOn_id.zpow₀ _ fun z hz => Or.inl (norm_ne_zero_iff.mp (by change ‖z‖ ≠ 0; rw [mem_sphere_zero_iff_norm.mp hz]; linarith))).mul
        (hw₀_diff.continuousOn.mono fun z hz => by
          show r₁W < ‖z‖ ∧ ‖z‖ < r₂W
          rw [mem_sphere_zero_iff_norm.mp hz]; exact ⟨hr₁W_lt_in, hr_in_lt_r₂W⟩)).circleIntegrable hr_in_pos.le
    · exact ((continuousOn_id.zpow₀ _ fun z hz => Or.inl (norm_ne_zero_iff.mp (by change ‖z‖ ≠ 0; rw [mem_sphere_zero_iff_norm.mp hz]; linarith))).mul
        (C.hw_diff.continuousOn.mono fun z hz => by
          show C.r₀ < ‖z‖ ∧ ‖z‖ < 1
          rw [mem_sphere_zero_iff_norm.mp hz]; exact ⟨hr₁W_gt.trans hr₁W_lt_in, hr_in_lt_r₂W.trans hr₂W_lt⟩)).circleIntegrable hr_in_pos.le
  have hw₀_norm : ‖w₀Seq - wSeq_r‖ ≤ C_lau * τ_def * η := by
    rw [hw₀_diff_seq]
    have h1 := norm_laurentSeq_le hr₁W_pos ((le_max_left r₁W r₁).trans_lt hs₁_lo) hs₁_in hs₂_in hs₂_hi
      (show 0 ≤ 2 * M_w * τ_def * C_in * η by positivity)
      (hw₀_diff.sub (C.hw_diff.mono fun z hz => ⟨hr₁W_gt.trans hz.1, hz.2.trans hr₂W_lt⟩))
      hdw₀_bd
    exact h1.trans_eq (by dsimp only [C_lau]; ring)
  have hw₀_lt_δ₀ : ‖w₀Seq - wSeq_r‖ < δ₀_m := by
    have hτ_b : τ_def ≤ δ₀_m / (2 * (C_lau + 1)) := P1.hτ_δ₀
    have h1 : C_lau * τ_def * η ≤ C_lau * (δ₀_m / (2 * (C_lau + 1))) := by
      have : C_lau * τ_def * η ≤ C_lau * τ_def := mul_le_of_le_one_right (by positivity) hη_le1
      exact this.trans (mul_le_mul_of_nonneg_left hτ_b hC_lau_pos.le)
    have h2 : C_lau * (δ₀_m / (2 * (C_lau + 1))) < δ₀_m := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 2 * (C_lau + 1)), mul_comm δ₀_m]
      exact mul_lt_mul_of_pos_right (by linarith) hδ₀_m
    exact lt_of_le_of_lt (hw₀_norm.trans h1) h2
  obtain ⟨f₀Seq, q_neg, hfp_neg, hqn_nn, hsum_bd, hmatch_eq, hreal_fn, _⟩ := hmatch_fn w₀Seq hw₀_lt_δ₀
  have hq_norm : ‖q_neg‖ ≤ C_m * C_lau * τ_def * η := by
    calc ‖q_neg‖ ≤ C_m * ‖w₀Seq - wSeq_r‖ := (le_add_of_nonneg_left (norm_nonneg _)).trans hsum_bd
      _ ≤ C_m * (C_lau * τ_def * η) := mul_le_mul_of_nonneg_left hw₀_norm hC_m.le
      _ = C_m * C_lau * τ_def * η := by ring
  have hf_diff_norm : ‖f₀Seq - fSeq_r‖ < min (ρ_W / 2) δ_f := by
    have hcm : 0 ≤ C_m * C_lau := mul_nonneg hC_m.le hC_lau_pos.le
    have h1 : ‖f₀Seq - fSeq_r‖ ≤ C_m * C_lau * τ_def := by
      have h := (le_add_of_nonneg_right (norm_nonneg q_neg)).trans hsum_bd
      have hle : C_lau * τ_def * η ≤ C_lau * τ_def :=
        mul_le_of_le_one_right (mul_nonneg hC_lau_pos.le hτ_def_pos.le) hη_le1
      calc ‖f₀Seq - fSeq_r‖ ≤ C_m * (C_lau * τ_def * η) := h.trans (mul_le_mul_of_nonneg_left hw₀_norm hC_m.le)
        _ ≤ C_m * (C_lau * τ_def) := mul_le_mul_of_nonneg_left hle hC_m.le
        _ = C_m * C_lau * τ_def := by ring
    have hτ_ρ : τ_def ≤ ρ_W / (2 * (C_m * C_lau + 1)) := P1.hτ_ρ
    have hτ_f : τ_def ≤ δ_f / (2 * (C_m * C_lau + 1)) := P1.hτ_f
    have hpos_d : 0 < 2 * (C_m * C_lau + 1) := by linarith only [hcm]
    refine lt_min ?_ ?_
    · calc ‖f₀Seq - fSeq_r‖ ≤ C_m * C_lau * (ρ_W / (2 * (C_m * C_lau + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left hτ_ρ hcm)
        _ < ρ_W / 2 := by
            rw [← mul_div_assoc, div_lt_div_iff₀ hpos_d (by norm_num : (0 : ℝ) < 2)]
            nlinarith only [hρ_W, hcm]
    · calc ‖f₀Seq - fSeq_r‖ ≤ C_m * C_lau * (δ_f / (2 * (C_m * C_lau + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left hτ_f hcm)
        _ < δ_f := by
            rw [← mul_div_assoc, div_lt_iff₀ hpos_d]
            nlinarith only [hδ_f, hcm]
  have hw₀_real : IsReal w₀Seq := fun m =>
    isReal_laurentCoeff hr_in_pos (fun z hz => by
      dsimp only [w₀_fn]
      rw [map_mul, C.hw_sym z ((hr₁W_gt.trans hr₁W_lt_in).trans_le hz.symm.le) (hz.symm ▸ (hr_in_lt_r₂W.trans hr₂W_lt)),
        ← Complex.exp_conj, map_neg, PD.hP_real z]) m
  obtain ⟨hf_diff_real, hq_real⟩ := hreal_fn hw₀_real
  obtain ⟨hf_in_cont0, hf_in_diff0, hf_in_bd0, hf_in_ev0, hf_in_real0⟩ := holo_pos_of_projNeg_zero_dl hr_in_pos hfp_neg
  obtain ⟨hq_cont, hq_diff, hq_bd, hq_ev, hq_real_fn⟩ := holo_neg_of_projNonneg_zero_dl hr_in_pos hqn_nn
  let f_in : ℂ → ℂ := fun z => f z + ∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in : ℂ)) ^ n
  let q_fn : ℂ → ℂ := fun z => ∑' n : ℕ, q_neg (-(n : ℤ) - 1) * (z / (r_in : ℂ)) ^ (-(n : ℤ) - 1)
  let w_star : ℂ → ℂ := fun z => w_ext z * Complex.exp (-PD.P_fn z) + a_fn z * q_fn z
  have hcorr_bd : ∀ z : ℂ, r_in ≤ ‖z‖ → ‖z‖ ≤ min R 2 →
      ‖w_star z - w_ext z * Complex.exp (-PD.P_fn z)‖ ≤ C_corr * τ_def * η := fun z h1 h2 => by
    dsimp only [w_star]; rw [add_sub_cancel_left, norm_mul]
    have ha_b : ‖a_fn z‖ ≤ M_a := (hMa0 z ⟨h1, h2⟩).trans (le_max_left _ _)
    have hq_b : ‖q_fn z‖ ≤ C_m * C_lau * τ_def * η := (hq_bd z h1).trans hq_norm
    calc ‖a_fn z‖ * ‖q_fn z‖ ≤ M_a * (C_m * C_lau * τ_def * η) :=
          mul_le_mul ha_b hq_b (norm_nonneg _) hM_a_pos.le
      _ ≤ (M_a * C_m * C_lau + 1) * τ_def * η := by
          have : 0 ≤ τ_def * η := mul_nonneg hτ_def_pos.le hη.le
          linarith only [this]
  -- Step 2: Every point in the closed collar `K_col = {s e^{it} | r_in ≤ s ≤ ρ + β_def B(t)}` maps into `C.G z 0`.
  have hB_max_S : (β_def + τ_def) * (C_B * η ^ ((3 : ℝ) / 4)) ≤ S_max / 2 := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ S_max / (2 * (β_def + τ_def)) := hB_le_cap.trans P2.hB_S
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
      have : β_def + τ_def ≠ 0 := by linarith
      field_simp [this])
  have hβB_half : β_def * (C_B * η ^ ((3 : ℝ) / 4)) ≤ 1 / 2 := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ 1 / (2 * β_def) := hB_le_cap.trans P2.hB_half
    exact (mul_le_mul_of_nonneg_left h1 hβ_def_pos.le).trans_eq (by field_simp [hβ_def_pos.ne'])
  have hβB_dw : β_def * (C_B * η ^ ((3 : ℝ) / 4)) ≤ d_w := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ d_w / β_def := hB_le_cap.trans P2.hB_dw
    exact (mul_le_mul_of_nonneg_left h1 hβ_def_pos.le).trans_eq (by field_simp [hβ_def_pos.ne'])
  have hβB_dsep : β_def * (C_B * η ^ ((3 : ℝ) / 4)) ≤ d_sep := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ d_sep := hB_le_cap.trans P2.hB_dsep
    have hβ1 : β_def ≤ 1 := P1.hβ_half.trans (by norm_num)
    exact (mul_le_of_le_one_left (mul_nonneg hC_B.le (Real.rpow_nonneg hη.le _)) hβ1).trans h1
  have hβB_R : β_def * (C_B * η ^ ((3 : ℝ) / 4)) ≤ (R - 1) / 2 := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ (R - 1) / 2 / β_def := hB_le_cap.trans P2.hB_R
    exact (mul_le_mul_of_nonneg_left h1 hβ_def_pos.le).trans_eq (by field_simp [hβ_def_pos.ne'])
  have hβB_exps : β_def * (C_B * η ^ ((3 : ℝ) / 4)) ≤ Real.exp C.s₀ - 1 := by
    have h1 : C_B * η ^ ((3 : ℝ) / 4) ≤ (Real.exp C.s₀ - 1) / β_def := hB_le_cap.trans P2.hB_exps
    exact (mul_le_mul_of_nonneg_left h1 hβ_def_pos.le).trans_eq (by field_simp [hβ_def_pos.ne'])
  have hcol_log : ∀ t : ℝ, ∀ s ∈ Icc r_in (ρ + β_def * B t),
      ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 ∧
      |Real.log ‖(s : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖| < C.s₀ := fun t s ⟨hs0, hs1⟩ => by
    have hs_pos : 0 < s := hr_in_pos.trans_le hs0
    have hn : ‖(s : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_exp_I_mul, mul_one]
    refine ⟨norm_ne_zero_iff.mp (by rw [hn]; linarith), ?_⟩
    rw [hn, abs_lt]; constructor
    · by_cases hs_lt1 : s < 1
      · have h := (C.hr₀_log ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
          ((hr₁_gt.trans hr_in_r₁).trans_le (by rw [hn]; exact hs0)) (by rw [hn]; exact hs_lt1)).2
        rw [hn] at h
        have h1 : -C.s₀ < -|Real.log s| := by linarith only [h]
        exact h1.trans_le (neg_abs_le (Real.log s))
      · push Not at hs_lt1
        have hnn : 0 ≤ Real.log s := Real.log_nonneg hs_lt1
        linarith only [hnn, C.hs₀]
    · have hhi : s < Real.exp C.s₀ := by
        have hβt : β_def * B t ≤ Real.exp C.s₀ - 1 :=
          (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_exps
        linarith
      exact (Real.log_lt_iff_lt_exp hs_pos).mpr hhi
  have hcol_P_mem : ∀ t : ℝ, ∀ s ∈ Icc r_in (ρ + β_def * B t),
      ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈ Ω_P := fun t s ⟨hs0, hs1⟩ =>
    hΩP_ray t s ⟨hr_in_pos.le.trans hs0, by linarith⟩
  have hcol_depth : ∀ t : ℝ, ∀ s ∈ Icc (1 - d₀) (ρ + β_def * B t),
      ∃ (ζ_m : ℂ) (θ : ℝ) (x : ℂ),
        ζ_m ∈ A.centers ∧ θ ∈ Icc (-A.r_arc) A.r_arc ∧
        ζ_m * Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) ∧
        x ∈ U ∧
        let ζ := Complex.exp (Complex.I * (t : ℂ))
        let z := (s : ℂ) * ζ
        let S := (1 - s) + (β_def + τ_def) * B t
        A.F_rc ζ_m θ (angleParam (angleOf ζ z)) x = w_star z ∧
        c_b * S ≤ 1 - ‖x‖ ∧
        1 - ‖x‖ ≤ C_b * S ∧
        ‖x - W_phi w_ext PD.ϕ_star t‖ ≤ C_b * S ∧
        ‖angleParam (p := p) (angleOf ζ z)‖ ≤ A.s₂ / 4 ∧
        z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ := fun t s ⟨hs_lo, hs_hi⟩ => by
    have hd₀_r1 : d₀ ≤ (1 - r_in) / 2 := P1.hd₀_rin
    have hs0 : r_in ≤ s := by linarith [hd₀_r1, hr_in_1]
    have hlog := hcol_log t s ⟨hs0, hs_hi⟩
    let d : ℝ := 1 - s
    have hd_lo : η - β_def * B t ≤ d := by dsimp only [d, ρ] at hs_hi ⊢; linarith
    have hd_hi : d ≤ d₀ := by dsimp only [d]; linarith
    obtain ⟨ζ_m, hζ_m, θ, hθ_lt, hζ_eq⟩ := A.hcover _ (exp_I_mul_mem_T t)
    have hθ_mem : θ ∈ Icc (-A.r_arc) A.r_arc := abs_le.mp hθ_lt.le
    let ζ := Complex.exp (Complex.I * (t : ℂ))
    let z := ((1 - d : ℝ) : ℂ) * ζ
    have hz_eq : z = (s : ℂ) * ζ := by dsimp only [z, d]; congr 1; push_cast; ring
    have hS_le : d + (β_def + τ_def) * B t ≤ S_max := by
      have h1 : (β_def + τ_def) * B t ≤ S_max / 2 :=
        (mul_le_mul_of_nonneg_left (hB_hi t) (add_nonneg hβ_def_pos.le hτ_def_pos.le)).trans hB_max_S
      linarith only [hd_hi, P1.hd₀_S, h1]
    have htz_s4 : ‖angleParam (p := p) (angleOf ζ z)‖ ≤ A.s₂ / 4 := by
      rw [norm_angleParam]
      have hd_half : |d| ≤ 1 / 2 := by
        have hβB_t : β_def * B t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_half
        rw [abs_le]; exact ⟨by linarith only [hd_lo, hβB_t, hη], by linarith only [hd_hi, P1.hd₀_half]⟩
      have h1md : 0 < 1 - d := by linarith [(abs_le.mp hd_half).2]
      have hτ_eq : angleOf ζ z = -Complex.I * (Real.log (1 - d) : ℂ) := by
        dsimp only [angleOf, z]; rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)),
          Complex.ofReal_log h1md.le]
      rw [hτ_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hl := abs_le.mp (abs_log_one_sub_add_le hd_half)
      have hd_S : |d| ≤ S_max := by
        have hβB_nn : 0 ≤ β_def * B t := mul_nonneg hβ_def_pos.le (hη.le.trans (hB_lo t))
        have hτB_nn : 0 ≤ τ_def * B t := mul_nonneg hτ_def_pos.le (hη.le.trans (hB_lo t))
        have hβB_le : β_def * B t ≤ (β_def + τ_def) * B t := by linarith only [hτB_nn]
        have hβτB_S : (β_def + τ_def) * B t ≤ S_max / 2 :=
          (mul_le_mul_of_nonneg_left (hB_hi t) (add_nonneg hβ_def_pos.le hτ_def_pos.le)).trans hB_max_S
        rw [abs_le]; exact ⟨by linarith only [hd_lo, hη, hβB_le, hβτB_S, P1.hS_max_pos],
          by linarith only [hS_le, hβB_nn, hτB_nn]⟩
      have hS_s2 : S_max ≤ A.s₂ / 8 := P1.hS_s2
      have hdsq : 2 * d ^ 2 ≤ |d| := by
        rw [← sq_abs d]
        nlinarith only [abs_nonneg d, hd_half]
      have h2d2 : 2 * d ^ 2 ≤ S_max := hdsq.trans hd_S
      have hd_abs := abs_le.mp hd_S
      rw [abs_le]
      exact ⟨by linarith only [hl.1, h2d2, hd_abs.2, hS_s2],
             by linarith only [hl.2, h2d2, hd_abs.1, hS_s2]⟩
    have hG_z : C.G z 0 = A.F_rc ζ_m θ (angleParam (angleOf ζ z)) '' U := by
      have h := A.hG_rc ζ_m hζ_m θ hθ_mem (angleParam (angleOf ζ z)) (mem_ball_zero_iff.mpr (by linarith [A.hs₂]))
      rw [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num))
        (by rw [hz_eq]; exact hlog.1), paramE_angleParam] at h
      exact h
    have hG_o : IsOpen (C.G z 0) := by
      rw [hz_eq]; exact C.hG_open _ 0 hlog.1 hlog.2 (fun _ => by simp [C.hs₀])
    have hP_diff_d : ‖PD.P_fn z - PD.P_fn ζ‖ ≤ C_P * τ_def * |d| := by
      have hseg_sub : ∀ w ∈ segment ℝ ζ z, w ∈ Ω_P := fun w hw => by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
        have hsm : a • ζ + b • z = ((a + b * s : ℝ) : ℂ) * ζ := by
          rw [hz_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
        rw [hsm]
        refine hΩP_ray t (a + b * s) ⟨by
          have : 0 ≤ b * s := mul_nonneg hb (hr_in_pos.le.trans hs0)
          linarith only [ha, this], ?_⟩
        have h1 : 1 ≤ 1 + β_def * B t := by linarith only [mul_nonneg hβ_def_pos.le (hη.le.trans (hB_lo t))]
        have h2 : s ≤ 1 + β_def * B t := by linarith only [hs_hi, hη]
        have h3 : a * 1 + b * s ≤ a * (1 + β_def * B t) + b * (1 + β_def * B t) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        rw [show a * (1 + β_def * B t) + b * (1 + β_def * B t) = (a + b) * (1 + β_def * B t) by ring,
          hab, one_mul] at h3
        linarith only [h3]
      have h := (convex_segment ζ z).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hΩP_diff.differentiableAt (hΩP_open.mem_nhds (hseg_sub w hw))).hasDerivAt.hasDerivWithinAt)
        (fun w hw => hΩP_deriv w (hseg_sub w hw))
        (left_mem_segment ℝ ζ z) (right_mem_segment ℝ ζ z)
      have hlen : ‖z - ζ‖ = |d| := by
        rw [show z - ζ = ((-d : ℝ) : ℂ) * ζ by dsimp only [z]; push_cast; ring,
          norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rwa [hlen] at h
    have hsr : C_err * S_max + (M_w1 * C_P + C_P + C_corr) * τ_def ≤ c_min / 2 := by
      have h1' := (le_div_iff₀ (by positivity : 0 < 8 * C_err)).mp P1.hS_err
      have h2' := (le_div_iff₀ (by positivity : 0 < 4 * (M_w1 * C_P + C_P + C_corr))).mp P1.hτ_err
      linarith
    have hlin_b : 2 * M_lin * Real.sqrt C_1 * Real.sqrt S_max < c_min / 8 ∧
        2 * M_lin / Real.sqrt (c_min / 16) * Real.sqrt S_max ≤ 1 / 2 := ⟨P1.hS_lin1, P1.hS_lin2⟩
    have hs_R : s ≤ R := by
      have hβt : β_def * B t ≤ (R - 1) / 2 :=
        (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_R
      linarith
    have hs_2 : s ≤ 2 := by
      have hβt : β_def * B t ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_half
      linarith
    have hzn : ‖z‖ = s := by
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_in_pos.le.trans hs0), norm_exp_I_mul, mul_one]
    have hcol_res := collar_depth_via_linear_error A P hM_w1 hM_w2 hd_w hw_T hw_d1 hw_tay
      hτ_def_pos hτ_le_1 hβ_def_pos hβ_le_τ hβ_abs hC_P_pos hC_corr_pos hC_B hη hsqrt_η_δ
      hd₀_pos P1.hd₀_half P1.hd₀_dw
      (by linarith [P1.hS_s2])
      (by linarith [P1.hd₀_S, hB_max_S])
      P1.hS_max_le1 hβB_half hβB_dw hsr hlin_b
      (by have h2 : max (8 : ℝ) (2 * A.C_65) ≤ max (8 : ℝ) (2 * A.C_65) + C_P := by linarith [hC_P_pos]
          exact (mul_le_mul_of_nonneg_right h2 hS_max_pos.le).trans
            ((mul_le_mul_of_nonneg_left P1.hS_inv (by positivity)).trans_eq (mul_one_div_cancel (by positivity))))
      (by have h2 : 8 + C_P ≤ max (8 : ℝ) (2 * A.C_65) + C_P := by linarith [le_max_left (8 : ℝ) (2 * A.C_65)]
          exact (mul_le_mul_of_nonneg_right h2 hS_max_pos.le).trans
            ((mul_le_mul_of_nonneg_left P1.hS_inv (by positivity)).trans_eq (mul_one_div_cancel (by positivity))))
      hζ_m hθ_mem hζ_eq (hB_lo t) (hB_hi t) (PD.hϕ_bound t)
      (PD.hP_re_bounds t).1 (PD.hP_re_bounds t).2 (PD.hP_im_eq t)
      hP_diff_d (hcorr_bd z (by rw [hzn]; exact hs0) (by rw [hzn]; exact le_min hs_R hs_2))
      hd_lo hd_hi hG_z hG_o
    obtain ⟨x, hxU, hFx, hd_lo_x, hd_hi_x, hdisp_x⟩ := hcol_res
    refine ⟨ζ_m, θ, x, hζ_m, hθ_mem, hζ_eq, hxU, ?_, hd_lo_x, hd_hi_x, ?_, ?_, ?_, ?_⟩
    · have hz_eq' : ((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) =
          (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := hz_eq
      dsimp only [z, ζ] at hFx ⊢
      rwa [hz_eq'] at hFx
    · simpa only [W_phi, show -Complex.I * (PD.ϕ_star t : ℂ) = ((-PD.ϕ_star t : ℝ) : ℂ) * Complex.I by push_cast; ring] using hdisp_x
    · have hz_eq' : ((1 - d : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) =
          (s : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := hz_eq
      dsimp only [z, ζ] at htz_s4 ⊢
      rwa [hz_eq'] at htz_s4
    · exact hlog.1
    · exact hlog.2
  have hcol_w_mem : ∀ t : ℝ, ∀ s ∈ Icc r_in (ρ + β_def * B t),
      r₁ < s ∧ s < R ∧ w_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈
        C.G ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) 0 := fun t s ⟨hs0, hs1⟩ => by
    have hsr1 : r₁ < s := (by dsimp only [r_a, r_in]; linarith : r₁ < r_in).trans_le hs0
    have hsR : s < R := by
      have hβt : β_def * B t ≤ (R - 1) / 2 :=
        (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_R
      linarith
    refine ⟨hsr1, hsR, ?_⟩
    by_cases hinner : s ≤ 1 - d₀
    · have hn : ‖(s : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_in_pos.le.trans hs0), norm_exp_I_mul, mul_one]
      apply hε_ann_sub _ (by rw [hn]; exact hs0) (by rw [hn]; exact hinner)
      have hcw_eq : w_ext ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) = C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) :=
        hw_eq _ (by rw [hn]; exact hsr1) (by rw [hn]; linarith [hd₀_pos])
      have hP_b : ‖PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤ τ_def * C_in_ann * η := by
        have hd0_lo : 0 ≤ 1 - d₀ := by linarith only [P1.hd₀_half]
        have hd0_lt1 : 1 - d₀ < 1 := by linarith only [hd₀_pos]
        have h := PD.hP_inner_bound (1 - d₀) hd0_lo hd0_lt1 _
          (mem_closedBall_zero_iff.mpr (by rw [hn]; exact hinner))
        rw [hWC0, show 1 - (1 - d₀) = d₀ by ring] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ_def_pos.le) hη.le)
      have hexp_b : ‖Complex.exp (-PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) - 1‖ ≤ 2 * (τ_def * C_in_ann * η) := by
        have h := Complex.norm_exp_sub_one_le (x := -PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          (by rw [norm_neg]; exact hP_b.trans hτ_Cin_η)
        rw [norm_neg] at h; exact h.trans (mul_le_mul_of_nonneg_left hP_b (by norm_num))
      have hcw_b : ‖C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤ M_w_ann :=
        (hMwa0 _ ⟨by rw [hn]; exact hs0, by rw [hn]; exact hinner⟩).trans (le_max_left _ _)
      have hco := hcorr_bd _ (by rw [hn]; exact hs0) (by rw [hn]; exact le_min hsR.le (by linarith [hd₀_pos]))
      have htri := norm_add_le
        (w_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) -
          w_ext ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (-PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))))
        (C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
          (Complex.exp (-PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) - 1))
      rw [hcw_eq] at htri hco
      have heq_s : w_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
          (w_star ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) -
            C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (-PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) +
          C.w ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
            (Complex.exp (-PD.P_fn ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) - 1) := by ring
      rw [heq_s]
      have hmul_b := (norm_mul _ _).le.trans (mul_le_mul hcw_b hexp_b (norm_nonneg _) hM_w_ann_pos.le)
      linarith [hε_ann_ctrl]
    · push Not at hinner
      obtain ⟨ζ_m, θ, x, hζ_m, hθ_mem, hζ_eq, hxU, hFx, _, _, _, htz_s4, hz_ne, hlog⟩ :=
        hcol_depth t s ⟨hinner.le, hs1⟩
      have hG_z : C.G ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) 0 =
          A.F_rc ζ_m θ (angleParam (angleOf (Complex.exp (Complex.I * (t : ℂ)))
            ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) '' U := by
        have h := A.hG_rc ζ_m hζ_m θ hθ_mem (angleParam (angleOf (Complex.exp (Complex.I * (t : ℂ)))
          ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) (mem_ball_zero_iff.mpr (by linarith [A.hs₂]))
        rw [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)) hz_ne,
          paramE_angleParam] at h
        exact h
      rw [hG_z]; exact ⟨x, hxU, hFx⟩
  -- Build open conjugation-symmetric neighborhood `Ω_sol` and glue `f_star`!
  let Ω_out_open : Set ℂ := {z : ℂ | z ∈ Ω_P ∧ r₁ < ‖z‖ ∧ ‖z‖ < min R (1 + d_sep) ∧ r_in < ‖z‖ ∧
    z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w_star z ∈ C.G z 0}
  have hw_star_diff : DifferentiableOn ℂ w_star {z : ℂ | z ∈ Ω_P ∧ r₁ < ‖z‖ ∧ ‖z‖ < min R (1 + d_sep) ∧ r_in < ‖z‖} := by
    intro z ⟨hzP, h1, h2, h3⟩
    have ho1 : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hw1 : DifferentiableAt ℂ w_ext z := hw_d.differentiableAt (ho1.mem_nhds ⟨h1, h2.trans_le (min_le_left _ _)⟩)
    have hw2 : DifferentiableAt ℂ (fun w => Complex.exp (-PD.P_fn w)) z :=
      (hΩP_diff.differentiableAt (hΩP_open.mem_nhds hzP)).neg.cexp
    have ha1 : DifferentiableAt ℂ a_fn z :=
      ha_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hr₁W_lt_in.trans h3))
    have hq1 : DifferentiableAt ℂ q_fn z :=
      hq_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds h3)
    exact ((hw1.mul hw2).add (ha1.mul hq1)).differentiableWithinAt
  have hΩ_out_open : IsOpen Ω_out_open := by
    have hbase : IsOpen {z : ℂ | z ∈ Ω_P ∧ r₁ < ‖z‖ ∧ ‖z‖ < min R (1 + d_sep) ∧ r_in < ‖z‖} :=
      hΩP_open.inter ((isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_norm)))
    have heq : Ω_out_open = {z : ℂ | z ∈ Ω_P ∧ r₁ < ‖z‖ ∧ ‖z‖ < min R (1 + d_sep) ∧ r_in < ‖z‖} ∩
        ((fun z : ℂ => (z, w_star z)) ⁻¹' {q : ℂ × ℂ | q.1 ≠ 0 ∧ |Real.log ‖q.1‖| < C.s₀ ∧ q.2 ∈ C.G q.1 0}) := by
      ext z; simp only [Ω_out_open, mem_inter_iff, mem_preimage, mem_setOf_eq]; tauto
    rw [heq]
    exact (continuousOn_id.prodMk hw_star_diff.continuousOn).isOpen_inter_preimage hbase C.hdom_z_open
  let Ω_raw : Set ℂ := ball (0 : ℂ) r_mid ∪ Ω_out_open
  let Ω_sol : Set ℂ := Ω_raw ∩ (conj '' Ω_raw)
  have hΩ_raw_open : IsOpen Ω_raw := isOpen_ball.union hΩ_out_open
  have hΩ_open : IsOpen Ω_sol := hΩ_raw_open.inter (Complex.conjCLE.toHomeomorph.isOpen_image.mpr hΩ_raw_open)
  have hΩ_conj : ∀ z ∈ Ω_sol, conj z ∈ Ω_sol := fun z ⟨h1, w, hw, heq⟩ => by
    refine ⟨?_, z, h1, rfl⟩
    have : conj z = w := by rw [← heq, Complex.conj_conj]
    rwa [this]
  have hcol_in_raw : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (ρ + β_def * B t),
      ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈ Ω_raw := fun t s ⟨hs0, hs1⟩ => by
    by_cases hlt : s < r_mid
    · left; rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_exp_I_mul, mul_one]; exact hlt
    · push Not at hlt; right
      have hs_in : r_in ≤ s := hr_mid_gt.le.trans hlt
      have hn : ‖(s : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_exp_I_mul, mul_one]
      have hlog := hcol_log t s ⟨hs_in, hs1⟩
      have hwm := hcol_w_mem t s ⟨hs_in, hs1⟩
      have hβt : β_def * B t < d_sep := by
        have h1 : B t ≤ d_sep := (hB_hi t).trans (hB_le_cap.trans P2.hB_dsep)
        have h2 : β_def * B t ≤ (1 / 2 : ℝ) * d_sep :=
          mul_le_mul P1.hβ_half h1 (hη.le.trans (hB_lo t)) (by norm_num)
        linarith only [h2, hd_sep]
      refine ⟨hcol_P_mem t s ⟨hs_in, hs1⟩, ?_, ?_, ?_, hlog.1, hlog.2, hwm.2.2⟩
      · rw [hn]; exact hwm.1
      · rw [hn]; exact lt_min hwm.2.1 (by linarith only [hs1, hβt, hη])
      · rw [hn]; exact hr_mid_gt.trans_le hlt
  have hΩ_collar : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) (ρ + β_def * B t),
      ((s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ∈ Ω_sol := fun t s hs => by
    refine ⟨hcol_in_raw t s hs, (s : ℂ) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ)), ?_, ?_⟩
    · refine hcol_in_raw (-t) s ?_; rwa [hB_even t]
    · rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]
  -- Define `f_star` by gluing `f_in` and `y_out z := C.π z 0 (w_star z)` across `‖z‖ = r_in`.
  let y_out : ℂ → ℂ := fun z => C.π z 0 (w_star z)
  let f_star : ℂ → ℂ := fun z => if ‖z‖ ≤ r_in then f_in z else y_out z
  have hf_ball_d : DifferentiableOn ℂ f (ball 0 1) :=
    ((values_diff c₀).differentiableOn.fst.mul hu.diff.snd).sub
      ((values_diff c₀).differentiableOn.snd.mul hu.diff.fst)
  have hf_in_cont : ContinuousOn f_in (closedBall 0 r_in) :=
    (hf_ball_d.continuousOn.mono (closedBall_subset_ball hr_in_1)).add hf_in_cont0
  have hf_in_diff : DifferentiableOn ℂ f_in (ball 0 r_in) :=
    (hf_ball_d.mono (ball_subset_ball hr_in_1.le)).add hf_in_diff0
  have hmid_sub_col : ∀ z : ℂ, r_in ≤ ‖z‖ → ‖z‖ ≤ r_mid →
      z ∈ Ω_P ∧ r₁ < ‖z‖ ∧ ‖z‖ < R ∧ z ≠ 0 ∧ |Real.log ‖z‖| < C.s₀ ∧ w_star z ∈ C.G z 0 := fun z h1 h2 => by
    have hze : ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      simpa only [mul_comm (z.arg : ℂ) Complex.I] using this
    have hs_hi : ‖z‖ ≤ ρ + β_def * B z.arg := by
      have : r_mid ≤ 1 - d₀ := by
        dsimp only [r_mid, r_b]; linarith [P1.hd₀_rin]
      have : 1 - d₀ ≤ ρ := by dsimp only [ρ]; linarith [hη_le_d0]
      linarith [mul_nonneg hβ_def_pos.le (hη.le.trans (hB_lo z.arg))]
    have hlog := hcol_log z.arg ‖z‖ ⟨h1, hs_hi⟩
    have hwm := hcol_w_mem z.arg ‖z‖ ⟨h1, hs_hi⟩
    have hPm := hcol_P_mem z.arg ‖z‖ ⟨h1, hs_hi⟩
    rw [hze] at hlog hwm hPm
    exact ⟨hPm, hwm.1, hwm.2.1, hlog.1, hlog.2, hwm.2.2⟩
  have hw_star_cont_mid : ContinuousOn w_star {z : ℂ | r_in ≤ ‖z‖ ∧ ‖z‖ ≤ r_mid} := by
    intro z ⟨h1, h2⟩
    have hm := hmid_sub_col z h1 h2
    have h1' : ContinuousAt w_ext z := (hw_d.continuousOn.continuousAt
      (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨hm.2.1, hm.2.2.1⟩))
    have h2' : ContinuousAt (fun w => Complex.exp (-PD.P_fn w)) z :=
      (PD.hP_diff.continuousOn.continuousAt (PD.hΩ_open.mem_nhds (PD.hD_sub (mem_closedBall_zero_iff.mpr (h2.trans (hr_mid_lt.trans hr_b_1).le))))).neg.cexp
    have h3' : ContinuousAt a_fn z :=
      ha_d.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hr₁W_lt_in.trans_le h1))
    have h4' : ContinuousWithinAt q_fn {w : ℂ | r_in ≤ ‖w‖} z := hq_cont z h1
    exact ((h1'.mul h2').continuousWithinAt.add (h3'.continuousWithinAt.mul (h4'.mono fun _ hw => hw.1)))
  have hyout_cont : ContinuousOn y_out {z : ℂ | r_in ≤ ‖z‖ ∧ ‖z‖ ≤ r_mid} :=
    C.hπ_diff_z.continuousOn.comp (continuousOn_id.prodMk hw_star_cont_mid)
      fun z hz => let hm := hmid_sub_col z hz.1 hz.2; ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  have hyout_diff : DifferentiableOn ℂ y_out {z : ℂ | r_in < ‖z‖ ∧ ‖z‖ < r_mid} :=
    C.hπ_diff_z.comp (differentiableOn_id.prodMk
      (hw_star_diff.mono fun z hz => by
        have hm := hmid_sub_col z hz.1.le hz.2.le
        exact ⟨hm.1, hm.2.1, lt_min hm.2.2.1 (by linarith only [hz.2, hr_mid_lt, hr_b_1, hd_sep]), hz.1⟩))
      fun z hz => let hm := hmid_sub_col z hz.1.le hz.2.le; ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  have hagree : ∀ z : ℂ, ‖z‖ = r_in → f_in z = y_out z := fun z hz => by
    have hf_in_eq : f_in z = evalA r_in f₀Seq z := by
      have hfe0 := hf_in_ev0 z hz
      change (∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in : ℂ)) ^ n) = evalA r_in (f₀Seq - fSeq_r) z at hfe0
      dsimp only [f_in]; rw [hfe0]
      have hf_ev : evalA r_in fSeq_r z = f z := by
        have hKc : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} := hKs_comp
        obtain ⟨Bf, hBf⟩ := hKc.exists_bound_of_continuousOn
          (hfW_d.continuousOn.mono fun w hw =>
            ⟨((le_max_left r₁W r₁).trans_lt hs₁_lo).trans_le hw.1, hw.2.trans_lt hs₂_hi⟩)
        exact evalA_laurentSeq hr₁W_pos ((le_max_left r₁W r₁).trans_lt hs₁_lo) hs₁_in hs₂_in hs₂_hi
          (le_max_right Bf 0) hfW_d (fun w w1 w2 => (hBf w ⟨w1, w2⟩).trans (le_max_left _ _))
          (by rw [hz]; exact hs₁_in) (by rw [hz]; exact hs₂_in)
      rw [← hf_ev, ← evalA_add r_in _ _ hz hr_in_pos, add_sub_cancel]
    have hfd_lt : ‖f_in z - f z‖ < ρ_W := by
      dsimp only [f_in]; rw [add_sub_cancel_left]
      exact ((hf_in_bd0 z (mem_closedBall_zero_iff.mpr hz.le)).trans_lt hf_diff_norm).trans_le
        ((min_le_left _ _).trans (by linarith [hρ_W]))
    have hw₀_ev : evalA r_in w₀Seq z = w₀_fn z := by
      obtain ⟨Bw, hBw⟩ := hKs_comp.exists_bound_of_continuousOn
        (hw₀_diff.continuousOn.mono fun w hw =>
          ⟨((le_max_left r₁W r₁).trans_lt hs₁_lo).trans_le hw.1, hw.2.trans_lt hs₂_hi⟩)
      exact evalA_laurentSeq hr₁W_pos ((le_max_left r₁W r₁).trans_lt hs₁_lo) hs₁_in hs₂_in hs₂_hi
        (le_max_right Bw 0) hw₀_diff (fun w w1 w2 => (hBw w ⟨w1, w2⟩).trans (le_max_left _ _))
        (by rw [hz]; exact hs₁_in) (by rw [hz]; exact hs₂_in)
    have hm := hmatch_eq z hz
    have hqez := hq_ev z hz; change q_fn z = evalA r_in q_neg z at hqez
    rw [← hf_in_eq, hw₀_ev, ← hqez] at hm
    have hw_eq_z : w₀_fn z = w_ext z * Complex.exp (-PD.P_fn z) := by
      dsimp only [w₀_fn]; congr 1
      exact (hw_eq z ((by dsimp only [r_a, r_in]; linarith : r₁ < r_in).trans_eq hz.symm)
        (hz.symm ▸ hr_in_1)).symm
    rw [hw_eq_z] at hm
    dsimp only [y_out, w_star, a_fn]; rw [← hm]
    exact (hW_mem (z, f_in z) ⟨hz.symm ▸ hr₁W_lt_in, hz.symm ▸ hr_in_lt_r₂W⟩ hfd_lt).2.symm
  have hf_mid_diff : DifferentiableOn ℂ f_star (ball 0 r_mid) :=
    glue_across_circle hr_in_pos hr_mid_gt hf_in_cont hf_in_diff hyout_cont hyout_diff hagree
  have hf_diff : DifferentiableOn ℂ f_star Ω_sol := fun z hz => by
    rcases hz.1 with hz_m | hz_o
    · exact ((hf_mid_diff.differentiableAt (isOpen_ball.mem_nhds hz_m)).differentiableWithinAt)
    · have hev : f_star =ᶠ[𝓝 z] y_out := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_o.2.2.2.1] with w hw
        dsimp only [f_star]; exact if_neg (not_le.mpr hw)
      have hy_d : DifferentiableAt ℂ y_out z :=
        (C.hπ_diff_z.comp (differentiableOn_id.prodMk (hw_star_diff.mono (s := Ω_out_open)
          (fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩)))
          (fun w hw => ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩)).differentiableAt
          (hΩ_out_open.mem_nhds hz_o)
      exact (hy_d.congr_of_eventuallyEq hev).differentiableWithinAt
  have hf_real : ∀ z ∈ Ω_sol, f_star (conj z) = conj (f_star z) := fun z hz => by
    dsimp only [f_star]; rw [Complex.norm_conj]
    split_ifs with hle
    · have hf_s : f (conj z) = conj (f z) := by
        dsimp only [f]; unfold det
        have hc_r : values c₀ (conj z) = (conj (values c₀ z).1, conj (values c₀ z).2) := by
          ext1 <;> simp [values, atC_conj]
        have hu_r : u (conj z) = (conj (u z).1, conj (u z).2) := hu.symm z (mem_ball_zero_iff.mpr (hle.trans_lt hr_in_1))
        rw [hc_r, hu_r]; simp [map_sub, map_mul]
      have hfr := hf_in_real0 hf_diff_real z (mem_closedBall_zero_iff.mpr hle)
      change (∑' n : ℕ, (f₀Seq - fSeq_r) n * (conj z / (r_in : ℂ)) ^ n) =
        conj (∑' n : ℕ, (f₀Seq - fSeq_r) n * (z / (r_in : ℂ)) ^ n) at hfr
      dsimp only [f_in]; rw [map_add, hf_s, hfr]
    · push Not at hle
      have hzo : z ∈ Ω_out_open := by
        rcases hz.1 with hzm | hzo
        · have hm := hmid_sub_col z hle.le (mem_ball_zero_iff.mp hzm).le
          exact ⟨hm.1, hm.2.1, lt_min hm.2.2.1 (by linarith [mem_ball_zero_iff.mp hzm, hr_mid_lt, hr_b_1, hd_sep]),
            hle, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
        · exact hzo
      have hws_sym : w_star (conj z) = conj (w_star z) := by
        have hqr := hq_real_fn hq_real z hle.le; change q_fn (conj z) = conj (q_fn z) at hqr
        dsimp only [w_star]
        rw [map_add, map_mul, map_mul, hw_sym z hzo.2.1 (hzo.2.2.1.trans_le (min_le_left _ _)),
          ← Complex.exp_conj, map_neg, PD.hP_real z, ha_sym z (hr₁W_lt_in.trans hle), hqr]
      dsimp only [y_out]; rw [hws_sym]
      have hpc := C.hπ_conj z 0 hzo.2.2.2.2.1 hzo.2.2.2.2.2.1 (fun _ => by simp [C.hs₀]) (w_star z) hzo.2.2.2.2.2.2
      change C.π (conj z) 0 (conj (w_star z)) = conj (C.π z 0 (w_star z))
      convert hpc using 2
      ext i <;> simp
  have havoid : ∀ z ∈ Ω_sol, ∀ i : Fin p, i ≠ i₀ →
      product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0) ≠ 0 := fun z hz i hi => by
    dsimp only [f_star]; split_ifs with hle
    · have hfd_lt : ‖f_in z - f z‖ < δ_f := by
        dsimp only [f_in]; rw [add_sub_cancel_left]
        exact ((hf_in_bd0 z (mem_closedBall_zero_iff.mpr hle)).trans_lt hf_diff_norm).trans_le (min_le_right _ _)
      exact hδ_f_sub z (mem_closedBall_zero_iff.mpr hle) (f_in z) hfd_lt i
    · push Not at hle
      have hzo : z ∈ Ω_out_open := by
        rcases hz.1 with hzm | hzo
        · have hm := hmid_sub_col z hle.le (mem_ball_zero_iff.mp hzm).le
          exact ⟨hm.1, hm.2.1, lt_min hm.2.2.1 (by linarith [mem_ball_zero_iff.mp hzm, hr_mid_lt, hr_b_1, hd_sep]),
            hle, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
        · exact hzo
      have hav := C.hπ_avoids z 0 hzo.2.2.2.2.1 hzo.2.2.2.2.2.1 (fun _ => by simp [C.hs₀]) (w_star z) hzo.2.2.2.2.2.2
      have hdet_ne : det (values (V i₀) z) (values (V i) z) ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc_det
          ((hsep_bd z (hr_in_sep.trans hle).le (hzo.2.2.1.trans_le (min_le_right _ _)).le).1 i₀ i hi.symm)))
      rw [product_affine_eq_det_sub_puncture hdet_ne]
      refine mul_ne_zero hdet_ne (sub_ne_zero.mpr fun heq => hav ?_)
      exact ⟨⟨i, hi⟩, mem_univ _, heq.symm⟩
  -- Step 3: eq. (8.8) on the ENTIRE closed collar `s ∈ [ρ, ρ + β_def * B t]`.
  have h88 : ∀ t : ℝ, ∀ s ∈ Icc ρ (ρ + β_def * B t),
      let z := (s : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      ‖f_star z‖ + ∑ i ∈ Finset.univ.erase i₀,
        ‖product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0)‖⁻¹ ≤
      Real.exp (C_88 * herglotzH W (W.t_phi PD.ϕ_star) t) := fun t s ⟨hs_lo, hs_hi⟩ => by
    have hs_ge_d0 : 1 - d₀ ≤ s := by dsimp only [ρ] at hs_lo; linarith [hη_le_d0]
    have hs_gt_rin : r_in < s := by
      linarith [P1.hd₀_rin, hr_in_1]
    obtain ⟨ζ_m, θ, x, hζ_m, hθ_mem, hζ_eq, hxU, hFx, hd_lo_x, hd_hi_x, hdisp_x, htz_s4, hz_ne, hlog⟩ :=
      hcol_depth t s ⟨hs_ge_d0, hs_hi⟩
    let ζ := Complex.exp (Complex.I * (t : ℂ))
    let z := (s : ℂ) * ζ
    have hS_lo : τ_def * B t ≤ (1 - s) + (β_def + τ_def) * B t := by dsimp only [ρ] at hs_hi; linarith
    have hS_hi : (1 - s) + (β_def + τ_def) * B t ≤ (1 + β_def + τ_def) * B t := by
      dsimp only [ρ] at hs_lo
      have : 1 - s ≤ B t := by linarith only [hs_lo, hB_lo t]
      linarith only [this]
    have hx_lo : c_b_h * B t ≤ 1 - ‖x‖ := by
      dsimp only [c_b_h]
      have := mul_le_mul_of_nonneg_left hS_lo hc_b_pos.le
      linarith only [hd_lo_x, this]
    have hx_hi : 1 - ‖x‖ ≤ C_b_h * B t := by
      dsimp only [C_b_h]
      have := mul_le_mul_of_nonneg_left hS_hi (hc_b_pos.le.trans hc_b_le)
      linarith only [hd_hi_x, this]
    have hx_dp : ‖x - W_phi w_ext PD.ϕ_star t‖ ≤ C_b_h * B t := by
      dsimp only [C_b_h]
      have := mul_le_mul_of_nonneg_left hS_hi (hc_b_pos.le.trans hc_b_le)
      linarith only [hdisp_x, this]
    have hB_b0 : B t ≤ b₀_h := (hB_hi t).trans (hB_le_cap.trans P2.hB_b0)
    -- Bound every horoball height at `x` by `C_h_tot * H(t)`.
    have hhoro := A.hhoroball ζ (exp_I_mul_mem_T t)
    have hsup_le : sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ 0) ξ h ∧ y = horoHeight ξ h x} ≤
        C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t := by
      have hH_ge1 := one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t
      refine csSup_le (by obtain ⟨ξ, h, hp'⟩ := hhoro.1; exact ⟨horoHeight ξ h x, ξ, h, hp', rfl⟩) ?_
      rintro _ ⟨ξ_c, h_c, hcusp, rfl⟩
      by_cases hgt1 : 1 < horoHeight ξ_c h_c x
      · obtain ⟨t_c, a_c, _, hcen, _, _, _, _, hh_bd⟩ :=
          hheight PD.hϕ_allowed (hη.trans_le (hB_lo t)) hB_b0 hxU hx_lo hx_hi hx_dp hcusp hgt1
        rcases W.hcomplete PD.ϕ_star PD.hϕ_allowed PD.hϕ_bound t_c a_c hcen with ⟨j, hjeq, ha_le⟩ | ha_sm
        · have hcd_eq : circDist t t_c = circDist t (W.t_phi PD.ϕ_star j) := by
            dsimp only [circDist]; rw [hjeq]
          rw [hcd_eq] at hh_bd
          have hDj_le : W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) ≤
              5 * (B t + circDist t (W.t_phi PD.ϕ_star j)) := by
            by_cases hle_l : circDist t (W.t_phi PD.ϕ_star j) ≤ W.ℓ j
            · have hℓ_p := (ell_pos_dl hη W j).1
              have hterm : W.ℓ j / 4 ≤ (W.ℓ j) ^ 3 / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 := by
                rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos (by linarith only [hℓ_p, circDist_nonneg t (W.t_phi PD.ϕ_star j)]))]
                have h2l : W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) ≤ 2 * W.ℓ j := by linarith only [hle_l]
                have hsq2 : (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 ≤ 4 * (W.ℓ j) ^ 2 := by
                  have hnn : 0 ≤ W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) := by linarith only [hℓ_p, circDist_nonneg t (W.t_phi PD.ϕ_star j)]
                  nlinarith only [h2l, hnn]
                have := mul_le_mul_of_nonneg_left hsq2 hℓ_p.le
                linarith only [this]
              have hsum_ge : W.ℓ j / 4 ≤ B t := by
                dsimp only [B, herglotzB]
                have := Finset.single_le_sum (f := fun k : Fin W.n_c =>
                  (W.ℓ k) ^ 3 / (W.ℓ k + circDist t (W.t_phi PD.ϕ_star k)) ^ 2)
                  (fun k _ => div_nonneg (pow_nonneg (ell_pos_dl hη W k).1.le 3) (sq_nonneg _)) (Finset.mem_univ j)
                linarith
              linarith [circDist_nonneg t (W.t_phi PD.ϕ_star j)]
            · push Not at hle_l
              have hBp : 0 ≤ B t := hη.le.trans (hB_lo t)
              have hcd : 0 ≤ circDist t (W.t_phi PD.ϕ_star j) := circDist_nonneg t (W.t_phi PD.ϕ_star j)
              linarith only [hle_l, hBp, hcd]
          have hD_pos : 0 < W.ℓ j + circDist t (W.t_phi PD.ϕ_star j) :=
            by linarith [(ell_pos_dl hη W j).1, circDist_nonneg t (W.t_phi PD.ϕ_star j)]
          have hterm_M : W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 ≤
              herglotzM0 W (W.t_phi PD.ϕ_star) t := by
            dsimp only [herglotzM0]
            have h1 := Finset.single_le_sum (f := fun k : Fin W.n_c =>
              W.a0 k / (W.ℓ k + circDist t (W.t_phi PD.ϕ_star k)) ^ 2)
              (fun k _ => div_nonneg (hη.le.trans (W.ha0_ge k)) (sq_nonneg _)) (Finset.mem_univ j)
            linarith [show 0 ≤ 1 / η by positivity]
          have hBd_pos : 0 < B t + circDist t (W.t_phi PD.ϕ_star j) :=
            by linarith [hη.trans_le (hB_lo t), circDist_nonneg t (W.t_phi PD.ϕ_star j)]
          have hfrac : a_c / (B t + circDist t (W.t_phi PD.ϕ_star j)) ^ 2 ≤
              Real.exp 1 * 25 * (W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2) := by
            calc a_c / (B t + circDist t (W.t_phi PD.ϕ_star j)) ^ 2
                ≤ (Real.exp 1 * W.a0 j) / ((W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) / 5) ^ 2 :=
                  div_le_div₀ (by have := hη.le.trans (W.ha0_ge j); positivity) ha_le
                    (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
              _ = Real.exp 1 * 25 * (W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2) := by
                  field_simp [hD_pos.ne']; ring
          calc horoHeight ξ_c h_c x ≤ C_h * (a_c * B t / (B t + circDist t (W.t_phi PD.ϕ_star j)) ^ 2) := hh_bd
            _ = C_h * B t * (a_c / (B t + circDist t (W.t_phi PD.ϕ_star j)) ^ 2) := by ring
            _ ≤ C_h * B t * (Real.exp 1 * 25 * (W.a0 j / (W.ℓ j + circDist t (W.t_phi PD.ϕ_star j)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hfrac (by have := hη.trans_le (hB_lo t); positivity)
            _ ≤ (Real.exp 1 * C_h * 25) * herglotzH W (W.t_phi PD.ϕ_star) t := by
                dsimp only [herglotzH]
                have hmul_M := mul_le_mul_of_nonneg_left hterm_M (show 0 ≤ B t from hη.le.trans (hB_lo t))
                have hmul_C := mul_le_mul_of_nonneg_left hmul_M (show 0 ≤ Real.exp 1 * C_h * 25 by positivity)
                linarith only [hmul_C]
            _ ≤ C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t := by
                refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hH_ge1])
                -- Cleanly ensure `c_b_h ≤ 1` in `C_h_tot`!
                have hc_bh_le1 : c_b_h ≤ 1 := by
                  dsimp only [c_b_h, c_b, c_min]
                  have h1 : 3 * min (1 / 2 : ℝ) (A.c_65 / 2) / 16 ≤ 3 / 32 := by
                    linarith only [min_le_left (1 / 2 : ℝ) (A.c_65 / 2)]
                  have h2 : 0 ≤ 3 * min (1 / 2 : ℝ) (A.c_65 / 2) / 16 := by positivity
                  calc 3 * min (1 / 2 : ℝ) (A.c_65 / 2) / 16 * τ_def
                      ≤ (3 / 32 : ℝ) * 1 := mul_le_mul h1 hτ_le_1 hτ_def_pos.le (by norm_num)
                    _ ≤ 1 := by norm_num
                exact (le_div_self (by positivity) hc_bh_pos hc_bh_le1).trans ((le_max_left _ _).trans (le_max_left _ _))
        · have hB_p : 0 < B t := hη.trans_le (hB_lo t)
          calc horoHeight ξ_c h_c x ≤ C_h * (a_c * B t / (B t + circDist t t_c) ^ 2) := hh_bd
            _ ≤ C_h * (Real.exp 1 * η * B t / B t ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right ha_sm hB_p.le) (sq_pos_of_pos hB_p)
                  (pow_le_pow_left₀ hB_p.le (by linarith [circDist_nonneg t t_c]) 2)) hC_h.le
            _ = Real.exp 1 * C_h * (η / B t) := by field_simp [hB_p.ne']
            _ ≤ Real.exp 1 * C_h * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hB_p).mpr (hB_lo t)) (by positivity)
            _ ≤ C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t := by
                have h1 : Real.exp 1 * C_h ≤ C_h_tot := (le_max_right _ _).trans (le_max_left _ _)
                have h2 : C_h_tot * 1 ≤ C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t :=
                  mul_le_mul_of_nonneg_left hH_ge1 hC_h_tot_pos.le
                linarith only [h1, h2]
      · push Not at hgt1
        have hmul : 1 ≤ C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t :=
          by simpa only [mul_one] using mul_le_mul hC_h_tot_ge1 hH_ge1 zero_le_one (by linarith only [hC_h_tot_ge1])
        linarith only [hgt1, hmul]
    -- Transfer eq. (6.3) from `C.π ζ 0 x` to `f_star z = A.h_rc ζ_m θ t_z (C.π ζ 0 x)`!
    let t_z : Param p := angleParam (angleOf ζ z)
    have htz_4s2 : t_z ∈ ball (0 : Param p) (4 * A.s₂) := mem_ball_zero_iff.mpr (by linarith [htz_s4, A.hs₂])
    have hfz_eq : f_star z = A.h_rc ζ_m θ t_z (C.π ζ 0 x) := by
      dsimp only [f_star]; rw [if_neg (not_le.mpr (by
        rw [show ‖z‖ = s by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_in_pos, hs_gt_rin]),
          norm_exp_I_mul, mul_one]]; exact hs_gt_rin))]
      dsimp only [y_out]; rw [← hFx]
      have hcomm := A.hh_comm_rc ζ_m hζ_m θ hθ_mem t_z htz_4s2 x hxU
      rwa [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)) hz_ne,
        paramE_angleParam] at hcomm
    have hz_sep : 1 - d_sep ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d_sep := by
      have hzn : ‖z‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_in_pos, hs_gt_rin]), norm_exp_I_mul, mul_one]
      have hd0_sep : d₀ ≤ d_sep := P1.hd₀_dsep
      have hβt : β_def * B t ≤ d_sep := (mul_le_mul_of_nonneg_left (hB_hi t) hβ_def_pos.le).trans hβB_dsep
      rw [hzn]; exact ⟨by linarith, by linarith⟩
    have hps_eq : A.h_rc ζ_m θ t_z '' punctureSet V c₀ i₀ ζ 0 = punctureSet V c₀ i₀ z 0 := by
      have h := punctureSet_image_h_rc A hζ_m hθ_mem htz_4s2 (paramE_angleParam _)
        (by rw [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)) hz_ne]; exact hz_ne)
        (by rw [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)) hz_ne]; exact hlog)
      dsimp only at h
      rwa [hζ_eq, paramZ_angleOf (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num)) hz_ne] at h
    have hlip := A.hh_lip_rc ζ_m hζ_m θ hθ_mem t_z htz_4s2
    have hS_ne : (Finset.univ.erase i₀).Nonempty := by
      have : 1 < (Finset.univ : Finset (Fin p)).card := by simp; omega
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; omega)
    obtain ⟨i₁, hi₁⟩ := hS_ne
    have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
    obtain ⟨s₁_p, hs₁_p, hs₁_eq⟩ : ∃ s₁_p ∈ punctureSet V c₀ i₀ ζ 0,
        A.h_rc ζ_m θ t_z s₁_p = puncture V c₀ i₀ z 0 i₁ := by
      have hm : puncture V c₀ i₀ z 0 i₁ ∈ punctureSet V c₀ i₀ z 0 := ⟨⟨i₁, hi₁_ne⟩, mem_univ _, rfl⟩
      rwa [← hps_eq] at hm
    have hs₁_norm : ‖s₁_p‖ ≤ M_punc := by
      obtain ⟨j, _, rfl⟩ := hs₁_p
      exact (hsep_bd ζ (by rw [norm_exp_I_mul]; linarith) (by rw [norm_exp_I_mul]; linarith)).2.1 j.1 j.2
    have hfz_norm : ‖f_star z‖ ≤ 9 * ‖C.π ζ 0 x‖ + 9 * M_punc + M_punc := by
      rw [hfz_eq]
      have h1 := norm_add_le (A.h_rc ζ_m θ t_z (C.π ζ 0 x) - A.h_rc ζ_m θ t_z s₁_p) (A.h_rc ζ_m θ t_z s₁_p)
      rw [sub_add_cancel] at h1
      have h2 := (hlip (C.π ζ 0 x) s₁_p).2
      have h3 := norm_sub_le (C.π ζ 0 x) s₁_p
      have h4 : ‖A.h_rc ζ_m θ t_z s₁_p‖ ≤ M_punc := by
        rw [hs₁_eq]; exact (hsep_bd z hz_sep.1 hz_sep.2).2.1 i₁ hi₁_ne
      linarith
    have hsum_inv : ∑ i ∈ Finset.univ.erase i₀,
        ‖product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0)‖⁻¹ ≤
        (9 / c_det) * ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset,
          ‖C.π ζ 0 x - s_p‖⁻¹ := by
      have hfin_eq : ∀ s_p, s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset ↔
          s_p ∈ punctureSet V c₀ i₀ ζ 0 := fun s_p =>
        (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.mem_toFinset
      let inv_h : Fin p → ℂ := fun i =>
        if hi : i ≠ i₀ then (by
          have hm : puncture V c₀ i₀ z 0 i ∈ punctureSet V c₀ i₀ z 0 := ⟨⟨i, hi⟩, mem_univ _, rfl⟩
          rw [← hps_eq] at hm; exact hm.choose) else 0
      have hinv_mem : ∀ i ∈ Finset.univ.erase i₀, inv_h i ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset := fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [hfin_eq]; dsimp only [inv_h]; rw [dif_pos hne]
        exact (hps_eq.symm.subset ⟨⟨i, hne⟩, mem_univ _, rfl⟩).choose_spec.1
      have hinv_eq : ∀ i ∈ Finset.univ.erase i₀, A.h_rc ζ_m θ t_z (inv_h i) = puncture V c₀ i₀ z 0 i := fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        dsimp only [inv_h]; rw [dif_pos hne]
        exact (hps_eq.symm.subset ⟨⟨i, hne⟩, mem_univ _, rfl⟩).choose_spec.2
      have hinv_inj : Set.InjOn inv_h (Finset.univ.erase i₀ : Set (Fin p)) := fun i₁' hi₁' i₂' hi₂' heq => by
        have hp_eq : puncture V c₀ i₀ z 0 i₁' = puncture V c₀ i₀ z 0 i₂' := by
          rw [← hinv_eq i₁' hi₁', ← hinv_eq i₂' hi₂', heq]
        by_contra hne
        have hd12 : det (vRow V z 0 i₁') (vRow V z 0 i₂') ≠ 0 := by
          unfold vRow rows; simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
          exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc_det
            ((hsep_bd z hz_sep.1 hz_sep.2).1 i₁' i₂' hne)))
        have hd01 : det (vRow V z 0 i₀) (vRow V z 0 i₁') ≠ 0 := by
          unfold vRow rows; simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
          exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc_det
            ((hsep_bd z hz_sep.1 hz_sep.2).1 i₀ i₁' (Finset.mem_erase.mp hi₁').1.symm)))
        have hd02 : det (vRow V z 0 i₀) (vRow V z 0 i₂') ≠ 0 := by
          unfold vRow rows; simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
          exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc_det
            ((hsep_bd z hz_sep.1 hz_sep.2).1 i₀ i₂' (Finset.mem_erase.mp hi₂').1.symm)))
        have hc0_ne : product (vRow V z 0 i₀) (values c₀ z) ≠ 0 := by
          unfold vRow rows; simp [hc z]
        exact puncture_distinct hc0_ne hd01 hd02 hd12 hp_eq
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.univ.erase i₀,
              ‖product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0)‖⁻¹
          ≤ ∑ i ∈ Finset.univ.erase i₀, (9 / c_det) * ‖C.π ζ 0 x - inv_h i‖⁻¹ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hd_ge := (hsep_bd z hz_sep.1 hz_sep.2).1 i₀ i hne.symm
            have hd_ne : det (values (V i₀) z) (values (V i) z) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            rw [product_affine_eq_det_sub_puncture hd_ne, norm_mul, mul_inv, hfz_eq, ← hinv_eq i hi]
            have hlo := (hlip (C.π ζ 0 x) (inv_h i)).1
            have hpos_d : 0 < ‖C.π ζ 0 x - inv_h i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => by
              have hmem : inv_h i ∈ punctureSet V c₀ i₀ ζ 0 := (hfin_eq _).mp (hinv_mem i hi)
              have hG_ζ : C.G ζ 0 = U := C.hG_unit ζ 0 (norm_exp_I_mul t) (fun _ => by simp [C.hs₀]) (fun _ => by simp)
              exact C.hπ_avoids ζ 0 (norm_ne_zero_iff.mp (by rw [norm_exp_I_mul]; norm_num))
                (by rw [norm_exp_I_mul, Real.log_one, abs_zero]; exact C.hs₀) (fun _ => by simp [C.hs₀]) x (hG_ζ ▸ hxU)
                (heq ▸ hmem))
            calc ‖det (values (V i₀) z) (values (V i) z)‖⁻¹ * ‖A.h_rc ζ_m θ t_z (C.π ζ 0 x) - A.h_rc ζ_m θ t_z (inv_h i)‖⁻¹
                ≤ c_det⁻¹ * ((1 / 9 : ℝ) * ‖C.π ζ 0 x - inv_h i‖)⁻¹ :=
                  mul_le_mul (inv_anti₀ hc_det hd_ge) (inv_anti₀ (by positivity) hlo) (by positivity) (by positivity)
              _ = (9 / c_det) * ‖C.π ζ 0 x - inv_h i‖⁻¹ := by field_simp [hc_det.ne', hpos_d.ne']
        _ = ∑ s_p ∈ (Finset.univ.erase i₀).image inv_h, (9 / c_det) * ‖C.π ζ 0 x - s_p‖⁻¹ :=
            (Finset.sum_image (f := fun s_p => (9 / c_det) * ‖C.π ζ 0 x - s_p‖⁻¹) hinv_inj).symm
        _ ≤ ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, (9 / c_det) * ‖C.π ζ 0 x - s_p‖⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun s_p hs_p => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs_p; exact hinv_mem i hi)
              (fun _ _ _ => by positivity)
    have h63 := hhoro.2.2.2.2 x hxU
    have hlog_bd : Real.log (2 + ‖C.π ζ 0 x‖ +
        ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹) ≤
        A.C_63 * (1 + C_h_tot) * herglotzH W (W.t_phi PD.ϕ_star) t := by
      have hH_ge1 := one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t
      calc _ ≤ A.C_63 * (1 + C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t) :=
            h63.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup_le) A.hC_63.le)
        _ ≤ A.C_63 * (1 + C_h_tot) * herglotzH W (W.t_phi PD.ϕ_star) t := by
            have h1 : 1 ≤ herglotzH W (W.t_phi PD.ϕ_star) t := hH_ge1
            have h2 : A.C_63 * (1 + C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t) ≤
                A.C_63 * (herglotzH W (W.t_phi PD.ϕ_star) t + C_h_tot * herglotzH W (W.t_phi PD.ϕ_star) t) :=
              mul_le_mul_of_nonneg_left (add_le_add_left h1 _) A.hC_63.le
            linarith only [h2]
    let K_lin : ℝ := 9 * (1 + M_punc + 1 / c_det) + 1
    have htot_le : ‖f_star z‖ + ∑ i ∈ Finset.univ.erase i₀,
        ‖product (values (V i) z) (cCol V c₀ i₀ z 0 + f_star z • bDir V i₀ z 0)‖⁻¹ ≤
        K_lin * (2 + ‖C.π ζ 0 x‖ +
          ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹) := by
      have hS_nn : 0 ≤ ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹ :=
        Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
      have hpi_nn : 0 ≤ ‖C.π ζ 0 x‖ := norm_nonneg _
      have h9c : 9 / c_det ≤ K_lin := by
        dsimp only [K_lin]; linarith only [hM_punc, show 9 * (1 / c_det) = 9 / c_det by ring]
      have h10m : 9 * M_punc + M_punc ≤ 2 * K_lin := by
        dsimp only [K_lin]; linarith only [hM_punc, show 0 < 1 / c_det by positivity]
      have h9 : (9 : ℝ) ≤ K_lin := by
        dsimp only [K_lin]; linarith only [hM_punc, show 0 < 1 / c_det by positivity]
      have hK_nn : 0 ≤ K_lin := by linarith only [h9]
      have h1 : 9 * ‖C.π ζ 0 x‖ ≤ K_lin * ‖C.π ζ 0 x‖ := mul_le_mul_of_nonneg_right h9 hpi_nn
      have h2 : (9 / c_det) * ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹ ≤
          K_lin * ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹ :=
        mul_le_mul_of_nonneg_right h9c hS_nn
      linarith only [hfz_norm, hsum_inv, h1, h2, h10m]
    have hK_ge1 : 1 ≤ K_lin := by dsimp only [K_lin]; linarith only [hM_punc, div_pos one_pos hc_det]
    calc _ ≤ K_lin * Real.exp (A.C_63 * (1 + C_h_tot) * herglotzH W (W.t_phi PD.ϕ_star) t) := by
          refine htot_le.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hK_ge1]))
          have hpos : 0 < 2 + ‖C.π ζ 0 x‖ +
              ∑ s_p ∈ (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset, ‖C.π ζ 0 x - s_p‖⁻¹ := by
            linarith [norm_nonneg (C.π ζ 0 x),
              Finset.sum_nonneg (s := (diskFiberCover C hp hsep hc (exp_I_mul_mem_T t)).fin.toFinset)
                (fun s_p _ => inv_nonneg.mpr (norm_nonneg (C.π ζ 0 x - s_p)))]
          exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr hlog_bd)
      _ = Real.exp (Real.log K_lin + A.C_63 * (1 + C_h_tot) * herglotzH W (W.t_phi PD.ϕ_star) t) := by
          rw [Real.exp_add, Real.exp_log (by linarith only [hK_ge1])]
      _ ≤ Real.exp (C_88 * herglotzH W (W.t_phi PD.ϕ_star) t) := by
          apply Real.exp_le_exp.mpr
          have hH_ge1 := one_le_herglotzH hη W (W.t_phi PD.ϕ_star) t
          have hlog_nn : 0 ≤ Real.log K_lin := Real.log_nonneg hK_ge1
          have h1 : Real.log K_lin ≤ Real.log K_lin * herglotzH W (W.t_phi PD.ϕ_star) t :=
            le_mul_of_one_le_right hlog_nn hH_ge1
          have h2 : 0 ≤ herglotzH W (W.t_phi PD.ϕ_star) t := by linarith only [hH_ge1]
          dsimp only [C_88, K_lin]; linarith only [h1, h2]
  exact ⟨⟨Ω_sol, f_star, hΩ_open, hΩ_conj, hΩ_collar, hf_diff, hf_real, havoid, h88⟩⟩

end Boundary12
