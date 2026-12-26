module

public import Boundary12.UnitColumn
import Mathlib.Tactic.Linarith

/-! Work on the slightly smaller circle of radius 1-δ/2. This leaves a
neighborhood of relative width δ/8 on which positive harmonic functions
can be sampled. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric InnerProductSpace
open scoped ComplexConjugate

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : Fin p → Row} {u : Row} {s r M δ A C : ℝ}

def width (δ : ℝ) := 1+δ/8
def core (δ : ℝ) := 1-δ/2
def loss (δ : ℝ) := Real.log (2/δ)
def loadAt (δ : ℝ) (x : ℂ) := loss δ + 1/(1-‖x‖)

theorem width_gt (hδ : 0 < δ) : 1 < width δ := by unfold width; linarith
theorem core_pos (hδ' : δ ≤ 1/2) : 0 < core δ := by unfold core; linarith
theorem core_lt (hδ : 0 < δ) : core δ < 1 := by unfold core; linarith

theorem within_core (hδ : 0 < δ) (hδ' : δ ≤ 1/2) {x : ℂ} (hx : x ∈ ball (0:ℂ) (width δ)) :
    (core δ : ℂ)*x ∈ ball (0:ℂ) (1-δ/4) := by
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (core_pos hδ').le]
  refine (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (core_pos hδ')).trans_le ?_
  unfold core width
  nlinarith

theorem core_norm (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (x : ℂ) :
    ‖(core δ : ℂ)*x‖ ≤ ‖x‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (core_pos hδ').le]
  exact mul_le_of_le_one_left (norm_nonneg _) (core_lt hδ).le

theorem smaller_loss (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    Real.log (2/(1-(1-δ/4))) ≤ 2 * loss δ := by
  have h := Real.log_le_log (by positivity : 0 < 2/(δ/4))
    (show 2/(δ/4) ≤ (2/δ)^2 by field_simp; linarith)
  rw [Real.log_pow] at h
  rw [sub_sub_cancel]
  exact_mod_cast h

theorem pair_norm_le {x : ℂ × ℂ} (hm : 1 ≤ M) (h : sqSize x ≤ M) :
    ‖x‖ ≤ M := by
  rw [Prod.norm_def,max_le_iff]
  unfold sqSize at h
  constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]

structure Ready (W : Fin p → Row) (u : Row) (δ M C : ℝ) : Prop where
  row : ∀ i, DifferentiableOn ℂ (W i) (ball 0 (width δ))
  analytic : DifferentiableOn ℂ u (ball 0 (width δ))
  real : RealColumn u (width δ)
  bound : ∀ x ∈ ball (0:ℂ) (width δ), ‖u x‖ ≤ 1
  rows : ∀ i, ∀ x ∈ ball (0:ℂ) (width δ), ‖W i x‖ ≤ M
  avoid : ∀ i, ∀ x ∈ ball (0:ℂ) (width δ), output (W i) u x ≠ 0
  positive : ∀ i, ∀ x ∈ ball (0:ℂ) (width δ), 0 < risk M (W i) u x
  upper : ∀ i, ∀ x ∈ D, risk M (W i) u x ≤ C * loadAt δ x

theorem ready_at (hp : 3 ≤ p) (hu : DifferentiableOn ℂ u D) (hsym : RealColumn u 1)
    (hn : ∀ i, ∀ z ∈ D, product (rows V i z) (u z) ≠ 0)
    (hr : 1/2 ≤ r) (hA : 0 < A) (hm : 1 ≤ M) (hc : 0 < C) (h : LogControl u r A)
    (ha : ∀ i, ∀ z ∈ E, sqSize (rows V i z) ≤ M)
    (hb : ∀ i, ∀ z ∈ D, logRisk M (rows V i) u z ≤ C/(1-‖z‖))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hrδ : r ≤ 1-δ/4) :
    ∃ v : Row, Ready (radial V (core δ)) v δ M (C+2*A) := by
  let s := 1-δ/4
  have hs : s < 1 := by unfold s; linarith
  have hreg := regular_of_output hu (hn ⟨0,by omega⟩)
  obtain ⟨g,hg,hgs,hg'⟩ := h.lift hr hreg.log_cont hsym hrδ hs
  let w := scaledColumn g u
  let f : ℂ → ℂ := fun x => (core δ : ℂ)*x
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have h₁ (x) (hx : x ∈ ball (0:ℂ) (width δ)) : f x ∈ ball (0:ℂ) s :=
    within_core hδ hδ' hx
  have h₂ (x) (hx : x ∈ ball (0:ℂ) (width δ)) : f x ∈ D := ball_subset_ball hs.le (h₁ x hx)
  have h₃ (i) (x) (hx : x ∈ ball (0:ℂ) (width δ)) :
      risk M (radial V (core δ) i) (w ∘ f) x =
        logRisk M (rows V i) u (f x) + (g (f x)).re - logSize u (f x) :=
    scaledColumn_risk M g (a := rows V i) (u := u) (z := f x) (hn i _ (h₂ _ hx))
  refine ⟨w ∘ f,fun i => ((values_diff _).comp hf).differentiableOn,?_,?_,?_,?_,?_,?_,?_⟩
  · have hw : DifferentiableOn ℂ w (ball 0 s) :=
      ((hg.neg.div_const 2).cexp).smul (hu.mono (ball_subset_ball hs.le))
    exact hw.comp hf.differentiableOn h₁
  · intro x hx
    have he : f (conj x) = conj (f x) := by simp [f]
    rw [Function.comp_apply,he]
    exact scaledColumn_symm hgs hsym hs _ (h₁ x hx)
  · intro x hx
    exact pair_norm_le le_rfl (scaledColumn_size (hreg.pos (h₂ x hx)) (hg' _ (h₁ x hx)).1)
  · intro i x hx
    exact pair_norm_le hm (ha i _ (ball_subset_closedBall (h₂ x hx)))
  · intro i x hx
    change output (rows V i) (scaledColumn g u) (f x) ≠ 0
    rw [scalar_output]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hn i _ (h₂ x hx))
  · intro i x hx
    rw [h₃ i _ hx]
    linarith [logRisk_pos hu (hn i) hm (ha i) _ (h₂ _ hx),(hg' _ (h₁ x hx)).1]
  · intro i x hx
    have hx' := ball_subset_ball (width_gt hδ).le hx
    have hx₁ := sub_pos.mpr (zero_disk.mp hx)
    have hx₂ : C/(1-‖f x‖) ≤ C/(1-‖x‖) :=
      div_le_div_of_nonneg_left hc.le hx₁ (sub_le_sub_left (core_norm hδ hδ' x) _)
    rw [h₃ i _ hx']
    have hg₁ := (hg' _ (h₁ x hx')).2
    have h₄ := mul_le_mul_of_nonneg_left (smaller_loss hδ hδ') hA.le
    have h₅ : 0 ≤ loss δ := zero_le_one.trans (log_loss hδ hδ')
    unfold loadAt
    rw [mul_add,mul_one_div,add_div]
    linarith [hb i _ (h₂ _ hx'),mul_nonneg hc.le h₅,div_pos (by positivity : 0 < 2*A) hx₁]

end Boundary12
