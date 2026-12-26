module

public import Boundary12.ColumnGrowth
public import DegreeTools.AnalyticDivision
import Mathlib.Tactic.Linarith

/-! Normalization on a disk by an analytic scalar. Symmetry is imposed
on the analytic lift, so its real part is an average of two majorants. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric InnerProductSpace OAI.CrouzeixHilbert.Conformal
open scoped ComplexConjugate

namespace Boundary12

def RealColumn (u : Row) (s : ℝ) : Prop :=
  ∀ z ∈ ball (0:ℂ) s, u (conj z) = (conj (u z).1,conj (u z).2)

def risk (M : ℝ) (a u : Row) (z : ℂ) := 1 + Real.log M - 2*Real.log ‖output a u z‖

variable {s r A M : ℝ} {u : Row}

theorem LogControl.lift (h : LogControl u r A) (hr : 1/2 ≤ r)
    (hc : ContinuousOn (logSize u) D) (hsym : RealColumn u 1) (hs : r ≤ s) (hs' : s < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 s) ∧
      (∀ z, g (conj z) = conj (g z)) ∧ ∀ z ∈ ball (0:ℂ) s,
      logSize u z ≤ (g z).re ∧ (g z).re ≤ logSize u z + A*Real.log (2/(1-s)) := by
  have hs₀ : 0 < s := by linarith
  have hd := harmonicContOnCl_dirichletExtension hs₀
    (hc.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hs')))
  obtain ⟨g,hg,hg'⟩ := hd.harmonicOnNhd.exists_analyticOnNhd_ball_re_eq
  refine ⟨DiskBounds.realPart g,realPart_diff hg.differentiableOn,realPart_symm _,fun z hz => ?_⟩
  have hz' : conj z ∈ ball (0:ℂ) s := by simpa [mem_ball_zero_iff] using hz
  have hu : logSize u (conj z) = logSize u z := by
    simp [logSize,sqSize,hsym z (ball_subset_ball hs'.le hz)]
  have h₁ := h s hs hs' z (ball_subset_closedBall hz)
  have h₂ := h s hs hs' _ (ball_subset_closedBall hz')
  rw [hu] at h₂
  have he : (DiskBounds.realPart g z).re = ((g z).re + (g (conj z)).re)/2 := by
    simp [DiskBounds.realPart,reflect]
  rw [he]
  have h₃ : (g z).re = dirichletExtension s (logSize u) z := hg' hz
  have h₄ : (g (conj z)).re = dirichletExtension s (logSize u) (conj z) := hg' hz'
  rw [h₃,h₄]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

def scaledColumn (g : ℂ → ℂ) (u : Row) : Row :=
  fun z => Complex.exp (-g z / 2) • u z

theorem scalar_output (g : ℂ → ℂ) (a u : Row) (z : ℂ) :
    output a (scaledColumn g u) z = Complex.exp (-g z / 2) * output a u z := by
  simp only [output,scaledColumn,product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scaledColumn_symm {g : ℂ → ℂ} (hg : ∀ z, g (conj z) = conj (g z))
    (hu : RealColumn u 1) (hs : s < 1) : RealColumn (scaledColumn g u) s := by
  intro z hz
  ext <;> simp [scaledColumn,hg,hu z (ball_subset_ball hs.le hz),← Complex.exp_conj,map_ofNat]

theorem scaledColumn_size {g : ℂ → ℂ} {z : ℂ} (hp : 0 < sqSize (u z))
    (h : logSize u z ≤ (g z).re) : sqSize (scaledColumn g u z) ≤ 1 := by
  have he : 2 * (-g z / 2).re = -(g z).re := by
    simp
    ring
  have ht : sqSize (scaledColumn g u z) = Real.exp (-(g z).re + logSize u z) := by
    rw [Real.exp_add,show Real.exp (logSize u z) = sqSize (u z) from Real.exp_log hp]
    simp only [scaledColumn,sqSize,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_mul,mul_pow,
      ← mul_add,Complex.norm_exp]
    rw [sq,← Real.exp_add,← two_mul,he]
  rw [ht,Real.exp_le_one_iff]
  linarith

theorem scaledColumn_risk {a : Row} {z : ℂ} (M : ℝ) (g : ℂ → ℂ) (hn : output a u z ≠ 0) :
    risk M a (scaledColumn g u) z = logRisk M a u z + (g z).re - logSize u z := by
  unfold risk logRisk
  rw [scalar_output,norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr hn),Real.log_exp]
  simp
  ring

end Boundary12
