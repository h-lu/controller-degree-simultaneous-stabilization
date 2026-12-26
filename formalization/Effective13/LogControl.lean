module

public import Effective13.OuterCircle
public import Boundary12.ColumnGrowth
import Mathlib.Tactic.Linarith

/-! Uniform Dirichlet estimates for the entire interval of real
radii. The larger comparison disk can depend on the requested depth. -/

@[expose] public section
noncomputable section
open Metric Set DiskBounds DiskIndex OAI.CrouzeixHilbert.Conformal InnerProductSpace

namespace Effective13

variable {n : ℕ} {L : Family} {a b : AR} {v w k : PairA}
  {R s t : ℝ} {u : Row} {z : ℂ}

theorem log_on_disk (h : Regular (fun x => (u x).1) (fun x => (u x).2))
    (hs : 0 < s) (hs' : s < 1) :
    HarmonicContOnCl (dirichletExtension s (Boundary12.logSize u)) (ball 0 s) ∧
    ∀ z ∈ closedBall (0:ℂ) s, Boundary12.logSize u z ≤
      dirichletExtension s (Boundary12.logSize u) z := by
  have he : ContinuousOn (Boundary12.logSize u) Boundary12.D := h.log_cont
  have hh := harmonicContOnCl_dirichletExtension hs
    (he.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hs')))
  exact ⟨hh,fun x hx => sub_nonpos.mp (h.lower hs hs' hh (B := 0)
    (fun y hy => by rw [dirichletExtension_eq_on_sphere hy]; exact (sub_self _).le) _ hx)⟩

theorem log_compare (h : Regular (fun x => (u x).1) (fun x => (u x).2))
    (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) (hz : z ∈ closedBall (0:ℂ) s) :
    dirichletExtension s (Boundary12.logSize u) z ≤
      dirichletExtension t (Boundary12.logSize u) z := by
  have h1 := (log_on_disk h hs (hst.trans_lt ht)).1
  obtain ⟨h2,h3⟩ := log_on_disk h (hs.trans_le hst) ht
  have hc := (harmonic_closed h1 hs).sub
    ((harmonic_closed h2 (hs.trans_le hst)).mono (closedBall_subset_closedBall hst))
  refine sub_nonpos.mp (supported_disk_max hs hc (fun x hx => ⟨_,
    (h1.harmonicOnNhd x hx).sub (h2.harmonicOnNhd x (ball_subset_ball hst hx)),
    Filter.Eventually.of_forall (fun _ => le_rfl)⟩) ?_ hz)
  intro x hx
  rw [Pi.sub_apply,dirichletExtension_eq_on_sphere hx]
  exact sub_nonpos.mpr (h3 _ (closedBall_subset_closedBall hst (sphere_subset_closedBall hx)))

def matrixCost (n : ℕ) := 1+4*n^2

theorem matrix_one (n : ℕ) : 1 ≤ (matrixCost n:ℝ) := by
  unfold matrixCost
  push_cast
  exact le_add_of_nonneg_right (by positivity)

theorem BRow.sq (h : BRow n b v) (hR : 0 < R) (hb : R ≤ (b:ℝ)) (hz : z ∈ E) :
    Boundary12.sqSize (plant R v z) ≤ 2*(n:ℝ)^2 := by
  have h₁ : ‖(R:ℂ)*z‖ ≤ (b:ℝ) := by
    rw [norm_scale hR.le]
    exact (mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp hz)).trans hb
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.1.eval h₁) _)
    (pow_le_pow_left₀ (norm_nonneg _) (h.2.eval h₁) _)

theorem MatrixCap.sq (h : MatrixCap n b (v,w)) (hR : 0 < R) (hb : R ≤ (b:ℝ))
    (hz : z ∈ E) :
    Boundary12.sqSize (plant R v z) + Boundary12.sqSize (plant R w z) ≤ matrixCost n := by
  unfold matrixCost
  push_cast
  linarith [BRow.sq (v := v) h.1 hR hb hz,BRow.sq (v := w) h.2.1 hR hb hz]

def diskCost (n : ℕ) := 1 + 2*matrixCost n + 2*lossCost n + 2*(2*derivCost n + 1)^2

theorem diskCost_pos (n : ℕ) : 0 < (diskCost n:ℝ) := by
  unfold diskCost
  positivity

theorem depth_compare (hs : 1/2 ≤ s) (hs' : s < 1)
    (hst : s ≤ t) (ht : t ≤ (1+s)/2) :
    -Real.log (1-t^2) ≤ 2*Real.log (2/(1-s)) := by
  have ht' : t < 1 := by linarith
  have hd := sub_pos.mpr hs'
  have h : 2/(1-t) ≤ 2 * (2/(1-s)) := by
    field_simp
    linarith
  refine (Boundary12.log_depth_loss (hs.trans hst) ht').trans
    ((Real.log_le_log (by have := sub_pos.mpr ht'; positivity) h).trans ?_)
  rw [Real.log_mul two_ne_zero (by positivity)]
  linarith [Boundary12.log_loss hd (by linarith),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem log_control_from_pair (hc : Caps n L a b) (ha : 0 < a)
    (hl : (a:ℝ) ≤ R) (hb : R ≤ (b:ℝ))
    (hreg : Regular (fun x => (u x).1) (fun x => (u x).2))
    (hi : MatrixCap n b (v,w)) (hd : cross v w ≠ 0)
    (ho : Regular (response R u v) (response R u w))
    (hw : ∀ x ∈ Boundary12.D, (1-‖x‖) * ‖wedge (response R u v) (response R u w) x‖ ≤
      derivCost n * mass (response R u v) (response R u w) x) :
    Boundary12.LogControl u (1/2) (diskCost n) := by
  have hR : 0 < R := lt_of_lt_of_le ha hl
  have hm := matrix_one n
  intro s hs hs' z hz
  have hs₀ : 0 < s := by linarith
  refine ⟨sub_nonneg.mpr ((log_on_disk hreg hs₀ hs').2 _ hz),?_⟩
  obtain ⟨t,hst,ht,ht'⟩ := BPoly.outer (P := cross v w) hi.2.2 hd hc.1 hs hs' hR (hc.lower ha hl)
  have ht₀ := hs₀.trans_le hst
  have ht₁ : t < 1 := by linarith
  have he : closedBall (0:ℂ) t ⊆ Boundary12.D := closedBall_subset_ball ht₁
  have he' : closedBall (0:ℂ) t ⊆ E := closedBall_subset_closedBall ht₁.le
  have hx := closedBall_subset_closedBall hst hz
  have hH := (log_on_disk hreg ht₀ ht₁).1
  let M : ℝ := matrixCost n
  let Ls := Real.log (2/(1-s))
  have houter (x) (hx : x ∈ sphere (0:ℂ) t) :
      dirichletExtension t (Boundary12.logSize u) x -
        Real.log (mass (response R u v) (response R u w) x) ≤
          Real.log M + 2*lossCost n*Ls := by
    rw [dirichletExtension_eq_on_sphere hx]
    have hx' := sphere_subset_closedBall hx
    have hdet := ht' x hx
    rw [cross_at] at hdet
    change Boundary12.det (plant R v x) (plant R w x) ≠ 0 ∧
      -Real.log ‖Boundary12.det (plant R v x) (plant R w x)‖ ≤ lossCost n * Ls at hdet
    have hlow := Boundary12.output_log_lower ho (he hx') hdet.1 hm (hi.sq hR hb (he' hx'))
    unfold Boundary12.logSize M
    unfold response at *
    linarith [hdet.2]
  have hx₁ := ho.upper ht₀ ht₁ hw hH houter z hx
  have hx₂ := Boundary12.output_log_upper ho (he hx) hm (hi.sq hR hb (he' hx))
  have hx₃ := log_compare hreg hs₀ hst ht₁ hz
  have hx₄ := mul_le_mul_of_nonneg_left (depth_compare hs hs' hst ht)
    (show 0 ≤ barrier (derivCost n) from sq_nonneg _)
  have hL := Boundary12.log_loss (sub_pos.mpr hs') (by linarith)
  have hx₅ := (Real.log_le_self (Nat.cast_nonneg (α := ℝ) (matrixCost n))).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)
  unfold diskCost
  push_cast
  unfold M Ls at hx₁
  unfold barrier at hx₁ hx₄
  unfold response at hx₁
  unfold Boundary12.logSize at hx₁ hx₃ ⊢
  linarith

theorem OnUnit.log_control (hu : OnUnit n L R u) (hc : Caps n L a b) (ha : 0 < a)
    (hl : (a:ℝ) ≤ R) (hb : R ≤ (b:ℝ)) (hd : simple L)
    (hv : v ∈ L) (hw : w ∈ L) (hk : k ∈ L) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    Boundary12.LogControl u (1/2) (diskCost n) := by
  have hR : 0 < R := lt_of_lt_of_le ha hl
  obtain ⟨i,j,hi,hij,ho,hw'⟩ := hu.auxiliary hc hR hb hd hv hw hk hvw hvk hwk
  exact log_control_from_pair hc ha hl hb
    (Boundary12.regular_of_output hu.diff (a := plant R v) (hu.avoid v hv)) hi hij ho hw'

end Effective13
