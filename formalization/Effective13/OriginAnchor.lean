module

public import Effective13.Collar
public import Boundary12.MovingRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A collision fixes the value of the quotient of two outputs. On a
circle surrounding it, use the projective coordinate of three rows. -/

@[expose] public section
noncomputable section
open Metric DiskBounds
open scoped Real ComplexConjugate

namespace Effective13

variable {n : ℕ} {L : Family} {a b : AR} {v w k : PairA}
  {R ρ : ℝ} {u : Row} {z : ℂ}

def inChart (u : Row) (v : PairA) : Row := fun z => (resp v u z)⁻¹ • u z

theorem resp_chart (w v : PairA) (u : Row) (z : ℂ) :
    resp w (inChart u v) z = (resp v u z)⁻¹ * resp w u z := by
  simp only [resp,inChart,product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem OpenSolution.chart (h : OpenSolution L R u) (hv : v ∈ L) :
    OpenSolution L R (inChart u v) ∧ ∀ z ∈ ball (0:ℂ) R, resp v (inChart u v) z = 1 := by
  refine ⟨⟨((h.diff_resp v).inv (h.ok _ hv)).smul h.diff,?_,?_⟩,?_⟩
  · intro z hz
    ext1 <;> simp only [inChart,resp,product,values,show atC = Boundary12.atC from rfl,
      Boundary12.atC_conj,h.real z hz,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      map_inv₀,map_add,map_mul]
  · intro w hw z hz
    rw [resp_chart]
    exact mul_ne_zero (inv_ne_zero (h.ok v hv z hz)) (h.ok w hw z hz)
  · intro z hz
    rw [resp_chart,inv_mul_cancel₀ (h.ok _ hv z hz)]

theorem contact_eval (hv : IsCoprime v.1 v.2)
    (he : Boundary12.det (values (AR.row w) z) (values (AR.row v) z) = 0) :
    resp w u z = atC (AR.realize (pairing w (dual v))) z * resp v u z := by
  unfold resp
  rw [cross_dual hv w _ ((cross_at _ _ _).trans he)]
  simp only [product,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem contact_bounds (hr : reduced L) (hc : Caps n L a b)
    (hv : v ∈ L) (hw : w ∈ L) (hz : ‖z‖ ≤ (b:ℝ))
    (h1 : resp v u z = 1)
    (he : Boundary12.det (values (AR.row w) z) (values (AR.row v) z) = 0) :
    Encloses n ‖resp w u z‖ := by
  have h₂ := contact_eval (u := u) (hr v hv) he
  have h₃ := contact_eval (u := u) (hr w hw) (w := v) (z := z) (by
    rw [Boundary12.det_swap,he,neg_zero])
  rw [h1,mul_one] at h₂
  rw [h1] at h₃
  refine Encloses.mk' (norm_nonneg _) (h₂ ▸ ?_) ?_
  · exact ((hc.2.2.1 v hv).2.2 w hw).2.1.eval hz
  · have hh := congrArg norm h₃
    rw [norm_one,norm_mul] at hh
    exact hh.le.trans (mul_le_mul_of_nonneg_right
      (((hc.2.2.1 w hw).2.2 v hv).2.1.eval hz) (norm_nonneg _))

def turns (n : ℕ) := 64*n*n

theorem Collar.length (h : Collar n L R ρ) (hc : Caps n L a b) (hb : R ≤ (b:ℝ)) :
    2*π*ρ ≤ width n/2*turns n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hc.1; omega)
  have he : width n/2*turns n = 8*(n:ℝ) := by
    unfold width turns
    push_cast
    field_simp
    ring
  have hb' : b ∈ disks L a b := by simp [disks]
  have ht := (le_abs_self _).trans (hc.2.2.2.1.1 b hb').1.1
  have hr : ρ ≤ n := by linarith [h.hi,width_pos hc.1]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four h.pos]

def ratioCost (n : ℕ) := detCost n * detCost n

def secondCost (n : ℕ) := ratioCost n * circleCost (ratioCost n*n) (turns n)

def originCost (n : ℕ) := detCost n * (secondCost n * n + n)

theorem Collar.ratio (h : Collar n L R ρ) (hc : Caps n L a b) (hd : simple L)
    (hb : R ≤ (b:ℝ)) (hz : z ∈ sphere (0:ℂ) ρ)
    (hv : v ∈ L) (hw : w ∈ L) (hk : k ∈ L) (hvk : v ≠ k) (hwk : w ≠ k) :
    Encloses (ratioCost n) ‖Boundary12.ratio (values (AR.row v) z) (values (AR.row w) z)
      (values (AR.row k) z)‖ := by
  have he {j : PairA} (hj : j ∈ L) := h.cross_bound hc hd hb hz (mem_ball_self (width_pos hc.1)) hj hk
  rw [Boundary12.ratio,norm_div,ratioCost,Nat.cast_mul]
  exact (he hv hvk).div (he hw hwk)

theorem Collar.second (h : Collar n L R ρ) (hc : Caps n L a b) (hd : simple L)
    (hr : reduced L) (hb : R ≤ (b:ℝ)) (hu : OpenSolution L R u)
    (h1 : ∀ z ∈ ball (0:ℂ) R, resp v u z = 1)
    (hv : v ∈ L) (hw : w ∈ L) (hk : k ∈ L) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (hz : z ∈ closedBall (0:ℂ) ρ)
    (he : Boundary12.det (values (AR.row w) z) (values (AR.row v) z) = 0) :
    ∀ y ∈ sphere (0:ℂ) ρ, ‖resp w u y‖ ≤ secondCost n := by
  let f := fun x => Boundary12.coord (values (AR.row v) x) (values (AR.row w) x)
    (values (AR.row k) x) (u x)
  have hn (x) (hx : x ∈ sphere (0:ℂ) ρ) (y) (hy : y ∈ ball x (width n))
      {i j : PairA} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :=
    norm_pos_iff.mp (h.cross_bound hc hd hb hx hy hi hj hij).pos
  have hf (x) (hx : x ∈ sphere (0:ℂ) ρ) : DifferentiableOn ℂ f (ball x (width n)) :=
    Boundary12.coord_diff (Boundary12.values_diff _).differentiableOn
      (Boundary12.values_diff _).differentiableOn (Boundary12.values_diff _).differentiableOn
      (hu.diff.mono (h.subset hx)) (fun y hy => hn x hx y hy hw hk hwk)
  have ho (x) (hx : x ∈ sphere (0:ℂ) ρ) (y) (hy : y ∈ ball x (width n)) :
      f y ≠ 0 ∧ f y ≠ 1 := by
    have hy' := h.subset hx hy
    exact Boundary12.coord_avoids (h1 _ hy') (hu.ok w hw _ hy') (hu.ok k hk _ hy')
      (hn x hx y hy hv hw hvw) (hn x hx y hy hv hk hvk) (hn x hx y hy hw hk hwk)
  have hs : closedBall (0:ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball
    (by linarith [h.hi,width_pos hc.1])
  obtain ⟨x,hx,hx'⟩ := same_norm ((hu.diff_resp w).mono hs)
    (fun y hy => hu.ok w hw _ (hs hy)) hz
  have hx₀ : Encloses ↑(ratioCost n*n) ‖f x‖ := by
    have he' := contact_bounds hr hc hv hw ((mem_ball_zero_iff.mp (hs hz)).le.trans hb)
      (h1 _ (hs hz)) he
    rw [← hx'] at he'
    rw [Nat.cast_mul]
    unfold f Boundary12.coord
    rw [norm_mul]
    exact (h.ratio hc hd hb hx hv hw hk hvk hwk).mul he'
  have ht : 0 < turns n := by
    have hn : 0 < n := by have := hc.1; omega
    unfold turns
    positivity
  intro y hy
  have hcost := circle_bound h.pos ht (h.length hc hb) hf ho (width_pos hc.1) hx hx₀ y hy
  unfold f Boundary12.coord at hcost
  rw [norm_mul] at hcost
  rw [secondCost,Nat.cast_mul]
  exact ((h.ratio hc hd hb hy hv hw hk hvk hwk).lower_right (norm_nonneg (resp w u y))).trans
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))

def hasThird (L : Family) := ∀ v ∈ L, ∀ w ∈ L, v ≠ w → ∃ k ∈ L, v ≠ k ∧ w ≠ k

theorem AnchorCase.origin (h : AnchorCase L a b R v) (hc : Caps n L a b) (hd : simple L)
    (hr : reduced L) (ht : hasThird L) (hb : R ≤ (b:ℝ)) (hu : OpenSolution L R u)
    (hv : v ∈ L) : ‖u 0‖ ≤ originCost n * ‖resp v u 0‖ := by
  obtain ⟨ρ,hρ,w,hw,hwv,z,hz,he⟩ := h.collar hc hv
  obtain ⟨k,hk,hvk,hwk⟩ := ht v hv w hw hwv.symm
  obtain ⟨hu',h1⟩ := hu.chart hv
  have hh := hρ.second hc hd hr hb hu' h1 hv hw hk hwv.symm hvk hwk hz he
  have hs : closedBall (0:ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball
    (by linarith [hρ.hi,width_pos hc.1])
  have h₀ := mem_closedBall_self (x := (0:ℂ)) hρ.pos
  rw [← div_le_iff₀ (norm_pos_iff.mpr (hu.ok v hv _ (hs h₀))),
    div_eq_inv_mul,← norm_inv,← norm_smul]
  refine Boundary12.disk_max (hu'.diff.mono hs) (fun y hy => ?_) h₀
  have hd' := hρ.cross_bound hc hd hb hy (mem_ball_self (width_pos hc.1)) hv hw hwv.symm
  have hy' := hs (sphere_subset_closedBall hy)
  have hyb := (mem_ball_zero_iff.mp hy').le.trans hb
  rw [originCost,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  refine (hd'.lower_right (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((Boundary12.solve_bound _ (values (AR.row w) y) _
      (h1 y hy')).trans ?_) (Nat.cast_nonneg _))
  exact add_le_add (mul_le_mul (hh _ hy) ((hc.2.2.1 v hv).1.eval hyb)
    (norm_nonneg _) (Nat.cast_nonneg _)) ((hc.2.2.1 w hw).1.eval hyb)

end Effective13
