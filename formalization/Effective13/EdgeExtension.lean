module

public import Effective13.EdgeDecision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Strict extension in the selected edge case of Section 3.1. The
output is an open solution on a genuinely larger disk. -/

@[expose] public section
noncomputable section
open Polynomial Filter Metric Set EdgeShift
open scoped Topology ComplexConjugate

namespace Effective13

def reduced (L : Family) := ∀ v ∈ L, IsCoprime v.1 v.2

@[fun_prop] theorem reduced_comp {α : Type} [Primcodable α] {l : α → Family} (h : Computable l) :
    ComputablePred fun a => reduced (l a) := by
  unfold reduced
  apply NumericCode.every h
  fun_prop

def affineColumn (v : PairA) (F : ℂ → ℂ) : Row := fun z =>
  (atC (AR.row v).2 z + F z * atC (AR.row (dual v)).1 z,
    -atC (AR.row v).1 z + F z * atC (AR.row (dual v)).2 z)

theorem affine_output (v w : PairA) (F : ℂ → ℂ) (z : ℂ) :
    product (values (AR.row w) z) (affineColumn v F z) =
      atC (AR.realize (cross w v)) z + F z * atC (AR.realize (pairing w (dual v))) z := by
  rw [cross_at,pairing_at]
  simp only [affineColumn,values,product,Boundary12.det]
  ring

variable {L : Family} {q b : AR} {v : PairA}

theorem edge_affine (hr : reduced L) (h : edge L q v b) :
    ∃ F, RealGerm (q:ℝ) F ∧ ∀ z ∈ disk (q:ℝ), ∀ w ∈ L,
      product (values (AR.row w) z) (affineColumn v F z) ≠ 0 := by
  let I := {w | w ∈ L ∧ w ≠ v}
  have hf : I.Finite := (List.finite_toSet L).subset fun _ hw => hw.1
  let _ : Finite I := hf.to_subtype
  let D := fun w : I => AR.realize (cross w.val v)
  let A := fun w : I => AR.realize (pairing w.val (dual v))
  obtain ⟨hq,hv,hb,hfree,hc⟩ := h
  have hd (w : I) (z : ℂ) (hz : ‖z‖ < (q:ℝ)) : Boundary12.atC (D w) z ≠ 0 :=
    (offOpen_iff hq _).mp (hfree _ w.property.1 w.property.2) z hz
  have ht (w : I) (z : ℂ) (_ : ‖z‖ = (q:ℝ)) :
      Boundary12.atC (D w) z = 0 → Boundary12.atC (A w) z ≠ 0 :=
    edge_transverse hv (hr _ w.property.1) z
  have he (w : I) (x : ℝ) (hx : |x| = (q:ℝ)) (hz : (D w).eval x = 0) :
      0 < (D w).eval 0 * ((b:ℝ)*(A w).eval x) :=
    compatible_sign hc w.property.1 w.property.2 x hx hz
  obtain ⟨F,hF,hn,ha⟩ := polynomial_avoid (D := D) (A := A)
    (show 0 < (q:ℝ) from hq) hd ht (show (b:ℝ) ≠ 0 from fun hz => hb (Subtype.ext hz)) he
  refine ⟨F,hF,fun z hz w hw => ?_⟩
  rw [affine_output]
  by_cases heq : w = v
  · subst w
    rw [pairing_at,dual_at hv,cross_at,Boundary12.det_same,zero_add,mul_one]
    exact hn _ hz
  exact ha (⟨w,hw,heq⟩ : I) z hz

theorem affine_regular {F : ℂ → ℂ} {z : ℂ} (v : PairA) (h : DifferentiableAt ℂ F z)
    (hc : F (conj z) = conj (F z)) :
    DifferentiableAt ℂ (affineColumn v F) z ∧
    affineColumn v F (conj z) = (conj (affineColumn v F z).1,conj (affineColumn v F z).2) := by
  have hd (P : ℝ[X]) : DifferentiableAt ℂ (atC P) z := Boundary12.atC_diff P z
  have he (P : ℝ[X]) : atC P (conj z) = conj (atC P z) := Boundary12.atC_conj P z
  exact ⟨((hd _).add (h.mul (hd _))).prodMk ((hd _).neg.add (h.mul (hd _))),
    by simp [affineColumn,hc,he]⟩

def plants (L : Family) (i : Fin L.length) := AR.row (L.get i)

theorem edge_extension (hr : reduced L) (h : edge L q v b) :
    ∃ R, (q:ℝ) < R ∧ Feasible (plants L) R := by
  obtain ⟨F,hF,havoid⟩ := edge_affine hr h
  let u := affineColumn v F
  let S := {z | DifferentiableAt ℂ u z ∧ u (conj z) = (conj (u z).1,conj (u z).2) ∧
    ∀ i, product (values (plants L i) z) (u z) ≠ 0}
  have hs : disk q ⊆ interior S := by
    intro z hz
    have hd := (affine_regular v (hF.at_point hz).1 (hF.at_point hz).2).1
    have hh : ∀ᶠ w in 𝓝 z, ∀ i, product (values (plants L i) w) (u w) ≠ 0 := by
      apply eventually_all.mpr
      intro i
      have hc : ContinuousAt (fun w => product (values (plants L i) w) (u w)) z :=
        Boundary12.product_cont.continuousAt.comp
          ((Boundary12.values_cont _).continuousAt.prodMk_nhds hd.continuousAt)
      exact hc.eventually_ne (havoid z hz (L.get i) (List.get_mem _ _))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hF _ hz,hh] with w hw hw'
    obtain ⟨hd',he'⟩ := affine_regular v hw.1 hw.2
    exact ⟨hd',he',hw'⟩
  obtain ⟨δ,hδ,ht⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open
    isOpen_interior hs
  rw [thickening_closedBall hδ (show (0:ℝ) ≤ q from h.1.le)] at ht
  have hk (z : ℂ) (hz : ‖z‖ < δ + (q:ℝ)) : z ∈ S :=
    interior_subset (ht (mem_ball_zero_iff.mpr hz))
  exact ⟨δ + q,by linarith,u,fun z hz => (hk z hz).1.differentiableWithinAt,fun z hz =>
    (hk z hz).2⟩

end Effective13
