module

public import Boundary12.AnalyticWindow
import Mathlib.Tactic.Linarith

/-! A single positive harmonic envelope for interpolation of both
components. The same constants work for all sufficiently small losses. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric InnerProductSpace

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : Fin p → Row} {u : Row} {δ M C : ℝ}

theorem Feasible.ready (hp : 3 ≤ p) (hd : DistinctPlants V) (hf : Feasible V 1) :
    ∃ η M C : ℝ, 0 < η ∧ 1 ≤ M ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → δ ≤ η →
        ∃ u : Row, Ready (radial V (core δ)) u δ M C := by
  obtain ⟨v,hv,h⟩ := hf
  have hv' : DifferentiableOn ℂ v D := by simpa only [D,Metric.ball,dist_zero_right] using hv
  have hs : RealColumn v 1 := fun x hx => (h x (zero_disk.mp hx)).1
  have hn (i) (z) (hz : z ∈ D) : product (rows V i z) (v z) ≠ 0 := (h z (zero_disk.mp hz)).2 i
  obtain ⟨r,A,M,C,hr,hr',hA,hm,hc,hl,ha,hb⟩ := column_growth hp hd hv' hn
  exact ⟨1-r,M,C+2*A,sub_pos.mpr hr',hm,by positivity,fun δ hδ hδ' hη =>
    ready_at hp hv' hs hn hr hA hm hc hl ha hb hδ hδ' (by linarith)⟩

theorem harmonic_sum {ι : Type} (s : Finset ι) {x : ℂ} {f : ι → ℂ → ℝ}
    (h : ∀ i, HarmonicAt (f i) x) : HarmonicAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

def envelope (W : Fin p → Row) (u : Row) (δ M : ℝ) (x : ℂ) : ℝ :=
  8*loss δ + 2*Real.log M + ∑ i, risk M (W i) u x

structure Envelope (δ K : ℝ) (H : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd H (ball 0 (width δ))
  lower : ∀ x ∈ ball (0:ℂ) (width δ), 1 ≤ H x
  upper : ∀ x ∈ D, H x ≤ K * loadAt δ x

def envelopeBound (p : ℕ) (M C : ℝ) := 8+2*Real.log M+p*C

theorem envelopeBound_pos (p : ℕ) (hm : 1 ≤ M) (hc : 0 < C) : 0 < envelopeBound p M C := by
  have h := Real.log_nonneg hm
  unfold envelopeBound
  positivity

theorem Ready.envelope (h : Ready W u δ M C) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hm : 1 ≤ M) : Envelope δ (envelopeBound p M C) (Boundary12.envelope W u δ M) := by
  have hl : 1 ≤ loss δ := log_loss hδ hδ'
  have hm' := Real.log_nonneg hm
  constructor
  · intro x hx
    apply (harmonicAt_const _).add
    apply harmonic_sum
    intro i
    have hd : DifferentiableOn ℂ (output (W i) u) (ball 0 (width δ)) :=
      product_diff (h.row i) h.analytic
    have ht := (hd.analyticOnNhd isOpen_ball _ hx).harmonicAt_log_norm (h.avoid i x hx)
    exact (harmonicAt_const _).sub (ht.const_smul (c := (2:ℝ)))
  · intro x hx
    exact le_add_of_le_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i _ => (h.positive i x hx).le)
  · intro x hx
    have hx₁ : loss δ ≤ loadAt δ x :=
      le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr (zero_disk.mp hx).le))
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.upper i x hx)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    unfold Boundary12.envelope envelopeBound
    linarith [mul_le_mul_of_nonneg_left (hl.trans hx₁) hm']

theorem Ready.dominates (h : Ready W u δ M C) (hm : 1 ≤ M) (i : Fin p)
    {x : ℂ} (hx : x ∈ ball (0:ℂ) (width δ)) :
    8*loss δ + Real.log M - Real.log ‖output (W i) u x‖ ≤ Boundary12.envelope W u δ M x := by
  have ht := Finset.single_le_sum (f := fun j => risk M (W j) u x)
    (fun j _ => (h.positive j x hx).le) (Finset.mem_univ i)
  have hh := h.positive i _ hx
  change 1 + Real.log M - 2*Real.log ‖output (W i) u x‖ ≤ _ at ht
  unfold risk at hh
  unfold Boundary12.envelope
  linarith [Real.log_nonneg hm]

end Boundary12
