module

public import Boundary12.FiberSetup
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local normalized covering charts, finite-chart gluing, conjugation symmetry,
uniform recentering, and the single-valued real holomorphic lift `w` of Lemma 4.1. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup
open scoped ComplexConjugate Topology

namespace FiberSetup

variable {p : ℕ}

/-! ### 1. Local normalized charts and their covering property -/

/-- A local normalized moving cover centered at `ζ ∈ T`, with target punctures
`punctureSet V c₀ i₀ (paramZ ζ t) (paramE t)` and base value `ψ.eval (paramZ ζ t)`. -/
structure LocalChart (V : Fin p → PairR) (c₀ : PairR) (i₀ : Fin p)
    (ψ : RealLaurent) (ζ : ℂ) where
  s : ℝ
  hs : 0 < s
  K : ℝ
  hK : 2 < K
  F : Param p → ℂ → ℂ
  P : Param p × ℂ → ℂ
  H : Param p → ℂ → ℂ
  π₀ : ℂ → ℂ
  hF : Bounded s K F
  hπ₀ : Centered ((· - ψ.eval ζ) '' punctureSet V c₀ i₀ ζ 0) π₀
  hP_diff : DifferentiableOn ℂ P (motionDomain s F)
  hP_comm : ∀ t ∈ ball (0 : Param p) s, ∀ x ∈ U,
    P (t, F t x) = H t (π₀ x) + ψ.eval (paramZ ζ t)
  hP_deriv : ∀ t ∈ ball (0 : Param p) s, ∀ w ∈ F t '' U,
    deriv (fun z => P (t, z)) w ≠ 0
  hP_avoids : ∀ t ∈ ball (0 : Param p) s, ∀ w ∈ F t '' U,
    P (t, w) ∉ punctureSet V c₀ i₀ (paramZ ζ t) (paramE t)
  hH_bij : ∀ t ∈ ball (0 : Param p) s, Function.Bijective (H t)
  hH_cont : ContinuousOn (fun q : Param p × ℂ => H q.1 q.2) (ball (0 : Param p) s ×ˢ univ)
  hH_lip : ∀ t ∈ ball (0 : Param p) s, ∀ y₁ y₂ : ℂ,
    (1 / 2 : ℝ) * ‖y₁ - y₂‖ ≤ ‖H t y₁ - H t y₂‖ ∧
    ‖H t y₁ - H t y₂‖ ≤ (3 / 2 : ℝ) * ‖y₁ - y₂‖
  hH_map : ∀ t ∈ ball (0 : Param p) s,
    H t '' ((· - ψ.eval ζ) '' punctureSet V c₀ i₀ ζ 0) =
      (· - ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t)
  hH_zero : ∀ t ∈ ball (0 : Param p) s, H t 0 = 0
  hreal_pos : ∀ t ∈ ball (0 : Param p) s, star t = t →
    P (t, 0) = ψ.eval (paramZ ζ t) ∧
    deriv (fun z => P (t, z)) 0 = (‖deriv (fun z => P (t, z)) 0‖ : ℂ)

/-- For any `t ∈ ball 0 s`, `H t` is a homeomorphism `ℂ ≃ₜ ℂ`. -/
def LocalChart.targetHomeomorph {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ} (C : LocalChart V c₀ i₀ ψ ζ)
    {t : Param p} (ht : t ∈ ball (0 : Param p) C.s) : ℂ ≃ₜ ℂ :=
  let e := Equiv.ofBijective (C.H t) (C.hH_bij t ht)
  { toEquiv := e
    continuous_toFun := C.hH_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y => ⟨ht, mem_univ y⟩
    continuous_invFun := by
      refine (LipschitzWith.of_dist_le_mul (K := 2) fun y₁ y₂ => ?_).continuous
      have hlow := (C.hH_lip t ht (e.symm y₁) (e.symm y₂)).1
      have h1 : e (e.symm y₁) = y₁ := e.apply_symm_apply y₁
      have h2 : e (e.symm y₂) = y₂ := e.apply_symm_apply y₂
      change C.H t (e.symm y₁) = y₁ at h1
      change C.H t (e.symm y₂) = y₂ at h2
      rw [h1, h2] at hlow
      rw [dist_eq_norm, dist_eq_norm]
      change ‖e.symm y₁ - e.symm y₂‖ ≤ (2 : ℝ) * ‖y₁ - y₂‖
      linarith }

/-- For any `t ∈ ball 0 (C.s / 4)`, `P(t, ·)` is a topological covering map
from `F t '' U` onto `(punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ`. -/
theorem LocalChart.isCoveringMapOn {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ} (C : LocalChart V c₀ i₀ ψ ζ)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (C.s / 4)) :
    IsCoveringMapOn (fun w : (C.F t '' U : Set ℂ) => C.P (t, w.1))
      (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
  have ht_s : t ∈ ball (0 : Param p) C.s := ball_subset_ball (by linarith [C.hs]) ht
  let b := ψ.eval (paramZ ζ t)
  let eF : U ≃ₜ (C.F t '' U : Set ℂ) := C.hF.fiberHomeomorph (mem_ball_zero_iff.mp ht).le
  let eH0 : ℂ ≃ₜ ℂ := C.targetHomeomorph ht_s
  let eH : ℂ ≃ₜ ℂ := eH0.trans (Homeomorph.addRight b)
  have hS : eH.symm ⁻¹' ((· - ψ.eval ζ) '' punctureSet V c₀ i₀ ζ 0)ᶜ =
      (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
    ext y
    simp only [mem_preimage, mem_compl_iff]
    constructor
    · intro hnot hy
      apply hnot
      have h1 : y - b ∈ (· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := ⟨y, hy, rfl⟩
      rw [← C.hH_map t ht_s] at h1
      obtain ⟨u, hu, hu_eq⟩ := h1
      have : eH.symm y = u := by
        apply eH.injective; rw [eH.apply_symm_apply]
        change y = C.H t u + b; rw [hu_eq]; ring
      exact this ▸ hu
    · intro hnot hy
      apply hnot
      have h1 : C.H t (eH.symm y) ∈ (· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := by
        rw [← C.hH_map t ht_s]; exact ⟨eH.symm y, hy, rfl⟩
      obtain ⟨v, hv, hv_eq⟩ := h1
      have hev : C.H t (eH.symm y) + b = y := eH.apply_symm_apply y
      have : v = y := by linear_combination hv_eq + hev
      exact this ▸ hv
  exact isCoveringMapOn_transport (P := fun w => C.P (t, w)) C.hπ₀.toCover eF eH hS
    fun x => C.hP_comm t ht_s x.1 x.2

/-- Joint continuity of `(t, y) ↦ (C.H t)⁻¹ y` on `ball 0 C.s ×ˢ univ`. -/
theorem LocalChart.invH_continuousAt {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ} (C : LocalChart V c₀ i₀ ψ ζ)
    (invH : Param p → ℂ → ℂ)
    (hinv : ∀ t ∈ ball (0 : Param p) C.s, ∀ y, C.H t (invH t y) = y)
    {t₀ : Param p} (ht₀ : t₀ ∈ ball (0 : Param p) C.s) (y₀ : ℂ) :
    ContinuousAt (fun q : Param p × ℂ => invH q.1 q.2) (t₀, y₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let x₀ := invH t₀ y₀
  have hx₀ : C.H t₀ x₀ = y₀ := hinv t₀ ht₀ y₀
  have hc : ContinuousAt (fun t : Param p => C.H t x₀) t₀ :=
    (C.hH_cont.continuousAt ((isOpen_ball (x := (0 : Param p)) (ε := C.s)).prod isOpen_univ |>.mem_nhds
      ⟨ht₀, mem_univ x₀⟩)).comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hc (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.mp (isOpen_ball (x := (0 : Param p)) (ε := C.s)) t₀ ht₀
  refine ⟨min δ₁ (min δ₂ (ε / 4)), lt_min hδ₁ (lt_min hδ₂ (by positivity)), fun q hq => ?_⟩
  have hdt : dist q.1 t₀ < min δ₁ (min δ₂ (ε / 4)) :=
    (le_max_left (dist q.1 t₀) (dist q.2 y₀)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hdy : dist q.2 y₀ < min δ₁ (min δ₂ (ε / 4)) :=
    (le_max_right (dist q.1 t₀) (dist q.2 y₀)).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hqt : q.1 ∈ ball (0 : Param p) C.s :=
    hδ₂' (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlow := (C.hH_lip q.1 hqt (invH q.1 q.2) x₀).1
  rw [hinv q.1 hqt q.2] at hlow
  have hHt : ‖C.H q.1 x₀ - y₀‖ < ε / 4 := by
    rw [← hx₀, ← dist_eq_norm]
    exact hδ₁' (hdt.trans_le (min_le_left _ _))
  have hdy' : ‖q.2 - y₀‖ < ε / 4 := by
    rw [← dist_eq_norm]; exact hdy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [dist_eq_norm]
  have htri : ‖q.2 - C.H q.1 x₀‖ ≤ ‖q.2 - y₀‖ + ‖C.H q.1 x₀ - y₀‖ := by
    have := norm_sub_le (q.2 - y₀) (C.H q.1 x₀ - y₀)
    simpa [sub_sub_sub_cancel_right] using this
  linarith

/-- Helper: shifted punctures are holomorphic in `t` near `0`. -/
theorem puncture_diff_param {V : Fin p → PairR} {c₀ : PairR} {i₀ j : Fin p}
    {ζ : ℂ} {s : ℝ}
    (hc_ne : ∀ t ∈ ball (0 : Param p) s,
      product (vRow V (paramZ ζ t) (paramE t) i₀) (values c₀ (paramZ ζ t)) ≠ 0)
    (hdet_ne : ∀ t ∈ ball (0 : Param p) s,
      det (vRow V (paramZ ζ t) (paramE t) i₀) (vRow V (paramZ ζ t) (paramE t) j) ≠ 0) :
    DifferentiableOn ℂ (fun t : Param p => puncture V c₀ i₀ (paramZ ζ t) (paramE t) j)
      (ball (0 : Param p) s) := by
  have hz := paramZ_diff (p := p) ζ
  have hv_fst : ∀ k, Differentiable ℂ (fun t : Param p => (vRow V (paramZ ζ t) (paramE t) k).1) :=
    fun k => ((atC_diff (V k).1).comp hz).add (paramE_fst_diff k)
  have hv_snd : ∀ k, Differentiable ℂ (fun t : Param p => (vRow V (paramZ ζ t) (paramE t) k).2) :=
    fun k => ((atC_diff (V k).2).comp hz).add (paramE_snd_diff k)
  have hc1 : Differentiable ℂ (fun t : Param p => (values c₀ (paramZ ζ t)).1) :=
    (atC_diff c₀.1).comp hz
  have hc2 : Differentiable ℂ (fun t : Param p => (values c₀ (paramZ ζ t)).2) :=
    (atC_diff c₀.2).comp hz
  have hnum_j : Differentiable ℂ (fun t : Param p =>
      product (vRow V (paramZ ζ t) (paramE t) j) (values c₀ (paramZ ζ t))) :=
    ((hv_fst j).mul hc1).add ((hv_snd j).mul hc2)
  have hden_c : Differentiable ℂ (fun t : Param p =>
      product (vRow V (paramZ ζ t) (paramE t) i₀) (values c₀ (paramZ ζ t))) :=
    ((hv_fst i₀).mul hc1).add ((hv_snd i₀).mul hc2)
  have hden_d : Differentiable ℂ (fun t : Param p =>
      det (vRow V (paramZ ζ t) (paramE t) i₀) (vRow V (paramZ ζ t) (paramE t) j)) :=
    ((hv_fst i₀).mul (hv_snd j)).sub ((hv_snd i₀).mul (hv_fst j))
  intro t ht
  have hdiv1 : DifferentiableAt ℂ (fun t' : Param p =>
      product (vRow V (paramZ ζ t') (paramE t') j) (values c₀ (paramZ ζ t')) *
        (product (vRow V (paramZ ζ t') (paramE t') i₀) (values c₀ (paramZ ζ t')))⁻¹) t :=
    (hnum_j t).mul ((hden_c t).inv (hc_ne t ht))
  have hd : DifferentiableAt ℂ (fun t' : Param p =>
      -(product (vRow V (paramZ ζ t') (paramE t') j) (values c₀ (paramZ ζ t')) *
        (product (vRow V (paramZ ζ t') (paramE t') i₀) (values c₀ (paramZ ζ t')))⁻¹) *
      (det (vRow V (paramZ ζ t') (paramE t') i₀) (vRow V (paramZ ζ t') (paramE t') j))⁻¹) t :=
    hdiv1.neg.mul ((hden_d t).inv (hdet_ne t ht))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun t' => by
    unfold puncture cCol product
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)).differentiableWithinAt

/-- Construct a `LocalChart` at any point `ζ ∈ T`. -/
theorem mkLocalChart (hp : 3 ≤ p) {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {δ₀ η₀ δ₁ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_half : δ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ₀)
    (hsep_unif : ∀ z : ℂ, |‖z‖ - 1| ≤ δ₀ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₀) →
      η₀ ≤ ‖product (vRow V z E i₀) (values c₀ z)‖ ∧
      (∀ i j, i ≠ j → η₀ ≤ ‖det (vRow V z E i) (vRow V z E j)‖) ∧
      (∀ j k, j ≠ k → j ≠ i₀ → k ≠ i₀ →
        η₀ ≤ ‖puncture V c₀ i₀ z E j - puncture V c₀ i₀ z E k‖))
    (hψ_av : ∀ z : ℂ, |‖z‖ - 1| ≤ δ₁ → ∀ E : Fin p → ℂ × ℂ, (∀ i, ‖E i‖ ≤ δ₁) →
      ψ.eval z ∉ punctureSet V c₀ i₀ z E)
    {ζ : ℂ} (hζ : ζ ∈ T) :
    ∃ C : LocalChart V c₀ i₀ ψ ζ, C.s ≤ δ₁ / 2 := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let r₀ := δ₁ / 2
  have hr₀ : 0 < r₀ := half_pos hδ₁
  have hmap_ball : ∀ t ∈ ball (0 : Param p) r₀,
      |‖paramZ ζ t‖ - 1| ≤ δ₁ ∧ (∀ i, ‖paramE t i‖ ≤ δ₁) ∧ paramZ ζ t ≠ 0 := by
    intro t ht
    have ht0 : ‖t 0‖ < r₀ := (norm_le_pi_norm t 0).trans_lt (mem_ball_zero_iff.mp ht)
    have him : |(t 0).im| ≤ r₀ := (Complex.abs_im_le_norm (t 0)).trans ht0.le
    have hnorm : ‖paramZ ζ t‖ = Real.exp (-(t 0).im) := paramZ_norm hζ_norm t
    have hlog : |‖paramZ ζ t‖ - 1| ≤ δ₁ := by
      rw [hnorm]
      have h1 : r₀ ≤ 1 / 4 := by unfold r₀; linarith
      have hexp_bound : ∀ x : ℝ, |x| ≤ 1 / 4 → |Real.exp x - 1| ≤ 2 * |x| := fun x hx => by
        rw [abs_le] at hx ⊢
        constructor
        · have := Real.add_one_le_exp x
          linarith [abs_nonneg x, le_abs_self x, neg_le_abs x]
        · have hle : Real.exp x ≤ 1 + 2 * x ∨ x ≤ 0 := by
            by_cases hxp : x ≤ 0
            · exact Or.inr hxp
            · left
              have hbnd := Real.exp_bound (show |x| ≤ 1 by rw [abs_le]; constructor <;> linarith)
                (by norm_num : 0 < 2)
              simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
                pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hbnd
              have h1' := (abs_le.mp hbnd).2
              norm_num at h1'
              nlinarith
          rcases hle with h | h
          · linarith [le_abs_self x]
          · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h
            linarith [abs_nonneg x]
      have := hexp_bound (-(t 0).im) (by rw [abs_neg]; linarith)
      rw [abs_neg] at this
      unfold r₀ at him; linarith
    refine ⟨hlog, fun i => ?_, ?_⟩
    · rw [paramE, Prod.norm_def, max_le_iff]
      have htb : ‖t‖ < δ₁ / 2 := mem_ball_zero_iff.mp ht
      exact ⟨(norm_le_pi_norm t _).trans (by linarith),
             (norm_le_pi_norm t _).trans (by linarith)⟩
    · rw [← norm_ne_zero_iff, hnorm]; exact (Real.exp_pos _).ne'
  -- Index the `p - 1` punctures by `Fin (p - 1)` via `i₀.succAbove`.
  let q : ℕ := p - 1
  have hq_eq : q + 1 = p := by omega
  let idx : Fin q → Fin p := fun k => ((i₀.cast hq_eq.symm).succAbove k).cast hq_eq
  have hidx_ne : ∀ k : Fin q, idx k ≠ i₀ := fun k heq => by
    have := congrArg (Fin.cast hq_eq.symm) heq
    exact Fin.succAbove_ne (i₀.cast hq_eq.symm) k (by simp [idx] at this)
  have hidx_inj : Function.Injective idx := fun k₁ k₂ heq => by
    have := congrArg (Fin.cast hq_eq.symm) heq
    exact Fin.succAbove_right_injective (by
      simpa only [idx, Fin.cast_cast, Fin.cast_refl, id_eq] using this)
  have hidx_surj : ∀ j : Fin p, j ≠ i₀ → ∃ k : Fin q, idx k = j := fun j hj => by
    have hne : j.cast hq_eq.symm ≠ i₀.cast hq_eq.symm := fun heq =>
      hj (by have := congrArg (Fin.cast hq_eq) heq; simpa using this)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    exact ⟨k, by dsimp only [idx]; rw [hk]; simp⟩
  let a : Fin q → Param p → ℂ := fun k t =>
    puncture V c₀ i₀ (paramZ ζ t) (paramE t) (idx k) - ψ.eval (paramZ ζ t)
  have ha_diff : ∀ k, DifferentiableOn ℂ (a k) (ball (0 : Param p) r₀) := fun k => by
    have h1 := puncture_diff_param (V := V) (c₀ := c₀) (i₀ := i₀) (j := idx k) (ζ := ζ) (s := r₀)
      (fun t ht => norm_pos_iff.mp (hη₀.trans_le
        (hsep_unif _ ((hmap_ball t ht).1.trans hδ₁_le) _
          (fun i => ((hmap_ball t ht).2.1 i).trans hδ₁_le)).1))
      (fun t ht => norm_pos_iff.mp (hη₀.trans_le
        ((hsep_unif _ ((hmap_ball t ht).1.trans hδ₁_le) _
          (fun i => ((hmap_ball t ht).2.1 i).trans hδ₁_le)).2.1 i₀ (idx k) (hidx_ne k).symm)))
    have h2 : DifferentiableOn ℂ (fun t : Param p => ψ.eval (paramZ ζ t)) (ball (0 : Param p) r₀) :=
      ψ.diff.comp (paramZ_diff ζ).differentiableOn fun t ht => (hmap_ball t ht).2.2
    exact h1.sub h2
  have hparamE0 : paramE (0 : Param p) = 0 := by ext i <;> simp [paramE]
  have ha_nz : ∀ k, a k 0 ≠ 0 := fun k heq => by
    have h0 := sub_eq_zero.mp heq
    rw [paramZ_zero, hparamE0] at h0
    exact hψ_av ζ (by simp [hζ_norm, hδ₁.le]) 0 (fun _ => by simp [hδ₁.le])
      ⟨⟨idx k, hidx_ne k⟩, mem_univ _, h0⟩
  have hS_eq_img : ∀ t, ((fun k : Fin q => a k t) '' univ) =
      (· - ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := fun t => by
    ext y; simp only [mem_image, mem_univ, true_and, punctureSet, a]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨⟨idx k, hidx_ne k⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
      obtain ⟨k, rfl⟩ := hidx_surj j hj; exact ⟨k, rfl⟩
  let S₀ : Set ℂ := (fun k : Fin q => a k 0) '' univ
  have hS₀_punc : Punctures S₀ := by
    refine ⟨finite_univ.image _, ?_, ?_⟩
    · rintro ⟨k, _, heq⟩; exact ha_nz k heq
    · have hk0 : 0 < q := by omega
      have hk1 : 1 < q := by omega
      let k₀ : Fin q := ⟨0, hk0⟩
      let k₁ : Fin q := ⟨1, hk1⟩
      refine ⟨a k₀ 0, ⟨k₀, mem_univ _, rfl⟩, a k₁ 0, ⟨k₁, mem_univ _, rfl⟩, ?_⟩
      intro heq
      have hne_idx : idx k₀ ≠ idx k₁ := fun h => by
        have := hidx_inj h; have := congrArg Fin.val this; simp [k₀, k₁] at this
      have := (hsep_unif ζ (by simp [hζ_norm, hδ₀.le]) 0 (fun _ => by simp [hδ₀.le])).2.2
        (idx k₀) (idx k₁) hne_idx (hidx_ne k₀) (hidx_ne k₁)
      have h0 : a k₀ 0 - a k₁ 0 = 0 := sub_eq_zero.mpr heq
      dsimp only [a] at h0; rw [paramZ_zero, hparamE0] at h0
      have hsub : puncture V c₀ i₀ ζ 0 (idx k₀) - puncture V c₀ i₀ ζ 0 (idx k₁) = 0 := by
        linear_combination h0
      rw [hsub, norm_zero] at this; linarith
  -- Choose cutoff radius `δ_ζ > 0`.
  have hδ_pos_all : ∀ k : Fin q, 0 < ‖a k 0‖ := fun k => norm_pos_iff.mpr (ha_nz k)
  let δ_set : Finset ℝ := insert (η₀ / 2) (Finset.univ.image fun k : Fin q => ‖a k 0‖)
  let δ_ζ := δ_set.min' (Finset.insert_nonempty _ _)
  have hδ_ζ : 0 < δ_ζ := by
    change 0 < δ_set.min' _; rw [Finset.lt_min'_iff]; intro x hx
    simp only [δ_set, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨k, rfl⟩
    · positivity
    · exact hδ_pos_all k
  have hδ_sep : ∀ k l : Fin q, k ≠ l → 2 * δ_ζ ≤ ‖a k 0 - a l 0‖ := fun k l hkl => by
    have h1 : δ_ζ ≤ η₀ / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have h2 := (hsep_unif ζ (by simp [hζ_norm, hδ₀.le]) 0 (fun _ => by simp [hδ₀.le])).2.2
      (idx k) (idx l) (fun h => hkl (hidx_inj h)) (hidx_ne k) (hidx_ne l)
    have hsub : a k 0 - a l 0 = puncture V c₀ i₀ ζ 0 (idx k) - puncture V c₀ i₀ ζ 0 (idx l) := by
      dsimp only [a]; rw [paramZ_zero, hparamE0]; ring
    rw [hsub]; linarith
  have hδ_zero : ∀ k : Fin q, δ_ζ ≤ ‖a k 0‖ := fun k =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  obtain ⟨r₁, hr₁, hr₁_le, R₀, hR₀, hShift, hH_cont, hH_move, hH_lip, hH_surj⟩ :=
    tentShift_shift a hr₀ hδ_ζ ha_diff ha_nz hδ_sep hδ_zero
  obtain ⟨s₁, hs₁, hs₁_le, K₁, hK₁, F₁, P₁, π₀, hπ₀, hF₁, hP₁_diff, hP₁_comm, hP₁_deriv, _⟩ :=
    moving_cover hS₀_punc hShift hR₀ hH_cont
  have hH_base : ∀ y, tentShift a δ_ζ 0 y = y := fun y => by simp [tentShift]
  obtain ⟨s', hs', hs'_le, K', hK', F', P', hF', hP'_diff, hP'_comm, hP'_deriv, hP'_pos⟩ :=
    normalize_moving_cover hπ₀ hF₁ hP₁_diff hP₁_comm hP₁_deriv hH_base
  have hs'_r₀ : s' ≤ r₀ := hs'_le.trans (hs₁_le.trans hr₁_le)
  have hH_map : ∀ t ∈ ball (0 : Param p) s',
      tentShift a δ_ζ t '' S₀ = (· - ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := by
    intro t ht
    rw [← hS_eq_img t]
    ext y; simp only [S₀, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (hH_move t (ball_subset_ball (hs'_le.trans hs₁_le) ht) k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨a k 0, ⟨k, rfl⟩, hH_move t (ball_subset_ball (hs'_le.trans hs₁_le) ht) k⟩
  let P_un : Param p × ℂ → ℂ := fun u => P' u + ψ.eval (paramZ ζ u.1)
  have hP_un_diff : DifferentiableOn ℂ P_un (motionDomain s' F') :=
    hP'_diff.add (ψ.diff.comp ((paramZ_diff ζ).comp differentiable_fst).differentiableOn
      fun u hu => (hmap_ball u.1 (ball_subset_ball hs'_r₀ hu.1)).2.2)
  have hP_un_comm : ∀ t ∈ ball (0 : Param p) s', ∀ x ∈ U,
      P_un (t, F' t x) = tentShift a δ_ζ t (π₀ x) + ψ.eval (paramZ ζ t) := fun t ht x hx => by
    dsimp only [P_un]; rw [hP'_comm t ht x hx]
  have hP_un_deriv : ∀ t ∈ ball (0 : Param p) s', ∀ w ∈ F' t '' U,
      deriv (fun z => P_un (t, z)) w ≠ 0 := fun t ht w hw => by
    change deriv (fun z => P' (t, z) + ψ.eval (paramZ ζ t)) w ≠ 0
    rw [deriv_add_const]; exact hP'_deriv t ht w hw
  have hP_un_avoids : ∀ t ∈ ball (0 : Param p) s', ∀ w ∈ F' t '' U,
      P_un (t, w) ∉ punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := by
    rintro t ht _ ⟨x, hx, rfl⟩ hmem
    rw [hP_un_comm t ht x hx] at hmem
    have h1 : tentShift a δ_ζ t (π₀ x) ∈
        (· - ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) :=
      ⟨_, hmem, by ring⟩
    rw [← hH_map t ht] at h1
    obtain ⟨y, hy, hy_eq⟩ := h1
    have hlip := (hH_lip t (ball_subset_ball (hs'_le.trans hs₁_le) ht) y (π₀ x)).1
    rw [hy_eq, sub_self, norm_zero] at hlip
    have : y = π₀ x := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - π₀ x)]))
    exact hπ₀.avoids x hx (this ▸ hy)
  have hH_zero : ∀ t ∈ ball (0 : Param p) s', tentShift a δ_ζ t 0 = 0 := fun t _ => by
    unfold tentShift
    rw [zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tent_eq_zero _ hδ_ζ (by simpa using hδ_zero k)]; simp
  refine ⟨⟨s', hs', K', hK', F', P_un, tentShift a δ_ζ, π₀, hF',
    by have := hS_eq_img 0; rw [paramZ_zero, hparamE0] at this; exact this ▸ hπ₀,
    hP_un_diff, hP_un_comm, hP_un_deriv, hP_un_avoids,
    fun t ht => ⟨fun y₁ y₂ heq => by
        have hlow := (hH_lip t (ball_subset_ball (hs'_le.trans hs₁_le) ht) y₁ y₂).1
        rw [heq, sub_self, norm_zero] at hlow
        exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y₁ - y₂)])),
      hH_surj t (ball_subset_ball (hs'_le.trans hs₁_le) ht)⟩,
    hH_cont.mono (prod_mono (ball_subset_ball (hs'_le.trans hs₁_le)) Subset.rfl),
    fun t ht => hH_lip t (ball_subset_ball (hs'_le.trans hs₁_le) ht),
    fun t ht => by
      have := hS_eq_img 0; rw [paramZ_zero, hparamE0] at this
      rw [← this]; exact hH_map t ht,
    hH_zero,
    fun t ht hst => by
      obtain ⟨h0, hpos⟩ := hP'_pos t ht hst
      refine ⟨?_, ?_⟩
      · dsimp only [P_un]; rw [h0, hπ₀.zero, hH_zero t ht, zero_add]
      · change deriv (fun z => P' (t, z) + ψ.eval (paramZ ζ t)) 0 = _
        rw [deriv_add_const]; exact hpos⟩, hs'_r₀⟩

/-! ### 2. Overlap uniqueness between any two local charts -/

/-- Translate the angle coordinate `t 0` by `τ ∈ ℝ`. -/
def shiftAngle (τ : ℝ) (t : Param p) : Param p :=
  fun k => if k.val = 0 then t k + (τ : ℂ) else t k

theorem paramZ_shiftAngle {ζ₁ ζ₂ : ℂ} {τ : ℝ} (hζ : ζ₂ * Complex.exp (Complex.I * τ) = ζ₁)
    (t : Param p) : paramZ ζ₂ (shiftAngle τ t) = paramZ ζ₁ t := by
  unfold paramZ shiftAngle
  simp only [Fin.val_zero, ↓reduceIte, mul_add, Complex.exp_add]
  rw [← hζ]; ring

theorem paramE_shiftAngle (τ : ℝ) (t : Param p) : paramE (shiftAngle τ t) = paramE t := by
  ext i <;> simp [paramE, shiftAngle]

theorem shiftAngle_diff (τ : ℝ) : Differentiable ℂ (shiftAngle (p := p) τ) := by
  rw [differentiable_pi]
  intro k; unfold shiftAngle
  split_ifs
  · exact (differentiable_apply k).add (differentiable_const _)
  · exact differentiable_apply k

/-- Two `LocalChart`s centered at `ζ₁, ζ₂ ∈ T` agree on any parameter representing
the same `(z, E)` within `s₁ / 8` and `s₂ / 8` of their respective centers (with real
angle difference `|θ₁|, |θ₂|`). -/
theorem localChart_agree {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ₁ ζ₂ : ℂ}
    (C₁ : LocalChart V c₀ i₀ ψ ζ₁) (C₂ : LocalChart V c₀ i₀ ψ ζ₂)
    {τ : ℝ} (hτ : ζ₂ * Complex.exp (Complex.I * τ) = ζ₁)
    {t₁ t₂ : Param p} (ht₂_eq : t₂ = shiftAngle τ t₁)
    (h1 : t₁ ∈ ball (0 : Param p) (C₁.s / 8))
    (h2 : t₂ ∈ ball (0 : Param p) (C₂.s / 8)) :
    C₁.F t₁ '' U = C₂.F t₂ '' U ∧
    ∀ w ∈ C₁.F t₁ '' U, C₁.P (t₁, w) = C₂.P (t₂, w) := by
  let c : Fin (1 + 2 * p) → ℝ := fun k => (t₁ k).re
  let r₀ := min (C₁.s / 8) (C₂.s / 8)
  have hr₀ : 0 < r₀ := lt_min (by linarith [C₁.hs]) (by linarith [C₂.hs])
  let r : Fin (1 + 2 * p) → ℝ := fun _ => r₀
  let Ω := Set.univ.pi fun k => ball (c k : ℂ) (r k)
  have ht₁_Ω : t₁ ∈ Ω := fun k _ => by
    rw [mem_ball, dist_eq_norm]
    have heq : t₁ k - (c k : ℂ) = ((t₁ k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [c]
    rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hi1 : |(t₁ k).im| < C₁.s / 8 :=
      (Complex.abs_im_le_norm (t₁ k)).trans_lt
        ((norm_le_pi_norm t₁ k).trans_lt (mem_ball_zero_iff.mp h1))
    have him_eq : (t₁ k).im = (t₂ k).im := by
      rw [ht₂_eq]; unfold shiftAngle; split_ifs <;> simp
    have hi2 : |(t₁ k).im| < C₂.s / 8 := by
      rw [him_eq]
      exact (Complex.abs_im_le_norm (t₂ k)).trans_lt
        ((norm_le_pi_norm t₂ k).trans_lt (mem_ball_zero_iff.mp h2))
    exact lt_min hi1 hi2
  have hΩ_1 : Ω ⊆ ball (0 : Param p) (C₁.s / 4) := fun t ht => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [C₁.hs])]
    intro k
    have hck : |(c k)| < C₁.s / 8 := by
      have := Complex.abs_re_le_norm (t₁ k)
      exact this.trans_lt ((norm_le_pi_norm t₁ k).trans_lt (mem_ball_zero_iff.mp h1))
    have htk : ‖t k - (c k : ℂ)‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using ht k (mem_univ k)
    calc ‖t k‖ = ‖(t k - (c k : ℂ)) + (c k : ℂ)‖ := by ring_nf
      _ ≤ ‖t k - (c k : ℂ)‖ + ‖(c k : ℂ)‖ := norm_add_le _ _
      _ < r₀ + C₁.s / 8 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ ≤ C₁.s / 4 := by linarith [min_le_left (C₁.s / 8) (C₂.s / 8)]
  have hΩ_2 : ∀ t ∈ Ω, shiftAngle τ t ∈ ball (0 : Param p) (C₂.s / 4) := fun t ht => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [C₂.hs])]
    intro k
    have hck : ‖shiftAngle τ t₁ k‖ < C₂.s / 8 := by
      rw [← ht₂_eq]; exact (norm_le_pi_norm t₂ k).trans_lt (mem_ball_zero_iff.mp h2)
    have hre : ‖(shiftAngle τ t₁ k).re‖ < C₂.s / 8 :=
      (Complex.abs_re_le_norm _).trans_lt hck
    have hdiff : shiftAngle τ t k - ((shiftAngle τ t₁ k).re : ℂ) =
        t k - (c k : ℂ) := by
      unfold shiftAngle; split_ifs
      · simp only [c, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add]; ring
      · rfl
    have htk : ‖t k - (c k : ℂ)‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using ht k (mem_univ k)
    calc ‖shiftAngle τ t k‖
        = ‖(shiftAngle τ t k - ((shiftAngle τ t₁ k).re : ℂ)) + ((shiftAngle τ t₁ k).re : ℂ)‖ := by ring_nf
      _ ≤ ‖shiftAngle τ t k - ((shiftAngle τ t₁ k).re : ℂ)‖ + ‖((shiftAngle τ t₁ k).re : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖t k - (c k : ℂ)‖ + ‖(shiftAngle τ t₁ k).re‖ := by rw [hdiff, Complex.norm_real]
      _ < r₀ + C₂.s / 8 := by linarith
      _ ≤ C₂.s / 4 := by linarith [min_le_right (C₁.s / 8) (C₂.s / 8)]
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := C₁.hF.zero_ball_subset_image
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := C₂.hF.zero_ball_subset_image
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hres := overlap_unique_cover (c := c) (r := r) (fun _ => hr₀)
    (S := fun t => punctureSet V c₀ i₀ (paramZ ζ₁ t) (paramE t))
    (G₁ := fun t => C₁.F t '' U)
    (G₂ := fun t => C₂.F (shiftAngle τ t) '' U)
    (P₁ := C₁.P)
    (P₂ := fun u => C₂.P (shiftAngle τ u.1, u.2))
    (base := fun t => ψ.eval (paramZ ζ₁ t))
    (fun t ht => C₁.hF.fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_1 ht)).le)
    (fun t ht => C₂.hF.fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_2 t ht)).le)
    (fun t ht => C₁.hF.isOpen_image_U (mem_ball_zero_iff.mp (hΩ_1 ht)).le)
    (fun t ht => C₂.hF.isOpen_image_U (mem_ball_zero_iff.mp (hΩ_2 t ht)).le)
    (fun t ht => ⟨0, mem_ball_self one_pos, C₁.hF.zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht))⟩)
    (fun t ht => ⟨0, mem_ball_self one_pos, C₂.hF.zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht))⟩)
    hρ
    (fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hΩ_1 ht)))
    (fun t ht => (ball_subset_ball (min_le_right _ _)).trans (hb₂ _ (hΩ_2 t ht)))
    (fun w hw t ht =>
      ((C₁.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₁.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_1 ht, (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hΩ_1 ht)) hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₁.hs]) hu.1, hu.2⟩)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun w hw t ht =>
      ((C₂.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₂.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_2 t ht, (ball_subset_ball (min_le_right _ _)).trans (hb₂ _ (hΩ_2 t ht)) hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₂.hs]) hu.1, hu.2⟩)).comp t
        ((shiftAngle_diff τ t).prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun t ht w hw =>
      ((C₁.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₁.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_1 ht, hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₁.hs]) hu.1, hu.2⟩)).comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht w hw =>
      ((C₂.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₂.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_2 t ht, hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₂.hs]) hu.1, hu.2⟩)).comp w
        ((differentiableAt_const (shiftAngle τ t)).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht => C₁.isCoveringMapOn (hΩ_1 ht))
    (fun t ht => by
      have := C₂.isCoveringMapOn (hΩ_2 t ht)
      rwa [paramZ_shiftAngle hτ, paramE_shiftAngle] at this)
    (fun t ht => C₁.hP_avoids t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)))
    (fun t ht w hw => by
      have := C₂.hP_avoids _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)) w hw
      rwa [paramZ_shiftAngle hτ, paramE_shiftAngle] at this)
    (fun t ht => C₁.hP_deriv t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)))
    (fun t ht => C₂.hP_deriv _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)))
    (fun t ht => by
      have h1 := C₁.hP_comm t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)) 0 (mem_ball_self one_pos)
      rw [C₁.hF.zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)), C₁.hπ₀.zero,
        C₁.hH_zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)), zero_add] at h1
      exact h1)
    (fun t ht => by
      have h2 := C₂.hP_comm _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)) 0 (mem_ball_self one_pos)
      rw [C₂.hF.zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)), C₂.hπ₀.zero,
        C₂.hH_zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)), zero_add,
        paramZ_shiftAngle hτ] at h2
      exact h2)
    (fun t ht him => by
      have hst1 : star t = t := by ext k; simp [Pi.star_apply, Complex.conj_eq_iff_im.mpr (him k)]
      have hst2 : star (shiftAngle τ t) = shiftAngle τ t := by
        ext k; simp only [Pi.star_apply, shiftAngle]
        split_ifs with hk
        · simp [Complex.conj_eq_iff_im.mpr (him k), Complex.conj_ofReal]
        · exact Complex.conj_eq_iff_im.mpr (him k)
      have hG1U := C₁.hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_1 ht)).le hst1
      have hG2U := C₂.hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_2 t ht)).le hst2
      have hmk_cent : ∀ {ζ' : ℂ} (C : LocalChart V c₀ i₀ ψ ζ') {t' : Param p}
          (ht' : t' ∈ ball (0 : Param p) (C.s / 4)) (hst' : star t' = t')
          (hGU : C.F t' '' U = U),
          Centered ((· - ψ.eval (paramZ ζ' t')) '' punctureSet V c₀ i₀ (paramZ ζ' t') (paramE t'))
            (fun w => C.P (t', w) - ψ.eval (paramZ ζ' t')) := by
        intro ζ' C t' ht' hst' hGU
        have ht's : t' ∈ ball (0 : Param p) C.s := ball_subset_ball (by linarith [C.hs]) ht'
        let b := ψ.eval (paramZ ζ' t')
        let e_sub : ℂ ≃ₜ ℂ := Homeomorph.addRight (-b)
        have hS_sub : e_sub.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ ζ' t') (paramE t'))ᶜ =
            ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ' t') (paramE t'))ᶜ := by
          ext y; simp only [mem_preimage, mem_compl_iff, mem_image, e_sub, Homeomorph.addRight_symm,
            Homeomorph.coe_addRight, neg_neg]
          constructor
          · rintro hnot ⟨x, hx, heq⟩; exact hnot (by convert hx using 1; linear_combination -heq)
          · intro hnot hx; exact hnot ⟨y + b, hx, by ring⟩
        have hcm0 := C.isCoveringMapOn ht'
        have hcm1 := hcm0.homeomorph_comp e_sub
        rw [hS_sub] at hcm1
        have hcm2 : IsCoveringMapOn (fun w : U => C.P (t', w.1) - b)
            ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ' t') (paramE t'))ᶜ := by
          let eU : U ≃ₜ (C.F t' '' U : Set ℂ) := Homeomorph.setCongr hGU.symm
          have hcm' := hcm1.comp_homeomorph eU
          convert hcm' using 1; ext w
          change C.P (t', w.1) - b = C.P (t', (eU w).1) + (-b)
          have : (eU w).1 = w.1 := rfl
          rw [this]; ring
        obtain ⟨h0, hpos⟩ := C.hreal_pos t' ht's hst'
        refine centered_of_isCoveringMapOn ((punctureSet_finite ..).image _) ?_ ?_ hcm2 ?_ ?_
        · intro w hw
          have hw' : w ∈ C.F t' '' U := hGU.symm ▸ hw
          exact (((C.hP_diff.differentiableAt (Filter.mem_of_superset
            (C.hF.isOpen_motionDomain.mem_nhds ⟨ht', hw'⟩)
            fun u hu => ⟨ball_subset_ball (by linarith [C.hs]) hu.1, hu.2⟩)).comp w
            ((differentiableAt_const t').prodMk differentiableAt_id)).sub (differentiableAt_const b)).differentiableWithinAt
        · rintro w hw ⟨x, hx, heq⟩
          have hw' : w ∈ C.F t' '' U := hGU.symm ▸ hw
          exact C.hP_avoids t' ht's w hw' (by
            have : x = C.P (t', w) := by dsimp only at heq; linear_combination heq
            exact this ▸ hx)
        · rw [h0, sub_self]
        · rw [deriv_sub_const]; exact hpos
      have hc1 := hmk_cent C₁ (hΩ_1 ht) hst1 hG1U
      have hc2 := hmk_cent C₂ (hΩ_2 t ht) hst2 hG2U
      rw [paramZ_shiftAngle hτ, paramE_shiftAngle] at hc2
      exact ⟨hG1U, hG2U, hc1, hc2⟩)
  exact ht₂_eq ▸ hres t₁ ht₁_Ω

/-- Derivative of `z ↦ conj (f (conj z))` at `conj u`. -/
private theorem deriv_conj_conj {f : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℂ f u) :
    deriv (fun z => conj (f (conj z))) (conj u) = conj (deriv f u) := by
  have h1 := hf.hasDerivAt
  have h2 : HasDerivAt (fun z => conj (f (conj z))) (conj (deriv f u)) (conj u) := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp h1
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro ε hε
    have hconj_t : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
    filter_upwards [hconj_t.eventually (h0 hε)] with h hh
    have heq : conj (f (conj (conj u + h))) - conj (f (conj (conj u))) - h • conj (deriv f u) =
        conj (f (u + conj h) - f u - conj h • deriv f u) := by
      simp [map_sub, map_mul, smul_eq_mul]
    rw [heq, Complex.norm_conj]; simpa [Complex.norm_conj] using hh
  exact h2.deriv

/-- Helper: for fixed `t ∈ ball 0 (C.s / 4)` and `w ∈ C.F t '' U`, `z ↦ C.P (t, z)` is differentiable at `w`. -/
theorem LocalChart.diff_slice {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ} (C : LocalChart V c₀ i₀ ψ ζ)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (C.s / 4)) {w : ℂ} (hw : w ∈ C.F t '' U) :
    DifferentiableAt ℂ (fun z => C.P (t, z)) w := by
  have hmem : motionDomain C.s C.F ∈ 𝓝 (t, w) :=
    Filter.mem_of_superset (C.hF.isOpen_motionDomain.mem_nhds ⟨ht, hw⟩)
      fun v hv => ⟨ball_subset_ball (by linarith [C.hs]) hv.1, hv.2⟩
  exact (C.hP_diff.differentiableAt hmem).comp w ((differentiableAt_const t).prodMk differentiableAt_id)

/-- Helper: `C.P (t, w) - ψ (paramZ ζ t)` is `Centered` on the real slice `star t = t`. -/
theorem LocalChart.centered_slice {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ} (C : LocalChart V c₀ i₀ ψ ζ)
    {t : Param p} (ht : t ∈ ball (0 : Param p) (C.s / 4)) (hst : star t = t)
    (hGU : C.F t '' U = U) :
    Centered ((· - ψ.eval (paramZ ζ t)) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))
      (fun w => C.P (t, w) - ψ.eval (paramZ ζ t)) := by
  have ht's : t ∈ ball (0 : Param p) C.s := ball_subset_ball (by linarith [C.hs]) ht
  let b := ψ.eval (paramZ ζ t)
  let e_sub : ℂ ≃ₜ ℂ := Homeomorph.addRight (-b)
  have hS_sub : e_sub.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ =
      ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
    ext y; simp only [mem_preimage, mem_compl_iff, mem_image, e_sub, Homeomorph.addRight_symm,
      Homeomorph.coe_addRight, neg_neg]
    constructor
    · rintro hnot ⟨x, hx, heq⟩; exact hnot (by convert hx using 1; linear_combination -heq)
    · intro hnot hx; exact hnot ⟨y + b, hx, by ring⟩
  have hcm1 := (C.isCoveringMapOn ht).homeomorph_comp e_sub
  rw [hS_sub] at hcm1
  let eU : U ≃ₜ (C.F t '' U : Set ℂ) := Homeomorph.setCongr hGU.symm
  have hcm2 : IsCoveringMapOn (fun w : U => C.P (t, w.1) - b)
      ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
    have hcm' := hcm1.comp_homeomorph eU
    convert hcm' using 1; ext w; change C.P (t, w.1) - b = C.P (t, w.1) + (-b); ring
  obtain ⟨h0, hpos⟩ := C.hreal_pos t ht's hst
  refine centered_of_isCoveringMapOn ((punctureSet_finite ..).image _) ?_ ?_ hcm2 ?_ ?_
  · intro w hw
    exact ((C.diff_slice ht (Eq.subset hGU.symm hw)).sub (differentiableAt_const b)).differentiableWithinAt
  · rintro w hw ⟨x, hx, heq⟩
    exact C.hP_avoids t ht's w (Eq.subset hGU.symm hw) (by
      have : x = C.P (t, w) := by dsimp only at heq; linear_combination heq
      exact this ▸ hx)
  · rw [h0, sub_self]
  · rw [deriv_sub_const]; exact hpos

/-- Ordinary conjugation symmetry between a `LocalChart` at `ζ` and a `LocalChart` at `conj ζ`. -/
theorem localChart_conj_agree {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p}
    {ψ : RealLaurent} {ζ : ℂ}
    (C₁ : LocalChart V c₀ i₀ ψ ζ) (C₂ : LocalChart V c₀ i₀ ψ (conj ζ))
    {t₁ : Param p}
    (h1 : t₁ ∈ ball (0 : Param p) (C₁.s / 8))
    (h2 : barCoord t₁ ∈ ball (0 : Param p) (C₂.s / 8)) :
    conj '' (C₂.F (barCoord t₁) '' U) = C₁.F t₁ '' U ∧
    ∀ w ∈ C₁.F t₁ '' U, conj (C₂.P (barCoord t₁, conj w)) = C₁.P (t₁, w) := by
  let c : Fin (1 + 2 * p) → ℝ := fun k => (t₁ k).re
  let r₀ := min (C₁.s / 8) (C₂.s / 8)
  have hr₀ : 0 < r₀ := lt_min (by linarith [C₁.hs]) (by linarith [C₂.hs])
  let r : Fin (1 + 2 * p) → ℝ := fun _ => r₀
  let Ω := Set.univ.pi fun k => ball (c k : ℂ) (r k)
  have ht₁_Ω : t₁ ∈ Ω := fun k _ => by
    rw [mem_ball, dist_eq_norm]
    have heq : t₁ k - (c k : ℂ) = ((t₁ k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [c]
    rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hi1 : |(t₁ k).im| < C₁.s / 8 :=
      (Complex.abs_im_le_norm (t₁ k)).trans_lt
        ((norm_le_pi_norm t₁ k).trans_lt (mem_ball_zero_iff.mp h1))
    have hi2 : |(t₁ k).im| < C₂.s / 8 := by
      have hnb := (norm_le_pi_norm (barCoord t₁) k).trans_lt (mem_ball_zero_iff.mp h2)
      have hb : ‖barCoord t₁ k‖ = ‖t₁ k‖ := by unfold barCoord; split_ifs <;> simp
      rw [hb] at hnb
      exact (Complex.abs_im_le_norm (t₁ k)).trans_lt hnb
    exact lt_min hi1 hi2
  have hΩ_1 : Ω ⊆ ball (0 : Param p) (C₁.s / 4) := fun t ht => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [C₁.hs])]
    intro k
    have hck : |c k| < C₁.s / 8 :=
      (Complex.abs_re_le_norm (t₁ k)).trans_lt
        ((norm_le_pi_norm t₁ k).trans_lt (mem_ball_zero_iff.mp h1))
    have htk : ‖t k - (c k : ℂ)‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using ht k (mem_univ k)
    calc ‖t k‖ = ‖(t k - (c k : ℂ)) + (c k : ℂ)‖ := by ring_nf
      _ ≤ ‖t k - (c k : ℂ)‖ + ‖(c k : ℂ)‖ := norm_add_le _ _
      _ < r₀ + C₁.s / 8 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ ≤ C₁.s / 4 := by linarith [min_le_left (C₁.s / 8) (C₂.s / 8)]
  have hΩ_2 : ∀ t ∈ Ω, barCoord t ∈ ball (0 : Param p) (C₂.s / 4) := fun t ht => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [C₂.hs])]
    intro k
    have hck : |c k| < C₂.s / 8 := by
      have hnb := (norm_le_pi_norm (barCoord t₁) k).trans_lt (mem_ball_zero_iff.mp h2)
      have hb : ‖barCoord t₁ k‖ = ‖t₁ k‖ := by unfold barCoord; split_ifs <;> simp
      rw [hb] at hnb
      exact (Complex.abs_re_le_norm (t₁ k)).trans_lt hnb
    have htk : ‖t k - (c k : ℂ)‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using ht k (mem_univ k)
    have hb : ‖barCoord t k‖ = ‖t k‖ := by unfold barCoord; split_ifs <;> simp
    rw [hb]
    calc ‖t k‖ = ‖(t k - (c k : ℂ)) + (c k : ℂ)‖ := by ring_nf
      _ ≤ ‖t k - (c k : ℂ)‖ + ‖(c k : ℂ)‖ := norm_add_le _ _
      _ < r₀ + C₂.s / 8 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ ≤ C₂.s / 4 := by linarith [min_le_right (C₁.s / 8) (C₂.s / 8)]
  let F₂ : Param p → ℂ → ℂ := fun t x => conj (C₂.F (barCoord t) (conj x))
  let P₂ : Param p × ℂ → ℂ := fun u => conj (C₂.P (barCoord u.1, conj u.2))
  let G₂ : Param p → Set ℂ := fun t => conj '' (C₂.F (barCoord t) '' U)
  have hS_conj : ∀ t, conj '' punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t)) =
      punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := fun t => by
    have hE_bar : paramE (barCoord t) = fun i => (conj (paramE t i).1, conj (paramE t i).2) :=
      funext (paramE_barCoord t)
    rw [punctureSet_conj, paramZ_barCoord, hE_bar, Complex.conj_conj]
    congr 1; ext i <;> simp
  have hG₂_img : ∀ t, F₂ t '' U = G₂ t := fun t => by
    ext w; simp only [F₂, G₂, mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨C₂.F (barCoord t) (conj x), ⟨conj x, by simpa using hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨conj y, by simpa using hy, by simp⟩
  let eConj : ℂ ≃ₜ ℂ := ⟨⟨conj, conj, Complex.conj_conj, Complex.conj_conj⟩,
    Complex.continuous_conj, Complex.continuous_conj⟩
  have hG₂_open : ∀ t ∈ Ω, IsOpen (G₂ t) := fun t ht =>
    eConj.isOpenMap _ (C₂.hF.isOpen_image_U (mem_ball_zero_iff.mp (hΩ_2 t ht)).le)
  have hF₂_homeo : ∀ t ∈ Ω, U ≃ₜ G₂ t := fun t ht =>
    let e2 := C₂.hF.fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_2 t ht)).le
    let e_u : U ≃ₜ U := ⟨⟨fun x => ⟨conj x.1, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp x.2⟩,
      fun x => ⟨conj x.1, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp x.2⟩,
      fun x => Subtype.ext (Complex.conj_conj x.1), fun x => Subtype.ext (Complex.conj_conj x.1)⟩,
      continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val),
      continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val)⟩
    let e_c : (C₂.F (barCoord t) '' U : Set ℂ) ≃ₜ G₂ t :=
      ⟨⟨fun w => ⟨conj w.1, w.1, w.2, rfl⟩,
        fun w => ⟨conj w.1, by obtain ⟨y, hy, heq⟩ := w.2; rw [← heq, Complex.conj_conj]; exact hy⟩,
        fun w => Subtype.ext (Complex.conj_conj w.1), fun w => Subtype.ext (Complex.conj_conj w.1)⟩,
        continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val),
        continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val)⟩
    e_u.trans (e2.trans e_c)
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := C₁.hF.zero_ball_subset_image
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := C₂.hF.zero_ball_subset_image
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hball₂ : ∀ t ∈ Ω, ball (0 : ℂ) ρ ⊆ G₂ t := fun t ht w hw => by
    have hcw : conj w ∈ ball (0 : ℂ) ρ₂ := by
      rw [mem_ball_zero_iff, Complex.norm_conj]
      exact (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
    exact ⟨conj w, hb₂ (barCoord t) (hΩ_2 t ht) hcw, Complex.conj_conj w⟩
  have hres := overlap_unique_cover (c := c) (r := r) (fun _ => hr₀)
    (S := fun t => punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))
    (G₁ := fun t => C₁.F t '' U) (G₂ := G₂) (P₁ := C₁.P) (P₂ := P₂)
    (base := fun t => ψ.eval (paramZ ζ t))
    (fun t ht => C₁.hF.fiberHomeomorph (mem_ball_zero_iff.mp (hΩ_1 ht)).le)
    hF₂_homeo
    (fun t ht => C₁.hF.isOpen_image_U (mem_ball_zero_iff.mp (hΩ_1 ht)).le)
    hG₂_open
    (fun t ht => ⟨0, mem_ball_self one_pos, C₁.hF.zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht))⟩)
    (fun t ht => ⟨0, ⟨0, mem_ball_self one_pos, C₂.hF.zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht))⟩, map_zero _⟩)
    hρ
    (fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hΩ_1 ht)))
    hball₂
    (fun w hw t ht =>
      ((C₁.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₁.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_1 ht, (ball_subset_ball (min_le_left _ _)).trans (hb₁ t (hΩ_1 ht)) hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₁.hs]) hu.1, hu.2⟩)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)
    (fun w hw t ht => by
      have hcw : conj w ∈ C₂.F (barCoord t) '' U := by
        obtain ⟨u, hu, heq⟩ := hball₂ t ht hw; rw [← heq, Complex.conj_conj]; exact hu
      have hdt : DifferentiableAt ℂ (fun u => C₂.P (u, conj w)) (barCoord t) :=
        (C₂.hP_diff.differentiableAt (Filter.mem_of_superset
          (C₂.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_2 t ht, hcw⟩)
          fun u hu => ⟨ball_subset_ball (by linarith [C₂.hs]) hu.1, hu.2⟩)).comp (barCoord t)
          (differentiableAt_id.prodMk (differentiableAt_const (conj w)))
      exact (differentiableAt_conj_barCoord hdt).differentiableWithinAt)
    (fun t ht w hw =>
      ((C₁.hP_diff.differentiableAt (Filter.mem_of_superset
        (C₁.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_1 ht, hw⟩)
        fun u hu => ⟨ball_subset_ball (by linarith [C₁.hs]) hu.1, hu.2⟩)).comp w
        ((differentiableAt_const t).prodMk differentiableAt_id)).differentiableWithinAt)
    (fun t ht w hw => by
      obtain ⟨u, hu, rfl⟩ := hw
      have hd : DifferentiableAt ℂ (fun z => C₂.P (barCoord t, z)) (conj (conj u)) := by
        rw [Complex.conj_conj]
        exact (C₂.hP_diff.differentiableAt (Filter.mem_of_superset
          (C₂.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_2 t ht, hu⟩)
          fun v hv => ⟨ball_subset_ball (by linarith [C₂.hs]) hv.1, hv.2⟩)).comp u
          ((differentiableAt_const (barCoord t)).prodMk differentiableAt_id)
      exact (differentiableAt_conj_star hd).differentiableWithinAt)
    (fun t ht => C₁.isCoveringMapOn (hΩ_1 ht))
    (fun t ht => by
      have hcm := C₂.isCoveringMapOn (hΩ_2 t ht)
      let e_c : G₂ t ≃ₜ (C₂.F (barCoord t) '' U : Set ℂ) :=
        ⟨⟨fun w => ⟨conj w.1, by obtain ⟨u, hu, heq⟩ := w.2; rw [← heq, Complex.conj_conj]; exact hu⟩,
          fun w => ⟨conj w.1, w.1, w.2, rfl⟩,
          fun w => Subtype.ext (Complex.conj_conj w.1), fun w => Subtype.ext (Complex.conj_conj w.1)⟩,
          continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val),
          continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val)⟩
      have hcm1 := hcm.homeomorph_comp eConj
      have hS_eq : eConj.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t)))ᶜ =
          (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
        ext y; simp only [mem_preimage, mem_compl_iff]
        rw [← hS_conj t]
        constructor
        · rintro hnot ⟨x, hx, heq⟩; exact hnot (by change conj y ∈ _; rw [← heq, Complex.conj_conj]; exact hx)
        · intro hnot hy; exact hnot ⟨conj y, hy, Complex.conj_conj y⟩
      rw [hS_eq] at hcm1
      exact hcm1.comp_homeomorph e_c)
    (fun t ht => C₁.hP_avoids t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)))
    (fun t ht w hw hmem => by
      obtain ⟨u, hu, rfl⟩ := hw
      have h1 : C₂.P (barCoord t, u) ∈
          punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t)) := by
        rw [← hS_conj t] at hmem
        obtain ⟨x, hx, heq⟩ := hmem
        have : C₂.P (barCoord t, u) = x := (starRingEnd ℂ).injective (by simpa [P₂] using heq.symm)
        exact this ▸ hx
      exact C₂.hP_avoids _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)) u hu h1)
    (fun t ht => C₁.hP_deriv t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)))
    (fun t ht w hw => by
      obtain ⟨u, hu, rfl⟩ := hw
      have hd : DifferentiableAt ℂ (fun z => C₂.P (barCoord t, z)) u :=
        (C₂.hP_diff.differentiableAt (Filter.mem_of_superset
          (C₂.hF.isOpen_motionDomain.mem_nhds ⟨hΩ_2 t ht, hu⟩)
          fun v hv => ⟨ball_subset_ball (by linarith [C₂.hs]) hv.1, hv.2⟩)).comp u
          ((differentiableAt_const (barCoord t)).prodMk differentiableAt_id)
      have hder : deriv (fun z => P₂ (t, z)) (conj u) =
          conj (deriv (fun z => C₂.P (barCoord t, z)) u) := deriv_conj_conj hd
      rw [hder]
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
        (C₂.hP_deriv _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)) u hu))
    (fun t ht => by
      have h1 := C₁.hP_comm t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)) 0 (mem_ball_self one_pos)
      rw [C₁.hF.zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)), C₁.hπ₀.zero,
        C₁.hH_zero t (ball_subset_ball (by linarith [C₁.hs]) (hΩ_1 ht)), zero_add] at h1
      exact h1)
    (fun t ht => by
      have h2 := C₂.hP_comm _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)) 0 (mem_ball_self one_pos)
      rw [C₂.hF.zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)), C₂.hπ₀.zero,
        C₂.hH_zero _ (ball_subset_ball (by linarith [C₂.hs]) (hΩ_2 t ht)), zero_add] at h2
      dsimp only [P₂]; rw [map_zero, h2, paramZ_barCoord, ψ.conj, Complex.conj_conj])
    (fun t ht him => by
      have hst1 : star t = t := by ext k; simp [Pi.star_apply, Complex.conj_eq_iff_im.mpr (him k)]
      have hst2 : star (barCoord t) = barCoord t := by
        ext k; simp only [Pi.star_apply, barCoord]
        split_ifs <;> simp [Complex.conj_eq_iff_im.mpr (him k)]
      have hG1U := C₁.hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_1 ht)).le hst1
      have hG2U' := C₂.hF.image_U_eq_of_star (mem_ball_zero_iff.mp (hΩ_2 t ht)).le hst2
      have hG2U : G₂ t = U := by
        dsimp only [G₂]; rw [hG2U']; ext w
        simp only [mem_image, mem_ball_zero_iff]
        exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; simpa using hx,
          fun hw => ⟨conj w, by simpa using hw, Complex.conj_conj w⟩⟩
      let b := ψ.eval (paramZ ζ t)
      have hmk1 := C₁.centered_slice (hΩ_1 ht) hst1 hG1U
      have hmk2 : Centered ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))
          (fun w => P₂ (t, w) - b) := by
        have ht's : barCoord t ∈ ball (0 : Param p) C₂.s :=
          ball_subset_ball (by linarith [C₂.hs] : C₂.s / 4 ≤ C₂.s) (hΩ_2 t ht)
        have hS_sym_t : conj '' ((· - conj b) '' punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t))) =
            (· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t) := by
          ext y; simp only [mem_image]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨conj x, ?_, by simp [map_sub]⟩
            rw [← hS_conj t]; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            rw [← hS_conj t] at hx; obtain ⟨u, hu, rfl⟩ := hx
            exact ⟨u - conj b, ⟨u, hu, rfl⟩, by simp [map_sub]⟩
        have hc2 := C₂.centered_slice (hΩ_2 t ht) hst2 hG2U'
        have hcb : conj b = ψ.eval (paramZ (conj ζ) (barCoord t)) := by
          dsimp only [b]; rw [paramZ_barCoord, ψ.conj]
        have heq_fn : ∀ w, P₂ (t, w) - b = conj (C₂.P (barCoord t, conj w) - ψ.eval (paramZ (conj ζ) (barCoord t))) := fun w => by
          dsimp only [P₂]; rw [map_sub, ← hcb, Complex.conj_conj]
        have hcm1 := (C₂.isCoveringMapOn (hΩ_2 t ht)).homeomorph_comp eConj
        have hS_c : eConj.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t)))ᶜ =
            (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
          ext y; simp only [mem_preimage, mem_compl_iff]; rw [← hS_conj t]
          constructor
          · rintro hnot ⟨x, hx, heq⟩; exact hnot (by change conj y ∈ _; rw [← heq, Complex.conj_conj]; exact hx)
          · intro hnot hy; exact hnot ⟨conj y, hy, Complex.conj_conj y⟩
        rw [hS_c] at hcm1
        let e_c : U ≃ₜ (C₂.F (barCoord t) '' U : Set ℂ) :=
          ⟨⟨fun x => ⟨conj x.1, Eq.subset hG2U'.symm (by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp x.2)⟩,
            fun w => ⟨conj w.1, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (Eq.subset hG2U' w.2)⟩,
            fun x => Subtype.ext (Complex.conj_conj x.1), fun w => Subtype.ext (Complex.conj_conj w.1)⟩,
            continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val),
            continuous_induced_rng.mpr (Complex.continuous_conj.comp continuous_subtype_val)⟩
        let e_sub : ℂ ≃ₜ ℂ := Homeomorph.addRight (-b)
        have hS_sub : e_sub.symm ⁻¹' (punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ =
            ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
          ext y; simp only [mem_preimage, mem_compl_iff, mem_image, e_sub, Homeomorph.addRight_symm,
            Homeomorph.coe_addRight, neg_neg]
          constructor
          · rintro hnot ⟨x, hx, heq⟩; exact hnot (by convert hx using 1; linear_combination -heq)
          · intro hnot hx; exact hnot ⟨y + b, hx, by ring⟩
        have hcm2 := (hcm1.comp_homeomorph e_c).homeomorph_comp e_sub
        rw [hS_sub] at hcm2
        have hcm3 : IsCoveringMapOn (fun w : U => P₂ (t, w.1) - b)
            ((· - b) '' punctureSet V c₀ i₀ (paramZ ζ t) (paramE t))ᶜ := by
          convert hcm2 using 1; ext w
          change conj (C₂.P (barCoord t, conj w.1)) - b = conj (C₂.P (barCoord t, conj w.1)) + (-b); ring
        refine centered_of_isCoveringMapOn ((punctureSet_finite ..).image _) ?_ ?_ hcm3 ?_ ?_
        · intro w hw
          have hcw : conj w ∈ C₂.F (barCoord t) '' U :=
            Eq.subset hG2U'.symm (by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hw)
          exact ((differentiableAt_conj_star (C₂.diff_slice (hΩ_2 t ht) hcw)).sub
            (differentiableAt_const b)).differentiableWithinAt
        · rintro w hw ⟨x, hx, heq⟩
          have hcw : conj w ∈ C₂.F (barCoord t) '' U :=
            Eq.subset hG2U'.symm (by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hw)
          have h1 : C₂.P (barCoord t, conj w) ∈
              punctureSet V c₀ i₀ (paramZ (conj ζ) (barCoord t)) (paramE (barCoord t)) := by
            have hx' : x = P₂ (t, w) := by dsimp only at heq; linear_combination heq
            rw [← hS_conj t] at hx; rw [hx'] at hx; obtain ⟨y, hy, hy_eq⟩ := hx
            exact ((starRingEnd ℂ).injective (by simpa [P₂] using hy_eq.symm)) ▸ hy
          exact C₂.hP_avoids _ ht's _ hcw h1
        · dsimp only [P₂]; rw [map_zero, (C₂.hreal_pos _ ht's hst2).1, paramZ_barCoord, ψ.conj,
            Complex.conj_conj, sub_self]
        · rw [deriv_sub_const]
          have hd0 : DifferentiableAt ℂ (fun z => C₂.P (barCoord t, z)) 0 :=
            C₂.diff_slice (hΩ_2 t ht) ⟨0, mem_ball_self one_pos, C₂.hF.zero _ ht's⟩
          have hder : deriv (fun z => P₂ (t, z)) 0 = conj (deriv (fun z => C₂.P (barCoord t, z)) 0) := by
            have := deriv_conj_conj (f := fun z => C₂.P (barCoord t, z)) (u := 0) hd0
            rwa [map_zero] at this
          rw [hder, (C₂.hreal_pos _ ht's hst2).2, Complex.conj_ofReal, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
      exact ⟨hG1U, hG2U, hmk1, hmk2⟩)
  obtain ⟨hdom, hval⟩ := hres t₁ ht₁_Ω
  exact ⟨hdom.symm, fun w hw => (hval w hw).symm⟩

end FiberSetup