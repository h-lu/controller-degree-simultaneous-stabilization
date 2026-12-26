module

public import Boundary12.InverseBranch
public import Boundary12.SmallFamilies
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 7.3: every proper subfamily of a separated critical family is
simultaneously stabilizable by a proper real rational controller. -/

@[expose] public section
noncomputable section
open Metric Set Filter DiskIndex DiskBounds Boundary12 Fiber FiberSetup Horoballs
open scoped ComplexConjugate Topology

namespace Boundary12

/-! ### 1. Joint continuity of a bounded holomorphic motion -/

/-- Joint continuity of `(t, x) ↦ F t x` on `ball 0 (s / 2) ×ˢ E` from `Bounded.lipschitz`
and `chord_holder_half`. -/
private theorem bounded_continuousAt_prod {p : ℕ} {s K : ℝ} {F : Param p → ℂ → ℂ}
    (hF : Bounded (4 * s) K F) {t₀ : Param p} (ht₀ : ‖t₀‖ < s / 2) {x₀ : ℂ} (hx₀ : x₀ ∈ E) :
    ContinuousWithinAt (fun q : Param p × ℂ => F q.1 q.2) (ball (0 : Param p) (s / 2) ×ˢ E) (t₀, x₀) := by
  have hs : 0 < s := by linarith [hF.pos]
  have hK : 0 < K := by linarith [hF.large]
  let C_t : ℝ := K / (2 * s)
  let C_x : ℝ := Real.sqrt (2 * K)
  have hC_t : 0 < C_t := by positivity
  have hC_x : 0 < C_x := Real.sqrt_pos.mpr (by linarith)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ : ℝ := min (min (s / 2) (ε / (2 * C_t))) ((ε / (2 * C_x)) ^ 2)
  refine ⟨δ, lt_min (lt_min (by linarith) (by positivity)) (by positivity), fun q hq hd => ?_⟩
  have hdt : ‖q.1 - t₀‖ < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd; exact hd.1
  have hdx : ‖q.2 - x₀‖ < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd; exact hd.2
  have hq1_lt : ‖q.1‖ < 4 * s / 2 := by
    have h1 : ‖q.1‖ < s / 2 := mem_ball_zero_iff.mp hq.1
    linarith [h1, hs]
  have ht0_lt : ‖t₀‖ < 4 * s / 2 := by linarith [ht₀, hs]
  have hdt_lt : ‖q.1 - t₀‖ < 4 * s / 2 := by
    have hmin : δ ≤ s / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hdt, hmin, hs]
  have hlip := hF.lipschitz hq.2 (mem_ball_zero_iff.mpr hq1_lt) (mem_ball_zero_iff.mpr ht0_lt)
    (by simpa [dist_eq_norm, norm_sub_rev] using hdt_lt)
  rw [dist_eq_norm, dist_eq_norm] at hlip
  have h1 : ‖F q.1 q.2 - F t₀ q.2‖ < ε / 2 := by
    have ht' : ‖q.1 - t₀‖ < ε / (2 * C_t) := hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlip' : ‖F q.1 q.2 - F t₀ q.2‖ ≤ C_t * ‖q.1 - t₀‖ := by
      have hCeq : K / (4 * s / 2) = C_t := by dsimp only [C_t]; ring
      rw [hCeq] at hlip
      simpa only [norm_sub_rev] using hlip
    calc ‖F q.1 q.2 - F t₀ q.2‖ ≤ C_t * ‖q.1 - t₀‖ := hlip'
      _ < C_t * (ε / (2 * C_t)) := mul_lt_mul_of_pos_left ht' hC_t
      _ = ε / 2 := by field_simp [hC_t.ne']
  have h2 : ‖F t₀ q.2 - F t₀ x₀‖ < ε / 2 := by
    have hh := chord_holder_half hF ht₀.le hq.2 hx₀
    have hx' : ‖q.2 - x₀‖ < (ε / (2 * C_x)) ^ 2 := hdx.trans_le (min_le_right _ _)
    have hsq : Real.sqrt ‖q.2 - x₀‖ < ε / (2 * C_x) := by
      have := Real.sqrt_lt_sqrt (norm_nonneg _) hx'; rwa [Real.sqrt_sq (by positivity)] at this
    calc ‖F t₀ q.2 - F t₀ x₀‖ ≤ C_x * Real.sqrt ‖q.2 - x₀‖ := hh
      _ < C_x * (ε / (2 * C_x)) := mul_lt_mul_of_pos_left hsq hC_x
      _ = ε / 2 := by field_simp [hC_x.ne']
  rw [dist_eq_norm]
  have htri := norm_add_le (F q.1 q.2 - F t₀ q.2) (F t₀ q.2 - F t₀ x₀)
  rw [sub_add_sub_cancel] at htri
  linarith

/-! ### 2. Finite overlapping-ball chains and boundary accumulation of preimages -/

/-- For a finite set `S ⊆ ℂ` and `y₀ ∈ Sᶜ`, every compact `K ⊆ Sᶜ` admits a uniform bound `N`
such that each `w ∈ K` can be joined to `y₀` by at most `N` overlapping open balls contained
in `Sᶜ` with consecutive points satisfying `dist (pt (i + 1)) (pt i) < r i / 2`. -/
private theorem exists_sym_ball_chain_bound {S K : Set ℂ} {y₀ : ℂ}
    (hS : S.Finite) (hK : IsCompact K) (hK_sub : K ⊆ Sᶜ) (hy₀ : y₀ ∈ Sᶜ) :
    ∃ (N : ℕ), ∀ w ∈ K, ∃ (n : ℕ) (pt : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
      n ≤ N ∧
      (∀ i, 0 < r i ∧ ball (pt i) (r i) ⊆ Sᶜ) ∧
      pt 0 = w ∧
      pt ⟨n, Nat.lt_succ_self n⟩ = y₀ ∧
      (∀ i : Fin n, dist (pt i.succ) (pt i.castSucc) < r i.castSucc / 2) := by
  have hopen : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  let Reach : Set ℂ := {w ∈ Sᶜ | ∃ (n : ℕ) (pt : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
    (∀ i, 0 < r i ∧ ball (pt i) (r i) ⊆ Sᶜ) ∧
    pt 0 = w ∧
    pt ⟨n, Nat.lt_succ_self n⟩ = y₀ ∧
    (∀ i : Fin n, dist (pt i.succ) (pt i.castSucc) < r i.castSucc / 2)}
  have hconn : IsPreconnected Sᶜ :=
    (hS.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hprepend : ∀ {a b : ℂ} {ρ : ℝ}, 0 < ρ → ball a ρ ⊆ Sᶜ → dist b a < ρ / 2 →
      b ∈ Reach → a ∈ Reach := by
    intro a b ρ hρ hsub hdist ⟨_, n, pt, r, hcr, hp0, hpn, hlink⟩
    refine ⟨hsub (mem_ball_self hρ), n + 1, Fin.cons a pt, Fin.cons ρ r, ?_, rfl, ?_, ?_⟩
    · intro i; refine Fin.cases ⟨hρ, hsub⟩ (fun j => hcr j) i
    · have hfin : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.succ ⟨n, Nat.lt_succ_self n⟩ := rfl
      rw [hfin, Fin.cons_succ]; exact hpn
    · intro i; refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one, hp0]
        exact hdist
      · intro j
        rw [← Fin.succ_castSucc]; simp only [Fin.cons_succ]; exact hlink j
  have hreach_open : IsOpen Reach := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwS, hwR⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen w hwS
    refine ⟨ρ / 4, by linarith, fun w' hw' => ?_⟩
    have hball_w' : ball w' (ρ / 2) ⊆ Sᶜ := fun z hz => hsub (by
      rw [mem_ball] at hz hw' ⊢
      calc dist z w ≤ dist z w' + dist w' w := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 4 := add_lt_add hz hw'
        _ < ρ := by linarith)
    have hdist : dist w w' < (ρ / 2) / 2 := by
      rw [dist_comm]; linarith [mem_ball.mp hw']
    exact hprepend (by linarith) hball_w' hdist ⟨hwS, hwR⟩
  have hcompl_open : IsOpen (Sᶜ \ Reach) := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwS, hwnR⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen w hwS
    refine ⟨ρ / 2, half_pos hρ, fun w' hw' => ?_⟩
    refine ⟨hsub (ball_subset_ball (by linarith) hw'), fun hw'R => ?_⟩
    have hdist : dist w' w < ρ / 2 := mem_ball.mp hw'
    exact hwnR (hprepend hρ hsub hdist hw'R)
  have hy_in : y₀ ∈ Reach := by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen y₀ hy₀
    exact ⟨hy₀, 0, fun _ => y₀, fun _ => ρ, fun _ => ⟨hρ, hsub⟩, rfl, rfl, fun i => i.elim0⟩
  have hK_reach : K ⊆ Reach := by
    intro w hw
    by_contra hwnR
    have hsub_u : Sᶜ ⊆ Reach ∪ (Sᶜ \ Reach) := fun z hz =>
      by_cases (fun h : z ∈ Reach => Or.inl h) (fun h => Or.inr ⟨hz, h⟩)
    obtain ⟨z, _, hz1, hz2⟩ := hconn Reach (Sᶜ \ Reach) hreach_open hcompl_open hsub_u
      ⟨y₀, hy₀, hy_in⟩ ⟨w, hK_sub hw, hK_sub hw, hwnR⟩
    exact hz2.2 hz1
  choose n_w pt_w r_w hcr_w hp0_w hpn_w hlink_w using fun w : K => (hK_reach w.2).2
  let ρ_w : K → ℝ := fun w => r_w w 0 / 4
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
    (fun w : K => ball w.1 (ρ_w w))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (by dsimp only [ρ_w]; linarith [(hcr_w ⟨z, hz⟩ 0).1])⟩)
  by_cases hne : F.Nonempty
  · let N := F.sup' hne (fun w => n_w w) + 1
    refine ⟨N, fun z hz => ?_⟩
    obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp (hF_cov hz)
    have h0_pos : 0 < r_w w 0 := (hcr_w w 0).1
    have hball_z : ball z (r_w w 0 / 2) ⊆ Sᶜ := fun u hu => (hcr_w w 0).2 (by
      rw [hp0_w w]
      rw [mem_ball] at hu hzw ⊢
      calc dist u w.1 ≤ dist u z + dist z w.1 := dist_triangle _ _ _
        _ < r_w w 0 / 2 + r_w w 0 / 4 := add_lt_add hu hzw
        _ < r_w w 0 := by linarith)
    refine ⟨n_w w + 1, Fin.cons z (pt_w w), Fin.cons (r_w w 0 / 2) (r_w w), ?_, ?_, rfl, ?_, ?_⟩
    · have := Finset.le_sup' (fun w => n_w w) hwF; omega
    · intro i; exact Fin.cases ⟨half_pos h0_pos, hball_z⟩ (fun j => hcr_w w j) i
    · have hfin : (⟨n_w w + 1, Nat.lt_succ_self (n_w w + 1)⟩ : Fin (n_w w + 2)) = Fin.succ ⟨n_w w, Nat.lt_succ_self (n_w w)⟩ := rfl
      rw [hfin, Fin.cons_succ]; exact hpn_w w
    · intro i; refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one, hp0_w w]
        rw [dist_comm]
        have hlt : dist z w.1 < r_w w 0 / 4 := mem_ball.mp hzw
        linarith
      · intro j
        rw [← Fin.succ_castSucc]; simp only [Fin.cons_succ]; exact hlink_w w j
  · refine ⟨0, fun z hz => ?_⟩
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov hz)
    exact (hne ⟨w, hwF⟩).elim

/-- Lift a finite overlapping-ball chain through a `Fiber.Cover S π`, bounding the total
displacement and boundary depth by `((3^n - 1) * (1 - ‖a‖))` and `(3^n * (1 - ‖a‖))`. -/
private theorem lift_ball_chain {S : Set ℂ} {π : ℂ → ℂ} (hcov : Fiber.Cover S π)
    {n : ℕ} {pt : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ}
    (hcr : ∀ i, 0 < r i ∧ ball (pt i) (r i) ⊆ Sᶜ)
    (hlink : ∀ i : Fin n, dist (pt i.succ) (pt i.castSucc) < r i.castSucc / 2)
    {a : ℂ} (ha : a ∈ U) (hπa : π a = pt 0) :
    ∃ x ∈ U, π x = pt ⟨n, Nat.lt_succ_self n⟩ ∧
      1 - ‖x‖ ≤ (3 : ℝ) ^ n * (1 - ‖a‖) ∧
      ‖x - a‖ ≤ ((3 : ℝ) ^ n - 1) * (1 - ‖a‖) := by
  induction n generalizing a with
  | zero =>
    refine ⟨a, ha, hπa, by simp, by simp⟩
  | succ k ih =>
    have hinv := hcov.inverse ha (hπa.symm ▸ mem_ball_self (hcr 0).1) (hcr 0).2
    obtain ⟨g, hg_d, hg_U, hga, hπg⟩ := hinv
    rw [hπa] at hga
    have hpt1_half : pt 1 ∈ ball (pt 0) (r 0 / 2) := by simpa [mem_ball] using hlink 0
    have hpt1_full : pt 1 ∈ ball (pt 0) (r 0) := ball_subset_ball (by linarith [(hcr 0).1]) hpt1_half
    have hbd := mobius_schwarz_disk_bound (hcr 0).1 hg_d hg_U hga (pt 1) hpt1_half
    obtain ⟨x, hxU, hπx, hdepth, hdisp⟩ := ih (pt := fun i => pt i.succ) (r := fun i => r i.succ)
      (fun i => hcr i.succ) (fun i => hlink i.succ) (hg_U hpt1_full) (hπg (pt 1) hpt1_full)
    have h1ma : 0 ≤ 1 - ‖a‖ := by linarith [mem_ball_zero_iff.mp ha]
    have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    refine ⟨x, hxU, hπx, ?_, ?_⟩
    · calc 1 - ‖x‖ ≤ (3 : ℝ) ^ k * (1 - ‖g (pt 1)‖) := hdepth
        _ ≤ (3 : ℝ) ^ k * (3 * (1 - ‖a‖)) := mul_le_mul_of_nonneg_left hbd.2 (by positivity)
        _ = (3 : ℝ) ^ (k + 1) * (1 - ‖a‖) := by ring
    · have htri := norm_add_le (x - g (pt 1)) (g (pt 1) - a)
      rw [sub_add_sub_cancel] at htri
      calc ‖x - a‖ ≤ ((3 : ℝ) ^ k - 1) * (1 - ‖g (pt 1)‖) + 2 * (1 - ‖a‖) := by linarith [htri, hdisp, hbd.1]
        _ ≤ ((3 : ℝ) ^ k - 1) * (3 * (1 - ‖a‖)) + 2 * (1 - ‖a‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hbd.2 (by linarith)) le_rfl
        _ = ((3 : ℝ) ^ (k + 1) - 1) * (1 - ‖a‖) := by ring

/-- Every cap `U ∩ ball ξ r` (`ξ ∈ T`, `0 < r < 1`) contains a point where all primitive
cusps of `π` have horoball height at most `1`. -/
private theorem exists_point_outside_horoballs {π : ℂ → ℂ} {ξ : ℂ} {r : ℝ}
    (hξ : ξ ∈ T) (hr : 0 < r) (hr1 : r < 1)
    (hdisj : ∀ ξ₁ h₁ ξ₂ h₂, IsPrimitiveCusp π ξ₁ h₁ → IsPrimitiveCusp π ξ₂ h₂ →
      ξ₁ ≠ ξ₂ → Disjoint {x ∈ U | 1 < horoHeight ξ₁ h₁ x} {x ∈ U | 1 < horoHeight ξ₂ h₂ x}) :
    ∃ a ∈ U ∩ ball ξ r, ∀ ξ_c h_c, IsPrimitiveCusp π ξ_c h_c → horoHeight ξ_c h_c a ≤ 1 := by
  by_contra hall
  push Not at hall
  let K : Set ℂ := U ∩ ball ξ r
  have hK_conn : IsPreconnected K :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball ξ r)).isPreconnected
  let H_set : ℂ → Set ℂ := fun ξ_c => {x ∈ U | ∃ h_c, IsPrimitiveCusp π ξ_c h_c ∧ 1 < horoHeight ξ_c h_c x}
  have hH_open : ∀ ξ_c, IsOpen (H_set ξ_c) := fun ξ_c => by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, h_c, hcusp, hgt⟩
    have hξc_n : ‖ξ_c‖ = 1 := hcusp.1
    have hsub_ne : ξ_c - x ≠ 0 := sub_ne_zero.mpr fun he => by
      have := mem_ball_zero_iff.mp hxU; rw [← he, hξc_n] at this; exact lt_irrefl 1 this
    have hcont : ContinuousAt (horoHeight ξ_c h_c) x := by
      unfold horoHeight
      exact (continuousAt_const.mul (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))).div
        (((continuousAt_const.sub continuousAt_id).norm).pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hsub_ne))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds hxU) (hcont.eventually (lt_mem_nhds hgt)))
    exact ⟨δ, hδ, fun y hy => ⟨(hδ_sub hy).1, h_c, hcusp, (hδ_sub hy).2⟩⟩
  have hH_disj : ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → Disjoint (H_set ξ₁) (H_set ξ₂) := by
    intro ξ₁ ξ₂ hne
    refine Set.disjoint_left.mpr fun x ⟨hxU, h₁, hc₁, hg₁⟩ ⟨_, h₂, hc₂, hg₂⟩ => ?_
    exact Set.disjoint_left.mp (hdisj ξ₁ h₁ ξ₂ h₂ hc₁ hc₂ hne) ⟨hxU, hg₁⟩ ⟨hxU, hg₂⟩
  have hξ_n : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  let a₀ : ℂ := ((1 - r / 2 : ℝ) : ℂ) * ξ
  have ha₀_K : a₀ ∈ K := by
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · dsimp only [a₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hξ_n, mul_one]; linarith
    · rw [mem_ball, dist_eq_norm, show a₀ - ξ = -((r / 2 : ℝ) : ℂ) * ξ by dsimp only [a₀]; push_cast; ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith), hξ_n, mul_one]; linarith
  obtain ⟨ξ₀, h₀, hc₀, hg₀⟩ := hall a₀ ha₀_K
  have hK_sub : K ⊆ H_set ξ₀ := by
    intro x hx
    by_contra hxn
    have hrest_open : IsOpen (⋃ (ξ_c : ℂ) (_ : ξ_c ≠ ξ₀), H_set ξ_c) :=
      isOpen_iUnion fun ξ_c => isOpen_iUnion fun _ => hH_open ξ_c
    have hcov_K : K ⊆ H_set ξ₀ ∪ ⋃ (ξ_c : ℂ) (_ : ξ_c ≠ ξ₀), H_set ξ_c := fun y hy => by
      obtain ⟨ξ_c, h_c, hc, hg⟩ := hall y hy
      by_cases he : ξ_c = ξ₀
      · subst he; exact Or.inl ⟨hy.1, h_c, hc, hg⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨ξ_c, he, hy.1, h_c, hc, hg⟩)
    obtain ⟨ξ_x, h_x, hc_x, hg_x⟩ := hall x hx
    have hne_x : ξ_x ≠ ξ₀ := fun he => hxn ⟨hx.1, h_x, he ▸ hc_x, he ▸ hg_x⟩
    obtain ⟨y, _, hy1, hy2⟩ := hK_conn (H_set ξ₀) _ (hH_open ξ₀) hrest_open hcov_K
      ⟨a₀, ha₀_K, ha₀_K.1, h₀, hc₀, hg₀⟩
      ⟨x, hx, mem_iUnion₂.mpr ⟨ξ_x, hne_x, hx.1, h_x, hc_x, hg_x⟩⟩
    obtain ⟨ξ_y, hne_y, hy_in⟩ := mem_iUnion₂.mp hy2
    exact Set.disjoint_left.mp (hH_disj ξ₀ ξ_y hne_y.symm) hy1 hy_in
  have hmem_T_eq : ∀ ζ ∈ T ∩ ball ξ r, ζ = ξ₀ := fun ζ ⟨hζ_T, hζ_b⟩ => by
    have hζ_n : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_T
    have hδ_pos : 0 < r - dist ζ ξ := sub_pos.mpr hζ_b
    let ρ_m : ℕ → ℝ := fun m => min (1 / 2) ((r - dist ζ ξ) / 2) / ((m : ℝ) + 1)
    have hρ_pos : ∀ m, 0 < ρ_m m := fun m => div_pos (lt_min (by norm_num) (by linarith)) (by positivity)
    have hρ_le : ∀ m, ρ_m m ≤ min (1 / 2) ((r - dist ζ ξ) / 2) := fun m =>
      div_le_self (lt_min (by norm_num) (by linarith)).le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hρ_t : Tendsto ρ_m atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hle : ∀ m : ℕ, ‖ξ₀ - ((1 - ρ_m m : ℝ) : ℂ) * ζ‖ ^ 2 ≤ h₀ * (1 - (1 - ρ_m m) ^ 2) := fun m => by
      let x_m : ℂ := ((1 - ρ_m m : ℝ) : ℂ) * ζ
      have hx_n : ‖x_m‖ = 1 - ρ_m m := by
        dsimp only [x_m]; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(hρ_le m).trans (min_le_left _ _)]), hζ_n, mul_one]
      have hx_K : x_m ∈ K := by
        refine ⟨mem_ball_zero_iff.mpr (by rw [hx_n]; linarith [hρ_pos m]), ?_⟩
        rw [mem_ball]
        have hd : dist x_m ζ = ρ_m m := by
          rw [dist_eq_norm, show x_m - ζ = -((ρ_m m : ℝ) : ℂ) * ζ by dsimp only [x_m]; push_cast; ring,
            norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le, hζ_n, mul_one]
        linarith [dist_triangle x_m ζ ξ, hd, (hρ_le m).trans (min_le_right _ _), hδ_pos]
      obtain ⟨_, h_m, hc_m, hg_m⟩ := hK_sub hx_K
      have hh_eq : h_m = h₀ := IsPrimitiveCusp.unique_height hc_m hc₀
      rw [hh_eq] at hg_m
      unfold horoHeight at hg_m
      have hden_pos : 0 < ‖ξ₀ - x_m‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun he => by
          have := mem_ball_zero_iff.mp hx_K.1; rw [← he, hc₀.1] at this; exact lt_irrefl 1 this)) 2
      have h1 := (one_lt_div hden_pos).mp hg_m
      rw [hx_n] at h1
      exact h1.le
    have hlim_rhs : Tendsto (fun m : ℕ => h₀ * (1 - (1 - ρ_m m) ^ 2)) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hρ_t
      have hsq : Tendsto (fun m : ℕ => 1 - (1 - ρ_m m) ^ 2) atTop (𝓝 (1 - (1 - 0) ^ 2)) :=
        tendsto_const_nhds.sub (hsub.pow 2)
      have hmul := tendsto_const_nhds (x := h₀) |>.mul hsq
      simpa using hmul
    have hlim_lhs : Tendsto (fun m : ℕ => ‖ξ₀ - ((1 - ρ_m m : ℝ) : ℂ) * ζ‖ ^ 2) atTop (𝓝 (‖ξ₀ - ζ‖ ^ 2)) := by
      have h1 : Tendsto (fun m : ℕ => ((1 - ρ_m m : ℝ) : ℂ) * ζ) atTop (𝓝 (((1 - 0 : ℝ) : ℂ) * ζ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hρ_t)).mul tendsto_const_nhds
      simpa using ((tendsto_const_nhds.sub h1).norm.pow 2)
    have hsq_le : ‖ξ₀ - ζ‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ₀ - ζ)]))).symm
  let ζ₁ : ℂ := ξ * Complex.exp (Complex.I * ((r / 4 : ℝ) : ℂ))
  let ζ₂ : ℂ := ξ * Complex.exp (Complex.I * ((-(r / 4) : ℝ) : ℂ))
  have hζ₁_in : ζ₁ ∈ T ∩ ball ξ r := by
    refine ⟨mem_sphere_zero_iff_norm.mpr (by dsimp only [ζ₁]; rw [norm_mul, hξ_n, norm_exp_I_mul, mul_one]), ?_⟩
    rw [mem_ball, dist_eq_norm, show ζ₁ - ξ = ξ * (Complex.exp (Complex.I * ((r / 4 : ℝ) : ℂ)) - 1) by
      dsimp only [ζ₁]; ring, norm_mul, hξ_n, one_mul]
    calc ‖Complex.exp (Complex.I * ((r / 4 : ℝ) : ℂ)) - 1‖
        = circDist (r / 4) 0 := by dsimp only [circDist]; simp
      _ ≤ |r / 4 - 0| := circDist_le_abs (r / 4) 0
      _ = r / 4 := by rw [sub_zero, abs_of_pos (by linarith)]
      _ < r := by linarith
  have hζ₂_in : ζ₂ ∈ T ∩ ball ξ r := by
    refine ⟨mem_sphere_zero_iff_norm.mpr (by dsimp only [ζ₂]; rw [norm_mul, hξ_n, norm_exp_I_mul, mul_one]), ?_⟩
    rw [mem_ball, dist_eq_norm, show ζ₂ - ξ = ξ * (Complex.exp (Complex.I * ((-(r / 4) : ℝ) : ℂ)) - 1) by
      dsimp only [ζ₂]; ring, norm_mul, hξ_n, one_mul]
    calc ‖Complex.exp (Complex.I * ((-(r / 4) : ℝ) : ℂ)) - 1‖
        = circDist (-(r / 4)) 0 := by dsimp only [circDist]; simp
      _ ≤ |-(r / 4) - 0| := circDist_le_abs (-(r / 4)) 0
      _ = r / 4 := by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]
      _ < r := by linarith
  have heq12 : ζ₁ = ζ₂ := (hmem_T_eq ζ₁ hζ₁_in).trans (hmem_T_eq ζ₂ hζ₂_in).symm
  have hcd_pos : 0 < circDist (r / 4) (-(r / 4)) := by
    rw [circDist_eq_two_abs_sin, show (r / 4 - -(r / 4)) / 2 = r / 4 by ring]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < r / 4) (by linarith [Real.two_le_pi] : r / 4 < Real.pi)
    rw [abs_of_pos hsin]; linarith
  have hcd_zero : circDist (r / 4) (-(r / 4)) = 0 := by
    dsimp only [circDist]
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_n]; norm_num)
    have := mul_left_cancel₀ hξ_ne heq12
    rw [this, sub_self, norm_zero]
  linarith

/-- Step 1 of §7.3: in the fiber over `ζ₀ ∈ T`, preimages of any non-puncture `y₀` accumulate
at every boundary point `ξ ∈ T`. -/
private theorem preimages_tend_to_boundary {p : ℕ} {V : Fin p → PairR} {c₀ : PairR} {i₀ : Fin p} {u : Row}
    {hp : 3 ≤ p} {hs : Separated V}
    {hc : ∀ z, product (values (V i₀) z) (values c₀ z) = 1}
    {C : CoverFamily V c₀ i₀ u} {T_cov : CoverTransport C}
    {w_ext : ℂ → ℂ} {r₁ R_e : ℝ}
    (A : CuspAtlas hp hs hc C T_cov w_ext r₁ R_e)
    {ζ₀ ξ y₀ : ℂ} (hζ₀ : ζ₀ ∈ T) (hξ : ξ ∈ T)
    (hy₀ : y₀ ∉ punctureSet V c₀ i₀ ζ₀ 0) :
    ∃ x : ℕ → ℂ, (∀ n, x n ∈ U ∧ C.π ζ₀ 0 (x n) = y₀) ∧ Tendsto x atTop (𝓝 ξ) := by
  let S := punctureSet V c₀ i₀ ζ₀ 0
  have hdc : DiskFiberCover S (C.π ζ₀ 0) := diskFiberCover C hp hs hc hζ₀
  have hhor := A.hhoroball ζ₀ hζ₀
  let B_big : ℝ := Real.exp (2 * A.C_63)
  have hB_pos : 0 < B_big := Real.exp_pos _
  let K_comp : Set ℂ := closedBall 0 B_big ∩ ⋂ s ∈ S, {w : ℂ | B_big⁻¹ ≤ ‖w - s‖}
  have hK_compact : IsCompact K_comp :=
    (isCompact_closedBall (0 : ℂ) B_big).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_biInter fun s _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      (fun _ hw => hw.1)
  have hK_sub : K_comp ⊆ Sᶜ := fun w hw hws => by
    have hge : B_big⁻¹ ≤ ‖w - w‖ := mem_iInter₂.mp hw.2 w hws
    rw [sub_self, norm_zero] at hge
    have hinv_pos : 0 < B_big⁻¹ := inv_pos.mpr hB_pos
    exact not_lt_of_ge hge hinv_pos
  obtain ⟨N, hN_chain⟩ := exists_sym_ball_chain_bound hdc.fin hK_compact hK_sub hy₀
  have ha_ex : ∀ n : ℕ, ∃ a ∈ U ∩ ball ξ (1 / ((n : ℝ) + 2)),
      ∀ ξ_c h_c, IsPrimitiveCusp (C.π ζ₀ 0) ξ_c h_c → horoHeight ξ_c h_c a ≤ 1 := fun n =>
    exists_point_outside_horoballs hξ (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun ξ₁ h₁ ξ₂ h₂ hc₁ hc₂ hne => (hhor.2.2.1 ξ₁ h₁ ξ₂ h₂ hc₁ hc₂ hne).1)
  choose a ha_mem ha_hor using ha_ex
  have hx_ex : ∀ n : ℕ, ∃ x ∈ U, C.π ζ₀ 0 x = y₀ ∧ ‖x - a n‖ ≤ ((3 : ℝ) ^ N - 1) * (1 - ‖a n‖) := by
    intro n
    have haU : a n ∈ U := (ha_mem n).1
    have hsup_le1 : sSup {y : ℝ | ∃ ξ_c h_c, IsPrimitiveCusp (C.π ζ₀ 0) ξ_c h_c ∧ y = horoHeight ξ_c h_c (a n)} ≤ 1 := by
      obtain ⟨ξ_c, h_c, hcusp⟩ := hhor.1
      refine csSup_le ⟨horoHeight ξ_c h_c (a n), ξ_c, h_c, hcusp, rfl⟩ ?_
      rintro y ⟨ξ', h', hc', rfl⟩; exact ha_hor n ξ' h' hc'
    have hlog := (hhor.2.2.2.2 (a n) haU).trans
      (mul_le_mul_of_nonneg_left (show 1 + sSup {y : ℝ | ∃ ξ h, IsPrimitiveCusp (C.π ζ₀ 0) ξ h ∧ y = horoHeight ξ h (a n)} ≤ 2 by
        have := add_le_add_right hsup_le1 1; linarith only [this]) A.hC_63.le)
    have hsum_pos : 0 ≤ ∑ s ∈ hdc.fin.toFinset, ‖C.π ζ₀ 0 (a n) - s‖⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    have hexp_bd : 2 + ‖C.π ζ₀ 0 (a n)‖ + ∑ s ∈ hdc.fin.toFinset, ‖C.π ζ₀ 0 (a n) - s‖⁻¹ ≤ B_big := by
      have harg_pos : 0 < 2 + ‖C.π ζ₀ 0 (a n)‖ + ∑ s ∈ hdc.fin.toFinset, ‖C.π ζ₀ 0 (a n) - s‖⁻¹ := by
        linarith [norm_nonneg (C.π ζ₀ 0 (a n)), hsum_pos]
      have h1 : Real.log (2 + ‖C.π ζ₀ 0 (a n)‖ + ∑ s ∈ hdc.fin.toFinset, ‖C.π ζ₀ 0 (a n) - s‖⁻¹) ≤ 2 * A.C_63 := by
        linarith [hlog]
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log harg_pos] at this
    have hπ_in_K : C.π ζ₀ 0 (a n) ∈ K_comp := by
      refine ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_iInter₂.mpr fun s hs => ?_⟩
      have hmem_fs : s ∈ hdc.fin.toFinset := hdc.fin.mem_toFinset.mpr hs
      have hterm := Finset.single_le_sum (f := fun s => ‖C.π ζ₀ 0 (a n) - s‖⁻¹)
        (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hmem_fs
      have hinv_le : ‖C.π ζ₀ 0 (a n) - s‖⁻¹ ≤ B_big := by linarith [norm_nonneg (C.π ζ₀ 0 (a n))]
      have hne_s : 0 < ‖C.π ζ₀ 0 (a n) - s‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hdc.avoids (a n) haU (he ▸ hs))
      exact (inv_le_comm₀ hB_pos hne_s).mpr hinv_le
    obtain ⟨m, pt, r, hm_le, hcr, hp0, hpm, hlink⟩ := hN_chain (C.π ζ₀ 0 (a n)) hπ_in_K
    obtain ⟨x, hxU, hπx, _, hdisp⟩ := lift_ball_chain hdc.toCover hcr hlink haU hp0.symm
    rw [hpm] at hπx
    refine ⟨x, hxU, hπx, hdisp.trans ?_⟩
    have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm_le
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [mem_ball_zero_iff.mp haU])
  choose x hx_U hx_π hx_disp using hx_ex
  refine ⟨x, fun n => ⟨hx_U n, hx_π n⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (3 : ℝ) ^ N
  have hM_pos : 0 < M := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M / ε)
  refine ⟨n₀, fun n hn => ?_⟩
  have hax : dist (a n) ξ < 1 / ((n : ℝ) + 2) := mem_ball.mp (ha_mem n).2
  have h1ma : 1 - ‖a n‖ ≤ 1 / ((n : ℝ) + 2) := by
    have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have htri := norm_add_le (a n) (ξ - a n); rw [add_sub_cancel, hξn] at htri
    rw [dist_eq_norm, norm_sub_rev] at hax; linarith
  have hsmall : M / ((n : ℝ) + 2) < ε := by
    have h1 : M / ε < (n : ℝ) + 2 := hn₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hn])
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h1; linarith
  rw [dist_eq_norm]
  have htri := norm_add_le (x n - a n) (a n - ξ); rw [sub_add_sub_cancel] at htri
  have h1 : ‖x n - a n‖ ≤ (M - 1) / ((n : ℝ) + 2) :=
    (hx_disp n).trans (by
      have := mul_le_mul_of_nonneg_left h1ma (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := N)] : 0 ≤ M - 1)
      linarith [show (M - 1) * (1 / ((n : ℝ) + 2)) = (M - 1) / ((n : ℝ) + 2) by ring])
  rw [dist_eq_norm] at hax
  calc ‖x n - ξ‖ ≤ (M - 1) / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by linarith
    _ = M / ((n : ℝ) + 2) := by ring
    _ < ε := hsmall

/-! ### 3. Elementary Rouché theorem for a simple zero -/

/-- If `g` is holomorphic on an open set containing `closedBall c r` (`r > 0`) with a single
simple zero at `c`, and `h` is holomorphic on the same open set with `‖h z - g z‖ < ‖g z‖`
on `sphere c r`, then `h` has a zero in `ball c r`. -/
private theorem rouche_simple_zero {g h : ℂ → ℂ} {c : ℂ} {r : ℝ} {Ω : Set ℂ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : closedBall c r ⊆ Ω)
    (hg_d : DifferentiableOn ℂ g Ω) (hh_d : DifferentiableOn ℂ h Ω)
    (hg0 : g c = 0) (hg'_ne : deriv g c ≠ 0)
    (hg_ne : ∀ z ∈ closedBall c r, z ≠ c → g z ≠ 0)
    (hdom : ∀ z ∈ sphere c r, ‖h z - g z‖ < ‖g z‖) :
    ∃ z ∈ ball c r, h z = 0 := by
  by_contra hno
  push Not at hno
  have hh_ne : ∀ z ∈ closedBall c r, h z ≠ 0 := fun z hz => by
    by_cases hs : z ∈ sphere c r
    · intro hz0
      have := hdom z hs; rw [hz0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
    · have hb : z ∈ ball c r := by
        rw [mem_ball]; rw [mem_closedBall] at hz; rw [mem_sphere] at hs
        exact lt_of_le_of_ne hz hs
      exact hno z hb
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdh_d_cb : DifferentiableOn ℂ (fun z => deriv h z / h z) (closedBall c r) := fun z hz =>
    (((hh_d.deriv hΩ).differentiableAt (hΩ.mem_nhds (hsub hz))).div
      (hh_d.differentiableAt (hΩ.mem_nhds (hsub hz))) (hh_ne z hz)).differentiableWithinAt
  have hint_h : (∮ z in C(c, r), deriv h z / h z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hdh_d_cb.continuousOn (fun z hz => hdh_d_cb.differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall))
  have hq_slit : ∀ z ∈ sphere c r, h z / g z ∈ Complex.slitPlane := fun z hz => by
    have hgz : g z ≠ 0 := hg_ne z (sphere_subset_closedBall hz) (fun he => by
      have := mem_sphere.mp hz; rw [he, dist_self] at this; linarith)
    have hlt1 : ‖h z / g z - 1‖ < 1 := by
      rw [show h z / g z - 1 = (h z - g z) / g z by field_simp [hgz], norm_div,
        div_lt_one (norm_pos_iff.mpr hgz)]
      exact hdom z hz
    have hre : 0 < (h z / g z).re := by
      have h1 : |(h z / g z - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt1
      have h2 := (abs_lt.mp h1).1
      rw [Complex.sub_re, Complex.one_re] at h2; linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hint_q : (∮ z in C(c, r), deriv h z / h z - deriv g z / g z) = 0 := by
    have hprim : ∀ z ∈ sphere c r,
        HasDerivAt (fun w => Complex.log (h w / g w)) (deriv h z / h z - deriv g z / g z) z := by
      intro z hz
      have hne_c : z ≠ c := fun he => by have := mem_sphere.mp hz; rw [he, dist_self] at this; linarith
      have hgz : g z ≠ 0 := hg_ne z (sphere_subset_closedBall hz) hne_c
      have hhz : h z ≠ 0 := hh_ne z (sphere_subset_closedBall hz)
      have hgd := (hg_d.differentiableAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hz)))).hasDerivAt
      have hhd := (hh_d.differentiableAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hz)))).hasDerivAt
      exact ((hhd.div hgd hgz).clog (hq_slit z hz)).congr_deriv (by
        have hdiv : (h / g) z = h z / g z := rfl
        rw [hdiv]; field_simp [hgz, hhz])
    have hcomp_d : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ => Complex.log (h (circleMap c r t) / g (circleMap c r t)))
          (deriv (circleMap c r) θ * (deriv h (circleMap c r θ) / h (circleMap c r θ) -
            deriv g (circleMap c r θ) / g (circleMap c r θ))) θ := fun θ => by
      have hm : circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
      have hcm : HasDerivAt (circleMap c r) (deriv (circleMap c r) θ) θ :=
        (hasDerivAt_circleMap c r θ).congr_deriv (deriv_circleMap c r θ).symm
      exact ((hprim _ hm).comp θ hcm).congr_deriv (by ring)
    have hq_int : (∮ z in C(c, r), deriv h z / h z - deriv g z / g z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap c r) θ * (deriv h (circleMap c r θ) / h (circleMap c r θ) -
            deriv g (circleMap c r θ) / g (circleMap c r θ)) := by
      unfold circleIntegral; refine intervalIntegral.integral_congr fun θ _ => ?_
      simp [smul_eq_mul]
    rw [hq_int]
    have hcont_d : Continuous (fun θ : ℝ =>
        deriv (circleMap c r) θ * (deriv h (circleMap c r θ) / h (circleMap c r θ) -
          deriv g (circleMap c r θ) / g (circleMap c r θ))) := by
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      have hm := circleMap_mem_sphere c hr.le θ
      have hne_c : circleMap c r θ ≠ c := fun he => by
        have := mem_sphere.mp hm; rw [he, dist_self] at this; linarith
      have hc_cm : ContinuousAt (circleMap c r) θ := (hasDerivAt_circleMap c r θ).continuousAt
      have hc_h := (hh_d.continuousOn.continuousAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hm)))).comp hc_cm
      have hc_g := (hg_d.continuousOn.continuousAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hm)))).comp hc_cm
      have hc_dh := ((hh_d.deriv hΩ).continuousOn.continuousAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hm)))).comp hc_cm
      have hc_dg := ((hg_d.deriv hΩ).continuousOn.continuousAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hm)))).comp hc_cm
      have hcd_cm : ContinuousAt (deriv (circleMap c r)) θ := by
        have : deriv (circleMap c r) = fun t => circleMap 0 r t * Complex.I := by
          funext t; exact deriv_circleMap c r t
        rw [this]; exact (hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const
      exact hcd_cm.mul ((hc_dh.div hc_h (hh_ne _ (sphere_subset_closedBall hm))).sub
        (hc_dg.div hc_g (hg_ne _ (sphere_subset_closedBall hm) hne_c)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hcomp_d θ)
      (hcont_d.intervalIntegrable 0 (2 * Real.pi))]
    simp [circleMap, Complex.exp_two_pi_mul_I]
  let k : ℂ → ℂ := dslope g c
  have hk_d : DifferentiableOn ℂ k Ω :=
    (Complex.differentiableOn_dslope (hΩ.mem_nhds (hsub (mem_closedBall_self hr.le)))).mpr hg_d
  have hk_ne : ∀ z ∈ closedBall c r, k z ≠ 0 := fun z hz => by
    by_cases he : z = c
    · subst he; simpa [k, dslope_same] using hg'_ne
    · change dslope g c z ≠ 0
      rw [dslope_of_ne g he, slope_def_field, hg0, sub_zero]
      exact div_ne_zero (hg_ne z hz he) (sub_ne_zero.mpr he)
  have hdk_d : DifferentiableOn ℂ (fun z => deriv k z / k z) (closedBall c r) := fun z hz =>
    (((hk_d.deriv hΩ).differentiableAt (hΩ.mem_nhds (hsub hz))).div
      (hk_d.differentiableAt (hΩ.mem_nhds (hsub hz))) (hk_ne z hz)).differentiableWithinAt
  have hint_k : (∮ z in C(c, r), deriv k z / k z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hdk_d.continuousOn (fun z hz => hdk_d.differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall))
  have hint_g : (∮ z in C(c, r), deriv g z / g z) = 2 * Real.pi * Complex.I := by
    have heq_sp : ∀ z ∈ sphere c r, deriv g z / g z = (z - c)⁻¹ + deriv k z / k z := fun z hz => by
      have hne : z ≠ c := fun he => by have := mem_sphere.mp hz; rw [he, dist_self] at this; linarith
      have hg_eq : g =ᶠ[𝓝 z] fun w => (w - c) * k w := by
        filter_upwards [isOpen_ne.mem_nhds hne] with w hw
        dsimp only [k]; rw [dslope_of_ne g hw, slope_def_field, hg0, sub_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]
      have hkd := (hk_d.differentiableAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hz)))).hasDerivAt
      have hgd : HasDerivAt g (1 * k z + (z - c) * deriv k z) z :=
        (((hasDerivAt_id z).sub_const c).mul hkd).congr_of_eventuallyEq hg_eq
      rw [hgd.deriv, hg_eq.self_of_nhds, one_mul]
      have hkz : k z ≠ 0 := hk_ne z (sphere_subset_closedBall hz)
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hkz, hzc]
    have hci_inv : CircleIntegrable (fun z => (z - c)⁻¹) c r :=
      (continuousOn_inv₀.comp (continuousOn_id.sub continuousOn_const) fun z hz =>
        sub_ne_zero.mpr fun he => by
          have := mem_sphere.mp hz; rw [show z = c from he, dist_self] at this; linarith).circleIntegrable hr.le
    have hci_k : CircleIntegrable (fun z => deriv k z / k z) c r :=
      (hdk_d.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
    rw [circleIntegral.integral_congr hr.le heq_sp, circleIntegral.integral_add hci_inv hci_k,
      hint_k, add_zero, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]
  have hci_h : CircleIntegrable (fun z => deriv h z / h z) c r :=
    (hdh_d_cb.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hci_g : CircleIntegrable (fun z => deriv g z / g z) c r := by
    have hcont : ContinuousOn (fun z => deriv g z / g z) (sphere c r) := fun z hz => by
      have hne : z ≠ c := fun he => by have := mem_sphere.mp hz; rw [he, dist_self] at this; linarith
      exact (((hg_d.deriv hΩ).differentiableAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hz)))).div
        (hg_d.differentiableAt (hΩ.mem_nhds (hsub (sphere_subset_closedBall hz))))
        (hg_ne z (sphere_subset_closedBall hz) hne)).continuousAt.continuousWithinAt
    exact hcont.circleIntegrable hr.le
  rw [circleIntegral.integral_sub hci_h hci_g, hint_h, hint_g, zero_sub, neg_eq_zero] at hint_q
  exact hpi hint_q

/-! ### 4. Main theorem of §7.3 -/

/-- **Section 7.3**: every proper subfamily of a separated critical family (`p ≥ 3`)
admits a proper real rational simultaneously stabilizing controller. -/
theorem all_proper_subfamilies {p : ℕ} {V : Fin p → PairR} {e : ℝ}
    (hp : 3 ≤ p) (he : e = 0 ∨ e = 1) (hv : ProperRows e V) (hd : DistinctPlants V)
    (hs : Separated V) (hcrit : Critical e V) :
    AllProperSubfamilies e V := by
  intro I hI
  by_cases hsmall : I.ncard ≤ 2
  · exact pair_works hv hd hs hcrit.1 hsmall
  push Not at hsmall
  by_contra hno_work
  classical
  -- Reindex `I` as `Fin k` (`3 ≤ k < p`) and pick a deleted row `i_del ∉ I`.
  let k := I.ncard
  have hk3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hcard_I : Fintype.card I = k := by
    change Fintype.card I = I.ncard
    rw [Set.ncard_eq_toFinset_card' I, Set.toFinset_card]
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq hcard_I).symm
  let V' : Fin k → PairR := fun j => V (eI j).val
  have hv' : ProperRows e V' := fun j => hv (eI j).val
  have hd' : DistinctPlants V' := fun j₁ j₂ hne =>
    hd _ _ fun heq => hne (eI.injective (Subtype.ext heq))
  have hs' : Separated V' := fun j₁ j₂ hne ζ hζ =>
    hs _ _ (fun heq => hne (eI.injective (Subtype.ext heq))) ζ hζ
  obtain ⟨i_del, hi_del⟩ : ∃ i_del : Fin p, i_del ∉ I := by
    by_contra hall; push Not at hall
    exact hI.ne (Set.eq_univ_of_forall hall)
  -- `V'` is critical since it inherits `Feasible V 1` and fails `Works`.
  obtain ⟨u_orig, hu_d, hu_prop⟩ := hcrit.1
  have hfeas' : Feasible V' 1 := ⟨u_orig, hu_d, fun z hz =>
    ⟨(hu_prop z hz).1, fun j => (hu_prop z hz).2 (eI j).val⟩⟩
  have hnu_top' : nu e (rows V') = ⊤ := by
    by_contra hne
    obtain ⟨u, hwu, _⟩ := nu_attained (lt_top_iff_ne_top.mpr hne)
    exact hno_work ⟨u, hwu.1, fun i z hz => by
      have hi := hwu.2 (eI.symm i) z hz
      simpa only [rows, V', eI.apply_symm_apply] using hi⟩
  have hcrit' : Critical e V' := ⟨hfeas', hnu_top'⟩
  -- Normalize the original `Feasible V 1` solution by `i₀' := 0`, keeping `i_del` nonvanishing on `D`.
  let i₀' : Fin k := ⟨0, by omega⟩
  let u_norm : Row := fun z => (product (rows V' i₀' z) (u_orig z))⁻¹ • u_orig z
  have hu_norm : Normalized (rows V') u_norm i₀' := by
    have h0_ne : ∀ z ∈ D, product (rows V' i₀' z) (u_orig z) ≠ 0 := fun z hz =>
      (hu_prop z (zero_disk.mp hz)).2 (eI i₀').val
    refine ⟨((product_diff ((values_diff (V' i₀')).differentiableOn.mono (subset_univ _))
      (hu_d.mono fun z hz => zero_disk.mp hz)).inv h0_ne).smul (hu_d.mono fun z hz => zero_disk.mp hz),
      fun z hz => ?_, fun z hz => ?_, fun j z hz => ?_⟩
    · ext1 <;> simp only [u_norm, (hu_prop z (zero_disk.mp hz)).1, rows, values, atC_conj,
        product, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_inv₀, map_add, map_mul]
    · have h0 := h0_ne z hz
      simp only [u_norm, product, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
      field_simp [h0]
    · have h0 := h0_ne z hz
      have hj := (hu_prop z (zero_disk.mp hz)).2 (eI j).val
      simp only [u_norm, product, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 hj ⊢
      rw [show (rows V' j z).1 * (((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ * (u_orig z).1) +
        (rows V' j z).2 * (((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ * (u_orig z).2) =
        ((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ *
          ((rows V' j z).1 * (u_orig z).1 + (rows V' j z).2 * (u_orig z).2) by ring]
      exact mul_ne_zero (inv_ne_zero h0) hj
  have hu_del_ne : ∀ z ∈ D, product (rows V i_del z) (u_norm z) ≠ 0 := fun z hz => by
    have h0 := (hu_prop z (zero_disk.mp hz)).2 (eI i₀').val
    have hdel := (hu_prop z (zero_disk.mp hz)).2 i_del
    change product (rows V i_del z) ((product (rows V' i₀' z) (u_orig z))⁻¹ • u_orig z) ≠ 0
    simp only [product, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 hdel ⊢
    rw [show (rows V i_del z).1 * (((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ * (u_orig z).1) +
      (rows V i_del z).2 * (((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ * (u_orig z).2) =
      ((rows V' i₀' z).1 * (u_orig z).1 + (rows V' i₀' z).2 * (u_orig z).2)⁻¹ *
        ((rows V i_del z).1 * (u_orig z).1 + (rows V i_del z).2 * (u_orig z).2) by ring]
    exact mul_ne_zero (inv_ne_zero h0) hdel
  -- Build the covering family, transport, critical lift extension, and cusp atlas for `V'`.
  obtain ⟨c₀, hc⟩ := bezout (hv' i₀').1
  obtain ⟨C⟩ := exists_cover_family hk3 hs' hc hu_norm
  obtain ⟨T_cov⟩ := C.exists_transport hk3 hs' hc
  obtain ⟨w_ext, r₁, R_e, _, _, _, _, hr₁_gt, hr₁_lt, hR_e_gt, _, _, _, _, _, _, _, _, _,
    hwe_d, hwe_eq, hwe_sym, _, hwe_T, _, _⟩ :=
    critical_lift_reflection hk3 hcrit' hs' hc hu_norm C
      (show C.r₀ < (C.r₀ + 1) / 2 by linarith [C.hr₀_lt])
      (show (C.r₀ + 1) / 2 < 1 by linarith [C.hr₀_lt])
  obtain ⟨A⟩ := exists_cuspAtlas C T_cov hk3 hs' hc (by linarith : C.r₀ ≤ r₁) hr₁_lt hR_e_gt hwe_d hwe_eq
    (fun ζ hζ => mem_sphere_zero_iff_norm.mpr (hwe_T ζ (mem_sphere_zero_iff_norm.mp hζ)))
  -- Pick a center `ζ₀ ∈ A.centers` (take `θ = 0`) and define the forbidden section `y_sec(z)` of row `i_del`.
  obtain ⟨ζ₀, hζ₀_c, _, _, _⟩ := A.hcover 1 (mem_sphere_zero_iff_norm.mpr norm_one)
  have hζ₀_T : ζ₀ ∈ T := A.hcenters_T ζ₀ hζ₀_c
  have hζ₀_n : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_T
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀_n]; norm_num)
  let ξ : ℂ := w_ext ζ₀
  have hξ_n : ‖ξ‖ = 1 := hwe_T ζ₀ hζ₀_n
  have hξ_T : ξ ∈ T := mem_sphere_zero_iff_norm.mpr hξ_n
  let y_sec : ℂ → ℂ := fun z =>
    -product (rows V i_del z) (values c₀ z) / det (rows V' i₀' z) (rows V i_del z)
  have hdel_ne_I : ∀ j : Fin k, (eI j).val ≠ i_del := fun j heq => hi_del (heq ▸ (eI j).2)
  have hdet_0_ne : det (rows V' i₀' ζ₀) (rows V i_del ζ₀) ≠ 0 :=
    hs (eI i₀').val i_del (hdel_ne_I i₀') ζ₀ hζ₀_n
  have hy0_av : y_sec ζ₀ ∉ punctureSet V' c₀ i₀' ζ₀ 0 := by
    rintro ⟨⟨j, hj⟩, _, hy_eq⟩
    have hv_eq : ∀ i, vRow V' ζ₀ 0 i = rows V' i ζ₀ := fun i => by apply Prod.ext <;> simp [vRow, rows]
    let col : ℂ × ℂ := values c₀ ζ₀ + y_sec ζ₀ • (-(rows V' i₀' ζ₀).2, (rows V' i₀' ζ₀).1)
    have hp_del : product (rows V i_del ζ₀) col = 0 := by
      have h1 : product (rows V i_del ζ₀) col =
          product (rows V i_del ζ₀) (values c₀ ζ₀) + y_sec ζ₀ * det (rows V' i₀' ζ₀) (rows V i_del ζ₀) := by
        dsimp only [col, product, det]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [h1]; dsimp only [y_sec]; rw [div_mul_cancel₀ _ hdet_0_ne]; ring
    have hp_j : product (rows V' j ζ₀) col = 0 := by
      have hre := hy_eq.symm
      have hdet_j_ne : det (rows V' i₀' ζ₀) (rows V' j ζ₀) ≠ 0 := hs' i₀' j hj.symm ζ₀ hζ₀_n
      have h1 : product (vRow V' ζ₀ 0 j) (cCol V' c₀ i₀' ζ₀ 0 + y_sec ζ₀ • bDir V' i₀' ζ₀ 0) = 0 :=
        (product_affine_eq_zero_iff (by rwa [hv_eq, hv_eq])).mpr hre
      have hcz := hc ζ₀
      change product (rows V' i₀' ζ₀) (values c₀ ζ₀) = 1 at hcz
      rw [hv_eq j] at h1
      dsimp only [cCol, bDir] at h1
      rw [hv_eq i₀', hcz, inv_one, one_smul] at h1
      exact h1
    have hcol_ne : col ≠ 0 := fun h0 => by
      have h1 : product (rows V' i₀' ζ₀) col = 1 := by
        have hcz := hc ζ₀
        change product (rows V' i₀' ζ₀) (values c₀ ζ₀) = 1 at hcz
        dsimp only [col, product] at hcz ⊢
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination hcz
      rw [h0, product] at h1; simp at h1
    have hdet_dj : det (rows V i_del ζ₀) (rows V' j ζ₀) = 0 := by
      have h1 : det (rows V i_del ζ₀) (rows V' j ζ₀) * col.1 = 0 := by
        dsimp only [det, product] at hp_del hp_j ⊢
        linear_combination (rows V' j ζ₀).2 * hp_del - (rows V i_del ζ₀).2 * hp_j
      have h2 : det (rows V i_del ζ₀) (rows V' j ζ₀) * col.2 = 0 := by
        dsimp only [det, product] at hp_del hp_j ⊢
        linear_combination (rows V i_del ζ₀).1 * hp_j - (rows V' j ζ₀).1 * hp_del
      by_contra hne
      exact hcol_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
    exact hs i_del (eI j).val (hdel_ne_I j).symm ζ₀ hζ₀_n hdet_dj
  -- Step 1: obtain `x_seq n ∈ U` with `C.π ζ₀ 0 (x_seq n) = y_sec ζ₀` and `x_seq → ξ`.
  obtain ⟨x_seq, hx_spec, hx_lim⟩ := preimages_tend_to_boundary A hζ₀_T hξ_T hy0_av
  -- Step 2: construct holomorphic lifts `l_seq n → l_lim` on `ball ζ₀ r_z`.
  have hθ0 : (0 : ℝ) ∈ Icc (-A.r_arc) A.r_arc := ⟨by linarith [A.hr_arc], A.hr_arc.le⟩
  have hζ0_eq : ζ₀ * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = ζ₀ := by simp
  have hdc : DiskFiberCover (punctureSet V' c₀ i₀' ζ₀ 0) (C.π ζ₀ 0) :=
    diskFiberCover C hk3 hs' hc hζ₀_T
  obtain ⟨r_p, hr_p, hr_p_sub⟩ := Metric.isOpen_iff.mp hdc.fin.isClosed.isOpen_compl (y_sec ζ₀) hy0_av
  have hk_ex : ∀ n : ℕ, ∃ k_n : ℂ → ℂ,
      DifferentiableOn ℂ k_n (ball (y_sec ζ₀) r_p) ∧
      (∀ y ∈ ball (y_sec ζ₀) r_p, k_n y ∈ U) ∧
      k_n (y_sec ζ₀) = x_seq n ∧
      (∀ y ∈ ball (y_sec ζ₀) r_p, C.π ζ₀ 0 (k_n y) = y) := fun n => by
    have := hdc.toCover.inverse (hx_spec n).1 ((hx_spec n).2.symm ▸ mem_ball_self hr_p) hr_p_sub
    rwa [(hx_spec n).2] at this
  choose k_seq hk_d hk_U hk_0 hk_proj using hk_ex
  let t_of : ℂ → Param k := fun z => angleParam (angleOf ζ₀ z)
  let y_pull : ℂ → ℂ := fun z => invH_rc A ζ₀ 0 (t_of z) (y_sec z)
  have ht_of_0 : t_of ζ₀ = 0 := by simp [t_of, angleOf_self, angleParam_zero]
  have hy_pull_0 : y_pull ζ₀ = y_sec ζ₀ := by
    dsimp only [y_pull]; rw [ht_of_0]
    have := invH_rc_h_rc A hζ₀_c hθ0 (mem_ball_self (by linarith [A.hs₂])) (y_sec ζ₀)
    rwa [A.hh_zero_rc ζ₀ hζ₀_c 0 hθ0] at this
  have hdet_c : ContinuousAt (fun z => det (rows V' i₀' z) (rows V i_del z)) ζ₀ :=
    (((values_cont (V' i₀')).fst.mul (values_cont (V i_del)).snd).sub
      ((values_cont (V' i₀')).snd.mul (values_cont (V i_del)).fst)).continuousAt
  have hy_sec_d : DifferentiableAt ℂ y_sec ζ₀ := by
    have h1 := values_diff (V i_del) ζ₀; have h2 := values_diff c₀ ζ₀; have h3 := values_diff (V' i₀') ζ₀
    exact (((h1.fst.mul h2.fst).add (h1.snd.mul h2.snd)).neg).div
      ((h3.fst.mul h1.snd).sub (h3.snd.mul h1.fst)) hdet_0_ne
  have ht_of_c : ContinuousAt t_of ζ₀ :=
    angleParam_diff.differentiableAt.continuousAt.comp
      (angleOf_diffAt hζ₀_ne (by rw [div_self hζ₀_ne]; exact Complex.one_mem_slitPlane)).continuousAt
  have hy_pull_c : ContinuousAt y_pull ζ₀ := by
    have hinv_c : ContinuousAt (fun q : Param k × ℂ => invH_rc A ζ₀ 0 q.1 q.2) (0, y_sec ζ₀) :=
      invH_rc_cont_at A hζ₀_c hθ0 (mem_ball_self (lt_min (half_pos A.hs₂) C.hs₀)) (by
        have h0 : invH_rc A ζ₀ 0 0 (y_sec ζ₀) = y_sec ζ₀ := by
          have := invH_rc_h_rc A hζ₀_c hθ0 (mem_ball_self (by linarith [A.hs₂])) (y_sec ζ₀)
          rwa [A.hh_zero_rc ζ₀ hζ₀_c 0 hθ0] at this
        rw [h0, hζ0_eq]; exact hy0_av)
    exact ContinuousAt.comp (g := fun q : Param k × ℂ => invH_rc A ζ₀ 0 q.1 q.2)
      (f := fun z => (t_of z, y_sec z)) (by simpa only [ht_of_0] using hinv_c) (ht_of_c.prodMk hy_sec_d.continuousAt)
  let l_lim : ℂ → ℂ := fun z => A.F_rc ζ₀ 0 (t_of z) ξ
  let g_fn : ℂ → ℂ := fun z => w_ext z - l_lim z
  have hg0 : g_fn ζ₀ = 0 := by
    dsimp only [g_fn, l_lim, ξ]
    rw [ht_of_0, (A.hF_rc ζ₀ hζ₀_c 0 hθ0).base _ (sphere_subset_closedBall hξ_T), sub_self]
  have hdl_0 : deriv l_lim ζ₀ = (-Complex.I / ζ₀) * angleDeriv (A.F_rc ζ₀ 0) 0 ξ := by
    have ht_hd : HasDerivAt (angleOf ζ₀) (-Complex.I / ζ₀) ζ₀ := hasDerivAt_angleOf_self hζ₀_ne
    have hF_hd : HasDerivAt (fun τ : ℂ => A.F_rc ζ₀ 0 (angleParam τ) ξ) (angleDeriv (A.F_rc ζ₀ 0) 0 ξ) 0 := by
      have hm : (0 : Param k) ∈ ball (0 : Param k) (4 * A.s₂) := mem_ball_self (by linarith [A.hs₂])
      have hd := ((((A.hF_rc ζ₀ hζ₀_c 0 hθ0).diff _ (sphere_subset_closedBall hξ_T)).comp
        angleParam_diff.differentiableOn fun τ hτ =>
          mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by linarith [A.hs₂])))).hasDerivAt
      have heq : (fun τ : ℂ => A.F_rc ζ₀ 0 (0 + angleParam τ) ξ) =
          fun τ : ℂ => A.F_rc ζ₀ 0 (angleParam τ) ξ := by funext τ; rw [zero_add]
      unfold angleDeriv; rw [heq]; exact hd
    exact (((angleOf_self (ζ := ζ₀) ▸ hF_hd).comp ζ₀ ht_hd).congr_deriv (mul_comm _ _)).deriv
  have hwe_at0 : DifferentiableAt ℂ w_ext ζ₀ :=
    hwe_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨show r₁ < ‖ζ₀‖ by linarith [hζ₀_n, hr₁_lt], show ‖ζ₀‖ < R_e by linarith [hζ₀_n, hR_e_gt]⟩)
  have hl_at0 : DifferentiableAt ℂ l_lim ζ₀ :=
    (((A.hF_rc ζ₀ hζ₀_c 0 hθ0).diff _ (sphere_subset_closedBall hξ_T)).comp
      angleParam_diff.differentiableOn fun τ hτ =>
        mem_ball_zero_iff.mpr (by rw [norm_angleParam]; exact mem_ball_zero_iff.mp hτ)).differentiableAt
      (isOpen_ball.mem_nhds (by rw [angleOf_self]; exact mem_ball_self (by linarith [A.hs₂])))
      |>.comp ζ₀ (angleOf_diffAt hζ₀_ne (by rw [div_self hζ₀_ne]; exact Complex.one_mem_slitPlane))
  have hg'_lb : A.c_65 ≤ ‖deriv g_fn ζ₀‖ := by
    have h65 := A.h65 ζ₀ hζ₀_c 0 hθ0
    dsimp only at h65; rw [hζ0_eq] at h65
    have hdg : deriv g_fn ζ₀ = deriv w_ext ζ₀ - deriv l_lim ζ₀ :=
      (hwe_at0.hasDerivAt.sub hl_at0.hasDerivAt).deriv
    rw [hdg, hdl_0]
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_n]; norm_num)
    have hfac : deriv w_ext ζ₀ - (-Complex.I / ζ₀) * angleDeriv (A.F_rc ζ₀ 0) 0 ξ =
        (ξ / ζ₀) * (ζ₀ * deriv w_ext ζ₀ / ξ + Complex.I * angleDeriv (A.F_rc ζ₀ 0) 0 ξ / ξ) := by
      field_simp [hζ₀_ne, hξ_ne]; ring
    rw [hfac, norm_mul, norm_div, hξ_n, hζ₀_n, div_one, one_mul]
    exact h65.2.1.trans (Complex.re_le_norm _)
  have hg'_ne : deriv g_fn ζ₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le A.hc_65 hg'_lb)
  -- Cleanly extract `r_z > 0`.
  have hrad_nhds : ∀ᶠ z in 𝓝 ζ₀,
      z / ζ₀ ∈ Complex.slitPlane ∧
      r₁ < ‖z‖ ∧ ‖z‖ < R_e ∧
      ‖t_of z‖ < min (A.s₂ / 4) (C.s₀ / 2) ∧
      det (rows V' i₀' z) (rows V i_del z) ≠ 0 ∧
      y_pull z ∈ ball (y_sec ζ₀) (r_p / 2) ∧
      (z ≠ ζ₀ → g_fn z ≠ 0) ∧
      ‖w_ext (z / (‖z‖ : ℂ)) - ξ‖ ≤ A.δ_ang / 2 ∧
      |Complex.arg (z / (‖z‖ : ℂ) / ζ₀)| ≤ A.r_arc := by
    have h1 : ∀ᶠ z in 𝓝 ζ₀, z / ζ₀ ∈ Complex.slitPlane :=
      (continuousAt_id.div_const ζ₀).eventually (Complex.isOpen_slitPlane.mem_nhds
        (by change ζ₀ / ζ₀ ∈ Complex.slitPlane; rw [div_self hζ₀_ne]; exact Complex.one_mem_slitPlane))
    have h2 : ∀ᶠ z in 𝓝 ζ₀, r₁ < ‖z‖ ∧ ‖z‖ < R_e :=
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨show r₁ < ‖ζ₀‖ by linarith [hζ₀_n, hr₁_lt], show ‖ζ₀‖ < R_e by linarith [hζ₀_n, hR_e_gt]⟩
    have h3 : ∀ᶠ z in 𝓝 ζ₀, ‖t_of z‖ < min (A.s₂ / 4) (C.s₀ / 2) :=
      ht_of_c.norm.eventually (gt_mem_nhds (by change ‖t_of ζ₀‖ < _; rw [ht_of_0, norm_zero]; exact lt_min (by linarith [A.hs₂]) (half_pos C.hs₀)))
    have h4 : ∀ᶠ z in 𝓝 ζ₀, det (rows V' i₀' z) (rows V i_del z) ≠ 0 :=
      hdet_c.eventually (isOpen_ne.mem_nhds hdet_0_ne)
    have h5 : ∀ᶠ z in 𝓝 ζ₀, y_pull z ∈ ball (y_sec ζ₀) (r_p / 2) :=
      hy_pull_c.eventually (isOpen_ball.mem_nhds (hy_pull_0.symm ▸ mem_ball_self (half_pos hr_p)))
    have h6 : ∀ᶠ z in 𝓝 ζ₀, z ≠ ζ₀ → g_fn z ≠ 0 := by
      have hg_at : HasDerivAt g_fn (deriv g_fn ζ₀) ζ₀ := (hwe_at0.sub hl_at0).hasDerivAt
      have hpos : 0 < ‖deriv g_fn ζ₀‖ / 2 := half_pos (norm_pos_iff.mpr hg'_ne)
      have hev := (hasDerivAt_iff_tendsto_slope.mp hg_at).norm.eventually
        (lt_mem_nhds (by linarith : ‖deriv g_fn ζ₀‖ / 2 < ‖deriv g_fn ζ₀‖))
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with z hz hne hz0
      have hps := hz hne; rw [slope_def_field, hz0, hg0, sub_zero, zero_div, norm_zero] at hps; linarith
    have hrad_c : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) ζ₀ :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
        (by simp [hζ₀_n])
    have hrad_0 : ζ₀ / (‖ζ₀‖ : ℂ) = ζ₀ := by simp [hζ₀_n]
    have hwa : ∀ᶠ z in 𝓝 ζ₀, ‖w_ext (z / (‖z‖ : ℂ)) - ξ‖ ≤ A.δ_ang / 2 := by
      have hwe_at' : ContinuousAt w_ext (ζ₀ / (‖ζ₀‖ : ℂ)) := hrad_0.symm ▸ hwe_at0.continuousAt
      have hcomp_c : ContinuousAt (fun z : ℂ => w_ext (z / (‖z‖ : ℂ))) ζ₀ :=
        ContinuousAt.comp (g := w_ext) (f := fun z : ℂ => z / (‖z‖ : ℂ)) hwe_at' hrad_c
      exact ((hcomp_c.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by change ‖w_ext (ζ₀ / (‖ζ₀‖ : ℂ)) - ξ‖ < _; rw [hrad_0]; simpa [ξ] using half_pos A.hδ_ang))).mono fun _ h => h.le
    have harg_c : ContinuousAt (fun z : ℂ => Complex.arg (z / (‖z‖ : ℂ) / ζ₀)) ζ₀ :=
      (Complex.continuousAt_arg (by rw [hrad_0, div_self hζ₀_ne]; exact Complex.one_mem_slitPlane)).comp
        (hrad_c.div_const ζ₀)
    have harc : ∀ᶠ z in 𝓝 ζ₀, |Complex.arg (z / (‖z‖ : ℂ) / ζ₀)| ≤ A.r_arc :=
      (harg_c.abs.eventually (gt_mem_nhds (by
        change |Complex.arg (ζ₀ / (‖ζ₀‖ : ℂ) / ζ₀)| < A.r_arc
        rw [hrad_0, div_self hζ₀_ne, Complex.arg_one, abs_zero]; exact A.hr_arc))).mono fun _ h => h.le
    filter_upwards [h1, h2, h3, h4, h5, h6, hwa, harc] with z h1 h2 h3 h4 h5 h6 hwa' harc'
    exact ⟨h1, h2.1, h2.2, h3, h4, h5, h6, hwa', harc'⟩
  obtain ⟨r_z, hr_z, hr_z_sub⟩ := Metric.mem_nhds_iff.mp hrad_nhds
  -- Define `l_seq n z := A.F_rc ζ₀ 0 (t_of z) (k_seq n (y_pull z))`, continuous & holomorphic on `ball ζ₀ r_z`!
  let l_seq : ℕ → ℂ → ℂ := fun n z => A.F_rc ζ₀ 0 (t_of z) (k_seq n (y_pull z))
  have hl_proj : ∀ n, ∀ z ∈ ball ζ₀ r_z, l_seq n z ∈ C.G z 0 ∧ C.π z 0 (l_seq n z) = y_sec z := by
    intro n z hz
    obtain ⟨_, hr1, _, ht_n, _, hyp_b, _, _, _⟩ := hr_z_sub hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [C.hr₀])
    have ht_4s : t_of z ∈ ball (0 : Param k) (4 * A.s₂) :=
      mem_ball_zero_iff.mpr (ht_n.trans (lt_of_le_of_lt (min_le_left _ _) (by linarith [A.hs₂])))
    have hk_in_U : k_seq n (y_pull z) ∈ U := hk_U n _ (ball_subset_ball (by linarith) hyp_b)
    have hG := A.hG_rc ζ₀ hζ₀_c 0 hθ0 (t_of z) ht_4s
    have hcomm := A.hh_comm_rc ζ₀ hζ₀_c 0 hθ0 (t_of z) ht_4s (k_seq n (y_pull z)) hk_in_U
    rw [hζ0_eq, paramZ_angleOf hζ₀_ne hz_ne, paramE_angleParam] at hG hcomm
    refine ⟨hG.symm ▸ ⟨k_seq n (y_pull z), hk_in_U, rfl⟩, ?_⟩
    rw [show l_seq n z = A.F_rc ζ₀ 0 (t_of z) (k_seq n (y_pull z)) from rfl, hcomm,
      hk_proj n _ (ball_subset_ball (by linarith) hyp_b), h_rc_invH_rc A hζ₀_c hθ0 ht_4s (y_sec z)]
  have hl_cont : ∀ n, ContinuousOn (l_seq n) (ball ζ₀ r_z) := fun n z hz => by
    obtain ⟨harg, _, _, ht_n, hdet_ne, hyp_b, _, _, _⟩ := hr_z_sub hz
    have ht_c : ContinuousAt t_of z :=
      angleParam_diff.differentiableAt.continuousAt.comp (angleOf_diffAt hζ₀_ne harg).continuousAt
    have hy_c : ContinuousAt y_sec z := by
      have h1 := values_diff (V i_del) z; have h2 := values_diff c₀ z; have h3 := values_diff (V' i₀') z
      exact (((h1.fst.mul h2.fst).add (h1.snd.mul h2.snd)).neg).div
        ((h3.fst.mul h1.snd).sub (h3.snd.mul h1.fst)) hdet_ne |>.continuousAt
    have hinv_c : ContinuousAt (fun q : Param k × ℂ => invH_rc A ζ₀ 0 q.1 q.2) (t_of z, y_sec z) :=
      invH_rc_cont_at A hζ₀_c hθ0
        (mem_ball_zero_iff.mpr (ht_n.trans_le (min_le_min (by linarith [A.hs₂]) (by linarith [C.hs₀]))))
        (by rw [hζ0_eq]; exact hr_p_sub (ball_subset_ball (by linarith) hyp_b))
    have hyp_c : ContinuousAt y_pull z :=
      ContinuousAt.comp (g := fun q : Param k × ℂ => invH_rc A ζ₀ 0 q.1 q.2) (f := fun w => (t_of w, y_sec w))
        hinv_c (ht_c.prodMk hy_c)
    have hk_c : ContinuousAt (fun w => k_seq n (y_pull w)) z :=
      ((hk_d n).continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hyp_b))).comp hyp_c
    have hF_c := bounded_continuousAt_prod (A.hF_rc ζ₀ hζ₀_c 0 hθ0)
      (ht_n.trans_le ((min_le_left _ _).trans (by linarith [A.hs₂])))
      (ball_subset_closedBall (hk_U n _ (ball_subset_ball (by linarith) hyp_b)))
    have hmaps : ∀ᶠ w in 𝓝 z, (t_of w, k_seq n (y_pull w)) ∈ ball (0 : Param k) (A.s₂ / 2) ×ˢ E :=
      (ht_c.prodMk hk_c).eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.mpr (ht_n.trans_le ((min_le_left _ _).trans (by linarith [A.hs₂]))),
         hk_U n _ (ball_subset_ball (by linarith) hyp_b)⟩) |>.mono fun w hw => ⟨hw.1, ball_subset_closedBall hw.2⟩
    have htend : Tendsto (l_seq n) (𝓝 z) (𝓝 (l_seq n z)) :=
      hF_c.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(ht_c.prodMk hk_c).tendsto, hmaps⟩)
    exact htend.mono_left nhdsWithin_le_nhds
  have hl_diff : ∀ n, DifferentiableOn ℂ (l_seq n) (ball ζ₀ r_z) := fun n z hz => by
    obtain ⟨_, hr1, _, ht_n, hdet_ne, _, _, _, _⟩ := hr_z_sub hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [C.hr₀])
    have hl_log : |Real.log ‖z‖| < C.s₀ := by
      have harg_n : ‖angleOf ζ₀ z‖ < C.s₀ / 2 := by
        simpa only [t_of, norm_angleParam] using ht_n.trans_le (min_le_right _ _)
      have hre : (angleOf ζ₀ z).im = -Real.log ‖z‖ := by
        have h1 : Complex.log (z / ζ₀) = (Real.log ‖z / ζ₀‖ : ℂ) + (Complex.arg (z / ζ₀) : ℂ) * Complex.I := by
          rw [← Complex.re_add_im (Complex.log (z / ζ₀)), Complex.log_re, Complex.log_im]
        dsimp only [angleOf]; rw [h1, norm_div, hζ₀_n, div_one]; simp
      have h1 : |Real.log ‖z‖| = |(angleOf ζ₀ z).im| := by rw [hre, abs_neg]
      have h2 : ‖angleOf ζ₀ z‖ < C.s₀ / 2 := harg_n
      have h3 : |(angleOf ζ₀ z).im| ≤ ‖angleOf ζ₀ z‖ := Complex.abs_im_le_norm _
      have h4 : C.s₀ / 2 < C.s₀ := half_lt_self C.hs₀
      exact lt_of_le_of_lt (h1.trans_le h3) (h2.trans h4)
    obtain ⟨W, δ, hδ, hW_d, hW_0, _, hW_left⟩ := C.local_inverse_branch hz_ne hl_log (hl_proj n z hz).1
    have hpair_c : ContinuousAt (fun w => (w, l_seq n w)) z :=
      continuousAt_id.prodMk ((hl_cont n).continuousAt (isOpen_ball.mem_nhds hz))
    have hy_at : DifferentiableAt ℂ y_sec z := by
      have h1 := values_diff (V i_del) z; have h2 := values_diff c₀ z; have h3 := values_diff (V' i₀') z
      exact (((h1.fst.mul h2.fst).add (h1.snd.mul h2.snd)).neg).div
        ((h3.fst.mul h1.snd).sub (h3.snd.mul h1.fst)) hdet_ne
    have hev_eq : l_seq n =ᶠ[𝓝 z] fun w => W (w, y_sec w) := by
      filter_upwards [hpair_c.eventually hW_left, isOpen_ball.mem_nhds hz] with w hw hwb
      rw [← (hl_proj n w hwb).2]; exact hw.symm
    have hW_at : DifferentiableAt ℂ W (z, y_sec z) := by
      rw [← (hl_proj n z hz).2]
      exact hW_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact ((hW_at.comp z (differentiableAt_id.prodMk hy_at)).congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g_fn (ball ζ₀ r_z) := fun z hz => by
    obtain ⟨harg, hr1, hRe, ht_n, _, _, _, _, _⟩ := hr_z_sub hz
    have hwe_at := hwe_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hr1, hRe⟩)
    have ht_4s : t_of z ∈ ball (0 : Param k) (4 * A.s₂) :=
      mem_ball_zero_iff.mpr (ht_n.trans (lt_of_le_of_lt (min_le_left _ _) (by linarith [A.hs₂])))
    have hl_at := (((A.hF_rc ζ₀ hζ₀_c 0 hθ0).diff _ (sphere_subset_closedBall hξ_T)).differentiableAt
      (isOpen_ball.mem_nhds ht_4s)).comp z (angleParam_diff.differentiableAt.comp z (angleOf_diffAt hζ₀_ne harg))
    exact (hwe_at.sub hl_at).differentiableWithinAt
  -- Find zeros `z_m → ζ₀` of `w_ext - l_seq (n_m)` using `rouche_simple_zero`!
  have hzero_ex : ∀ m : ℕ, ∃ (z : ℂ) (n : ℕ),
      z ∈ ball ζ₀ (min (r_z / 2) (1 / ((m : ℝ) + 1))) ∧
      w_ext z = l_seq n z ∧
      ‖x_seq n - ξ‖ < 1 / ((m : ℝ) + 1) := fun m => by
    let r_m : ℝ := min (r_z / 2) (1 / ((m : ℝ) + 1))
    have hr_m : 0 < r_m := lt_min (half_pos hr_z) (by positivity)
    have hcb_m : closedBall ζ₀ r_m ⊆ ball ζ₀ r_z :=
      closedBall_subset_ball (by linarith [min_le_left (r_z / 2) (1 / ((m : ℝ) + 1))])
    have hg_ne_sp : ∀ z ∈ sphere ζ₀ r_m, 0 < ‖g_fn z‖ := fun z hz =>
      norm_pos_iff.mpr ((hr_z_sub (hcb_m (sphere_subset_closedBall hz))).2.2.2.2.2.2.1
        (fun he => by have := mem_sphere.mp hz; rw [he, dist_self] at this; linarith))
    obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere ζ₀ r_m).exists_isMinOn
      ⟨ζ₀ + (r_m : ℂ), by simp [mem_sphere, dist_eq_norm, abs_of_pos hr_m]⟩
      (hg_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_m)).norm
    let δ : ℝ := ‖g_fn z_min‖ / 2
    have hδ : 0 < δ := half_pos (hg_ne_sp z_min hz_min)
    let C_h : ℝ := Real.sqrt (2 * A.K₂)
    have hC_h : 0 < C_h := Real.sqrt_pos.mpr (by linarith [A.hK₂])
    let η_x : ℝ := min ((δ / C_h) ^ 2 / 4) (1 / ((m : ℝ) + 1))
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hx_lim η_x (lt_min (by positivity) (by positivity))
    have hxn_d : ‖x_seq n - ξ‖ < η_x := by simpa [dist_eq_norm] using hn n le_rfl
    have hdom : ∀ z ∈ sphere ζ₀ r_m, ‖(w_ext z - l_seq n z) - g_fn z‖ < ‖g_fn z‖ := fun z hz => by
      have heq_sub : (w_ext z - l_seq n z) - g_fn z = l_lim z - l_seq n z := by dsimp only [g_fn]; ring
      rw [heq_sub, norm_sub_rev]
      obtain ⟨_, _, _, ht_n, _, hyp_b, _, _, _⟩ := hr_z_sub (hcb_m (sphere_subset_closedBall hz))
      have ht_half : ‖t_of z‖ ≤ A.s₂ / 2 := by linarith [ht_n.le.trans (min_le_left _ _), A.hs₂]
      have hkb := mobius_schwarz_disk_bound hr_p (hk_d n) (hk_U n) (hk_0 n) (y_pull z) hyp_b
      have h1mx : 1 - ‖x_seq n‖ < η_x := by
        have htri := norm_add_le (x_seq n) (ξ - x_seq n); rw [add_sub_cancel, hξ_n] at htri
        have hxn_d' : ‖ξ - x_seq n‖ < η_x := by rwa [norm_sub_rev]
        have hle1 : 1 ≤ ‖x_seq n‖ + ‖ξ - x_seq n‖ := htri
        linarith [hle1, hxn_d']
      have hk_ξ : ‖k_seq n (y_pull z) - ξ‖ < (δ / C_h) ^ 2 := by
        have htri := norm_add_le (k_seq n (y_pull z) - x_seq n) (x_seq n - ξ); rw [sub_add_sub_cancel] at htri
        have hη_le : η_x ≤ (δ / C_h) ^ 2 / 4 := min_le_left _ _
        have h1 : ‖k_seq n (y_pull z) - x_seq n‖ ≤ 2 * (1 - ‖x_seq n‖) := hkb.1
        have h2 : ‖k_seq n (y_pull z) - x_seq n‖ < 2 * η_x := lt_of_le_of_lt h1 (by linarith [h1mx])
        have h3 : ‖k_seq n (y_pull z) - ξ‖ < 3 * η_x := lt_of_le_of_lt htri (by linarith [h2, hxn_d])
        have hpos_d : 0 < (δ / C_h) ^ 2 := sq_pos_of_pos (div_pos hδ hC_h)
        linarith [h3, hη_le, hpos_d]
      have hh := chord_holder_half (A.hF_rc ζ₀ hζ₀_c 0 hθ0) ht_half
        (ball_subset_closedBall (hk_U n _ (ball_subset_ball (by linarith) hyp_b)))
        (sphere_subset_closedBall hξ_T)
      have hsq : Real.sqrt ‖k_seq n (y_pull z) - ξ‖ < δ / C_h := by
        have := Real.sqrt_lt_sqrt (norm_nonneg _) hk_ξ; rwa [Real.sqrt_sq (by positivity)] at this
      have hlt_δ : ‖l_seq n z - l_lim z‖ < δ :=
        hh.trans_lt ((mul_lt_mul_of_pos_left hsq hC_h).trans_eq (mul_div_cancel₀ δ hC_h.ne'))
      have hmin_le : 2 * δ ≤ ‖g_fn z‖ := by
        have hm : ‖g_fn z_min‖ ≤ ‖g_fn z‖ := hmin hz
        dsimp only [δ]; linarith [hm]
      have hpos_δ : 0 < δ := hδ
      linarith [hlt_δ, hmin_le, hpos_δ]
    obtain ⟨z, hz_b, hz0⟩ := rouche_simple_zero hr_m isOpen_ball hcb_m hg_diff
      (fun w hw => ((hwe_d.differentiableAt (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨(hr_z_sub hw).2.1, (hr_z_sub hw).2.2.1⟩)).sub
        ((hl_diff n).differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt)
      hg0 hg'_ne (fun w hw hne => (hr_z_sub (hcb_m hw)).2.2.2.2.2.2.1 hne) hdom
    exact ⟨z, n, hz_b, sub_eq_zero.mp hz0, hxn_d.trans_le (min_le_right _ _)⟩
  choose z_seq n_seq hz_b hzw_eq hxn_err using hzero_ex
  -- For sufficiently large `m`, rule out `‖z_seq m‖ = 1` and `‖z_seq m‖ > 1`!
  have hz_in_rz : ∀ m, z_seq m ∈ ball ζ₀ r_z := fun m =>
    ball_subset_ball (by linarith [min_le_left (r_z / 2) (1 / ((m : ℝ) + 1))]) (hz_b m)
  have hz_lim : Tendsto z_seq atTop (𝓝 ζ₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨m₀, fun m hm => (mem_ball.mp (hz_b m)).trans_le ((min_le_right _ _).trans ?_)⟩
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (hm₀.trans_le (Nat.cast_le.mpr hm)); linarith
  -- Uniform `C²` Taylor bound on `w_ext` and `A.F_rc ζ₀ θ'` near `ζ₀`.
  let ρ_w : ℝ := min (1 - r₁) (R_e - 1) / 4
  have hρ_w : 0 < ρ_w := by positivity
  obtain ⟨δ_w, M_w, hδ_w, hM_w, hw_tay, hw_d_bd⟩ := holo_annulus_taylor_bound hr₁_lt hR_e_gt hwe_d
  let C_mot : ℝ := 4 * Real.sqrt (2 * A.K₂) / A.s₂
  let C_t_ang : ℝ := A.K₂ / (A.s₂ ^ 2) + A.K₂ / A.s₂
  let ε_x : ℝ := (A.c_65 / (16 * (2 * C_mot + 1))) ^ 2
  have hC_mot : 0 < C_mot := by have := A.hK₂; have := A.hs₂; positivity
  have hC_t_ang : 0 < C_t_ang := by have := A.hK₂; have := A.hs₂; positivity
  have hε_x : 0 < ε_x := by have := A.hc_65; positivity
  -- Choose `m` large enough so `‖z_seq m - ζ₀‖`, `d_m`, `|θ'_m|`, and `‖x_m - w_ext ζ'_m‖` are tiny.
  have hfinal_ev : ∀ᶠ m in atTop,
      ‖z_seq m‖ - 1 ≤ min δ_w (min (A.s₂ / 8) (min (1 / 2) (A.c_65 / (16 * (M_w + 4 * C_t_ang + 1))))) ∧
      ‖k_seq (n_seq m) (y_pull (z_seq m)) - ξ‖ ≤ min (A.δ_ang / 4) (ε_x / 3) ∧
      ‖w_ext (z_seq m / (‖z_seq m‖ : ℂ)) - ξ‖ ≤ min (A.δ_ang / 4) (ε_x / 3) ∧
      |Complex.arg (z_seq m / (‖z_seq m‖ : ℂ) / ζ₀)| ≤ min (A.s₂ / 2) (ε_x / (3 * (A.K₂ / A.s₂ + 1))) := by
    have hε_k : 0 < min (A.δ_ang / 4) (ε_x / 3) := lt_min (by linarith [A.hδ_ang]) (by positivity)
    have hε_θ : 0 < min (A.s₂ / 2) (ε_x / (3 * (A.K₂ / A.s₂ + 1))) :=
      lt_min (half_pos A.hs₂) (by have := A.hK₂; have := A.hs₂; positivity)
    have h1 : ∀ᶠ m in atTop,
        ‖z_seq m‖ - 1 ≤ min δ_w (min (A.s₂ / 8) (min (1 / 2) (A.c_65 / (16 * (M_w + 4 * C_t_ang + 1))))) :=
      ((hz_lim.norm.sub tendsto_const_nhds).eventually
        (gt_mem_nhds (by rw [hζ₀_n, sub_self]; exact lt_min hδ_w (lt_min (by linarith [A.hs₂]) (lt_min (by norm_num) (by have := A.hc_65; positivity)))))).mono
        fun _ h => h.le
    have h2 : ∀ᶠ m in atTop, ‖k_seq (n_seq m) (y_pull (z_seq m)) - ξ‖ ≤ min (A.δ_ang / 4) (ε_x / 3) := by
      have hxn_lim : Tendsto (fun m => x_seq (n_seq m)) atTop (𝓝 ξ) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
        refine ⟨m₀, fun m hm => ?_⟩
        rw [dist_eq_norm]
        refine (hxn_err m).trans ?_
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp (hm₀.trans_le (Nat.cast_le.mpr hm)); linarith
      have hev_xn : ∀ᶠ m in atTop, dist (x_seq (n_seq m)) ξ < min (A.δ_ang / 4) (ε_x / 3) / 4 := by
        obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hxn_lim (min (A.δ_ang / 4) (ε_x / 3) / 4) (by positivity)
        exact Filter.eventually_atTop.mpr ⟨m₀, hm₀⟩
      filter_upwards [hev_xn] with m hm
      have hkb := mobius_schwarz_disk_bound hr_p (hk_d (n_seq m)) (hk_U (n_seq m)) (hk_0 (n_seq m))
        (y_pull (z_seq m)) (hr_z_sub (hz_in_rz m)).2.2.2.2.2.1
      rw [dist_eq_norm] at hm
      have h1mx : 1 - ‖x_seq (n_seq m)‖ < min (A.δ_ang / 4) (ε_x / 3) / 4 := by
        have htri := norm_add_le (x_seq (n_seq m)) (ξ - x_seq (n_seq m)); rw [add_sub_cancel, hξ_n] at htri
        rw [norm_sub_rev] at hm; linarith
      have htri := norm_add_le (k_seq (n_seq m) (y_pull (z_seq m)) - x_seq (n_seq m)) (x_seq (n_seq m) - ξ)
      rw [sub_add_sub_cancel] at htri
      linarith [hkb.1, h1mx, hm]
    have h3 : ∀ᶠ m in atTop, ‖w_ext (z_seq m / (‖z_seq m‖ : ℂ)) - ξ‖ ≤ min (A.δ_ang / 4) (ε_x / 3) := by
      have hrad_c : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) ζ₀ :=
        continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt) (by simp [hζ₀_n])
      have hrad_0 : ζ₀ / (‖ζ₀‖ : ℂ) = ζ₀ := by simp [hζ₀_n]
      have hwe_at' : ContinuousAt w_ext (ζ₀ / (‖ζ₀‖ : ℂ)) := hrad_0.symm ▸ hwe_at0.continuousAt
      have hcomp_c : ContinuousAt (fun z : ℂ => w_ext (z / (‖z‖ : ℂ))) ζ₀ :=
        ContinuousAt.comp (g := w_ext) (f := fun z : ℂ => z / (‖z‖ : ℂ)) hwe_at' hrad_c
      have hlim : Tendsto (fun m => ‖w_ext (z_seq m / (‖z_seq m‖ : ℂ)) - ξ‖) atTop
          (𝓝 ‖w_ext (ζ₀ / (‖ζ₀‖ : ℂ)) - ξ‖) :=
        ((hcomp_c.tendsto.comp hz_lim).sub (tendsto_const_nhds (x := ξ))).norm
      exact (hlim.eventually (gt_mem_nhds (by rw [hrad_0]; simpa [ξ] using hε_k))).mono fun _ h => h.le
    have h4 : ∀ᶠ m in atTop, |Complex.arg (z_seq m / (‖z_seq m‖ : ℂ) / ζ₀)| ≤ min (A.s₂ / 2) (ε_x / (3 * (A.K₂ / A.s₂ + 1))) := by
      have hrad_c : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) ζ₀ :=
        continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt) (by simp [hζ₀_n])
      have hrad_0 : ζ₀ / (‖ζ₀‖ : ℂ) = ζ₀ := by simp [hζ₀_n]
      have harg_c : ContinuousAt (fun z : ℂ => Complex.arg (z / (‖z‖ : ℂ) / ζ₀)) ζ₀ :=
        (Complex.continuousAt_arg (by rw [hrad_0, div_self hζ₀_ne]; exact Complex.one_mem_slitPlane)).comp
          (hrad_c.div_const ζ₀)
      exact ((harg_c.tendsto.comp hz_lim).abs.eventually
        (gt_mem_nhds (by rw [hrad_0, div_self hζ₀_ne, Complex.arg_one, abs_zero]; exact hε_θ))).mono fun _ h => h.le
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hfinal_ev.exists
  let z := z_seq m
  let n := n_seq m
  have hz_b' : z ∈ ball ζ₀ r_z := hz_in_rz m
  obtain ⟨harg_slit, hr1, _, ht_n, hdet_ne, hyp_b, _, _, hθ'_abs⟩ := hr_z_sub hz_b'
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [C.hr₀])
  let θ' : ℝ := Complex.arg (z / (‖z‖ : ℂ) / ζ₀)
  have hθ'_Icc : θ' ∈ Icc (-A.r_arc) A.r_arc := abs_le.mp hθ'_abs
  have hθ'_eq : ζ₀ * Complex.exp (Complex.I * (θ' : ℂ)) = z / (‖z‖ : ℂ) := by
    have hzn : ‖z / (‖z‖ : ℂ) / ζ₀‖ = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz_ne), hζ₀_n, div_one]
    have hexp := Complex.norm_mul_exp_arg_mul_I (z / (‖z‖ : ℂ) / ζ₀)
    rw [hzn, Complex.ofReal_one, one_mul, mul_comm] at hexp
    dsimp only [θ']; rw [hexp, mul_div_cancel₀ _ hζ₀_ne]
  -- Rule out `‖z‖ = 1`!
  have hne_one : ‖z‖ ≠ 1 := fun h1 => by
    have hG_U : C.G z 0 = U := C.hG_unit z 0 h1 (fun _ => by simp [C.hs₀]) (fun _ => by simp)
    have hmem_U : w_ext z ∈ U := by rw [← hG_U, hzw_eq m]; exact (hl_proj n z hz_b').1
    rw [mem_ball_zero_iff, hwe_T z h1] at hmem_U; exact lt_irrefl 1 hmem_U
  -- Rule out `‖z‖ > 1` using `A.h65_perturb` + Taylor + `motion_diff_linear_error`!
  have hlt_one : ‖z‖ < 1 := by
    by_contra hge; push Not at hge
    have hgt : 1 < ‖z‖ := lt_of_le_of_ne hge hne_one.symm
    let d : ℝ := ‖z‖ - 1
    have hd_pos : 0 < d := by linarith
    have hd_dw : d ≤ δ_w := hm1.trans (min_le_left _ _)
    have hd_s2 : d ≤ A.s₂ / 8 := hm1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd_half : d ≤ 1 / 2 := hm1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd_c65 : d ≤ A.c_65 / (16 * (M_w + 4 * C_t_ang + 1)) :=
      hm1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let ζ' : ℂ := z / (‖z‖ : ℂ)
    have hζ'_n : ‖ζ'‖ = 1 := by
      dsimp only [ζ']; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_self (by linarith)]
    have hζ'_T : ζ' ∈ T := mem_sphere_zero_iff_norm.mpr hζ'_n
    have hζ'_ne : ζ' ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ'_n]; norm_num)
    have hz_eq' : z = ((1 + d : ℝ) : ℂ) * ζ' := by
      dsimp only [ζ', d]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (by linarith : ‖z‖ ≠ 0)]; ring
    have hdz : ‖z - ζ'‖ = d := by
      have hsub : z - ζ' = (d : ℂ) * ζ' := by rw [hz_eq']; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hζ'_n, mul_one]
    let t_d : Param k := angleParam (angleOf ζ' z)
    have hlog_d : 0 < Real.log (1 + d) ∧ Real.log (1 + d) ≤ d :=
      ⟨Real.log_pos (by linarith), by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d)]⟩
    have htd_eq : angleOf ζ' z = -Complex.I * (Real.log (1 + d) : ℂ) := by
      dsimp only [angleOf]; rw [hz_eq', mul_div_cancel_right₀ _ hζ'_ne, Complex.ofReal_log (by linarith)]
    have htd_n : ‖t_d‖ = Real.log (1 + d) := by
      dsimp only [t_d]; rw [norm_angleParam, htd_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hlog_d.1.le]
    have htd_le : ‖t_d‖ ≤ d := htd_n.le.trans hlog_d.2
    have htd_4s : t_d ∈ ball (0 : Param k) (4 * A.s₂) := mem_ball_zero_iff.mpr (by linarith [A.hs₂])
    have hwz_G : w_ext z ∈ C.G z 0 := by rw [hzw_eq m]; exact (hl_proj n z hz_b').1
    have hG_rc := A.hG_rc ζ₀ hζ₀_c θ' hθ'_Icc t_d htd_4s
    rw [hθ'_eq, paramZ_angleOf hζ'_ne hz_ne, paramE_angleParam] at hG_rc
    obtain ⟨x_m, hx_m_U, hx_m_eq⟩ := hG_rc ▸ hwz_G
    let ξ' : ℂ := w_ext ζ'
    have hξ'_n : ‖ξ'‖ = 1 := hwe_T ζ' hζ'_n
    have hξ'_T : ξ' ∈ T := mem_sphere_zero_iff_norm.mpr hξ'_n
    have hξ'_ne : ξ' ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ'_n]; norm_num)
    -- Bound `‖x_m - ξ'‖ ≤ ε_x` using `A.hF_rc_eq` and `angleDeriv_props`.
    have hxm_k : ‖x_m - ξ'‖ ≤ ε_x := by
      have ht_4s : t_of z ∈ ball (0 : Param k) (4 * A.s₂) :=
        mem_ball_zero_iff.mpr (ht_n.trans (lt_of_le_of_lt (min_le_left _ _) (by linarith [A.hs₂])))
      have hk_U' : k_seq n (y_pull z) ∈ U := hk_U n _ (ball_subset_ball (by linarith) hyp_b)
      have h1 := A.hF_rc_eq ζ₀ hζ₀_c θ' hθ'_Icc t_d htd_4s x_m (ball_subset_closedBall hx_m_U)
      have h2 := A.hF_rc_eq ζ₀ hζ₀_c 0 hθ0 (t_of z) ht_4s (k_seq n (y_pull z)) (ball_subset_closedBall hk_U')
      have hθ'_arg : θ' = Complex.arg (z / ζ₀) := by
        dsimp only [θ']
        have hfac : z / (‖z‖ : ℂ) / ζ₀ = (((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ) * (z / ζ₀) := by
          push_cast; ring
        rw [hfac, Complex.arg_real_mul (z / ζ₀) (inv_pos.mpr (by linarith))]
      have hparam_eq : angleParam (θ' : ℂ) + t_d = t_of z := by
        rw [← angleParam_add]; congr 1
        have hlog0 : Complex.log (z / ζ₀) = (Real.log ‖z‖ : ℂ) + (Complex.arg (z / ζ₀) : ℂ) * Complex.I := by
          rw [← Complex.re_add_im (Complex.log (z / ζ₀)), Complex.log_re, Complex.log_im, norm_div, hζ₀_n, div_one]
        change (θ' : ℂ) + angleOf ζ' z = angleOf ζ₀ z
        rw [show angleOf ζ₀ z = -Complex.I * Complex.log (z / ζ₀) from rfl, hlog0, htd_eq, hθ'_arg]
        have hld : Real.log (1 + d) = Real.log ‖z‖ := by congr 1; dsimp only [d]; ring
        rw [hld]; apply Complex.ext <;> simp
      have hginv0 : ∀ y ∈ E, A.g_inv_rc ζ₀ 0 y = y := fun y hy => by
        have h := (A.hginv_spec ζ₀ hζ₀_c 0 hθ0).2.1 y hy
        simpa only [Complex.ofReal_zero, angleParam_zero, (T_cov.hF ζ₀ hζ₀_T).base y hy] using h
      have hF0_eq : ∀ t ∈ ball (0 : Param k) (4 * A.s₂), ∀ y ∈ E, A.F_rc ζ₀ 0 t y = T_cov.F ζ₀ t y :=
        fun t ht y hy => by
          rw [A.hF_rc_eq ζ₀ hζ₀_c 0 hθ0 t ht y hy, Complex.ofReal_zero, angleParam_zero, zero_add, hginv0 y hy]
      have hg_in_E : A.g_inv_rc ζ₀ θ' x_m ∈ E :=
        ((A.hginv_spec ζ₀ hζ₀_c θ' hθ'_Icc).1 x_m (ball_subset_closedBall hx_m_U)).1
      have hFeq : A.F_rc ζ₀ 0 (t_of z) (A.g_inv_rc ζ₀ θ' x_m) = A.F_rc ζ₀ 0 (t_of z) (k_seq n (y_pull z)) := by
        rw [hF0_eq _ ht_4s _ hg_in_E, ← hparam_eq, ← h1, hx_m_eq, hzw_eq m, hparam_eq]
      have hg_eq : A.g_inv_rc ζ₀ θ' x_m = k_seq n (y_pull z) :=
        (A.hF_rc ζ₀ hζ₀_c 0 hθ0).inj (t_of z) ht_4s hg_in_E (ball_subset_closedBall hk_U') hFeq
      have hxm_eq_F : x_m = A.F_rc ζ₀ 0 (angleParam (θ' : ℂ)) (k_seq n (y_pull z)) := by
        have hθ'_4s : angleParam (p := k) (θ' : ℂ) ∈ ball (0 : Param k) (4 * A.s₂) :=
          mem_ball_zero_iff.mpr (by rw [norm_angleParam, Complex.norm_real, Real.norm_eq_abs]; linarith [hm4.trans (min_le_left _ _), A.hs₂])
        rw [hF0_eq _ hθ'_4s _ (ball_subset_closedBall hk_U'), ← hg_eq]
        exact ((A.hginv_spec ζ₀ hζ₀_c θ' hθ'_Icc).1 x_m (ball_subset_closedBall hx_m_U)).2.symm
      have hxm_dist : ‖x_m - k_seq n (y_pull z)‖ ≤ ε_x / 3 := by
        have hθ'_le : |θ'| ≤ A.s₂ / 2 := hm4.trans (min_le_left _ _)
        have hθ'_bd : |θ'| ≤ ε_x / (3 * (A.K₂ / A.s₂ + 1)) := hm4.trans (min_le_right _ _)
        have hφ_d : DifferentiableOn ℂ (fun τ : ℂ => A.F_rc ζ₀ 0 (angleParam τ) (k_seq n (y_pull z))) (ball 0 (A.s₂)) := by
          have := (angleDeriv_props (A.hF_rc ζ₀ hζ₀_c 0 hθ0)).2.2.2 0 (mem_closedBall_self (half_pos A.hs₂).le)
            (k_seq n (y_pull z)) (ball_subset_closedBall hk_U')
          simpa only [zero_add] using this
        have hφ_der : ∀ τ ∈ closedBall (0 : ℂ) (A.s₂ / 2),
            ‖deriv (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam σ) (k_seq n (y_pull z))) τ‖ ≤ A.K₂ / A.s₂ := fun τ hτ => by
          have hτ_n : ‖τ‖ ≤ A.s₂ / 2 := mem_closedBall_zero_iff.mp hτ
          have hshift : deriv (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam σ) (k_seq n (y_pull z))) τ =
              angleDeriv (A.F_rc ζ₀ 0) (angleParam τ) (k_seq n (y_pull z)) := by
            unfold angleDeriv
            have heq : (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam τ + angleParam σ) (k_seq n (y_pull z))) =
                fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam (τ + σ)) (k_seq n (y_pull z)) := by
              funext σ; rw [angleParam_add]
            rw [heq]
            have hda := (hφ_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [A.hs₂])))).hasDerivAt
            have hda' : HasDerivAt (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam σ) (k_seq n (y_pull z)))
                (deriv (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam σ) (k_seq n (y_pull z))) τ) (τ + 0) := by rwa [add_zero]
            exact (hda'.comp_const_add τ (0 : ℂ)).deriv.symm
          rw [hshift]
          exact (angleDeriv_props (A.hF_rc ζ₀ hζ₀_c 0 hθ0)).2.1 (angleParam τ)
            (mem_closedBall_zero_iff.mpr (by rw [norm_angleParam]; exact hτ_n)) _ (ball_subset_closedBall hk_U')
        have hmvt := (convex_closedBall (0 : ℂ) (A.s₂ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ : ℂ => A.F_rc ζ₀ 0 (angleParam τ) (k_seq n (y_pull z)))
          (f' := fun τ : ℂ => deriv (fun σ : ℂ => A.F_rc ζ₀ 0 (angleParam σ) (k_seq n (y_pull z))) τ)
          (C := A.K₂ / A.s₂)
          (fun τ hτ => (hφ_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
            (by linarith [mem_closedBall_zero_iff.mp hτ, A.hs₂])))).hasDerivAt.hasDerivWithinAt)
          hφ_der
          (mem_closedBall_self (half_pos A.hs₂).le)
          (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hθ'_le))
        rw [← hxm_eq_F, angleParam_zero, (A.hF_rc ζ₀ hζ₀_c 0 hθ0).base _ (ball_subset_closedBall hk_U'),
          sub_zero, Complex.norm_real, Real.norm_eq_abs] at hmvt
        calc ‖x_m - k_seq n (y_pull z)‖ ≤ (A.K₂ / A.s₂) * |θ'| := hmvt
          _ ≤ (A.K₂ / A.s₂ + 1) * (ε_x / (3 * (A.K₂ / A.s₂ + 1))) :=
              mul_le_mul (by linarith) hθ'_bd (abs_nonneg _) (by have := A.hK₂; have := A.hs₂; positivity)
          _ = ε_x / 3 := by have := A.hK₂; have := A.hs₂; field_simp
      have htri1 := norm_add_le (x_m - k_seq n (y_pull z)) (k_seq n (y_pull z) - ξ)
      rw [sub_add_sub_cancel] at htri1
      have htri2 := norm_add_le (x_m - ξ) (ξ - ξ')
      rw [sub_add_sub_cancel] at htri2
      have hk_e : ‖k_seq n (y_pull z) - ξ‖ ≤ ε_x / 3 := hm2.trans (min_le_right _ _)
      have hw_e : ‖ξ - ξ'‖ ≤ ε_x / 3 := by rw [norm_sub_rev]; exact hm3.trans (min_le_right _ _)
      linarith [hxm_dist, htri1, htri2, hk_e, hw_e]
    have hxm_err : ‖(w_ext z - A.F_rc ζ₀ θ' t_d ξ') - (x_m - ξ')‖ ≤ A.c_65 / 4 * d := by
      have hlin := motion_diff_linear_error (A.hF_rc ζ₀ hζ₀_c θ' hθ'_Icc)
        (by linarith [A.hs₂] : ‖t_d‖ ≤ A.s₂ / 4)
        (ball_subset_closedBall hx_m_U) (sphere_subset_closedBall hξ'_T)
      rw [hx_m_eq] at hlin
      have hsq : Real.sqrt ‖x_m - ξ'‖ ≤ A.c_65 / (16 * (2 * C_mot + 1)) := by
        have := Real.sqrt_le_sqrt hxm_k; rwa [Real.sqrt_sq (by have := A.hc_65; positivity)] at this
      calc ‖(w_ext z - A.F_rc ζ₀ θ' t_d ξ') - (x_m - ξ')‖
          ≤ C_mot * ‖t_d‖ * Real.sqrt ‖x_m - ξ'‖ := hlin
        _ ≤ C_mot * d * (A.c_65 / (16 * (2 * C_mot + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htd_le hC_mot.le) hsq (Real.sqrt_nonneg _) (by positivity)
        _ ≤ (A.c_65 / 4) * d := by
            have h1 : C_mot ≤ 4 * (2 * C_mot + 1) := by linarith [hC_mot]
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd_pos.le)
              (by have := A.hc_65; positivity : 0 ≤ A.c_65 / (16 * (2 * C_mot + 1)))
            have h3 : 4 * (2 * C_mot + 1) * d * (A.c_65 / (16 * (2 * C_mot + 1))) = (A.c_65 / 4) * d := by
              field_simp; ring
            linarith
    -- Taylor expansion of `w_ext z - A.F_rc ζ₀ θ' t_d ξ'` gives `Re ((...) / ξ') ≥ (A.c_65 / 2) * d`!
    have hre_out : (A.c_65 / 2) * d ≤ ((w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ').re := by
      have hw_t := hw_tay ζ' hζ'_T z (by rw [hdz]; exact hd_dw)
      rw [hdz, show z - ζ' = (d : ℂ) * ζ' by rw [hz_eq']; push_cast; ring] at hw_t
      have hF_t : ‖A.F_rc ζ₀ θ' t_d ξ' - ξ' - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))‖ ≤
          4 * C_t_ang * d ^ 2 := by
        have htay := (angleDeriv_props (A.hF_rc ζ₀ hζ₀_c θ' hθ'_Icc)).2.2.1 0
          (mem_closedBall_self (half_pos A.hs₂).le) ξ' (sphere_subset_closedBall hξ'_T)
          (angleOf ζ' z) (by have h := htd_le; dsimp only [t_d] at h; rw [norm_angleParam] at h; linarith [h, hd_s2])
        rw [zero_add, (A.hF_rc ζ₀ hζ₀_c θ' hθ'_Icc).base _ (sphere_subset_closedBall hξ'_T)] at htay
        have hτ_le : ‖angleOf ζ' z‖ ≤ d := by simpa only [t_d, norm_angleParam] using htd_le
        have hder_bd : ‖angleDeriv (A.F_rc ζ₀ θ') 0 ξ'‖ ≤ A.K₂ / A.s₂ :=
          (angleDeriv_props (A.hF_rc ζ₀ hζ₀_c θ' hθ'_Icc)).2.1 0
            (mem_closedBall_self (half_pos A.hs₂).le) ξ' (sphere_subset_closedBall hξ'_T)
        have hlog_err : |Real.log (1 + d) - d| ≤ d ^ 2 := by
          have hhi : Real.log (1 + d) ≤ d := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d)]
          have hlo : d - d ^ 2 ≤ Real.log (1 + d) := by
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + d))
            rw [Real.log_inv] at h1
            have h2 : (1 + d)⁻¹ - 1 = -d / (1 + d) := by field_simp [(by linarith : 0 < 1 + d).ne']; ring
            rw [h2] at h1
            have h3 : -d / (1 + d) ≤ -d + d ^ 2 := by
              rw [div_le_iff₀ (by linarith : 0 < 1 + d)]; nlinarith [hd_pos]
            linarith
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hlin_err : ‖angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (angleOf ζ' z - (-Complex.I * (d : ℂ)))‖ ≤
            (A.K₂ / A.s₂) * d ^ 2 := by
          rw [norm_mul, htd_eq, show -Complex.I * (Real.log (1 + d) : ℂ) - (-Complex.I * (d : ℂ)) =
            -Complex.I * ((Real.log (1 + d) - d : ℝ) : ℂ) by push_cast; ring,
            norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hder_bd hlog_err (abs_nonneg _) (by have := A.hK₂; have := A.hs₂; positivity)
        have hsplit : A.F_rc ζ₀ θ' t_d ξ' - ξ' - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ)) =
            (A.F_rc ζ₀ θ' t_d ξ' - ξ' - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * angleOf ζ' z) +
              angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (angleOf ζ' z - (-Complex.I * (d : ℂ))) := by ring
        rw [hsplit]
        have hsq : ‖angleOf ζ' z‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ_le 2
        calc ‖(A.F_rc ζ₀ θ' t_d ξ' - ξ' - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * angleOf ζ' z) +
              angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (angleOf ζ' z - (-Complex.I * (d : ℂ)))‖
            ≤ (4 * A.K₂ / A.s₂ ^ 2) * ‖angleOf ζ' z‖ ^ 2 + (A.K₂ / A.s₂) * d ^ 2 :=
              (norm_add_le _ _).trans (add_le_add htay hlin_err)
          _ ≤ (4 * A.K₂ / A.s₂ ^ 2) * d ^ 2 + (A.K₂ / A.s₂) * d ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hsq (by have := A.hK₂; have := A.hs₂; positivity)) le_rfl
          _ ≤ 4 * C_t_ang * d ^ 2 := by
              dsimp only [C_t_ang]
              have hnn : 0 ≤ 3 * (A.K₂ / A.s₂) * d ^ 2 := by have := A.hK₂; have := A.hs₂; positivity
              have hsp : 4 * (A.K₂ / A.s₂ ^ 2 + A.K₂ / A.s₂) * d ^ 2 =
                  (4 * A.K₂ / A.s₂ ^ 2) * d ^ 2 + (A.K₂ / A.s₂) * d ^ 2 + 3 * (A.K₂ / A.s₂) * d ^ 2 := by ring
              linarith [hnn, hsp]
      have h65 := A.h65 ζ₀ hζ₀_c θ' hθ'_Icc
      dsimp only at h65; rw [hθ'_eq] at h65
      have hlead_re : A.c_65 * d ≤
          ((deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) / ξ').re := by
        have heq : (deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) / ξ' =
            (d : ℂ) * (ζ' * deriv w_ext ζ' / ξ' + Complex.I * angleDeriv (A.F_rc ζ₀ θ') 0 ξ' / ξ') := by
          field_simp [hξ'_ne]; ring
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [h65.2.1, hd_pos]
      have hrem_n : ‖((w_ext z - A.F_rc ζ₀ θ' t_d ξ') -
          (deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ)))) / ξ'‖ ≤
          (M_w + 4 * C_t_ang) * d ^ 2 := by
        rw [norm_div, hξ'_n, div_one,
          show (w_ext z - A.F_rc ζ₀ θ' t_d ξ') - (deriv w_ext ζ' * ((d : ℂ) * ζ') -
              angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) =
            (w_ext z - ξ' - deriv w_ext ζ' * ((d : ℂ) * ζ')) -
              (A.F_rc ζ₀ θ' t_d ξ' - ξ' - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) by ring]
        exact (norm_sub_le _ _).trans (by linarith [hw_t, hF_t])
      have hrem_small : (M_w + 4 * C_t_ang) * d ^ 2 ≤ (A.c_65 / 2) * d := by
        have h1 := (le_div_iff₀ (by have := A.hK₂; have := A.hs₂; positivity : 0 < 16 * (M_w + 4 * C_t_ang + 1))).mp hd_c65
        nlinarith [hd_pos, hM_w, A.hc_65, A.hK₂, A.hs₂]
      have hre_diff : |((w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ').re -
          ((deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) / ξ').re| ≤
          (A.c_65 / 2) * d := by
        let num_err : ℂ := (w_ext z - A.F_rc ζ₀ θ' t_d ξ') -
          (deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ)))
        have h1 : |(num_err / ξ').re| ≤ ‖num_err / ξ'‖ := Complex.abs_re_le_norm _
        have h2 : (num_err / ξ').re = ((w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ').re -
          ((deriv w_ext ζ' * ((d : ℂ) * ζ') - angleDeriv (A.F_rc ζ₀ θ') 0 ξ' * (-Complex.I * (d : ℂ))) / ξ').re := by
          dsimp only [num_err]; rw [sub_div, Complex.sub_re]
        rw [← h2]; exact h1.trans (le_trans hrem_n hrem_small)
      linarith [(abs_le.mp hre_diff).1, hlead_re]
    -- Contradict `‖x_m‖ < 1`!
    have hnorm_ge : 1 + (A.c_65 / 2) * d ≤ ‖ξ' + (w_ext z - A.F_rc ζ₀ θ' t_d ξ')‖ := by
      calc 1 + (A.c_65 / 2) * d ≤ 1 + ((w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ').re := by linarith
        _ = (1 + (w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ').re := by simp
        _ ≤ ‖1 + (w_ext z - A.F_rc ζ₀ θ' t_d ξ') / ξ'‖ := Complex.re_le_norm _
        _ = ‖(ξ' + (w_ext z - A.F_rc ζ₀ θ' t_d ξ')) / ξ'‖ := by congr 1; field_simp [hξ'_ne]
        _ = ‖ξ' + (w_ext z - A.F_rc ζ₀ θ' t_d ξ')‖ := by rw [norm_div, hξ'_n, div_one]
    have htri := norm_add_le x_m ((ξ' + (w_ext z - A.F_rc ζ₀ θ' t_d ξ')) - x_m)
    rw [add_sub_cancel, show (ξ' + (w_ext z - A.F_rc ζ₀ θ' t_d ξ')) - x_m =
      (w_ext z - A.F_rc ζ₀ θ' t_d ξ') - (x_m - ξ') by ring] at htri
    have hx_lt1 : ‖x_m‖ < 1 := mem_ball_zero_iff.mp hx_m_U
    linarith [hnorm_ge, htri, hxm_err, mul_pos A.hc_65 hd_pos]
  -- Now `r₁ < ‖z‖ < 1`, so `w_ext z = C.w z` and `product (rows V i_del z) (u_norm z) = 0`!
  have hz_D : z ∈ D := zero_disk.mpr hlt_one
  have hπ_w : C.π z 0 (C.w z) = y_sec z := by
    rw [← hwe_eq z hr1 hlt_one, hzw_eq m]; exact (hl_proj n z hz_b').2
  have hcoord := C.hw_proj z (by linarith [hr1]) hlt_one
  have hdet_eq : det (values c₀ z) (u_norm z) = y_sec z := by
    rw [← hcoord, hπ_w]
  have hrecon : u_norm z = cCol V' c₀ i₀' z 0 + y_sec z • bDir V' i₀' z 0 := by
    have hv_eq : vRow V' z 0 i₀' = rows V' i₀' z := by apply Prod.ext <;> simp [vRow, rows]
    have hc1 : product (vRow V' z 0 i₀') (cCol V' c₀ i₀' z 0) = 1 :=
      product_cCol_self (by rw [hv_eq]; simp [rows, hc z])
    have hu1 : product (vRow V' z 0 i₀') (u_norm z) = 1 := by
      rw [hv_eq]; exact hu_norm.one z hz_D
    have hcr := coord_recon hc1 hu1
    simpa only [cCol, bDir, hv_eq, rows, hc z, inv_one, one_smul, hdet_eq] using hcr
  have hzero : product (rows V i_del z) (u_norm z) = 0 := by
    have hv_eq : vRow V' z 0 i₀' = rows V' i₀' z := by apply Prod.ext <;> simp [vRow, rows]
    have h1 : product (rows V i_del z) (u_norm z) =
        product (rows V i_del z) (values c₀ z) + y_sec z * det (rows V' i₀' z) (rows V i_del z) := by
      rw [hrecon]; dsimp only [cCol, bDir, product, det]
      have hc_z : product (values (V' i₀') z) (values c₀ z) = 1 := hc z
      rw [hv_eq]; change _ = _; dsimp only [rows, product] at hc_z ⊢
      rw [hc_z, inv_one, one_smul]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h1]; dsimp only [y_sec]; rw [div_mul_cancel₀ _ hdet_ne]; ring
  exact hu_del_ne z hz_D hzero

end Boundary12
