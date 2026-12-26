module

public import Boundary12.CostAfterLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Transfer estimates from actual integer columns to the minimum and
to both infima. The unconditional rates here still have a logarithmic
loss and do not use boundary separation. -/

@[expose] public section
noncomputable section
open DiskIndex Metric Polynomial Filter Set
open scoped ENNReal Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {W : Fin p → Row} {e B : ℝ} {u : PairZ}

theorem SizeAtMost.minimum (hu : SizeAtMost u B) (hw : Works e W (toRealPair u)) :
    ∃ m : ℕ, nu e W = (m : ℕ∞) ∧ (m : ℝ) ≤ B := by
  obtain ⟨v,_,he⟩ := nu_attained hw.nu_lt_top
  have hl := hw.nu_le
  rw [he] at hl
  have hm := ENat.natCast_le_natCast.mp hl
  have hm' : max (toRealPair u).1.natDegree (toRealPair u).2.natDegree ≤
      max u.1.natDegree u.2.natDegree := max_le_max natDegree_map_le natDegree_map_le
  exact ⟨_,he,(Nat.cast_le.mpr (hm.trans hm')).trans hu.1⟩

theorem Feasible.radial_cost (h : Feasible V 1) (hp : 3 ≤ p) (hd : DistinctPlants V) :
    ∃ B : ℝ, 0 < B ∧ ∀ e r : ℝ, 1/2 ≤ r → r < 1 →
      (∃ m : ℕ, nu e (radial V r) = (m : ℕ∞) ∧ (m : ℝ) ≤ B * baseCost (1-r)) ∧
      ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧
        SizeAtMost u (B * baseCost (1-r)) := by
  obtain ⟨B,hB,hb⟩ := h.uniform_integer hp hd
  refine ⟨B,hB,fun e r hr hr' => ?_⟩
  obtain ⟨u,hu,hs⟩ := hb (1-r) (by linarith) (by linarith) r (by linarith) (by linarith) e
  exact ⟨hs.minimum hu,u,hu,hs⟩

theorem distances_of_radial [NeZero p] (hv : ProperRows e V) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (hn : ∀ᶠ n : ℕ in atTop, nu e (radial V (1-d n)) ≤ (n : ℕ∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      delta gap e V n ≤ C*d n ∧ delta factorDist e V n ≤ C*d n := by
  have ht : Tendsto (fun n => 1-d n) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hd,
      hp.mono fun _ h => sub_lt_self _ h⟩
  obtain ⟨C,hC,he⟩ := radial_estimates hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hn,ht.eventually he] with n hn' he'
  obtain ⟨ha,hf,hg⟩ := he'
  rw [sub_sub_cancel] at hf hg
  exact ⟨(delta_gap_le hv ha hn').trans hg,(delta_factor_le hv ha hn').trans hf⟩

theorem Feasible.log_distances (h : Feasible V 1) (hp : 3 ≤ p) (hd : DistinctPlants V)
    (hv : ProperRows e V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      delta gap e V n ≤ C*Real.log n/n ∧ delta factorDist e V n ≤ C*Real.log n/n := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨B,hB,hb⟩ := h.radial_cost hp hd
  let A := B+2
  have hA : 2 < A := by unfold A; linarith
  let d := fun n : ℕ => A*(Real.log n/n)
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq,d] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul A
  have hl : ∀ᶠ n : ℕ in atTop, Real.exp 1 < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Real.exp 1))
  have ha : ∀ᶠ n : ℕ in atTop, 0 < d n ∧ nu e (radial V (1-d n)) ≤ (n : ℕ∞) := by
    filter_upwards [hl,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn ht'
    have hn' := (Real.exp_pos _).trans hn
    have h₁ := (Real.lt_log_iff_exp_lt hn').mpr hn
    have h₂ : 0 < d n := mul_pos (by linarith) (div_pos (by linarith) hn')
    refine ⟨h₂,?_⟩
    obtain ⟨m,he,hm⟩ := (hb e (1-d n) (by linarith) (by linarith)).1
    rw [sub_sub_cancel,baseCost,loss] at hm
    have hd' : (n:ℝ) * d n = A*Real.log n := by unfold d; field_simp
    have h₃ := Real.log_le_log (by positivity : 0 < 2/d n)
      ((div_le_iff₀ h₂).mpr (show 2 ≤ n * d n by rw [hd']; nlinarith))
    have h₄ : B * ((d n)⁻¹ * Real.log (2/d n)) ≤ n := by
      rw [← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ h₂,hd']
      unfold A
      nlinarith
    rw [he,ENat.natCast_le_natCast]
    exact_mod_cast hm.trans h₄
  obtain ⟨C,hC,hc⟩ := distances_of_radial hv ht (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)
  refine ⟨C*A,mul_pos hC (by linarith),?_⟩
  filter_upwards [hc] with n hn
  simpa only [d,mul_assoc,mul_div_assoc] using hn

end Boundary12
