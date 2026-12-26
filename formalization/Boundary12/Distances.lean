module

public import Boundary12.GapToFactor

/-! Nonempty order-constrained classes, and comparison of the two infima. -/

@[expose] public section
noncomputable section
open Set DiskIndex Filter
open scoped Topology ENNReal

namespace Boundary12

variable {e : ℝ} {p : ℕ} {V : Fin p → PairR} {W : Fin p → Row} {n : ℕ}

theorem trivial_controller (e : ℝ) (p : ℕ) :
    ∃ W : Fin p → Row, Ambient e W ∧ nu e W ≤ (0 : ℕ∞) := by
  let v : PairR := (1,0)
  refine ⟨fun _ => values v,fun _ => polynomial_admissible (v := v) ⟨1,0,by simp [v]⟩ (by simp [v]),
    (Works.nu_le (u := v) ?_).trans ?_⟩
  · exact ⟨by simp [v],fun i z hz => by simp [product,v,values]⟩
  · simp [v]

theorem le_delta {d : Row → Row → ℝ} {c : ℝ}
    (hc : ∀ W, Ambient e W → nu e W ≤ (n : ℕ∞) → c ≤ maxDist d (rows V) W) :
    c ≤ delta d e V n := by
  obtain ⟨W,ha,h⟩ := trivial_controller e p
  refine le_csInf ⟨_,W,ha,h.trans bot_le,rfl⟩ ?_
  rintro _ ⟨U,hu,hn,rfl⟩
  exact hc U hu hn

theorem delta_le {d : Row → Row → ℝ}
    (hl : ∀ U, Ambient e U → 0 ≤ maxDist d (rows V) U)
    (ha : Ambient e W) (hn : nu e W ≤ (n : ℕ∞)) :
    delta d e V n ≤ maxDist d (rows V) W := by
  refine csInf_le ⟨0,?_⟩ ⟨W,ha,hn,rfl⟩
  rintro _ ⟨U,hu,_,rfl⟩
  exact hl U hu

variable [NeZero p]

theorem delta_gap_le (hv : ProperRows e V) (ha : Ambient e W) (hn : nu e W ≤ (n : ℕ∞)) :
    delta gap e V n ≤ maxDist gap (rows V) W :=
  delta_le (fun _ => max_gap_nonneg (ambient_rows hv)) ha hn

theorem delta_factor_le (hv : ProperRows e V) (ha : Ambient e W) (hn : nu e W ≤ (n : ℕ∞)) :
    delta factorDist e V n ≤ maxDist factorDist (rows V) W :=
  delta_le (fun _ => max_factor_nonneg (ambient_rows hv)) ha hn

theorem delta_nonneg (hv : ProperRows e V) (n : ℕ) :
    0 ≤ delta gap e V n ∧ 0 ≤ delta factorDist e V n :=
  ⟨le_delta (fun _ hw _ => max_gap_nonneg (ambient_rows hv) hw),
    le_delta (fun _ hw _ => max_factor_nonneg (ambient_rows hv) hw)⟩

theorem compare_delta (he : (e : ℂ) ∈ E) (hv : ProperRows e V) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ,
      a * delta gap e V n ≤ delta factorDist e V n ∧
      delta factorDist e V n ≤ b * delta gap e V n := by
  obtain ⟨a,ha,hl⟩ := max_gap_le_factor (ambient_rows hv)
  obtain ⟨δ,B,hδ,hB,hc⟩ := max_factor_of_gap he hv
  obtain ⟨U,hu,hn⟩ := trivial_controller e p
  let b := max B (maxDist factorDist (rows V) U / δ)
  have hb := hB.trans_le (show B ≤ b from le_max_left _ _)
  refine ⟨a,b,ha,hb,fun n => ⟨le_delta ?_,?_⟩⟩
  · intro W hw hd
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp ((delta_gap_le hv hw hd).trans (hl W hw))
  · rw [mul_comm,← div_le_iff₀ hb]
    apply le_delta
    intro W hw hd
    rw [div_le_iff₀ hb,mul_comm]
    rcases lt_or_ge (maxDist gap (rows V) W) δ with hg|hg
    · obtain ⟨W',hw',heq,hf⟩ := hc W hw hg
      exact (delta_factor_le hv hw' (heq.trans_le hd)).trans (hf.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (max_gap_nonneg (ambient_rows hv) hw)))
    · exact (delta_factor_le hv hu (hn.trans bot_le)).trans
        (((div_le_iff₀ hδ).mp (show maxDist factorDist (rows V) U / δ ≤ b from
          le_max_right _ _)).trans (mul_le_mul_of_nonneg_left hg hb.le))

theorem delta_tendsto (hv : ProperRows e V) (hr : 1 ≤ radius V) :
    Tendsto (fun n => delta factorDist e V n) atTop (𝓝 0) ∧
    Tendsto (fun n => delta gap e V n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := radial_estimates hv
  have hboth (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, delta factorDist e V n < ε ∧ delta gap e V n < ε := by
    have hm : ∀ᶠ r : ℝ in 𝓝[<] 1, C * (1 - r) < ε :=
      (show Continuous (fun r : ℝ => C * (1 - r)) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using hε : C * (1 - 1) < ε))
    obtain ⟨r,⟨ha,hf,hg⟩,hb,hr',hr''⟩ := (h.and (hm.and
      (((lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin)))).exists
    obtain ⟨u,hu⟩ := radial_works_of_radius hr hr' hr'' e
    filter_upwards [eventually_ge_atTop (max u.1.natDegree u.2.natDegree)] with n hn
    have hd := hu.nu_le.trans (ENat.natCast_le_natCast.mpr hn)
    exact ⟨(delta_factor_le hv ha hd).trans_lt (hf.trans_lt hb),
      (delta_gap_le hv ha hd).trans_lt (hg.trans_lt hb)⟩
  constructor
  · apply tendsto_order.2
    exact ⟨fun _ h' => Eventually.of_forall fun n => h'.trans_le (delta_nonneg hv n).2,
      fun _ h' => (hboth _ h').mono fun _ hn => hn.1⟩
  · apply tendsto_order.2
    exact ⟨fun _ h' => Eventually.of_forall fun n => h'.trans_le (delta_nonneg hv n).1,
      fun _ h' => (hboth _ h').mono fun _ hn => hn.2⟩

end Boundary12
