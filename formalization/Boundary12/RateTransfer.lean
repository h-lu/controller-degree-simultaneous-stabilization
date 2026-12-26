module

public import Boundary12.RadialCost
public import Boundary12.PositiveDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Translate estimates on individual columns to the simultaneous
constants of (1.4). The two distances use independent infima. -/

@[expose] public section
noncomputable section
open DiskIndex Metric Filter Set
open scoped ENNReal Topology

namespace Boundary12

variable {p : ℕ} {V : Fin p → PairR} {e c C : ℝ}

theorem integer_to_upper [NeZero p] (hv : ProperRows e V) (hC : 0 < C)
    (h : ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧
      SizeAtMost u (C/(1-r))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      delta gap e V n ≤ B/n ∧ delta factorDist e V n ≤ B/n := by
  let d := fun n : ℕ => C/(n:ℝ)
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n in atTop, 0 < d n := (eventually_gt_atTop 0).mono fun n hn =>
    div_pos hC (Nat.cast_pos.mpr hn)
  have ht : Tendsto (fun n => 1-d n) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hd,
      hp.mono fun _ hn => sub_lt_self _ hn⟩
  have hn : ∀ᶠ n in atTop, nu e (radial V (1-d n)) ≤ (n:ℕ∞) := by
    filter_upwards [ht.eventually h] with n hh
    obtain ⟨u,hw,hs⟩ := hh
    obtain ⟨m,hm,hm'⟩ := hs.minimum hw
    rw [sub_sub_cancel] at hm'
    unfold d at hm'
    rw [div_div_cancel₀ hC.ne'] at hm'
    rw [hm,ENat.natCast_le_natCast]
    exact_mod_cast hm'
  obtain ⟨B,hB,hb⟩ := distances_of_radial hv hd hp hn
  refine ⟨B*C,by positivity,?_⟩
  simpa only [d,mul_div_assoc] using hb

theorem column_to_lower [NeZero p] (hv : ProperRows e V) (he : (e:ℂ) ∈ E) (hc : 0 < c)
    (h : ∀ W, Ambient e W → ∀ u : PairR, Works e W u →
      c ≤ maxDist factorDist (rows V) W * (1+(max u.1.natDegree u.2.natDegree:ℕ) : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n →
      a/n ≤ delta gap e V n ∧ a/n ≤ delta factorDist e V n := by
  obtain ⟨_,b,_,hb,hb'⟩ := compare_delta he hv
  refine ⟨min (c/2/b) (c/2),by positivity,fun n hn => ?_⟩
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hl : c/2/(n:ℝ) ≤ delta factorDist e V n := by
    apply le_delta
    intro W hw hu
    obtain ⟨u,hwu,heq⟩ := nu_attained (hu.trans_lt (ENat.natCast_lt_top n))
    rw [heq,ENat.natCast_le_natCast] at hu
    have he' : (1:ℝ)+(max u.1.natDegree u.2.natDegree:ℕ) ≤ 2*n := by
      linarith [(Nat.cast_le (α := ℝ)).mpr hu,show (1:ℝ) ≤ n by exact_mod_cast hn]
    have hh := (h W hw u hwu).trans (mul_le_mul_of_nonneg_left he'
      (max_factor_nonneg (ambient_rows hv) hw))
    rw [div_le_iff₀ hn']
    linarith
  refine ⟨(div_le_div_of_nonneg_right (min_le_left _ _) hn'.le).trans ?_,
    (div_le_div_of_nonneg_right (min_le_right _ _) hn'.le).trans hl⟩
  rw [div_right_comm,div_le_iff₀ hb,mul_comm]
  exact hl.trans (hb' n).2

theorem sharp_distances [NeZero p] (hv : ProperRows e V) (he : (e:ℂ) ∈ E)
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ W, Ambient e W → ∀ u : PairR, Works e W u →
      c ≤ maxDist factorDist (rows V) W * (1+(max u.1.natDegree u.2.natDegree:ℕ) : ℝ))
    (hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧
      SizeAtMost u (C/(1-r))) : SharpDistances e V := by
  obtain ⟨a,ha,ha'⟩ := column_to_lower hv he hc hl
  obtain ⟨b,hb,hb'⟩ := integer_to_upper hv hC hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb'
  refine ⟨a,b,ha,hb,N+1,by omega,fun n hn => ?_⟩
  have h₁ := ha' n (by omega)
  have h₂ := hN n (by omega)
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem sharp_radial [NeZero p] (hv : ProperRows e V)
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ W, Ambient e W → ∀ u : PairR, Works e W u →
      c ≤ maxDist factorDist (rows V) W * (1+(max u.1.natDegree u.2.natDegree:ℕ) : ℝ))
    (hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ u : PairZ, Works e (radial V r) (toRealPair u) ∧
      SizeAtMost u (C/(1-r))) : SharpRadial e V := by
  obtain ⟨B,hB,hb⟩ := radial_estimates hv
  have ht : ∀ᶠ r : ℝ in 𝓝[<] 1, B*(1-r) < c/2 :=
    (show Continuous (fun r : ℝ => B*(1-r)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using half_pos hc : B*(1-1) < c/2))
  have hp := (eventually_proper hv).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  obtain ⟨r₀,hr₀,hr⟩ := mem_nhdsLT_iff_exists_Ioo_subset'
    (show (0:ℝ) < 1 from zero_lt_one) |>.mp
      (show {r | _} ∈ 𝓝[<] (1:ℝ) from (hu.and hb).and (ht.and hp))
  refine ⟨c/2/B,C,max (1/2) r₀,by positivity,hC,by positivity,
    max_lt (by norm_num) hr₀,fun r hr1 hr2 => ?_⟩
  obtain ⟨⟨⟨v,hv',hs⟩,ha,hf,_⟩,ht',hp'⟩ := hr
    (show r ∈ Ioo r₀ 1 from ⟨(le_max_right _ _).trans_lt hr1,hr2⟩)
  obtain ⟨m,hm,hm'⟩ := hs.minimum hv'
  obtain ⟨u,hw,he⟩ := nu_attained hv'.nu_lt_top
  have heq := Nat.cast_injective (he.symm.trans hm)
  have hlow := hl _ ha u hw
  rw [heq] at hlow
  have h₁ := hlow.trans (mul_le_mul_of_nonneg_right hf (by positivity))
  refine ⟨hp',⟨m,hm,?_,hm'⟩,v,hv',hs⟩
  rw [div_le_iff₀ (sub_pos.mpr hr2),div_le_iff₀ hB]
  linarith

end Boundary12
