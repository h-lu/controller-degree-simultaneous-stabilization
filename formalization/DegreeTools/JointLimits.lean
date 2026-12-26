module

public import DegreeTools.CircleControl
public import DegreeTools.Montel
import Mathlib.Tactic.Linarith

/-! Joint convergence with a moving point. Compactness gives uniform
bounds on a common neighborhood of each compact subset. -/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace DiskBounds

variable {X : Type*} [NormedAddCommGroup X] {s K : Set ℂ} {F : ℕ → ℂ → X} {f : ℂ → X}

def JointOn (F : ℕ → ℂ → X) (f : ℂ → X) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, Tendsto (fun t : ℕ × ℂ => F t.1 t.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z))

theorem JointOn.at_point (h : JointOn F f s) {z : ℂ} (hz : z ∈ s) :
    Tendsto (fun n => F n z) atTop (𝓝 (f z)) :=
  (h z hz).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem JointOn.subseq (h : JointOn F f s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    JointOn (fun n => F (φ n)) f s :=
  fun z hz => (h z hz).comp (hφ.tendsto_atTop.prodMap tendsto_id)

theorem joint_limit (hs : IsOpen s) (hc : ContinuousOn f s)
    (h : TendstoLocallyUniformlyOn F f atTop s) : JointOn F f s := by
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t,ht,hb⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h (ε/2) (by positivity) z hz
  rw [hs.nhdsWithin_eq hz] at ht
  have hf := Metric.tendsto_nhds.mp (hc.continuousAt (hs.mem_nhds hz)) (ε/2) (by positivity)
  filter_upwards [tendsto_fst.eventually hb,tendsto_snd.eventually (eventually_mem_set.mpr ht),
    tendsto_snd.eventually hf] with ⟨n,w⟩ hn hw hd
  exact (dist_triangle_left _ _ (f w)).trans_lt
    ((add_lt_add (hn w hw) hd).trans_eq (add_halves ε))

theorem collar {P : ℕ → ℂ → Prop} (hk : IsCompact K)
    (h : ∀ z ∈ K, ∀ᶠ t : ℕ × ℂ in atTop ×ˢ 𝓝 z, P t.1 t.2) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball x d, P n z := by
  have he : ∀ᶠ t : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, P t.1 t.2 :=
    hk.mem_prod_nhdsSet_of_forall h
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp he
  obtain ⟨d,hd,hs⟩ := (Metric.mem_nhdsSet_iff hk).mp hq
  exact ⟨d,hd,hp.mono fun n hn x hx z hz =>
    hpq hn (hs (mem_thickening_iff.mpr ⟨x,hx,mem_ball.mp hz⟩))⟩

theorem uniform_on {P : ℕ → ℂ → Prop} (hk : IsCompact K)
    (h : ∀ z ∈ K, ∀ᶠ t : ℕ × ℂ in atTop ×ˢ 𝓝 z, P t.1 t.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  obtain ⟨d,hd,hb⟩ := collar hk h
  exact hb.mono fun n hn x hx => hn x hx x (mem_ball_self hd)

theorem JointOn.bounds (h : JointOn F f s) (hc : ContinuousOn f s)
    (hk : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ s) (h0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ n in atTop, ∀ z ∈ K, m ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ M := by
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne (hc.norm.mono hs)
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne (hc.norm.mono hs)
  have hp := norm_pos_iff.mpr (h0 x hx)
  refine ⟨‖f x‖/2,‖f y‖+1,by positivity,by positivity,uniform_on hk ?_⟩
  intro z hz
  have hl : ‖f x‖/2 < ‖f z‖ := lt_of_lt_of_le (by linarith : ‖f x‖/2 < ‖f x‖) (hmin hz)
  have hu : ‖f z‖ < ‖f y‖+1 := lt_of_le_of_lt (hmax hz) (lt_add_one _)
  exact ((h z (hs hz)).norm.eventually (Ioo_mem_nhds hl hu)).mono fun t ht => ⟨ht.1.le,ht.2.le⟩

theorem JointOn.nonzero_collar (h : JointOn F f s) (hk : IsCompact K)
    (hs : K ⊆ s) (h0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball x d, F n z ≠ 0 :=
  collar hk fun z hz => (h z (hs hz)).eventually_ne (h0 z hz)

end DiskBounds
