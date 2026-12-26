module

public import Effective13.EffectiveGrowth
public import Effective13.WindowEstimate
public import Effective13.CompactWindow
import Mathlib.Tactic.Linarith

/-! Assemble a single integer constant covering degree and individual
coefficient costs at every feasible trial radius and every loss. -/

@[expose] public section
noncomputable section
open DiskBounds DiskIndex Metric

namespace Effective13

variable {n p : ℕ} {L : Family} {a b : AR} {R e δ : ℝ} {V : Fin p → PairR} {u : Row}

theorem obtain_three (hp : 3 ≤ p) (hm : L.map AR.row = List.ofFn V)
    (hd : DistinctPlants V) (ht : hasThird L) :
    ∃ v ∈ L, ∃ w ∈ L, ∃ k ∈ L, v ≠ w ∧ v ≠ k ∧ w ≠ k := by
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin p := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  obtain ⟨v,hv,h₁⟩ := member_of_map hm i
  obtain ⟨w,hw,h₂⟩ := member_of_map hm j
  have he : v ≠ w := by
    intro he
    apply hd i j hij
    rw [← h₁,← h₂,he,mul_comm,sub_self]
  obtain ⟨k,hk,h₃,h₄⟩ := ht v hv w hw he
  exact ⟨v,hv,w,hw,k,hk,he,h₃,h₄⟩

theorem OnUnit.ready (hu : OnUnit n L R u) (hc : Caps n L a b) (hp : 3 ≤ p)
    (hm : L.map AR.row = List.ofFn V) (hd : DistinctPlants V) (hr : ProperRows e V)
    (ha : 0 < a) (hl : (a:ℝ) ≤ R) (hb : R ≤ (b:ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ f, Boundary12.Ready (Boundary12.radial (Boundary12.dilate V R) (Boundary12.core δ)) f
      δ (matrixCost n) (growthCost n + 2*diskCost n) := by
  obtain ⟨_,hd',ht⟩ := map_properties hp hm hd hr
  obtain ⟨v,hv,w,hw,k,hk,hvw,hvk,hwk⟩ := obtain_three hp hm hd ht
  have hh := hu.log_control hc ha hl hb hd' hv hw hk hvw hvk hwk
  have hR : 0 < R := lt_of_lt_of_le ha hl
  have he (i : Fin p) : ∃ v ∈ L, Boundary12.rows (Boundary12.dilate V R) i = plant R v := by
    obtain ⟨j,hj,hj'⟩ := member_of_map hm i
    exact ⟨j,hj,by rw [Boundary12.rows_dilate]; funext z; unfold Boundary12.radial plant; rw [hj']; rfl⟩
  refine Boundary12.ready_at hp hu.diff hu.real ?_ le_rfl (diskCost_pos n)
    (matrix_one n) (growth_pos n) hh ?_ ?_ hδ hδ' (by linarith)
  · intro i
    obtain ⟨j,hj,hj'⟩ := he i
    rw [hj']
    exact hu.avoid _ hj
  · intro i
    obtain ⟨j,hj,hj'⟩ := he i
    rw [hj']
    exact OnUnit.row_size hc hR hb hj
  · intro i
    obtain ⟨j,hj,hj'⟩ := he i
    rw [hj']
    exact hu.growth hj hc hR hb hh

def envelopeNat (n : ℕ) := 8 + 2*matrixCost n + n*(growthCost n+2*diskCost n)
def roundingNat (n : ℕ) := 210003*envelopeNat n + matrixCost n + 2
def controllerCost (n : ℕ) := 8*roundingNat n + 12

theorem controllerCost_pos (n : ℕ) : 0 < controllerCost n := by
  unfold controllerCost
  omega

theorem controllerCost_comp : Computable controllerCost := by
  have h : Computable (fun n : ℕ => origin n) := origin_comp
  unfold controllerCost roundingNat envelopeNat growthCost riskBase diskCost matrixCost
    lossCost rootCost derivCost
  fun_prop

theorem roundingNat_bound (hp : p ≤ n) :
    Boundary12.price (matrixCost n) (Boundary12.envelopeBound p (matrixCost n)
      (growthCost n + 2*diskCost n)) ≤ roundingNat n := by
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp : (p:ℝ) ≤ n)
    (by positivity : 0 ≤ (growthCost n:ℝ)+2*diskCost n)
  unfold Boundary12.price Boundary12.envelopeBound roundingNat envelopeNat
  push_cast
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (matrixCost n))]

theorem Caps.integer (hc : Caps n L a b) (hp : 3 ≤ p)
    (hm : L.map AR.row = List.ofFn V) (hd : DistinctPlants V) (hr : ProperRows e V)
    (ha : 0 < a) (hl : (a:ℝ) ≤ R) (hb : R ≤ (b:ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hf : Feasible V R) (e' : ℝ) :
    ∃ v : PairZ, Works e' (radial V (R*(1-δ))) (toRealPair v) ∧
      SizeAtMost v (controllerCost n * δ⁻¹ * Real.log (2/δ)) := by
  obtain ⟨u,hu⟩ := hc.unit hp hm hd hr ha hl hb hf
  obtain ⟨f,hf'⟩ := hu.ready hc hp hm hd hr ha hl hb hδ hδ'
  have hl' : 0 < (growthCost n:ℝ) + 2*diskCost n := by have := growth_pos n; positivity
  obtain ⟨v,hv,hv'⟩ := hf'.round (matrix_one n) hl' hδ hδ' (r := 1-δ) (by linarith) le_rfl e'
  rw [Boundary12.radial_dilate] at hv
  have he : L.length = p := by simpa using congrArg List.length hm
  have ht := roundingNat_bound (show p ≤ n from he ▸ hc.2.1)
  have hL : 1 ≤ Boundary12.baseCost δ := loss_scale_ge_one hδ hδ'
  refine ⟨v,hv,SizeAtMost.mono hv' ?_⟩
  rw [mul_assoc]
  change _ ≤ (controllerCost n:ℝ) * Boundary12.baseCost δ
  unfold controllerCost
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht (zero_le_one.trans hL)]

end Effective13
