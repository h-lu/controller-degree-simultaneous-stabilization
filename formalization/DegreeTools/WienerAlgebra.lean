module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.SmoothSeries
public import DegreeTools.LogLift
public import DegreeTools.DiskIndex

/-!
# Wiener algebra on a circle, annulus Cauchy theory, Wiener–Hopf factorization, and Lemma 5.1

We model `A_r = {g(z) = ∑_{k : ℤ} g_k z^k | ∑ |g_k| r^k < ∞}` via rescaled coefficients
`c_k = g_k r^k` in `lp (fun _ : ℤ => ℂ) 1`, which is already a complete Banach space with norm
`‖c‖ = ∑' k : ℤ, ‖c k‖`.
-/

@[expose] public section
noncomputable section

open Complex Metric Set Filter MeasureTheory
open scoped ComplexConjugate Topology ENNReal

namespace WienerAlgebra

private theorem summable_int_of_nat_neg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hp : Summable (fun n : ℕ => f n)) (hn : Summable (fun n : ℕ => f (-(n : ℤ) - 1))) :
    Summable f :=
  summable_of_sum_le (c := (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n : ℤ) - 1)) hf fun s => by
    let sp : Finset ℕ := s.image (fun k => k.toNat)
    let sn : Finset ℕ := s.image (fun k => (-k - 1).toNat)
    have hsub : ∑ k ∈ s, f k ≤ (∑ n ∈ sp, f n) + ∑ n ∈ sn, f (-(n : ℤ) - 1) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := s)
        (t := sp.image (fun n : ℕ => (n : ℤ)) ∪ sn.image (fun n : ℕ => -(n : ℤ) - 1))
        (f := f)
        (fun k hk => by
          rw [Finset.mem_union]
          by_cases h0 : 0 ≤ k
          · left; exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_image_of_mem _ hk, Int.toNat_of_nonneg h0⟩
          · right; exact Finset.mem_image.mpr ⟨(-k - 1).toNat, Finset.mem_image_of_mem _ hk, by omega⟩)
        (fun k _ _ => hf k)
      refine h1.trans (le_trans (le_of_le_of_eq (le_add_of_nonneg_right
        (Finset.sum_nonneg fun k _ => hf k)) (Finset.sum_union_inter
        (s₁ := sp.image (fun n : ℕ => (n : ℤ)))
        (s₂ := sn.image (fun n : ℕ => -(n : ℤ) - 1)) (f := f))) (add_le_add ?_ ?_))
      · exact (Finset.sum_image (fun a _ b _ h => by omega)).le
      · exact (Finset.sum_image (fun a _ b _ h => by omega)).le
    exact hsub.trans (add_le_add (hp.sum_le_tsum sp (fun _ _ => hf _)) (hn.sum_le_tsum sn (fun _ _ => hf _)))

/-! ### 1. The Banach algebra `WienerSeq = ℓ¹(ℤ, ℂ)` -/

/-- Rescaled Wiener algebra `A_r` modeled as `ℓ¹(ℤ, ℂ)` via `c_k = g_k r^k`. -/
abbrev WienerSeq := lp (fun _ : ℤ => ℂ) 1

theorem memℓp_one_iff {f : ℤ → ℂ} : Memℓp f 1 ↔ Summable (fun k : ℤ => ‖f k‖) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]

def mkSeq (f : ℤ → ℂ) (hf : Summable (fun k : ℤ => ‖f k‖)) : WienerSeq :=
  ⟨f, memℓp_one_iff.mpr hf⟩

@[simp] theorem mkSeq_apply (f : ℤ → ℂ) (hf : Summable (fun k : ℤ => ‖f k‖)) (k : ℤ) :
    mkSeq f hf k = f k := rfl

theorem summable_norm (c : WienerSeq) : Summable (fun k : ℤ => ‖c k‖) :=
  memℓp_one_iff.mp c.2

theorem norm_eq_tsum (c : WienerSeq) : ‖c‖ = ∑' k : ℤ, ‖c k‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) c
  simpa only [ENNReal.toReal_one, Real.rpow_one, one_div_one] using h

theorem norm_apply_le (c : WienerSeq) (k : ℤ) : ‖c k‖ ≤ ‖c‖ := by
  rw [norm_eq_tsum]
  exact (summable_norm c).le_tsum k (fun j _ => norm_nonneg _)

/-- Basis element `δ_n` corresponding to `(z / r) ^ n`. -/
def delta (n : ℤ) : WienerSeq :=
  mkSeq (fun k => if k = n then 1 else 0) (by
    refine summable_of_ne_finset_zero (s := {n}) fun k hk => ?_
    simp [Finset.mem_singleton.not.mp hk])

@[simp] theorem delta_apply (n k : ℤ) : delta n k = if k = n then 1 else 0 := rfl

theorem norm_delta (n : ℤ) : ‖delta n‖ = 1 := by
  rw [norm_eq_tsum]
  have heq : (fun k : ℤ => ‖delta n k‖) = fun k => if k = n then (1 : ℝ) else 0 := by
    ext k; by_cases hk : k = n <;> simp [hk]
  rw [heq, tsum_ite_eq]

/-- Unit element `δ_0` of `WienerSeq`. -/
def oneSeq : WienerSeq := delta 0

theorem norm_oneSeq : ‖oneSeq‖ = 1 := norm_delta 0

theorem summable_conv_pair (c d : WienerSeq) :
    Summable (fun q : ℤ × ℤ => ‖c q.1‖ * ‖d q.2‖) :=
  Summable.mul_of_nonneg (summable_norm c) (summable_norm d) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem summable_conv_row (c d : WienerSeq) (n : ℤ) :
    Summable (fun k : ℤ => ‖c k * d (n - k)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_norm c).mul_right ‖d‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le d (n - k)) (norm_nonneg _)

theorem summable_conv_total (c d : WienerSeq) :
    Summable (fun n : ℤ => ‖∑' k : ℤ, c k * d (n - k)‖) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hsum_q : Summable (fun q : ℤ × ℤ => ‖c q.2‖ * ‖d (q.1 - q.2)‖) :=
    (e.summable_iff (f := fun q : ℤ × ℤ => ‖c q.1‖ * ‖d q.2‖)).mpr (summable_conv_pair c d)
  have hsum_n : Summable (fun n : ℤ => ∑' k : ℤ, ‖c k * d (n - k)‖) := by
    have h := (summable_prod_of_nonneg (f := fun q : ℤ × ℤ => ‖c q.2‖ * ‖d (q.1 - q.2)‖)
      (fun _ => by positivity)).mp hsum_q |>.2
    simpa only [norm_mul] using h
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_n
  exact norm_tsum_le_tsum_norm (summable_conv_row c d n)

/-- Convolution product on `WienerSeq` (corresponding to pointwise multiplication on `|z| = r`). -/
def conv (c d : WienerSeq) : WienerSeq :=
  mkSeq (fun n => ∑' k : ℤ, c k * d (n - k)) (summable_conv_total c d)

theorem conv_apply (c d : WienerSeq) (n : ℤ) :
    conv c d n = ∑' k : ℤ, c k * d (n - k) := rfl

theorem norm_conv_le (c d : WienerSeq) : ‖conv c d‖ ≤ ‖c‖ * ‖d‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, norm_eq_tsum]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hsum_q : Summable (fun q : ℤ × ℤ => ‖c q.2‖ * ‖d (q.1 - q.2)‖) :=
    (e.summable_iff (f := fun q : ℤ × ℤ => ‖c q.1‖ * ‖d q.2‖)).mpr (summable_conv_pair c d)
  have hsum_n : Summable (fun n : ℤ => ∑' k : ℤ, ‖c k * d (n - k)‖) := by
    simpa only [norm_mul] using (summable_prod_of_nonneg (fun _ : ℤ × ℤ => by positivity)).mp hsum_q |>.2
  calc ∑' n : ℤ, ‖conv c d n‖
      ≤ ∑' n : ℤ, ∑' k : ℤ, ‖c k * d (n - k)‖ :=
        Summable.tsum_le_tsum (fun n => norm_tsum_le_tsum_norm (summable_conv_row c d n))
          (summable_conv_total c d) hsum_n
    _ = ∑' q : ℤ × ℤ, ‖c q.2‖ * ‖d (q.1 - q.2)‖ := by
        simpa only [norm_mul] using (hsum_q.tsum_prod).symm
    _ = ∑' q : ℤ × ℤ, ‖c q.1‖ * ‖d q.2‖ :=
        e.tsum_eq (fun q : ℤ × ℤ => ‖c q.1‖ * ‖d q.2‖)
    _ = (∑' k : ℤ, ‖c k‖) * (∑' m : ℤ, ‖d m‖) :=
        (tsum_mul_tsum_of_summable_norm (f := fun k : ℤ => ‖c k‖) (g := fun m : ℤ => ‖d m‖)
          (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using summable_norm c)
          (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using summable_norm d)).symm

theorem conv_comm (c d : WienerSeq) : conv c d = conv d c := by
  ext n; rw [conv_apply, conv_apply]
  have heq : ∀ k : ℤ, c k * d (n - k) = d (n - k) * c (n - (n - k)) := fun k => by
    rw [sub_sub_cancel, mul_comm]
  rw [show (fun k : ℤ => c k * d (n - k)) = fun k => d (n - k) * c (n - (n - k)) from funext heq]
  exact (Equiv.subLeft n).tsum_eq (fun k => d k * c (n - k))

theorem conv_assoc (c d e : WienerSeq) : conv (conv c d) e = conv c (conv d e) := by
  ext n; simp only [conv_apply]
  have h1 : ∀ m : ℤ, (∑' k : ℤ, c k * d (m - k)) * e (n - m) = ∑' k : ℤ, c k * (d (m - k) * e (n - m)) := fun m => by
    rw [← tsum_mul_right]; congr 1; ext k; ring
  simp_rw [h1]
  have hsum : Summable (fun q : ℤ × ℤ => c q.2 * (d (q.1 - q.2) * e (n - q.1))) := by
    refine Summable.of_norm ?_
    let φ : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q => (q.2, q.1 - q.2)
        invFun := fun q => (q.1 + q.2, q.1)
        left_inv := fun q => by ext <;> simp
        right_inv := fun q => by ext <;> simp }
    have hbd : Summable (fun q : ℤ × ℤ => ‖c q.2‖ * ‖d (q.1 - q.2)‖ * ‖e‖) :=
      ((φ.summable_iff (f := fun q : ℤ × ℤ => ‖c q.1‖ * ‖d q.2‖)).mpr (summable_conv_pair c d)).mul_right ‖e‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hbd
    simp only [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_apply_le e (n - q.1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hswap := Summable.tsum_comm (f := fun m k : ℤ => c k * (d (m - k) * e (n - m))) hsum
  refine hswap.symm.trans (tsum_congr fun k => ?_)
  rw [← tsum_mul_left]
  have hshift := (Equiv.subRight k).tsum_eq (fun j : ℤ => c k * (d j * e (n - k - j)))
  rw [← hshift]
  refine tsum_congr fun j => ?_
  simp only [Equiv.subRight_apply]; rw [show n - k - (j - k) = n - j by ring]

@[simp] theorem delta_zero_conv (c : WienerSeq) : conv oneSeq c = c := by
  ext n; rw [conv_apply]
  have heq : (fun k : ℤ => oneSeq k * c (n - k)) = fun k => if k = 0 then c n else 0 := by
    ext k; by_cases hk : k = 0 <;> simp [oneSeq, hk]
  rw [heq, tsum_ite_eq]

@[simp] theorem conv_delta_zero (c : WienerSeq) : conv c oneSeq = c := by
  rw [conv_comm, delta_zero_conv]

theorem conv_delta (m n : ℤ) : conv (delta m) (delta n) = delta (m + n) := by
  ext k; rw [conv_apply]
  have heq : (fun j : ℤ => delta m j * delta n (k - j)) =
      fun j => if j = m then (if k = m + n then 1 else 0) else 0 := by
    ext j; by_cases hj : j = m
    · rw [hj]; simp only [delta_apply, ↓reduceIte, one_mul]
      by_cases hk : k = m + n
      · simp [hk]
      · have hne : k - m ≠ n := fun h => hk (by omega)
        simp [hk, hne]
    · simp [delta_apply, hj]
  rw [heq, tsum_ite_eq, delta_apply]

@[simp] theorem zero_conv (c : WienerSeq) : conv 0 c = 0 := by
  ext n; simp [conv_apply]

@[simp] theorem conv_zero (c : WienerSeq) : conv c 0 = 0 := by
  ext n; simp [conv_apply]

theorem add_conv (c₁ c₂ d : WienerSeq) : conv (c₁ + c₂) d = conv c₁ d + conv c₂ d := by
  ext n; simp only [conv_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  exact Summable.tsum_add (Summable.of_norm (summable_conv_row c₁ d n))
    (Summable.of_norm (summable_conv_row c₂ d n))

theorem conv_add (c d₁ d₂ : WienerSeq) : conv c (d₁ + d₂) = conv c d₁ + conv c d₂ := by
  rw [conv_comm, add_conv, conv_comm d₁, conv_comm d₂]

theorem neg_conv (c d : WienerSeq) : conv (-c) d = -conv c d := by
  ext n; simp [conv_apply, tsum_neg]

theorem conv_neg (c d : WienerSeq) : conv c (-d) = -conv c d := by
  rw [conv_comm, neg_conv, conv_comm]

theorem sub_conv (c₁ c₂ d : WienerSeq) : conv (c₁ - c₂) d = conv c₁ d - conv c₂ d := by
  rw [sub_eq_add_neg, add_conv, neg_conv, ← sub_eq_add_neg]

theorem conv_sub (c d₁ d₂ : WienerSeq) : conv c (d₁ - d₂) = conv c d₁ - conv c d₂ := by
  rw [sub_eq_add_neg, conv_add, conv_neg, ← sub_eq_add_neg]

theorem smul_conv (a : ℂ) (c d : WienerSeq) : conv (a • c) d = a • conv c d := by
  ext n; simp only [conv_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

theorem conv_smul (a : ℂ) (c d : WienerSeq) : conv c (a • d) = a • conv c d := by
  rw [conv_comm, smul_conv, conv_comm]

/-- Natural powers under convolution. -/
def convPow (c : WienerSeq) : ℕ → WienerSeq
  | 0 => oneSeq
  | n + 1 => conv (convPow c n) c

theorem norm_convPow_le (c : WienerSeq) : ∀ n : ℕ, ‖convPow c n‖ ≤ ‖c‖ ^ n
  | 0 => by simp [convPow, norm_oneSeq]
  | n + 1 => by
      simp only [convPow, pow_succ]
      exact (norm_conv_le _ _).trans (mul_le_mul_of_nonneg_right (norm_convPow_le c n) (norm_nonneg c))

theorem conv_tsum_left {ι : Type*} (f : ι → WienerSeq) (hf : Summable (fun i => ‖f i‖))
    (d : WienerSeq) : conv (∑' i, f i) d = ∑' i, conv (f i) d := by
  let L : WienerSeq →L[ℂ] WienerSeq :=
    LinearMap.mkContinuous
      { toFun := fun c => conv c d
        map_add' := fun a b => add_conv a b d
        map_smul' := fun a c => smul_conv a c d }
      ‖d‖ (fun c => by rw [mul_comm]; exact norm_conv_le c d)
  have hs : Summable f := Summable.of_norm hf
  exact L.map_tsum hs

theorem conv_tsum_right {ι : Type*} (c : WienerSeq) (f : ι → WienerSeq)
    (hf : Summable (fun i => ‖f i‖)) : conv c (∑' i, f i) = ∑' i, conv c (f i) := by
  rw [conv_comm, conv_tsum_left f hf c]
  exact tsum_congr fun i => conv_comm (f i) c

/-! ### 2. Real sequences and projections `P_+`, `P_-`, `P_>`, `P_≤` -/

/-- Real Wiener sequence: all Laurent coefficients are real. -/
def IsReal (c : WienerSeq) : Prop := ∀ k : ℤ, (c k).im = 0

theorem isClosed_isReal : IsClosed {c : WienerSeq | IsReal c} := by
  have heq : {c : WienerSeq | IsReal c} = ⋂ k : ℤ, {c : WienerSeq | (c k).im = 0} := by
    ext c; simp [IsReal]
  rw [heq]
  refine isClosed_iInter fun k => isClosed_eq ?_ continuous_const
  exact Complex.continuous_im.comp (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℤ => ℂ) 1 k).continuous

theorem IsReal.zero : IsReal 0 := fun _ => by simp
theorem IsReal.oneSeq : IsReal oneSeq := fun k => by
  change (delta 0 k).im = 0; rw [delta_apply]; split_ifs <;> simp
theorem IsReal.delta (n : ℤ) : IsReal (delta n) := fun k => by by_cases hk : k = n <;> simp [hk]
theorem IsReal.add {c d : WienerSeq} (hc : IsReal c) (hd : IsReal d) : IsReal (c + d) := fun k => by
  simp [hc k, hd k]
theorem IsReal.sub {c d : WienerSeq} (hc : IsReal c) (hd : IsReal d) : IsReal (c - d) := fun k => by
  simp [hc k, hd k]
theorem IsReal.neg {c : WienerSeq} (hc : IsReal c) : IsReal (-c) := fun k => by simp [hc k]
theorem IsReal.real_smul (a : ℝ) {c : WienerSeq} (hc : IsReal c) : IsReal ((a : ℂ) • c) := fun k => by
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hc k]; ring
theorem IsReal.conv {c d : WienerSeq} (hc : IsReal c) (hd : IsReal d) : IsReal (conv c d) := fun n => by
  rw [conv_apply]
  have heq : (fun k : ℤ => c k * d (n - k)) = fun k => (((c k).re * (d (n - k)).re : ℝ) : ℂ) := by
    ext k; apply Complex.ext <;> simp [hc k, hd (n - k)]
  rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_im]

/-- Projection onto any subset `S : Set ℤ` of frequencies. -/
def projSet (S : Set ℤ) (c : WienerSeq) : WienerSeq := by
  classical
  exact mkSeq (fun k => if k ∈ S then c k else 0) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_norm c)
    split_ifs <;> simp)

theorem projSet_apply (S : Set ℤ) (c : WienerSeq) (k : ℤ) [Decidable (k ∈ S)] :
    projSet S c k = if k ∈ S then c k else 0 := by
  unfold projSet; simp only [mkSeq_apply]; by_cases h : k ∈ S <;> simp [h]

theorem norm_projSet_le (S : Set ℤ) (c : WienerSeq) : ‖projSet S c‖ ≤ ‖c‖ := by
  classical
  rw [norm_eq_tsum, norm_eq_tsum]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_norm _) (summable_norm _)
  rw [projSet_apply]; split_ifs <;> simp

theorem projSet_add (S : Set ℤ) (c d : WienerSeq) :
    projSet S (c + d) = projSet S c + projSet S d := by
  classical ext k; simp only [projSet_apply, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp

theorem projSet_sub (S : Set ℤ) (c d : WienerSeq) :
    projSet S (c - d) = projSet S c - projSet S d := by
  classical ext k; simp only [projSet_apply, lp.coeFn_sub, Pi.sub_apply]; split_ifs <;> simp

theorem projSet_smul (S : Set ℤ) (a : ℂ) (c : WienerSeq) :
    projSet S (a • c) = a • projSet S c := by
  classical ext k; simp only [projSet_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem projSet_zero (S : Set ℤ) : projSet S 0 = 0 := by
  classical ext k; simp [projSet_apply]

theorem IsReal.projSet (S : Set ℤ) {c : WienerSeq} (hc : IsReal c) : IsReal (projSet S c) := fun k => by
  classical rw [projSet_apply]; split_ifs <;> simp [hc k]

abbrev projNonneg : WienerSeq → WienerSeq := projSet {k | 0 ≤ k}
abbrev projNeg : WienerSeq → WienerSeq := projSet {k | k < 0}
abbrev projPos : WienerSeq → WienerSeq := projSet {k | 0 < k}
abbrev projNonpos : WienerSeq → WienerSeq := projSet {k | k ≤ 0}

theorem projNonneg_add_projNeg (c : WienerSeq) : projNonneg c + projNeg c = c := by
  ext k; simp only [lp.coeFn_add, Pi.add_apply, projNonneg, projNeg, projSet_apply, mem_ofPred_eq]
  by_cases h : 0 ≤ k
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem projPos_add_projNonpos (c : WienerSeq) : projPos c + projNonpos c = c := by
  ext k; simp only [lp.coeFn_add, Pi.add_apply, projPos, projNonpos, projSet_apply, mem_ofPred_eq]
  by_cases h : 0 < k
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem projNonneg_conv_of_nonneg {c d : WienerSeq} (hc : projNeg c = 0) (hd : projNeg d = 0) :
    projNeg (conv c d) = 0 := by
  ext n; simp only [projNeg, projSet_apply, mem_ofPred_eq, lp.coeFn_zero, Pi.zero_apply]
  split_ifs with hn
  · rw [conv_apply]
    have hz : ∀ k : ℤ, c k * d (n - k) = 0 := fun k => by
      by_cases hk : k < 0
      · have hck : c k = 0 := by
          have := congrArg (fun x : WienerSeq => x k) hc
          simpa [projNeg, projSet_apply, hk] using this
        simp [hck]
      · have hnk : n - k < 0 := by omega
        have hdn : d (n - k) = 0 := by
          have := congrArg (fun x : WienerSeq => x (n - k)) hd
          simpa [projNeg, projSet_apply, hnk] using this
        simp [hdn]
    simp [hz]
  · rfl

theorem projNonneg_eq_self_of_projNeg_zero {c : WienerSeq} (hc : projNeg c = 0) :
    projNonneg c = c := by
  have := projNonneg_add_projNeg c; rwa [hc, add_zero] at this

theorem projNeg_projNonneg (c : WienerSeq) : projNeg (projNonneg c) = 0 := by
  ext k; simp only [projNeg, projNonneg, projSet_apply, mem_ofPred_eq, lp.coeFn_zero, Pi.zero_apply]
  split_ifs <;> try rfl
  omega

theorem projNonneg_projNeg (c : WienerSeq) : projNonneg (projNeg c) = 0 := by
  ext k; simp only [projNeg, projNonneg, projSet_apply, mem_ofPred_eq, lp.coeFn_zero, Pi.zero_apply]
  split_ifs <;> try rfl
  omega

theorem isClosed_nonneg : IsClosed {c : WienerSeq | projNeg c = 0} := by
  let L : WienerSeq →L[ℂ] WienerSeq :=
    LinearMap.mkContinuous
      { toFun := projNeg
        map_add' := projSet_add _
        map_smul' := fun a c => by rw [RingHom.id_apply]; exact projSet_smul _ a c }
      1 (fun c => by rw [one_mul]; exact norm_projSet_le _ c)
  exact isClosed_eq L.continuous continuous_const

/-! ### 3. Evaluation `evalA r c z` and holomorphy of `P_+`, `P_-` -/

/-- Evaluation of `c ∈ WienerSeq` as a Laurent series on `|z| = r`: `∑' k, c k * (z / r) ^ k`. -/
def evalA (r : ℝ) (c : WienerSeq) (z : ℂ) : ℂ :=
  ∑' k : ℤ, c k * (z / (r : ℂ)) ^ k

theorem norm_evalA_le {r : ℝ} (hr : 0 < r) (c : WienerSeq) {z : ℂ} (hz : ‖z‖ = r) :
    ‖evalA r c z‖ ≤ ‖c‖ := by
  rw [evalA, norm_eq_tsum]
  have h1 : ‖z / (r : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hsum : Summable (fun k : ℤ => ‖c k * (z / (r : ℂ)) ^ k‖) := by
    simpa only [norm_mul, norm_zpow, h1, one_zpow, mul_one] using summable_norm c
  exact (norm_tsum_le_tsum_norm hsum).trans_eq (by
    simp only [norm_mul, norm_zpow, h1, one_zpow, mul_one])

theorem evalA_add (r : ℝ) (c d : WienerSeq) {z : ℂ} (hz : ‖z‖ = r) (hr : 0 < r) :
    evalA r (c + d) z = evalA r c z + evalA r d z := by
  have h1 : ‖z / (r : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hs : ∀ x : WienerSeq, Summable (fun k : ℤ => x k * (z / (r : ℂ)) ^ k) := fun x =>
    Summable.of_norm (by simpa only [norm_mul, norm_zpow, h1, one_zpow, mul_one] using summable_norm x)
  simp only [evalA, lp.coeFn_add, Pi.add_apply, add_mul]
  exact Summable.tsum_add (hs c) (hs d)

theorem evalA_sub (r : ℝ) (c d : WienerSeq) {z : ℂ} (hz : ‖z‖ = r) (hr : 0 < r) :
    evalA r (c - d) z = evalA r c z - evalA r d z := by
  have h1 : ‖z / (r : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hs : ∀ x : WienerSeq, Summable (fun k : ℤ => x k * (z / (r : ℂ)) ^ k) := fun x =>
    Summable.of_norm (by simpa only [norm_mul, norm_zpow, h1, one_zpow, mul_one] using summable_norm x)
  simp only [evalA, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  exact Summable.tsum_sub (hs c) (hs d)

theorem evalA_smul (r : ℝ) (a : ℂ) (c : WienerSeq) (z : ℂ) :
    evalA r (a • c) z = a * evalA r c z := by
  simp only [evalA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

theorem evalA_delta (r : ℝ) (n : ℤ) (z : ℂ) : evalA r (delta n) z = (z / (r : ℂ)) ^ n := by
  rw [evalA]
  have heq : (fun k : ℤ => delta n k * (z / (r : ℂ)) ^ k) =
      fun k => if k = n then (z / (r : ℂ)) ^ n else 0 := by
    ext k; by_cases hk : k = n <;> simp [hk]
  rw [heq, tsum_ite_eq]

theorem evalA_oneSeq (r : ℝ) (z : ℂ) : evalA r oneSeq z = 1 := by
  simp [oneSeq, evalA_delta]

theorem evalA_conv {r : ℝ} (hr : 0 < r) (c d : WienerSeq) {z : ℂ} (hz : ‖z‖ = r) :
    evalA r (conv c d) z = evalA r c z * evalA r d z := by
  let u : ℂ := z / (r : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  simp only [evalA, conv_apply]
  have h1 : ∀ n : ℤ, (∑' k : ℤ, c k * d (n - k)) * u ^ n = ∑' k : ℤ, (c k * u ^ k) * (d (n - k) * u ^ (n - k)) := by
    intro n; rw [← tsum_mul_right]; congr 1; ext k
    rw [show u ^ n = u ^ k * u ^ (n - k) by rw [← zpow_add₀ hu_ne, add_sub_cancel]]; ring
  simp_rw [show z / (r : ℂ) = u from rfl, h1]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hsum_base : Summable (fun q : ℤ × ℤ => (c q.1 * u ^ q.1) * (d q.2 * u ^ q.2)) :=
    Summable.of_norm (by
      simpa only [norm_mul, norm_zpow, hu, one_zpow, mul_one] using summable_conv_pair c d)
  have hsum_e : Summable (fun q : ℤ × ℤ => (c q.2 * u ^ q.2) * (d (q.1 - q.2) * u ^ (q.1 - q.2))) :=
    (e.summable_iff (f := fun q : ℤ × ℤ => (c q.1 * u ^ q.1) * (d q.2 * u ^ q.2))).mpr hsum_base
  calc ∑' n : ℤ, ∑' k : ℤ, (c k * u ^ k) * (d (n - k) * u ^ (n - k))
      = ∑' q : ℤ × ℤ, (c q.2 * u ^ q.2) * (d (q.1 - q.2) * u ^ (q.1 - q.2)) := hsum_e.tsum_prod.symm
    _ = ∑' q : ℤ × ℤ, (c q.1 * u ^ q.1) * (d q.2 * u ^ q.2) :=
        e.tsum_eq (fun q : ℤ × ℤ => (c q.1 * u ^ q.1) * (d q.2 * u ^ q.2))
    _ = (∑' k : ℤ, c k * u ^ k) * (∑' m : ℤ, d m * u ^ m) :=
        (tsum_mul_tsum_of_summable_norm
          (f := fun k : ℤ => c k * u ^ k) (g := fun m : ℤ => d m * u ^ m)
          (by simpa only [norm_mul, norm_zpow, hu, one_zpow, mul_one] using summable_norm c)
          (by simpa only [norm_mul, norm_zpow, hu, one_zpow, mul_one] using summable_norm d)).symm

theorem evalA_conj_of_isReal {r : ℝ} {c : WienerSeq} (hc : IsReal c) (z : ℂ) :
    evalA r c (conj z) = conj (evalA r c z) := by
  simp only [evalA]
  rw [Complex.conj_tsum]
  congr 1; ext k
  rw [map_mul, map_zpow₀, map_div₀, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hc k)]

theorem evalA_continuousOn_sphere {r : ℝ} (hr : 0 < r) (c : WienerSeq) :
    ContinuousOn (evalA r c) (sphere 0 r) := by
  refine continuousOn_tsum (fun k => ?_) (summable_norm c) (fun k z hz => ?_)
  · refine (continuousOn_const.mul (ContinuousOn.zpow₀
      (continuousOn_id.div_const (r : ℂ)) k fun z hz => ?_))
    left; exact div_ne_zero (norm_ne_zero_iff.mp (by change ‖z‖ ≠ 0; rw [mem_sphere_zero_iff_norm.mp hz]; exact hr.ne'))
      (Complex.ofReal_ne_zero.mpr hr.ne')
  · rw [norm_mul, norm_zpow, norm_div, mem_sphere_zero_iff_norm.mp hz,
      Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne', one_zpow, mul_one]

/-- Holomorphy of an absolutely convergent power series `∑' n, a n * (z / r)^n` on `ball 0 r`. -/
theorem differentiableOn_powerSeries {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ => ‖a n‖)) :
    DifferentiableOn ℂ (fun z => ∑' n : ℕ, a n * (z / (r : ℂ)) ^ n) (ball 0 r) := by
  intro z hz
  let s := (‖z‖ + r) / 2
  have hs_lt : s < r := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
  have hs_gt : ‖z‖ < s := by dsimp only [s]; linarith [mem_ball_zero_iff.mp hz]
  have hs_pos : 0 < s := (norm_nonneg z).trans_lt hs_gt
  have hq : s / r < 1 := (div_lt_one hr).mpr hs_lt
  have hq0 : 0 ≤ s / r := div_nonneg hs_pos.le hr.le
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (s / r) ^ (n - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (s / r) ^ n) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq
    have h2 : Tendsto (fun n : ℕ => (s / r) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
    have hsum_lim : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * (s / r) ^ (n - 1) + (s / r) ^ (n - 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        (h1.comp (tendsto_sub_atTop_nat 1)).add (h2.comp (tendsto_sub_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith [pow_nonneg hq0 (n - 1)]
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  have hu : Summable (fun n : ℕ => ‖a n‖ * ((n : ℝ) * (s / r) ^ (n - 1) * r⁻¹)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n =>
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((hM ⟨n, rfl⟩).trans (le_max_left _ _)) (inv_nonneg.mpr hr.le))
        (norm_nonneg _))
      (hsum.mul_right (max M 0 * r⁻¹))
  have hsum_z : Summable (fun n : ℕ => a n * (z / (r : ℂ)) ^ n) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one hr).mpr (mem_ball_zero_iff.mp hz).le))) hsum)
  have hd : HasDerivAt (fun w : ℂ => ∑' n : ℕ, a n * (w / (r : ℂ)) ^ n)
      (∑' n : ℕ, a n * ((n : ℂ) * (z / (r : ℂ)) ^ (n - 1) * (r : ℂ)⁻¹)) z :=
    hasDerivAt_tsum_of_isPreconnected
      (g := fun n (w : ℂ) => a n * (w / (r : ℂ)) ^ n)
      (g' := fun n (w : ℂ) => a n * ((n : ℂ) * (w / (r : ℂ)) ^ (n - 1) * (r : ℂ)⁻¹))
      hu isOpen_ball (convex_ball 0 s).isPreconnected
      (fun n w _ => by
        have h := ((hasDerivAt_pow n (w / (r : ℂ))).comp w ((hasDerivAt_id w).div_const (r : ℂ))).const_mul (a n)
        exact by convert h using 1 <;> simp [one_div, id_eq])
      (fun n w hw => by
        simp only [norm_mul, norm_pow, norm_div, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (mem_ball_zero_iff.mp hw).le hr.le) _)
              (Nat.cast_nonneg n))
            (by positivity))
          (norm_nonneg _))
      (mem_ball_zero_iff.mpr hs_gt) hsum_z (mem_ball_zero_iff.mpr hs_gt)
  exact hd.differentiableAt.differentiableWithinAt

/-- Positive-frequency part `evalA r (projNonneg c)` is holomorphic on `ball 0 r` and continuous on `closedBall 0 r`. -/
theorem evalA_projNonneg_spec {r : ℝ} (hr : 0 < r) (c : WienerSeq) :
    ContinuousOn (evalA r (projNonneg c)) (closedBall 0 r) ∧
    DifferentiableOn ℂ (evalA r (projNonneg c)) (ball 0 r) ∧
    ∀ z ∈ closedBall 0 r, ‖evalA r (projNonneg c) z‖ ≤ ‖projNonneg c‖ := by
  have hsum_nat : Summable (fun n : ℕ => ‖c n‖) :=
    (summable_norm c).comp_injective Int.ofNat_injective
  have hbd : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) r, ‖c n * (z / (r : ℂ)) ^ n‖ ≤ ‖c n‖ := fun n z hz => by
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hle1 : ‖z‖ / r ≤ 1 := (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hz)
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hle1)
  have heq : ∀ z ∈ closedBall (0 : ℂ) r, evalA r (projNonneg c) z = ∑' n : ℕ, c n * (z / (r : ℂ)) ^ n :=
    fun z hz => by
      rw [evalA]
      have hs_pos : Summable (fun n : ℕ => projNonneg c (n : ℤ) * (z / (r : ℂ)) ^ (n : ℤ)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          simpa only [projNonneg, projSet_apply, mem_ofPred_eq, Int.natCast_nonneg, ↓reduceIte,
            zpow_natCast] using hbd n z hz) hsum_nat)
      have hs_neg : Summable (fun n : ℕ => projNonneg c (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) := by
        have hz : (fun n : ℕ => projNonneg c (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) = fun _ => 0 := by
          ext n; simp only [projNonneg, projSet_apply, mem_ofPred_eq, show ¬(0 ≤ -((n : ℤ) + 1)) by omega,
            ↓reduceIte, zero_mul]
        rw [hz]; exact summable_zero
      rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg]
      have hneg0 : (∑' n : ℕ, projNonneg c (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) = 0 := by
        refine (tsum_congr fun n => ?_).trans tsum_zero
        simp only [projNonneg, projSet_apply, mem_ofPred_eq, show ¬(0 ≤ -((n : ℤ) + 1)) by omega,
          ↓reduceIte, zero_mul]
      rw [hneg0, add_zero]
      refine tsum_congr fun n => ?_
      simp only [projNonneg, projSet_apply, mem_ofPred_eq, Int.natCast_nonneg, ↓reduceIte, zpow_natCast]
  have hcont : ContinuousOn (evalA r (projNonneg c)) (closedBall 0 r) :=
    (continuousOn_tsum (fun n => (continuous_const.mul ((continuous_id.div_const _).pow n)).continuousOn)
      hsum_nat hbd).congr heq
  have hdiff : DifferentiableOn ℂ (evalA r (projNonneg c)) (ball 0 r) := by
    refine DifferentiableOn.congr ?_ (fun z hz => heq z (ball_subset_closedBall hz))
    exact differentiableOn_powerSeries hr hsum_nat
  have hnorm_bd : ∀ z ∈ closedBall (0 : ℂ) r, ‖evalA r (projNonneg c) z‖ ≤ ‖projNonneg c‖ := fun z hz => by
    rw [evalA, norm_eq_tsum]
    have hsum : Summable (fun k : ℤ => ‖projNonneg c k * (z / (r : ℂ)) ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_norm (projNonneg c))
      simp only [projNonneg, projSet_apply, mem_ofPred_eq]
      split_ifs with hk
      · rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        have hk0 : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
        rw [hk0, zpow_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (by positivity) ((div_le_one hr).mpr (mem_closedBall_zero_iff.mp hz)))
      · simp
    refine (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum (fun k => ?_) hsum (summable_norm _))
    simp only [projNonneg, projSet_apply, mem_ofPred_eq]
    split_ifs with hk
    · rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hk0 : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      rw [hk0, zpow_natCast]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one hr).mpr (mem_closedBall_zero_iff.mp hz)))
    · simp
  exact ⟨hcont, hdiff, hnorm_bd⟩

/-- Negative-frequency part `evalA r (projNeg c)` is holomorphic on `{z | r < ‖z‖}`,
continuous on `{z | r ≤ ‖z‖}`, bounded by `‖projNeg c‖`, and tends to `0` as `‖z‖ → ∞`. -/
theorem evalA_projNeg_spec {r : ℝ} (hr : 0 < r) (c : WienerSeq) :
    ContinuousOn (evalA r (projNeg c)) {z : ℂ | r ≤ ‖z‖} ∧
    DifferentiableOn ℂ (evalA r (projNeg c)) {z : ℂ | r < ‖z‖} ∧
    (∀ z : ℂ, r ≤ ‖z‖ → ‖evalA r (projNeg c) z‖ ≤ ‖projNeg c‖) := by
  let flip : WienerSeq := mkSeq (fun k => if 0 < k then c (-k) else 0) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_norm c).comp_injective neg_injective)
    split_ifs <;> simp)
  have hflip_neg : projNeg flip = 0 := by
    ext k; simp only [projNeg, projSet_apply, mem_ofPred_eq, flip, mkSeq_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs <;> try rfl
    omega
  have hflip_eq : ∀ z : ℂ, z ≠ 0 → evalA r (projNeg c) z = evalA (1 / r) (projNonneg flip) z⁻¹ := by
    intro z hz; rw [projNonneg_eq_self_of_projNeg_zero hflip_neg, evalA, evalA]
    have heq := Equiv.neg ℤ |>.tsum_eq (fun k : ℤ => projNeg c k * (z / (r : ℂ)) ^ k)
    rw [← heq]; congr 1; ext k
    have hinv : z⁻¹ / ((1 / r : ℝ) : ℂ) = (z / (r : ℂ))⁻¹ := by
      push_cast; field_simp [hz, Complex.ofReal_ne_zero.mpr hr.ne']
    simp only [Equiv.neg_apply, flip, mkSeq_apply, projNeg, projSet_apply, mem_ofPred_eq, hinv,
      inv_zpow, zpow_neg]
    by_cases hk : 0 < k
    · simp [hk]
    · simp [hk]
  have hsp := evalA_projNonneg_spec (one_div_pos.mpr hr) flip
  have hnorm_flip : ‖projNonneg flip‖ = ‖projNeg c‖ := by
    rw [projNonneg_eq_self_of_projNeg_zero hflip_neg, norm_eq_tsum, norm_eq_tsum]
    rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => ‖projNeg c k‖)]
    congr 1; ext k
    simp only [Equiv.neg_apply, flip, mkSeq_apply, projNeg, projSet_apply, mem_ofPred_eq]
    by_cases hk : 0 < k
    · simp [hk]
    · simp [hk]
  have hcont : ContinuousOn (evalA r (projNeg c)) {z : ℂ | r ≤ ‖z‖} := by
    refine (hsp.1.comp (continuousOn_inv₀.mono (show {z : ℂ | r ≤ ‖z‖} ⊆ {0}ᶜ from
        fun z hz => norm_pos_iff.mp (hr.trans_le hz))) fun z (hz : r ≤ ‖z‖) => ?_).congr
      fun z (hz : r ≤ ‖z‖) => hflip_eq z (norm_pos_iff.mp (hr.trans_le hz))
    rw [mem_closedBall_zero_iff, norm_inv, one_div]
    exact inv_anti₀ hr hz
  have hdiff : DifferentiableOn ℂ (evalA r (projNeg c)) {z : ℂ | r < ‖z‖} := by
    refine (hsp.2.1.comp (differentiableOn_inv.mono (show {z : ℂ | r < ‖z‖} ⊆ {0}ᶜ from
        fun z hz => norm_pos_iff.mp (hr.trans hz))) fun z (hz : r < ‖z‖) => ?_).congr
      fun z (hz : r < ‖z‖) => hflip_eq z (norm_pos_iff.mp (hr.trans hz))
    rw [mem_ball_zero_iff, norm_inv, one_div]
    exact inv_strictAnti₀ hr hz
  have hbd : ∀ z : ℂ, r ≤ ‖z‖ → ‖evalA r (projNeg c) z‖ ≤ ‖projNeg c‖ := fun z hz => by
    rw [hflip_eq z (norm_pos_iff.mp (hr.trans_le hz)), ← hnorm_flip]
    exact hsp.2.2 z⁻¹ (by rw [mem_closedBall_zero_iff, norm_inv, one_div]; exact inv_anti₀ hr hz)
  exact ⟨hcont, hdiff, hbd⟩

/-! ### 4. Annulus Cauchy theory, Laurent expansion, and circle gluing -/

/-- If `h` is holomorphic on the open annulus `r₁ < ‖w‖ < r₂`, then `∮_{|w|=ρ} h(w) dw`
is independent of `ρ ∈ (r₁, r₂)`. -/
theorem circleIntegral_eq_of_annulus {r₁ r₂ s₁ s₂ : ℝ} {h : ℂ → ℂ}
    (hr₁ : 0 ≤ r₁) (hs₁ : r₁ < s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ < r₂)
    (hh : DifferentiableOn ℂ h {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) :
    (∮ w in C(0, s₁), h w) = ∮ w in C(0, s₂), h w := by
  have hopen : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have han : AnalyticOnNhd ℂ h {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := hh.analyticOnNhd hopen
  have hdh_cont : ContinuousOn (deriv h) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (han.deriv).continuousOn
  let F : ℝ → ℝ → ℂ := fun ρ θ => deriv (circleMap 0 ρ) θ • h (circleMap 0 ρ θ)
  have hF_eq : ∀ ρ θ : ℝ, F ρ θ = (ρ : ℂ) * I * exp ((θ : ℂ) * I) * h ((ρ : ℂ) * exp ((θ : ℂ) * I)) :=
    fun ρ θ => by
      dsimp only [F]; rw [deriv_circleMap, smul_eq_mul]; simp only [circleMap, zero_add]; ring
  have hconst_der : ∀ ρ ∈ Ioo r₁ r₂, HasDerivAt (fun t => ∮ w in C(0, t), h w) 0 ρ := by
    intro ρ hρ
    let δ := min (ρ - r₁) (r₂ - ρ) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hρ.1) (sub_pos.mpr hρ.2))
    let a := ρ - δ; let b := ρ + δ
    have ha : r₁ < a := by dsimp only [a, δ]; linarith [hρ.1, hρ.2, min_le_left (ρ - r₁) (r₂ - ρ)]
    have hb : b < r₂ := by dsimp only [b, δ]; linarith [hρ.1, hρ.2, min_le_right (ρ - r₁) (r₂ - ρ)]
    have ha_pos : 0 < a := hr₁.trans_lt ha
    let K : Set ℂ := {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}
    have hK_sub : K ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hh.continuousOn.mono hK_sub)
    obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hdh_cont.mono hK_sub)
    let M : ℝ := max M₁ 0 + max b 0 * max M₂ 0
    let F' : ℝ → ℝ → ℂ := fun t θ =>
      I * exp ((θ : ℂ) * I) * (h (circleMap 0 t θ) + (t : ℂ) * exp ((θ : ℂ) * I) * deriv h (circleMap 0 t θ))
    have hmem_K : ∀ t ∈ ball ρ δ, ∀ θ : ℝ, circleMap 0 t θ ∈ K := fun t ht θ => by
      have ht' : |t - ρ| < δ := by simpa [mem_ball, Real.dist_eq] using ht
      have hta : a ≤ t := by dsimp only [a]; linarith [(abs_lt.mp ht').1]
      have htb : t ≤ b := by dsimp only [b]; linarith [(abs_lt.mp ht').2]
      have hnorm : ‖circleMap 0 t θ‖ = t := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_pos.le.trans hta),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by linarith [hnorm], by linarith [hnorm]⟩
    have hhd : ∀ t ∈ ball ρ δ, ∀ θ : ℝ, HasDerivAt (fun s => F s θ) (F' t θ) t := fun t ht θ => by
      have hmem : circleMap 0 t θ ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := hK_sub (hmem_K t ht θ)
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I * exp ((θ : ℂ) * I)) (I * exp ((θ : ℂ) * I)) t := by
        simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).mul_const (exp ((θ : ℂ) * I))
      have h2 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (exp ((θ : ℂ) * I)) t := by
        simpa [circleMap_zero, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (exp ((θ : ℂ) * I))
      have h3 : HasDerivAt (fun s : ℝ => h (circleMap 0 s θ)) (deriv h (circleMap 0 t θ) * exp ((θ : ℂ) * I)) t := by
        have hs := (hh.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt.scomp t h2
        rw [smul_eq_mul, mul_comm] at hs
        exact hs
      have hmul := h1.mul h3
      have hFeq : (fun s : ℝ => F s θ) = fun s : ℝ => ((s : ℂ) * I * exp ((θ : ℂ) * I)) * h (circleMap 0 s θ) :=
        funext fun s => by rw [hF_eq, circleMap_zero]
      rw [hFeq]
      convert hmul using 1
      dsimp only [F']; simp only [circleMap_zero]; ring
    have hF_meas : ∀ᶠ t in 𝓝 ρ, AEStronglyMeasurable (F t) (MeasureTheory.volume.restrict (uIoc 0 (2 * Real.pi))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
      refine Continuous.aestronglyMeasurable ?_
      have hc : Continuous (fun θ : ℝ => h (circleMap 0 t θ)) :=
        (hh.continuousOn.mono hK_sub).comp_continuous (continuous_circleMap 0 t) (fun θ => hmem_K t ht θ)
      have hmul : Continuous (fun θ : ℝ => ((t : ℂ) * I * exp ((θ : ℂ) * I)) * h (circleMap 0 t θ)) :=
        (by fun_prop : Continuous fun θ : ℝ => (t : ℂ) * I * exp ((θ : ℂ) * I)).mul hc
      exact hmul.congr fun θ => by rw [hF_eq, circleMap_zero]
    have hF_int : IntervalIntegrable (F ρ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by
        have hc : Continuous (fun θ : ℝ => h (circleMap 0 ρ θ)) :=
          (hh.continuousOn.mono hK_sub).comp_continuous (continuous_circleMap 0 ρ)
            (fun θ => hmem_K ρ (mem_ball_self hδ) θ)
        have hmul : Continuous (fun θ : ℝ => ((ρ : ℂ) * I * exp ((θ : ℂ) * I)) * h (circleMap 0 ρ θ)) :=
          (by fun_prop : Continuous fun θ : ℝ => (ρ : ℂ) * I * exp ((θ : ℂ) * I)).mul hc
        exact hmul.congr fun θ => by rw [hF_eq, circleMap_zero])
        0 (2 * Real.pi))
    have hF'_meas : AEStronglyMeasurable (F' ρ) (MeasureTheory.volume.restrict (uIoc 0 (2 * Real.pi))) := by
      refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun θ : ℝ => h (circleMap 0 ρ θ)) :=
        (hh.continuousOn.mono hK_sub).comp_continuous (continuous_circleMap 0 ρ)
          (fun θ => hmem_K ρ (mem_ball_self hδ) θ)
      have hc2 : Continuous (fun θ : ℝ => deriv h (circleMap 0 ρ θ)) :=
        (hdh_cont.mono hK_sub).comp_continuous (continuous_circleMap 0 ρ)
          (fun θ => hmem_K ρ (mem_ball_self hδ) θ)
      exact (by fun_prop : Continuous fun θ : ℝ => I * exp ((θ : ℂ) * I)).mul
        (hc1.add ((by fun_prop : Continuous fun θ : ℝ => (ρ : ℂ) * exp ((θ : ℂ) * I)).mul hc2))
    have hbd : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ uIoc 0 (2 * Real.pi) → ∀ t ∈ ball ρ δ, ‖F' t θ‖ ≤ M :=
      Eventually.of_forall fun θ _ t ht => by
        have hK := hmem_K t ht θ
        have ht_nn : 0 ≤ t := ha_pos.le.trans (by
          have : |t - ρ| < δ := by simpa [mem_ball, Real.dist_eq] using ht
          dsimp only [a]; linarith [(abs_lt.mp this).1])
        have ht_le : t ≤ b := by
          have : |t - ρ| < δ := by simpa [mem_ball, Real.dist_eq] using ht
          dsimp only [b]; linarith [(abs_lt.mp this).2]
        dsimp only [F', M]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ((hM₁ _ hK).trans (le_max_left _ _)) ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul (ht_le.trans (le_max_left _ _)) ((hM₂ _ hK).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
    have hstep := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_ball.mem_nhds (mem_ball_self hδ)) hF_meas hF_int hF'_meas hbd
      intervalIntegrable_const (Eventually.of_forall fun θ _ t ht => hhd t ht θ)).2
    -- Show `∫ θ in 0..2π, F' ρ θ = 0` by FTC on `G θ = ρ⁻¹ * circleMap 0 ρ θ * h (circleMap 0 ρ θ)`.
    have hρ_pos : 0 < ρ := hr₁.trans_lt hρ.1
    let G : ℝ → ℂ := fun θ => ((ρ : ℂ)⁻¹ * circleMap 0 ρ θ) * h (circleMap 0 ρ θ)
    have hG_der : ∀ θ ∈ uIcc 0 (2 * Real.pi), HasDerivAt G (F' ρ θ) θ := fun θ _ => by
      have hmem : circleMap 0 ρ θ ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
        hK_sub (hmem_K ρ (mem_ball_self hδ) θ)
      have hcm : HasDerivAt (circleMap 0 ρ) (I * circleMap 0 ρ θ) θ := by
        simpa [circleMap_zero, mul_comm, mul_assoc] using hasDerivAt_circleMap 0 ρ θ
      have hh_d : HasDerivAt (fun s => h (circleMap 0 ρ s)) (deriv h (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) θ :=
        (hh.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt.comp θ hcm
      have hmul := (hcm.const_mul (ρ : ℂ)⁻¹).mul hh_d
      convert hmul using 1
      dsimp only [F']
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
      simp only [circleMap_zero]; field_simp [hρc]
    have hint_F' : IntervalIntegrable (F' ρ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by
        have hc1 : Continuous (fun θ : ℝ => h (circleMap 0 ρ θ)) :=
          (hh.continuousOn.mono hK_sub).comp_continuous (continuous_circleMap 0 ρ)
            (fun θ => hmem_K ρ (mem_ball_self hδ) θ)
        have hc2 : Continuous (fun θ : ℝ => deriv h (circleMap 0 ρ θ)) :=
          (hdh_cont.mono hK_sub).comp_continuous (continuous_circleMap 0 ρ)
            (fun θ => hmem_K ρ (mem_ball_self hδ) θ)
        exact (by fun_prop : Continuous fun θ : ℝ => I * exp ((θ : ℂ) * I)).mul
          (hc1.add ((by fun_prop : Continuous fun θ : ℝ => (ρ : ℂ) * exp ((θ : ℂ) * I)).mul hc2)))
        0 (2 * Real.pi))
    have hzero : (∫ θ in (0 : ℝ)..2 * Real.pi, F' ρ θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_der hint_F']
      dsimp only [G]
      have hp : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      rw [hp]; simp
    rw [hzero] at hstep
    exact hstep
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ∮ w in C(0, t), h w) (f' := fun _ => (0 : ℂ))
    (fun t ht => hconst_der t ⟨hs₁.trans_le (uIcc_of_le hs ▸ ht).1, (uIcc_of_le hs ▸ ht).2.trans_lt hs₂⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact (sub_eq_zero.mp hftc.symm).symm

/-- Boundary version of `circleIntegral_eq_of_annulus`: if `h` is continuous on the closed
annulus `s₁ ≤ ‖w‖ ≤ s₂` and holomorphic on the open annulus `s₁ < ‖w‖ < s₂`, the two
boundary integrals agree. -/
theorem circleIntegral_eq_of_annulus_closed {s₁ s₂ : ℝ} {h : ℂ → ℂ}
    (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hc : ContinuousOn h {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂})
    (hh : DifferentiableOn ℂ h {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ < s₂}) :
    (∮ w in C(0, s₁), h w) = ∮ w in C(0, s₂), h w := by
  let g : ℝ → ℂ := fun t => ∮ w in C(0, t), h w
  have hg_cont : ContinuousOn g (Icc s₁ s₂) := by
    have hK_comp : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
      (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (circleMap 0 p.1) p.2 • h (circleMap 0 p.1 p.2))
        (Icc s₁ s₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * I * exp ((p.2 : ℂ) * I))
          (Icc s₁ s₂ ×ˢ Icc 0 (2 * Real.pi)) := by fun_prop
      have hcm_c : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
        simp_rw [circleMap_zero]; fun_prop
      have h2 : ContinuousOn (fun p : ℝ × ℝ => h (circleMap 0 p.1 p.2))
          (Icc s₁ s₂ ×ˢ Icc 0 (2 * Real.pi)) :=
        hc.comp hcm_c.continuousOn fun p hp => by
          have hn : ‖circleMap 0 p.1 p.2‖ = p.1 := by
            rw [circleMap_zero, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hs₁.le.trans hp.1.1), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ⟨by linarith [hn, hp.1.1], by linarith [hn, hp.1.2]⟩
      exact (h1.mul h2).congr fun p _ => by
        simp only [Pi.mul_apply, deriv_circleMap, smul_eq_mul, circleMap_zero]; ring
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * Real.pi + 1)) (by positivity)
    refine ⟨δ, hδ, fun t ht hdt => ?_⟩
    have hint : ∀ s ∈ Icc s₁ s₂,
        IntervalIntegrable (fun θ => deriv (circleMap 0 s) θ • h (circleMap 0 s θ))
          MeasureTheory.volume 0 (2 * Real.pi) := fun s hs' =>
      (Continuous.intervalIntegrable (by
        have h1 : Continuous (fun θ : ℝ => h (circleMap 0 s θ)) :=
          hc.comp_continuous (continuous_circleMap 0 s) fun θ => by
            have hn : ‖circleMap 0 s θ‖ = s := by
              rw [circleMap_zero, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hs₁.le.trans hs'.1), Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨by linarith [hn, hs'.1], by linarith [hn, hs'.2]⟩
        exact ((by fun_prop : Continuous fun θ : ℝ => (s : ℂ) * I * exp ((θ : ℂ) * I)).mul h1).congr
          fun θ => by simp only [Pi.mul_apply, deriv_circleMap, smul_eq_mul, circleMap_zero]; ring) 0 (2 * Real.pi))
    rw [dist_eq_norm]; dsimp only [g, circleIntegral]
    rw [← intervalIntegral.integral_sub (hint t ht) (hint t₀ ht₀)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * Real.pi + 1)) fun θ hθ => by
      have hθ' : θ ∈ Icc 0 (2 * Real.pi) := by
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      exact (le_of_eq (dist_eq_norm _ _).symm).trans (hδ' (t, θ) ⟨ht, hθ'⟩ (t₀, θ) ⟨ht₀, hθ'⟩ (by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdt, by simpa using hδ⟩)).le
    rw [sub_zero, abs_of_pos (by positivity)] at hbd
    have hlt : ε / (2 * Real.pi + 1) * (2 * Real.pi) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hε, Real.pi_pos]
    exact hbd.trans_lt hlt
  let εn : ℕ → ℝ := fun n => (s₂ - s₁) / (2 * (n + 2 : ℝ))
  have hε_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
  have hε_lt : ∀ n, s₁ + εn n < s₂ - εn n := fun n => by
    dsimp only [εn]
    have : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (s₂ - s₁) / (2 * (n + 2 : ℝ)) < (s₂ - s₁) / 2 :=
      div_lt_div_of_pos_left (sub_pos.mpr hs) (by norm_num) (by linarith)
    linarith
  have hε_tend : Tendsto εn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 * (n + 2 : ℝ))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop h1
  have heq_n : ∀ n, g (s₁ + εn n) = g (s₂ - εn n) := fun n =>
    circleIntegral_eq_of_annulus hs₁.le (by linarith [hε_pos n]) (hε_lt n).le (by linarith [hε_pos n]) hh
  have ht1 : Tendsto (fun n => g (s₁ + εn n)) atTop (𝓝 (g s₁)) :=
    (hg_cont.continuousWithinAt (left_mem_Icc.mpr hs.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add hε_tend)
        (Eventually.of_forall fun n => ⟨by linarith [hε_pos n], by linarith [hε_lt n, hε_pos n]⟩))
  have ht2 : Tendsto (fun n => g (s₂ - εn n)) atTop (𝓝 (g s₂)) :=
    (hg_cont.continuousWithinAt (right_mem_Icc.mpr hs.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.sub hε_tend)
        (Eventually.of_forall fun n => ⟨by linarith [hε_lt n, hε_pos n], by linarith [hε_pos n]⟩))
  exact tendsto_nhds_unique ht1 (by simpa only [heq_n] using ht2)

/-- **Annulus Cauchy integral formula**: for `g` holomorphic on `r₁ < ‖w‖ < r₂` and
`r₁ < s₁ < ‖z‖ < s₂ < r₂`, `g z` is the difference of the outer and inner Cauchy integrals. -/
theorem annulus_cauchy_formula {r₁ r₂ s₁ s₂ : ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hr₁ : 0 ≤ r₁) (hs₁ : r₁ < s₁) (hz₁ : s₁ < ‖z‖) (hz₂ : ‖z‖ < s₂) (hs₂ : s₂ < r₂)
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) :
    g z = (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₂), (w - z)⁻¹ • g w) -
          (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₁), (w - z)⁻¹ • g w) := by
  have hopen : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz_mem : z ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := ⟨hs₁.trans hz₁, hz₂.trans hs₂⟩
  have hds_diff : DifferentiableOn ℂ (dslope g z) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    (differentiableOn_dslope (hopen.mem_nhds hz_mem)).mpr hg
  have heq := circleIntegral_eq_of_annulus hr₁ hs₁ (hz₁.trans hz₂).le hs₂ hds_diff
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hs₁_pos : 0 < s₁ := hr₁.trans_lt hs₁
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans (hz₁.trans hz₂)
  have hsplit : ∀ s : ℝ, s = s₁ ∨ s = s₂ →
      (∮ w in C(0, s), dslope g z w) =
      (∮ w in C(0, s), (w - z)⁻¹ • g w) - (∮ w in C(0, s), (w - z)⁻¹ • g z) := by
    intro s hs
    have hne : ∀ w ∈ sphere (0 : ℂ) s, w ≠ z := fun w hw heq' => by
      subst heq'; rw [mem_sphere_zero_iff_norm] at hw
      rcases hs with rfl | rfl <;> linarith
    have hc1 : CircleIntegrable (fun w => (w - z)⁻¹ • g w) 0 s :=
      (((continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.mpr (hne w hw)).smul
        (hg.continuousOn.mono fun w hw => by
          rw [mem_sphere_zero_iff_norm] at hw
          rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩)).circleIntegrable
        (by rcases hs with rfl | rfl <;> linarith)
    have hc2 : CircleIntegrable (fun w => (w - z)⁻¹ • g z) 0 s :=
      (((continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.mpr (hne w hw)).smul
        continuousOn_const).circleIntegrable (by rcases hs with rfl | rfl <;> linarith)
    have hcongr : (∮ w in C(0, s), dslope g z w) =
        ∮ w in C(0, s), ((w - z)⁻¹ • g w - (w - z)⁻¹ • g z) :=
      circleIntegral.integral_congr (by rcases hs with rfl | rfl <;> linarith) fun w hw => by
        rw [dslope_of_ne g (hne w hw), slope_def_field, smul_eq_mul, smul_eq_mul]; ring
    rw [hcongr, circleIntegral.integral_sub hc1 hc2]
  rw [hsplit s₁ (Or.inl rfl), hsplit s₂ (Or.inr rfl)] at heq
  have hin : (∮ w in C(0, s₁), (w - z)⁻¹ • g z) = 0 := by
    have hdiff_in : DifferentiableOn ℂ (fun w => (w - z)⁻¹ • g z) (ball 0 ((s₁ + ‖z‖) / 2)) := fun w hw =>
      (((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr fun h => by
        change w = z at h; rw [h] at hw; linarith [mem_ball_zero_iff.mp hw])).smul_const (g z)).differentiableWithinAt
    have hcl_sub : closedBall (0 : ℂ) s₁ ⊆ ball 0 ((s₁ + ‖z‖) / 2) :=
      closedBall_subset_ball (by linarith)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hs₁_pos.le
      (s := ∅) countable_empty (hdiff_in.continuousOn.mono hcl_sub)
      (fun w hw => hdiff_in.differentiableAt
        (isOpen_ball.mem_nhds (hcl_sub (ball_subset_closedBall hw.1))))
  have hout : (∮ w in C(0, s₂), (w - z)⁻¹ • g z) = (2 * Real.pi * I) * g z := by
    have := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty (mem_ball_zero_iff.mpr hz₂) (f := fun _ : ℂ => g z)
      continuousOn_const (fun w _ => differentiableAt_const (g z))
    simpa [smul_eq_mul] using this
  rw [hin, sub_zero, hout] at heq
  have hsub : (∮ w in C(0, s₂), (w - z)⁻¹ • g w) - (∮ w in C(0, s₁), (w - z)⁻¹ • g w) =
      (2 * Real.pi * I) * g z := by
    linear_combination -heq
  calc g z = (2 * Real.pi * I)⁻¹ * ((2 * Real.pi * I) * g z) := by rw [inv_mul_cancel_left₀ hpi]
    _ = (2 * Real.pi * I)⁻¹ * ((∮ w in C(0, s₂), (w - z)⁻¹ • g w) - (∮ w in C(0, s₁), (w - z)⁻¹ • g w)) := by
        rw [← hsub]
    _ = (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₂), (w - z)⁻¹ • g w) -
        (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₁), (w - z)⁻¹ • g w) := by ring

/-- Rescaled Laurent coefficient `c_k = g_k * r^k` computed on `|w| = r`. -/
def laurentCoeff (r : ℝ) (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), w ^ (-k - 1) * g w) * (r : ℂ) ^ k

theorem norm_circleIntegral_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ M) :
    ‖∮ w in C(0, r), f w‖ ≤ 2 * Real.pi * r * M := by
  unfold circleIntegral
  have hle : ‖∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r) θ • f (circleMap 0 r θ)‖ ≤
      (r * M) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one]
      have hwn : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hwn]
      exact mul_le_mul_of_nonneg_left (hbd _ (mem_sphere_zero_iff_norm.mpr hwn)) hr
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
  linarith

/-- Geometric bounds on the rescaled Laurent coefficients of a bounded holomorphic function on an annulus. -/
theorem laurentCoeff_bounds {r₁ r₂ s₁ s₂ r B : ℝ} {g : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hrs₁ : s₁ < r) (hrs₂ : r < s₂) (hs₂ : s₂ < r₂)
    (_hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hbd : ∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ ≤ s₂ → ‖g w‖ ≤ B) :
    (∀ n : ℕ, ‖laurentCoeff r g n‖ ≤ B * (r / s₂) ^ n) ∧
    (∀ n : ℕ, ‖laurentCoeff r g (-(n : ℤ) - 1)‖ ≤ B * (s₁ / r) ^ (n + 1)) ∧
    Summable (fun k : ℤ => ‖laurentCoeff r g k‖) := by
  have hr_pos : 0 < r := (hr₁.trans hs₁).trans hrs₁
  have hs₁_pos : 0 < s₁ := hr₁.trans hs₁
  have hs₂_pos : 0 < s₂ := hr_pos.trans hrs₂
  have hpi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hcoeff_bd : ∀ (k : ℤ) (s : ℝ), r₁ < s → s < r₂ → s₁ ≤ s → s ≤ s₂ →
      ‖laurentCoeff r g k‖ ≤ B * (r / s) ^ k := fun k s h1 h2 hlo hhi => by
    have hs_pos : 0 < s := hr₁.trans h1
    have hdiff_k : DifferentiableOn ℂ (fun w => w ^ (-k - 1) * g w) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
      (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-k - 1)) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} from
        fun w hw => (hasDerivAt_zpow (-k - 1) w (Or.inl (norm_pos_iff.mp (hr₁.trans hw.1)))).differentiableAt.differentiableWithinAt).mul hg
    have hint_eq : (∮ w in C(0, r), w ^ (-k - 1) * g w) = ∮ w in C(0, s), w ^ (-k - 1) * g w := by
      rcases le_total r s with h | h
      · exact circleIntegral_eq_of_annulus hr₁.le (hs₁.trans hrs₁) h h2 hdiff_k
      · exact (circleIntegral_eq_of_annulus hr₁.le h1 h (hrs₂.trans hs₂) hdiff_k).symm
    dsimp only [laurentCoeff]; rw [hint_eq, norm_mul, norm_mul, hpi_norm, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hci := norm_circleIntegral_le (f := fun w => w ^ (-k - 1) * g w) hs_pos.le (M := s ^ (-k - 1) * B) fun w hw => by
      have hwn : ‖w‖ = s := mem_sphere_zero_iff_norm.mp hw
      rw [norm_mul, norm_zpow, hwn]
      exact mul_le_mul_of_nonneg_left (hbd w (hwn.symm ▸ hlo) (hwn.symm ▸ hhi)) (zpow_nonneg hs_pos.le _)
    calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, s), w ^ (-k - 1) * g w‖ * r ^ k
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * (s ^ (-k - 1) * B)) * r ^ k := by
          apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hr_pos.le k)
          exact mul_le_mul_of_nonneg_left hci (by positivity)
      _ = B * (r / s) ^ k := by
          rw [div_zpow, zpow_sub₀ hs_pos.ne', zpow_one, zpow_neg]
          field_simp [Real.pi_ne_zero, hs_pos.ne', (zpow_pos hs_pos k).ne']
  have hpos : ∀ n : ℕ, ‖laurentCoeff r g n‖ ≤ B * (r / s₂) ^ n := fun n => by
    simpa [zpow_natCast] using hcoeff_bd n s₂ (hs₁.trans (hrs₁.trans hrs₂)) hs₂ (hrs₁.trans hrs₂).le le_rfl
  have hneg : ∀ n : ℕ, ‖laurentCoeff r g (-(n : ℤ) - 1)‖ ≤ B * (s₁ / r) ^ (n + 1) := fun n => by
    have h := hcoeff_bd (-(n : ℤ) - 1) s₁ hs₁ (hrs₁.trans (hrs₂.trans hs₂)) le_rfl (hrs₁.trans hrs₂).le
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, inv_div] at h
    simpa [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] using h
  have hsum_pos : Summable (fun n : ℕ => ‖laurentCoeff r g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos
      ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hs₂_pos.le) ((div_lt_one hs₂_pos).mpr hrs₂)).mul_left B)
  have hsum_neg : Summable (fun n : ℕ => ‖laurentCoeff r g (-(n : ℤ) - 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg
      (((summable_geometric_of_lt_one (div_nonneg hs₁_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hrs₁)).comp_injective
        Nat.succ_injective).mul_left B)
  have hsum : Summable (fun k : ℤ => ‖laurentCoeff r g k‖) :=
    summable_int_of_nat_neg (fun _ => norm_nonneg _) hsum_pos hsum_neg
  exact ⟨hpos, hneg, hsum⟩

/-- The rescaled Laurent series in `WienerSeq` of a function holomorphic on an annulus containing `|z| = r`. -/
def laurentSeq (r : ℝ) (g : ℂ → ℂ) (_hr : 0 < r)
    (h : ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r ∧ r < r₂ ∧
      DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) : WienerSeq := by
  classical
  let r₁ := Classical.choose h
  let h1 := Classical.choose_spec h
  let r₂ := Classical.choose h1
  obtain ⟨hr₁, hr1r, hrr2, hg⟩ := Classical.choose_spec h1
  let s₁ := (r₁ + r) / 2
  let s₂ := (r + r₂) / 2
  have hs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hrs₁ : s₁ < r := by dsimp only [s₁]; linarith
  have hrs₂ : r < s₂ := by dsimp only [s₂]; linarith
  have hs₂ : s₂ < r₂ := by dsimp only [s₂]; linarith
  have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
  have hB_ex := hK.exists_bound_of_continuousOn
    (hg.continuousOn.mono fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩)
  let B := max (Classical.choose hB_ex) 0
  have hbd : ∀ w, s₁ ≤ ‖w‖ → ‖w‖ ≤ s₂ → ‖g w‖ ≤ B := fun w a b =>
    (Classical.choose_spec hB_ex w ⟨a, b⟩).trans (le_max_left _ _)
  exact mkSeq (laurentCoeff r g) (laurentCoeff_bounds hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right _ _) hg hbd).2.2

@[simp] theorem laurentSeq_apply {r : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (h : ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r ∧ r < r₂ ∧
      DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) (k : ℤ) :
    laurentSeq r g hr h k = laurentCoeff r g k := rfl

theorem norm_laurentSeq_le {r₁ r₂ s₁ s₂ r B : ℝ} {g : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hrs₁ : s₁ < r) (hrs₂ : r < s₂) (hs₂ : s₂ < r₂)
    (hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hbd : ∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ ≤ s₂ → ‖g w‖ ≤ B) :
    ‖laurentSeq r g ((hr₁.trans hs₁).trans hrs₁) ⟨r₁, r₂, hr₁, hs₁.trans hrs₁, hrs₂.trans hs₂, hg⟩‖ ≤
      B * (s₂ / (s₂ - r) + s₁ / (r - s₁)) := by
  have hr_pos : 0 < r := (hr₁.trans hs₁).trans hrs₁
  have hs₁_pos : 0 < s₁ := hr₁.trans hs₁
  have hs₂_pos : 0 < s₂ := hr_pos.trans hrs₂
  obtain ⟨hpos, hneg, hsum⟩ := laurentCoeff_bounds hr₁ hs₁ hrs₁ hrs₂ hs₂ hB hg hbd
  rw [norm_eq_tsum]; simp only [laurentSeq_apply]
  have hsplit : (∑' k : ℤ, ‖laurentCoeff r g k‖) =
      (∑' n : ℕ, ‖laurentCoeff r g n‖) + (∑' n : ℕ, ‖laurentCoeff r g (-(n : ℤ) - 1)‖) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ‖laurentCoeff r g k‖)
      (hsum.comp_injective Int.ofNat_injective)
      (hsum.comp_injective fun a b h => by omega)]
    congr 1; exact tsum_congr fun n => by congr 2; omega
  rw [hsplit]
  have h1 : (∑' n : ℕ, ‖laurentCoeff r g n‖) ≤ B * (s₂ / (s₂ - r)) := by
    have hg1 := summable_geometric_of_lt_one (div_nonneg hr_pos.le hs₂_pos.le) ((div_lt_one hs₂_pos).mpr hrs₂)
    calc (∑' n : ℕ, ‖laurentCoeff r g n‖)
        ≤ ∑' n : ℕ, B * (r / s₂) ^ n := Summable.tsum_le_tsum hpos (hsum.comp_injective Int.ofNat_injective) (hg1.mul_left B)
      _ = B * (1 - r / s₂)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr_pos.le hs₂_pos.le) ((div_lt_one hs₂_pos).mpr hrs₂)]
      _ = B * (s₂ / (s₂ - r)) := by field_simp [hs₂_pos.ne', (sub_pos.mpr hrs₂).ne']
  have h2 : (∑' n : ℕ, ‖laurentCoeff r g (-(n : ℤ) - 1)‖) ≤ B * (s₁ / (r - s₁)) := by
    have hg2 := summable_geometric_of_lt_one (div_nonneg hs₁_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hrs₁)
    calc (∑' n : ℕ, ‖laurentCoeff r g (-(n : ℤ) - 1)‖)
        ≤ ∑' n : ℕ, B * (s₁ / r) ^ (n + 1) :=
          Summable.tsum_le_tsum hneg (hsum.comp_injective fun a b h => by omega)
            ((hg2.comp_injective Nat.succ_injective).mul_left B)
      _ = B * ((s₁ / r) * ∑' n : ℕ, (s₁ / r) ^ n) := by
          rw [tsum_mul_left]; congr 1
          calc ∑' n : ℕ, (s₁ / r) ^ (n + 1)
              = ∑' n : ℕ, (s₁ / r) * (s₁ / r) ^ n := tsum_congr fun n => pow_succ' _ _
            _ = (s₁ / r) * ∑' n : ℕ, (s₁ / r) ^ n := tsum_mul_left
      _ = B * ((s₁ / r) * (1 - s₁ / r)⁻¹) := by
          rw [tsum_geometric_of_lt_one (div_nonneg hs₁_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hrs₁)]
      _ = B * (s₁ / (r - s₁)) := by field_simp [hr_pos.ne', (sub_pos.mpr hrs₁).ne']
  linarith

/-- On `s₁ < ‖z‖ < s₂`, the Laurent series converges to `g z`. -/
theorem evalA_laurentSeq {r₁ r₂ s₁ s₂ r B : ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hr₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hrs₁ : s₁ < r) (hrs₂ : r < s₂) (hs₂ : s₂ < r₂)
    (hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hbd : ∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ ≤ s₂ → ‖g w‖ ≤ B)
    (hz₁ : s₁ < ‖z‖) (hz₂ : ‖z‖ < s₂) :
    evalA r (laurentSeq r g ((hr₁.trans hs₁).trans hrs₁) ⟨r₁, r₂, hr₁, hs₁.trans hrs₁, hrs₂.trans hs₂, hg⟩) z = g z := by
  have hr_pos : 0 < r := (hr₁.trans hs₁).trans hrs₁
  have hs₁_pos : 0 < s₁ := hr₁.trans hs₁
  have hs₂_pos : 0 < s₂ := hr_pos.trans hrs₂
  have hz_pos : 0 < ‖z‖ := hs₁_pos.trans hz₁
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hcauchy := annulus_cauchy_formula hr₁.le hs₁ hz₁ hz₂ hs₂ hg
  have hout_eq : (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₂), (w - z)⁻¹ • g w) =
      ∑' n : ℕ, laurentCoeff r g n * (z / (r : ℂ)) ^ n := by
    have hq_lt : ‖z‖ / s₂ < 1 := (div_lt_one hs₂_pos).mpr hz₂
    have hterm_eq : ∀ n : ℕ, (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₂), (z ^ n * w ^ (-(n : ℤ) - 1)) * g w) =
        laurentCoeff r g n * (z / (r : ℂ)) ^ n := fun n => by
      have hdiff_n : DifferentiableOn ℂ (fun w => w ^ (-(n : ℤ) - 1) * g w) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
        (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-(n : ℤ) - 1)) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} from
          fun w hw => (hasDerivAt_zpow (-(n : ℤ) - 1) w (Or.inl (norm_pos_iff.mp (hr₁.trans hw.1)))).differentiableAt.differentiableWithinAt).mul hg
      have hieq := (circleIntegral_eq_of_annulus hr₁.le (hs₁.trans hrs₁) hrs₂.le hs₂ hdiff_n).symm
      rw [show (fun w => z ^ n * w ^ (-(n : ℤ) - 1) * g w) = fun w => z ^ n * (w ^ (-(n : ℤ) - 1) * g w) by
        ext w; ring, circleIntegral.integral_const_mul, hieq]
      dsimp only [laurentCoeff]; rw [zpow_natCast, div_pow]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hrc]
    have hker : ∀ w ∈ sphere (0 : ℂ) s₂,
        HasSum (fun n : ℕ => (z ^ n * w ^ (-(n : ℤ) - 1)) * g w) ((w - z)⁻¹ • g w) := fun w hw => by
      have hwn : ‖w‖ = s₂ := mem_sphere_zero_iff_norm.mp hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact hs₂_pos.ne')
      have hgeom : HasSum (fun n : ℕ => (z / w) ^ n) (1 - z / w)⁻¹ :=
        hasSum_geometric_of_norm_lt_one (by rw [norm_div, hwn]; exact hq_lt)
      convert (hgeom.mul_left w⁻¹).mul_right (g w) using 1
      · ext n; rw [div_pow, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ']; ring
      · rw [smul_eq_mul, show w⁻¹ * (1 - z / w)⁻¹ = (w - z)⁻¹ by field_simp [hw_ne]]
    have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
      (F := fun (n : ℕ) θ => deriv (circleMap 0 s₂) θ • ((z ^ n * (circleMap 0 s₂ θ) ^ (-(n : ℤ) - 1)) * g (circleMap 0 s₂ θ)))
      (f := fun θ => deriv (circleMap 0 s₂) θ • ((circleMap 0 s₂ θ - z)⁻¹ • g (circleMap 0 s₂ θ)))
      (bound := fun (n : ℕ) _ => (‖z‖ / s₂) ^ n * B)
      (fun n => by
        have h1 : Continuous (fun θ : ℝ => circleMap 0 s₂ θ) := continuous_circleMap 0 s₂
        have hne : ∀ θ : ℝ, circleMap 0 s₂ θ ≠ 0 := fun θ =>
          norm_ne_zero_iff.mp (by rw [circleMap_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs₂_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs₂_pos.ne')
        have hc_g : Continuous (fun θ : ℝ => g (circleMap 0 s₂ θ)) :=
          hg.continuousOn.comp_continuous h1 fun θ => by
            have hwn : ‖circleMap 0 s₂ θ‖ = s₂ := by
              rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₂_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨by linarith [hwn, hs₁, hrs₁, hrs₂], by linarith [hwn, hs₂]⟩
        have hcont : Continuous (fun θ : ℝ => deriv (circleMap 0 s₂) θ •
            ((z ^ n * (circleMap 0 s₂ θ) ^ (-(n : ℤ) - 1)) * g (circleMap 0 s₂ θ))) :=
          (by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ : ℝ => deriv (circleMap 0 s₂) θ).smul
            ((continuous_const.mul (h1.zpow₀ _ fun θ => Or.inl (hne θ))).mul hc_g)
        exact hcont.aestronglyMeasurable)
      (fun n => Eventually.of_forall fun θ _ => by
        have hwn : ‖circleMap 0 s₂ θ‖ = s₂ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₂_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [deriv_circleMap, norm_smul, norm_mul, hwn, Complex.norm_I, mul_one,
          norm_mul, norm_mul, norm_pow, norm_zpow, hwn,
          show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_succ]
        have hg_le : ‖g (circleMap 0 s₂ θ)‖ ≤ B :=
          hbd _ (by linarith [hwn, hrs₁, hrs₂]) (by linarith [hwn])
        calc s₂ * (‖z‖ ^ n * (s₂ ^ n * s₂)⁻¹ * ‖g (circleMap 0 s₂ θ)‖)
            ≤ s₂ * (‖z‖ ^ n * (s₂ ^ n * s₂)⁻¹ * B) := by gcongr
          _ = (‖z‖ / s₂) ^ n * B := by rw [div_pow]; field_simp [hs₂_pos.ne', (pow_pos hs₂_pos n).ne'])
      (Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one (by positivity) hq_lt).mul_right B)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Eventually.of_forall fun θ _ => by
        have hmem : circleMap 0 s₂ θ ∈ sphere (0 : ℂ) s₂ := by
          rw [mem_sphere_zero_iff_norm, circleMap_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs₂_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hker _ hmem).const_smul (deriv (circleMap 0 s₂) θ))
    have hts := (hsw.mul_left (2 * Real.pi * I)⁻¹).tsum_eq
    exact hts.symm.trans (tsum_congr fun n => by simpa only [circleIntegral] using hterm_eq n)
  have hin_eq : -(2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₁), (w - z)⁻¹ • g w) =
      ∑' n : ℕ, laurentCoeff r g (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1) := by
    have hq_lt : s₁ / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hz₁
    have hterm_eq : ∀ n : ℕ, (2 * Real.pi * I)⁻¹ * (∮ w in C(0, s₁), (z ^ (-(n : ℤ) - 1) * w ^ n) * g w) =
        laurentCoeff r g (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1) := fun n => by
      have hdiff_n : DifferentiableOn ℂ (fun w => w ^ (-(-(n : ℤ) - 1) - 1) * g w)
          {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
        (show DifferentiableOn ℂ (fun w : ℂ => w ^ (-(-(n : ℤ) - 1) - 1)) {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} from
          fun w hw => (hasDerivAt_zpow (-(-(n : ℤ) - 1) - 1) w (Or.inl (norm_pos_iff.mp (hr₁.trans hw.1)))).differentiableAt.differentiableWithinAt).mul hg
      have hieq := circleIntegral_eq_of_annulus hr₁.le hs₁ hrs₁.le (hrs₂.trans hs₂) hdiff_n
      have heq_p : -(-(n : ℤ) - 1) - 1 = (n : ℤ) := by ring
      rw [heq_p] at hieq
      rw [show (fun w => z ^ (-(n : ℤ) - 1) * w ^ n * g w) = fun w => z ^ (-(n : ℤ) - 1) * (w ^ (n : ℤ) * g w) by
        ext w; rw [zpow_natCast]; ring, circleIntegral.integral_const_mul, hieq]
      dsimp only [laurentCoeff]; rw [heq_p, div_zpow]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hrz : (r : ℂ) ^ (-(n : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hrc
      field_simp [hrz]
    have hker : ∀ w ∈ sphere (0 : ℂ) s₁,
        HasSum (fun n : ℕ => (z ^ (-(n : ℤ) - 1) * w ^ n) * g w) (-((w - z)⁻¹ • g w)) := fun w hw => by
      have hwn : ‖w‖ = s₁ := mem_sphere_zero_iff_norm.mp hw
      have hgeom : HasSum (fun n : ℕ => (w / z) ^ n) (1 - w / z)⁻¹ :=
        hasSum_geometric_of_norm_lt_one (by rw [norm_div, hwn]; exact hq_lt)
      convert (hgeom.mul_left z⁻¹).mul_right (g w) using 1
      · ext n; rw [div_pow, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ']; ring
      · rw [smul_eq_mul, ← neg_mul, show z⁻¹ * (1 - w / z)⁻¹ = -(w - z)⁻¹ by
          rw [show (1 - w / z) = (z - w) / z by field_simp [hz_ne], inv_div,
            ← mul_div_assoc, inv_mul_cancel₀ hz_ne, one_div, show z - w = -(w - z) by ring, inv_neg]]
    have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
      (F := fun (n : ℕ) θ => deriv (circleMap 0 s₁) θ • ((z ^ (-(n : ℤ) - 1) * (circleMap 0 s₁ θ) ^ n) * g (circleMap 0 s₁ θ)))
      (f := fun θ => deriv (circleMap 0 s₁) θ • (-((circleMap 0 s₁ θ - z)⁻¹ • g (circleMap 0 s₁ θ))))
      (bound := fun (n : ℕ) _ => (s₁ / ‖z‖) ^ (n + 1) * B)
      (fun n => Continuous.aestronglyMeasurable (by
        have h1 : Continuous (fun θ : ℝ => circleMap 0 s₁ θ) := continuous_circleMap 0 s₁
        have hc_g : Continuous (fun θ : ℝ => g (circleMap 0 s₁ θ)) :=
          hg.continuousOn.comp_continuous h1 fun θ => by
            have hwn : ‖circleMap 0 s₁ θ‖ = s₁ := by
              rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨by linarith [hwn, hs₁], by linarith [hwn, hrs₁, hrs₂, hs₂]⟩
        exact ((by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ : ℝ => deriv (circleMap 0 s₁) θ).smul
          ((continuous_const.mul (h1.pow n)).mul hc_g))))
      (fun n => Eventually.of_forall fun θ _ => by
        have hwn : ‖circleMap 0 s₁ θ‖ = s₁ := by
          rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [deriv_circleMap, norm_smul, norm_mul, hwn, Complex.norm_I, mul_one,
          norm_mul, norm_mul, norm_zpow, norm_pow, hwn,
          show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        have hg_le : ‖g (circleMap 0 s₁ θ)‖ ≤ B :=
          hbd _ (by linarith [hwn]) (by linarith [hwn, hrs₁, hrs₂])
        have : s₁ * ((‖z‖ ^ (n + 1))⁻¹ * s₁ ^ n * ‖g (circleMap 0 s₁ θ)‖) ≤ (s₁ / ‖z‖) ^ (n + 1) * B := by
          calc s₁ * ((‖z‖ ^ (n + 1))⁻¹ * s₁ ^ n * ‖g (circleMap 0 s₁ θ)‖)
              ≤ s₁ * ((‖z‖ ^ (n + 1))⁻¹ * s₁ ^ n * B) := by gcongr
            _ = (s₁ / ‖z‖) ^ (n + 1) * B := by
                rw [div_pow]; field_simp [hz_pos.ne', (pow_pos hz_pos (n + 1)).ne']; rw [pow_succ']; ring
        exact this)
      (Eventually.of_forall fun _ _ =>
        ((summable_geometric_of_lt_one (by positivity) hq_lt).comp_injective Nat.succ_injective).mul_right B)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ => by
        have hmem : circleMap 0 s₁ θ ∈ sphere (0 : ℂ) s₁ := by
          rw [mem_sphere_zero_iff_norm, circleMap_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs₁_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hker _ hmem).const_smul (deriv (circleMap 0 s₁) θ))
    have hts := (hsw.mul_left (2 * Real.pi * I)⁻¹).tsum_eq
    rw [show (fun θ => deriv (circleMap 0 s₁) θ • -((circleMap 0 s₁ θ - z)⁻¹ • g (circleMap 0 s₁ θ))) =
      fun θ => -(deriv (circleMap 0 s₁) θ • ((circleMap 0 s₁ θ - z)⁻¹ • g (circleMap 0 s₁ θ))) by
        ext θ; simp, intervalIntegral.integral_neg] at hts
    have hneg : -(2 * Real.pi * I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 s₁) θ • ((circleMap 0 s₁ θ - z)⁻¹ • g (circleMap 0 s₁ θ)) =
        ∑' n : ℕ, (2 * Real.pi * I)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            deriv (circleMap 0 s₁) θ • ((z ^ (-(n : ℤ) - 1) * (circleMap 0 s₁ θ) ^ n) * g (circleMap 0 s₁ θ)) := by
      simpa only [mul_neg, neg_mul] using hts.symm
    exact hneg.trans (tsum_congr fun n => by simpa only [circleIntegral] using hterm_eq n)
  rw [evalA]
  have hsum_laurent : Summable (fun k : ℤ => laurentCoeff r g k * (z / (r : ℂ)) ^ k) := by
    obtain ⟨hpos, hneg, _⟩ := laurentCoeff_bounds hr₁ hs₁ hrs₁ hrs₂ hs₂ hB hg hbd
    have hs_pos : Summable (fun n : ℕ => ‖laurentCoeff r g n * (z / (r : ℂ)) ^ (n : ℤ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs₂_pos).mpr hz₂)).mul_left B)
      rw [norm_mul, norm_zpow, zpow_natCast, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc ‖laurentCoeff r g n‖ * (‖z‖ / r) ^ n
          ≤ (B * (r / s₂) ^ n) * (‖z‖ / r) ^ n := mul_le_mul_of_nonneg_right (hpos n) (by positivity)
        _ = B * (‖z‖ / s₂) ^ n := by rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hr_pos.ne']
    have hs_neg : Summable (fun n : ℕ => ‖laurentCoeff r g (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hz_pos).mpr hz₁)).comp_injective
          Nat.succ_injective).mul_left B)
      rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      calc ‖laurentCoeff r g (-((n + 1 : ℕ) : ℤ))‖ * (r / ‖z‖) ^ (n + 1)
          ≤ (B * (s₁ / r) ^ (n + 1)) * (r / ‖z‖) ^ (n + 1) := by
            have hn := hneg n
            rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hn
            exact mul_le_mul_of_nonneg_right hn (by positivity)
        _ = B * (s₁ / ‖z‖) ^ (n + 1) := by rw [mul_assoc, ← mul_pow]; congr 1; congr 1; field_simp [hr_pos.ne']
    exact Summable.of_norm (summable_int_of_nat_neg (fun _ => norm_nonneg _) hs_pos hs_neg)
  simp only [laurentSeq_apply]
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => laurentCoeff r g k * (z / (r : ℂ)) ^ k)
    (hsum_laurent.comp_injective Int.ofNat_injective)
    (hsum_laurent.comp_injective fun a b h => by omega)
  have hneg_congr : (∑' n : ℕ, laurentCoeff r g (-((n : ℤ) + 1)) * (z / (r : ℂ)) ^ (-((n : ℤ) + 1))) =
      ∑' n : ℕ, laurentCoeff r g (-(n : ℤ) - 1) * (z / (r : ℂ)) ^ (-(n : ℤ) - 1) :=
    tsum_congr fun n => by congr 3 <;> omega
  rw [hsplit, hneg_congr]; simp_rw [zpow_natCast]; rw [← hout_eq, ← hin_eq, hcauchy]; ring

/-- Orthogonality of `(z / r)^k` along `C(0, r)`: recovers `c k` from `evalA r c`. -/
theorem laurentCoeff_evalA {r : ℝ} (hr : 0 < r) (c : WienerSeq) (k : ℤ) :
    laurentCoeff r (evalA r c) k = c k := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
    (F := fun m θ => deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * (c m * (circleMap 0 r θ / (r : ℂ)) ^ m)))
    (f := fun θ => deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * evalA r c (circleMap 0 r θ)))
    (bound := fun m _ => r ^ (-k) * ‖c m‖)
    (fun m => by
      have h1 := continuous_circleMap 0 r
      have hne : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ =>
        norm_ne_zero_iff.mp (by rw [circleMap_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.ne')
      have hcont : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ •
          ((circleMap 0 r θ) ^ (-k - 1) * (c m * (circleMap 0 r θ / (r : ℂ)) ^ m))) :=
        (by simp_rw [deriv_circleMap]; fun_prop : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ).smul
          ((h1.zpow₀ _ fun θ => Or.inl (hne θ)).mul
            (continuous_const.mul ((h1.div_const (r : ℂ)).zpow₀ m fun θ =>
              Or.inl (div_ne_zero (hne θ) hrc))))
      exact hcont.aestronglyMeasurable)
    (fun m => Eventually.of_forall fun θ _ => by
      have hwn : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [deriv_circleMap, norm_smul, norm_mul, hwn, Complex.norm_I, mul_one,
        norm_mul, norm_zpow, norm_mul, norm_zpow, norm_div, hwn,
        Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne', one_zpow, mul_one]
      rw [← mul_assoc, show r * r ^ (-k - 1) = r ^ (-k) by
        rw [zpow_sub₀ hr.ne', zpow_one, div_eq_mul_inv]; field_simp [hr.ne']])
    (Eventually.of_forall fun _ _ => (summable_norm c).mul_left (r ^ (-k)))
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Eventually.of_forall fun θ _ => by
      have hwn : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsum : Summable (fun m : ℤ => c m * (circleMap 0 r θ / (r : ℂ)) ^ m) :=
        Summable.of_norm (by simpa only [norm_mul, norm_zpow, norm_div, hwn,
          Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne', one_zpow, mul_one] using summable_norm c)
      exact (hsum.hasSum.mul_left _).const_smul _)
  have horth : ∀ m : ℤ,
      (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), w ^ (-k - 1) * (c m * (w / (r : ℂ)) ^ m)) * (r : ℂ) ^ k =
      if m = k then c k else 0 := fun m => by
    have hsim : ∀ θ : ℝ, deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * (c m * (circleMap 0 r θ / (r : ℂ)) ^ m)) =
        (I * c m * (r : ℂ) ^ (-k)) * exp ((((m - k : ℤ) : ℂ) * I) * θ) := fun θ => by
      rw [deriv_circleMap, smul_eq_mul, circleMap_zero, mul_div_cancel_left₀ _ hrc,
        mul_zpow, ← exp_int_mul, ← exp_int_mul]
      have hre : (r : ℂ) * (r : ℂ) ^ (-k - 1) = (r : ℂ) ^ (-k) := by
        rw [zpow_sub₀ hrc, zpow_one]; field_simp [hrc]
      have he : exp ((θ : ℂ) * I) * exp (((-k - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)) * exp ((m : ℂ) * ((θ : ℂ) * I)) =
          exp ((((m - k : ℤ) : ℂ) * I) * θ) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      calc (r : ℂ) * exp ((θ : ℂ) * I) * I * (((r : ℂ) ^ (-k - 1) * exp (((-k - 1 : ℤ) : ℂ) * ((θ : ℂ) * I))) *
              (c m * exp ((m : ℂ) * ((θ : ℂ) * I))))
          = I * c m * ((r : ℂ) * (r : ℂ) ^ (-k - 1)) *
              (exp ((θ : ℂ) * I) * exp (((-k - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)) * exp ((m : ℂ) * ((θ : ℂ) * I))) := by ring
        _ = I * c m * (r : ℂ) ^ (-k) * exp ((((m - k : ℤ) : ℂ) * I) * θ) := by rw [hre, he]
    unfold circleIntegral; simp_rw [hsim, intervalIntegral.integral_const_mul]
    by_cases hmk : m = k
    · subst hmk; simp only [sub_self, Int.cast_zero, zero_mul, exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_zero, ↓reduceIte]
      have h1 : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * c m * (r : ℂ) ^ (-m) * ((2 * Real.pi : ℝ) : ℂ)) * (r : ℂ) ^ m =
          (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I) * c m * ((r : ℂ) ^ (-m) * (r : ℂ) ^ m) := by
        push_cast; ring
      rw [h1, inv_mul_cancel₀ hpi, one_mul, show (r : ℂ) ^ (-m) * (r : ℂ) ^ m = 1 by
        rw [← zpow_add₀ hrc, neg_add_cancel, zpow_zero], mul_one]
    · simp only [hmk, ↓reduceIte]
      have hne : ((m - k : ℤ) : ℂ) * I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)) Complex.I_ne_zero
      have hder : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ => exp ((((m - k : ℤ) : ℂ) * I) * s) / (((m - k : ℤ) : ℂ) * I))
            (exp ((((m - k : ℤ) : ℂ) * I) * θ)) θ := fun θ _ => by
        have hlin : HasDerivAt (fun s : ℝ => (((m - k : ℤ) : ℂ) * I) * (s : ℂ)) (((m - k : ℤ) : ℂ) * I) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (((m - k : ℤ) : ℂ) * I)
        have h := hlin.cexp.div_const (((m - k : ℤ) : ℂ) * I)
        convert h using 1; field_simp [hne]
      have hz : (∫ θ in (0 : ℝ)..2 * Real.pi, exp ((((m - k : ℤ) : ℂ) * I) * θ)) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hp : exp ((((m - k : ℤ) : ℂ) * I) * (2 * Real.pi : ℝ)) = 1 := by
          rw [show (((m - k : ℤ) : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ) = ((m - k : ℤ) : ℂ) * (2 * Real.pi * I) by
            push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I (m - k)
        rw [hp, Complex.ofReal_zero, mul_zero, exp_zero, sub_self]
      rw [hz, mul_zero, mul_zero, zero_mul]
  have hts := ((hsw.mul_left (2 * Real.pi * I)⁻¹).mul_right ((r : ℂ) ^ k)).tsum_eq
  dsimp only [laurentCoeff, circleIntegral]
  rw [← hts]
  have heq : (fun m : ℤ => (2 * Real.pi * I)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r) θ •
        ((circleMap 0 r θ) ^ (-k - 1) * (c m * (circleMap 0 r θ / (r : ℂ)) ^ m))) * (r : ℂ) ^ k) =
      fun m => if m = k then c k else 0 := funext fun m => horth m
  rw [heq, tsum_ite_eq]

/-- Uniqueness of `WienerSeq` from boundary values on `|z| = r`. -/
theorem eq_of_evalA_eq {r : ℝ} (hr : 0 < r) {c d : WienerSeq}
    (h : ∀ z : ℂ, ‖z‖ = r → evalA r c z = evalA r d z) : c = d := by
  ext k; rw [← laurentCoeff_evalA hr c k, ← laurentCoeff_evalA hr d k]
  dsimp only [laurentCoeff]; congr 2
  exact circleIntegral.integral_congr hr.le fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw; rw [h w hw]

/-- Reality of Laurent coefficients from conjugation symmetry on `|z| = r`. -/
theorem isReal_laurentCoeff {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hconj : ∀ z : ℂ, ‖z‖ = r → g (conj z) = conj (g z)) (k : ℤ) :
    (laurentCoeff r g k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  dsimp only [laurentCoeff]
  rw [map_mul, map_mul, map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_zpow₀, Complex.conj_ofReal]
  have hc_int : conj (∮ w in C(0, r), w ^ (-k - 1) * g w) = -(∮ w in C(0, r), w ^ (-k - 1) * g w) := by
    unfold circleIntegral
    rw [← intervalIntegral.intervalIntegral_conj]
    have h1 : ∀ θ : ℝ, conj (deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * g (circleMap 0 r θ))) =
        -(deriv (circleMap 0 r) (-θ) • ((circleMap 0 r (-θ)) ^ (-k - 1) * g (circleMap 0 r (-θ)))) := fun θ => by
      have hcc : conj (circleMap 0 r θ) = circleMap 0 r (-θ) := by
        simp [circleMap_zero, ← exp_conj]
      have hwn : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        map_mul, map_zpow₀, hcc, ← hconj _ hwn, hcc, Complex.conj_I]
      ring
    simp_rw [h1, intervalIntegral.integral_neg]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * g (circleMap 0 r θ)))
    rw [hcomp]
    have hper : Function.Periodic
        (fun θ => deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-k - 1) * g (circleMap 0 r θ)))
        (2 * Real.pi) := fun θ => by
      dsimp only; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 r θ]
    simpa [sub_eq_add_neg, neg_zero] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [hc_int]; ring

theorem laurentSeq_conv {r₁ r₂ r : ℝ} {f g : ℂ → ℂ} (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hf : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hg : DifferentiableOn ℂ g {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) :
    laurentSeq r (fun z => f z * g z) (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hf.mul hg⟩ =
      conv (laurentSeq r f (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hf⟩)
           (laurentSeq r g (hr₁.trans h1) ⟨r₁, r₂, hr₁, h1, h2, hg⟩) := by
  have hr : 0 < r := hr₁.trans h1
  let s₁ := (r₁ + r) / 2; let s₂ := (r + r₂) / 2
  have hs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hrs₁ : s₁ < r := by dsimp only [s₁]; linarith
  have hrs₂ : r < s₂ := by dsimp only [s₂]; linarith
  have hs₂ : s₂ < r₂ := by dsimp only [s₂]; linarith
  have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun w hw => mem_closedBall_zero_iff.mpr hw.2)
  have hsub : {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
    fun w hw => ⟨hs₁.trans_le hw.1, hw.2.trans_lt hs₂⟩
  obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hsub)
  refine eq_of_evalA_eq hr fun z hz => ?_
  rw [evalA_conv hr _ _ hz,
    evalA_laurentSeq (g := fun z => f z * g z) hr₁ hs₁ hrs₁ hrs₂ hs₂ (mul_nonneg (le_max_right Bf 0) (le_max_right Bg 0)) (hf.mul hg)
      (fun w a b => by
        rw [norm_mul]
        exact mul_le_mul ((hBf w ⟨a, b⟩).trans (le_max_left _ _)) ((hBg w ⟨a, b⟩).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)) (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂),
    evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right Bf 0) hf
      (fun w a b => (hBf w ⟨a, b⟩).trans (le_max_left _ _)) (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂),
    evalA_laurentSeq hr₁ hs₁ hrs₁ hrs₂ hs₂ (le_max_right Bg 0) hg
      (fun w a b => (hBg w ⟨a, b⟩).trans (le_max_left _ _)) (hz.symm ▸ hrs₁) (hz.symm ▸ hrs₂)]

/-- **Circle gluing**: if `f₀` is continuous on `closedBall 0 r` / holomorphic on `ball 0 r`,
`f₁` is continuous on `r ≤ ‖z‖ ≤ R` / holomorphic on `r < ‖z‖ < R`, and `f₀ = f₁` on `‖z‖ = r`,
then their union is holomorphic on `ball 0 R` (via the outer Cauchy integral). -/
theorem glue_across_circle {r R : ℝ} {f₀ f₁ : ℂ → ℂ} (hr : 0 < r) (hrR : r < R)
    (hf₀_c : ContinuousOn f₀ (closedBall 0 r)) (hf₀_d : DifferentiableOn ℂ f₀ (ball 0 r))
    (hf₁_c : ContinuousOn f₁ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R})
    (hf₁_d : DifferentiableOn ℂ f₁ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    (hagree : ∀ w : ℂ, ‖w‖ = r → f₀ w = f₁ w) :
    DifferentiableOn ℂ (fun z => if ‖z‖ ≤ r then f₀ z else f₁ z) (ball 0 R) := by
  let F : ℂ → ℂ := fun z => (2 * Real.pi * I)⁻¹ * ∮ w in C(0, R), (w - z)⁻¹ • f₁ w
  have hR_pos : 0 < R := hr.trans hrR
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hci_R : CircleIntegrable f₁ 0 R :=
    (hf₁_c.mono fun w hw => by
      have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      exact ⟨hwn.symm ▸ hrR.le, hwn.le⟩).circleIntegrable hR_pos.le
  have hF_diff : DifferentiableOn ℂ F (ball 0 R) := fun z hz => by
    have hnot : z ∉ sphere (0 : ℂ) |R| := by
      rw [abs_of_pos hR_pos, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hz).ne
    exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_R hnot).const_mul _).differentiableAt.differentiableWithinAt
  have hinv_diff : ∀ {S : Set ℂ} {p : ℂ}, (∀ w ∈ S, w ≠ p) →
      DifferentiableOn ℂ (fun w : ℂ => (w - p)⁻¹) S := fun {S p} hne w hw =>
    ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr (hne w hw))).differentiableWithinAt
  have hF_eq : ∀ z ∈ ball (0 : ℂ) R, F z = if ‖z‖ ≤ r then f₀ z else f₁ z := fun z hz => by
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    by_cases hzr : ‖z‖ < r
    · simp only [hzr.le, ↓reduceIte]
      have hdiff_ann : DifferentiableOn ℂ (fun w => (w - z)⁻¹ • f₁ w) {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} :=
        (hinv_diff fun w hw h => by subst h; linarith [hw.1]).smul hf₁_d
      have hcont_ann : ContinuousOn (fun w => (w - z)⁻¹ • f₁ w) {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} :=
        ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
          sub_ne_zero.mpr fun h => by change w = z at h; subst h; linarith [hw.1]).smul hf₁_c
      have hring := (circleIntegral_eq_of_annulus_closed hr hrR hcont_ann hdiff_ann).symm
      have hcongr : (∮ w in C(0, r), (w - z)⁻¹ • f₁ w) = ∮ w in C(0, r), (w - z)⁻¹ • f₀ w :=
        circleIntegral.integral_congr hr.le fun w hw => by
          rw [mem_sphere_zero_iff_norm] at hw; rw [hagree w hw]
      have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) countable_empty (mem_ball_zero_iff.mpr hzr) hf₀_c (fun w hw => hf₀_d.differentiableAt
          (isOpen_ball.mem_nhds hw.1))
      dsimp only [F]; rw [hring, hcongr, hcauchy, smul_eq_mul, inv_mul_cancel_left₀ hpi]
    · push Not at hzr
      by_cases heq : ‖z‖ = r
      · simp only [heq.le, ↓reduceIte]
        let s : ℕ → ℝ := fun n => 1 - 1 / (n + 2 : ℝ)
        have hs_pos : ∀ n, 0 < s n := fun n => by
          dsimp only [s]; have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have := (div_lt_one (by linarith : (0 : ℝ) < (n : ℝ) + 2)).mpr this; linarith
        have hs_lt : ∀ n, s n < 1 := fun n => by dsimp only [s]; linarith [show 0 < (1 : ℝ) / (n + 2) by positivity]
        have hs_tend : Tendsto s atTop (𝓝 1) := by
          have : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [s] using tendsto_const_nhds.sub this
        have hF_n : ∀ n, F ((s n : ℂ) * z) = f₀ ((s n : ℂ) * z) := fun n => by
          have hnorm : ‖(s n : ℂ) * z‖ < r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos n).le, heq]
            nlinarith [hs_lt n, hr]
          have hdiff_ann : DifferentiableOn ℂ (fun w => (w - (s n : ℂ) * z)⁻¹ • f₁ w) {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} :=
            (hinv_diff fun w hw h => by subst h; linarith [hw.1]).smul hf₁_d
          have hcont_ann : ContinuousOn (fun w => (w - (s n : ℂ) * z)⁻¹ • f₁ w) {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} :=
            ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
              sub_ne_zero.mpr fun h => by change w = (s n : ℂ) * z at h; rw [h] at hw; linarith [hw.1]).smul hf₁_c
          have hring := (circleIntegral_eq_of_annulus_closed hr hrR hcont_ann hdiff_ann).symm
          have hcongr : (∮ w in C(0, r), (w - (s n : ℂ) * z)⁻¹ • f₁ w) = ∮ w in C(0, r), (w - (s n : ℂ) * z)⁻¹ • f₀ w :=
            circleIntegral.integral_congr hr.le fun w hw => by
              rw [mem_sphere_zero_iff_norm] at hw; rw [hagree w hw]
          have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
            (s := ∅) countable_empty (mem_ball_zero_iff.mpr hnorm) hf₀_c
            (fun w hw => hf₀_d.differentiableAt (isOpen_ball.mem_nhds hw.1))
          dsimp only [F]; rw [hring, hcongr, hcauchy, smul_eq_mul, inv_mul_cancel_left₀ hpi]
        have hz_tend : Tendsto (fun n => (s n : ℂ) * z) atTop (𝓝 z) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hs_tend).mul_const z
        have htF : Tendsto (fun n => F ((s n : ℂ) * z)) atTop (𝓝 (F z)) :=
          (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp hz_tend
        have htf0 : Tendsto (fun n => f₀ ((s n : ℂ) * z)) atTop (𝓝 (f₀ z)) :=
          (hf₀_c.continuousWithinAt (mem_closedBall_zero_iff.mpr heq.le)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
              (Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos n).le, heq]
                nlinarith [hs_lt n, hr])))
        exact tendsto_nhds_unique htF (by simpa only [hF_n] using htf0)
      · have hgt : r < ‖z‖ := lt_of_le_of_ne hzr (Ne.symm heq)
        simp only [not_le.mpr hgt, ↓reduceIte]
        have hdiff_in : DifferentiableOn ℂ (fun w => (w - z)⁻¹ • f₀ w) (ball 0 r) :=
          (hinv_diff fun w hw h => by subst h; linarith [mem_ball_zero_iff.mp hw]).smul hf₀_d
        have hcont_in : ContinuousOn (fun w => (w - z)⁻¹ • f₀ w) (closedBall 0 r) :=
          ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
            sub_ne_zero.mpr fun h => by change w = z at h; subst h; linarith [mem_closedBall_zero_iff.mp hw]).smul hf₀_c
        have hin0 : (∮ w in C(0, r), (w - z)⁻¹ • f₁ w) = 0 := by
          have hcongr : (∮ w in C(0, r), (w - z)⁻¹ • f₁ w) = ∮ w in C(0, r), (w - z)⁻¹ • f₀ w :=
            circleIntegral.integral_congr hr.le fun w hw => by
              rw [mem_sphere_zero_iff_norm] at hw; rw [hagree w hw]
          rw [hcongr]
          exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
            (s := ∅) countable_empty hcont_in (fun w hw => hdiff_in.differentiableAt (isOpen_ball.mem_nhds hw.1))
        let s₁ := (r + ‖z‖) / 2
        let s₂ := (‖z‖ + R) / 2
        have hs₁ : r < s₁ := by dsimp only [s₁]; linarith
        have hz₁ : s₁ < ‖z‖ := by dsimp only [s₁]; linarith
        have hz₂ : ‖z‖ < s₂ := by dsimp only [s₂]; linarith
        have hs₂ : s₂ < R := by dsimp only [s₂]; linarith
        have h1 : (∮ w in C(0, s₁), (w - z)⁻¹ • f₁ w) = ∮ w in C(0, r), (w - z)⁻¹ • f₁ w :=
          (circleIntegral_eq_of_annulus_closed hr hs₁
            (ContinuousOn.smul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
              sub_ne_zero.mpr fun h => by change w = z at h; subst h; linarith [hw.2])
              (hf₁_c.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩))
            ((hinv_diff fun w hw h => by subst h; linarith [hw.2]).smul
              (hf₁_d.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩))).symm
        have h2 : (∮ w in C(0, s₂), (w - z)⁻¹ • f₁ w) = ∮ w in C(0, R), (w - z)⁻¹ • f₁ w :=
          circleIntegral_eq_of_annulus_closed (hr.trans (hs₁.trans (hz₁.trans hz₂))) hs₂
            (ContinuousOn.smul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
              sub_ne_zero.mpr fun h => by change w = z at h; subst h; linarith [hw.1])
              (hf₁_c.mono fun w hw => ⟨by linarith [hw.1], hw.2⟩))
            ((hinv_diff fun w hw h => by subst h; linarith [hw.1]).smul
              (hf₁_d.mono fun w hw => ⟨by linarith [hw.1], hw.2⟩))
        have hcf := annulus_cauchy_formula hr.le hs₁ hz₁ hz₂ hs₂ hf₁_d
        dsimp only [F]; rw [← h2, hcf, h1, hin0, mul_zero, sub_zero]
  exact hF_diff.congr (fun z hz => (hF_eq z hz).symm)

end WienerAlgebra

