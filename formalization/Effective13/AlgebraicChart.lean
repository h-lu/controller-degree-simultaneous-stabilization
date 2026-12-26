module

public import Effective13.OriginChoice
public import DegreeTools.SeparatedWedge
public import Boundary12.ColumnMajorant
import Mathlib.Tactic.Linarith

/-! Pullback by an arbitrary positive real radius. Every exception of
the auxiliary pair comes from a root of an original minor, even when
the two minors have a nonconstant common divisor. -/

@[expose] public section
noncomputable section
open Metric Set DiskBounds
open scoped ComplexConjugate

namespace Effective13

def plant (R : ℝ) (v : PairA) : Row := fun z => values (AR.row v) (R*z)

def response (R : ℝ) (u : Row) (v : PairA) := Boundary12.output (plant R v) u

structure OnUnit (n : ℕ) (L : Family) (R : ℝ) (u : Row) : Prop where
  diff : DifferentiableOn ℂ u Boundary12.D
  real : ∀ z ∈ Boundary12.D, u (conj z) = (conj (u z).1,conj (u z).2)
  avoid : ∀ v ∈ L, ∀ z ∈ Boundary12.D, response R u v z ≠ 0
  bound : ∀ v ∈ L, ‖u 0‖ ≤ origin n * ‖response R u v 0‖

variable {n p : ℕ} {L : Family} {a b : AR} {v w k : PairA} {P Q : PA}
  {R e : ℝ} {V : Fin p → PairR} {u : Row} {z : ℂ}

theorem norm_scale (hR : 0 ≤ R) (z : ℂ) : ‖(R:ℂ)*z‖ = R*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]

theorem plant_diff (R : ℝ) (v : PairA) : Differentiable ℂ (plant R v) :=
  (Boundary12.values_diff _).comp (differentiable_const _ |>.mul differentiable_id)

theorem Caps.unit (hc : Caps n L a b) (hp : 3 ≤ p) (hm : L.map AR.row = List.ofFn V)
    (hd : DistinctPlants V) (hr : ProperRows e V) (ha : 0 < a)
    (hl : (a:ℝ) ≤ R) (hu : R ≤ (b:ℝ)) (hf : Feasible V R) :
    ∃ u, OnUnit n L R u := by
  obtain ⟨u,ho,h₀⟩ := hc.choose_for hp hm hd hr ha hl hu hf
  have hR : 0 < R := lt_of_lt_of_le ha hl
  have hs : MapsTo (fun z : ℂ => (R:ℂ)*z) Boundary12.D (ball (0:ℂ) R) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_scale hR.le]
    exact mul_lt_of_lt_one_right hR (Boundary12.zero_disk.mp hz)
  refine ⟨fun z => u (R*z),ho.diff.comp (by fun_prop) hs,fun z hz => ?_,
    fun v hv _ hz => ho.ok v hv _ (hs hz),fun v hv => ?_⟩
  · simpa only [map_mul,Complex.conj_ofReal] using ho.real _ (hs hz)
  · simpa [response,plant,Boundary12.output,resp,Boundary12.product,product] using h₀ _ hv

theorem Caps.upper (hc : Caps n L a b) (hb : R ≤ (b:ℝ)) : R ≤ n :=
  hb.trans ((le_abs_self _).trans
    (hc.2.2.2.1.1 b (by simp [disks])).1.1)

theorem Caps.lower (hc : Caps n L a b) (ha : 0 < a) (hl : (a:ℝ) ≤ R) : 1 ≤ n * R := by
  have h' : 0 < (a:ℝ) := ha
  have ht := (hc.2.2.2.1.1 a List.mem_cons_self).1.2 h'.ne'
  rw [abs_of_pos h'] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

theorem Caps.pool_gap (hc : Caps n L a b) (hR : 0 < R) (hb : R ≤ (b:ℝ))
    {x y : ℂ} (he : x ≠ y) (hx : ∃ r ∈ pool L, (r:ℂ) = R*x)
    (hy : ∃ r ∈ pool L, (r:ℂ) = R*y) : 1 ≤ (n:ℝ)^2 * dist x y := by
  obtain ⟨r,hr,hr'⟩ := hx
  obtain ⟨s,hs,hs'⟩ := hy
  have he' : (AC.modulus (r-s):ℝ) = R * dist x y := by
    change ‖(r:ℂ)-(s:ℂ)‖ = _
    rw [hr',hs',← mul_sub,norm_scale hR.le,dist_eq_norm]
  have ht := (hc.2.2.2.1.2 r hr s hs).2 (by rw [he']; exact (mul_pos hR (dist_pos.mpr he)).ne')
  rw [he',abs_of_pos (mul_pos hR (dist_pos.mpr he))] at ht
  rw [sq,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc.upper hb) dist_nonneg) (Nat.cast_nonneg _))

theorem cross_away (hd : simple L) (hv : v ∈ L) (hw : w ∈ L) (he : v ≠ w)
    (hz : ¬ ∃ r ∈ pool L, (r:ℂ) = z) : atC (AR.realize (cross v w)) z ≠ 0 := by
  intro h
  obtain ⟨r,hr,hr'⟩ := (AR.roots_iff (hd _ hv _ hw he) _).mp h
  exact hz ⟨r,List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨w,hw,hr⟩⟩,hr'⟩

def times (P : PA) (v : PairA) : PairA := (P*v.1,P*v.2)

theorem times_response (P : PA) (v : PairA) (R : ℝ) (u : Row) (z : ℂ) :
    response R u (times P v) z = atC (AR.realize P) (R*z) * response R u v z := by
  simp only [times,response,Boundary12.output,Boundary12.product,plant,values,AR.row,AR.realize,
    Polynomial.map_mul,atC,Polynomial.eval₂_mul]
  ring

theorem times_cross (P Q : PA) (v w : PairA) :
    cross (times P v) (times Q w) = P * Q * cross v w := by
  unfold cross times
  ring

theorem multiply_at (P Q : PA) (z : ℂ) :
    atC (AR.realize (P*Q)) z = atC (AR.realize P) z * atC (AR.realize Q) z := by
  rw [AR.realize,Polynomial.map_mul]
  exact Boundary12.atC_mul _ _ _

theorem OnUnit.pair (hu : OnUnit n L R u) (hv : v ∈ L) (hw : w ∈ L)
    (hp : IsCoprime P Q) :
    Regular (response R u (times P v)) (response R u (times Q w)) := by
  refine ⟨Boundary12.product_diff (plant_diff _ _).differentiableOn hu.diff,
    Boundary12.product_diff (plant_diff _ _).differentiableOn hu.diff,fun z hz => ?_⟩
  rw [times_response,times_response]
  exact (Boundary12.no_common_zero ((realize_coprime (P,Q)).mpr hp) ((R:ℂ)*z)).imp
    (fun h => mul_ne_zero h (hu.avoid _ hv z hz)) (fun h => mul_ne_zero h (hu.avoid _ hw z hz))

theorem OnUnit.triple (hu : OnUnit n L R u) (hv : v ∈ L) (hw : w ∈ L) (hk : k ∈ L)
    (hd : simple L) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    {H : PA} (h₁ : cross w k = H * P) (h₂ : cross v k = H * Q)
    (hz : z ∈ Boundary12.D) (ho : ¬ ∃ r ∈ pool L, (r:ℂ) = R*z) :
    ordinary (response R u (times P v)) (response R u (times Q w)) z := by
  have hp := cross_away hd hw hk hwk ho
  have hq := cross_away hd hv hk hvk ho
  rw [h₁,multiply_at] at hp
  rw [h₂,multiply_at] at hq
  unfold ordinary
  rw [times_response,times_response]
  refine ⟨mul_ne_zero (right_ne_zero_of_mul hp) (hu.avoid v hv z hz),
    mul_ne_zero (right_ne_zero_of_mul hq) (hu.avoid w hw z hz),fun he => ?_⟩
  apply mul_ne_zero (cross_away hd hv hw hvw ho) (hu.avoid k hk z hz)
  have hj : atC (AR.realize (cross v w)) (R*z)*response R u k z =
      atC (AR.realize (cross v k)) (R*z)*response R u w z -
        atC (AR.realize (cross w k)) (R*z)*response R u v z := by
    rw [cross_at,cross_at,cross_at]
    exact Boundary12.det_product _ _ _ _
  rw [hj,h₁,h₂,multiply_at,multiply_at,mul_assoc,mul_assoc,he,sub_self]

def derivCost (n : ℕ) := 8*n^2*localCost

theorem OnUnit.auxiliary (hu : OnUnit n L R u) (hc : Caps n L a b)
    (hR : 0 < R) (hb : R ≤ (b:ℝ)) (hd : simple L)
    (hv : v ∈ L) (hw : w ∈ L) (hk : k ∈ L) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    ∃ i j : PairA, MatrixCap n b (i,j) ∧ cross i j ≠ 0 ∧
      Regular (response R u i) (response R u j) ∧
      ∀ x ∈ Boundary12.D, (1-‖x‖) * ‖wedge (response R u i) (response R u j) x‖ ≤
        derivCost n * mass (response R u i) (response R u j) x := by
  let W := NumericCode.Dense.reduction (cross w k,cross v k)
  let P := W.2.1.1
  let Q := W.2.1.2
  have ht : NumericCode.Dense.Reduces (cross w k,cross v k) W := NumericCode.Dense.reduction_spec _
  have h₁ : cross w k = W.1 * P := ht.1
  have h₂ : cross v k = W.1 * Q := ht.2.1
  have h₃ := hd w hw k hk hwk
  have h₄ := hd v hv k hk hvk
  rw [h₁] at h₃
  rw [h₂] at h₄
  have hr := hu.pair hv hw (P := P) (Q := Q) ht.coprime
  have hs (x) (hx : x ∈ Boundary12.D)
      (he : ¬ ordinary (response R u (times P v)) (response R u (times Q w)) x) :
      ∃ r ∈ pool L, (r:ℂ) = R*x := by
    by_contra h
    exact he (hu.triple hv hw hk hd hvw hvk hwk h₁ h₂ hx h)
  have hg : exceptionGap (response R u (times P v)) (response R u (times Q w)) ((n:ℝ)^2) :=
    fun _ hx he _ hy he' hne => hc.pool_gap hR hb hne (hs _ hy he') (hs _ hx he)
  refine ⟨times P v,times Q w,((hc.2.2.1 v hv).2.2 w hw).2.2 k hk,?_,hr,fun x hx => ?_⟩
  · rw [times_cross]
    exact mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul h₃) (right_ne_zero_of_mul h₄))
      (hd v hv w hw hvw)
  · unfold derivCost
    push_cast
    exact hr.separated (one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast (le_trans (by decide) hc.1)))
      hg hx

end Effective13
