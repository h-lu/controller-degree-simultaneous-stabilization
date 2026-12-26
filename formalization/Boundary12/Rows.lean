module

public import Boundary12.Statement
public import DegreeTools.DiskIndex
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Real polynomial rows and admissible rational representatives on the closed disk. -/

@[expose] public section
noncomputable section
open Polynomial DiskIndex Set Metric
open scoped ComplexConjugate

namespace Boundary12

@[simp] theorem atC_real (P : ℝ[X]) (x : ℝ) : atC P x = Complex.ofReal (P.eval x) :=
  eval₂_at_apply (algebraMap ℝ ℂ) x

@[simp] theorem atC_add (P Q : ℝ[X]) (z : ℂ) : atC (P+Q) z = atC P z + atC Q z :=
  eval₂_add ..
@[simp] theorem atC_sub (P Q : ℝ[X]) (z : ℂ) : atC (P-Q) z = atC P z - atC Q z :=
  map_sub (eval₂RingHom (algebraMap ℝ ℂ) z) P Q
@[simp] theorem atC_mul (P Q : ℝ[X]) (z : ℂ) : atC (P*Q) z = atC P z * atC Q z :=
  eval₂_mul ..
@[simp] theorem atC_neg (P : ℝ[X]) (z : ℂ) : atC (-P) z = -atC P z :=
  map_neg (eval₂RingHom (algebraMap ℝ ℂ) z) P
@[simp] theorem atC_one (z : ℂ) : atC 1 z = 1 := eval₂_one ..
@[simp] theorem atC_zero (z : ℂ) : atC 0 z = 0 := eval₂_zero ..
@[simp] theorem atC_X (z : ℂ) : atC X z = z := eval₂_X ..
@[simp] theorem atC_C (a : ℝ) (z : ℂ) : atC (C a) z = a :=
  eval₂_C (algebraMap ℝ ℂ) z

theorem atC_map (P : ℝ[X]) : atC P = fun z => (P.map (algebraMap ℝ ℂ)).eval z :=
  funext fun z => (eval_map _ z).symm

@[fun_prop] theorem atC_diff (P : ℝ[X]) : Differentiable ℂ (atC P) := by
  rw [atC_map]
  exact fun z => ((P.map (algebraMap ℝ ℂ)).hasDerivAt z).differentiableAt

@[fun_prop] theorem atC_cont (P : ℝ[X]) : Continuous (atC P) := (atC_diff P).continuous

@[simp] theorem atC_conj (P : ℝ[X]) (z : ℂ) : atC P (conj z) = conj (atC P z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [atC_add,hP,hQ,map_add]
  | monomial n a =>
    simp [atC, ← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_pow]

theorem values_diff (u : PairR) : Differentiable ℂ (values u) :=
  (atC_diff _).prodMk (atC_diff _)

theorem values_cont (u : PairR) : Continuous (values u) := (values_diff u).continuous

theorem bezout {v : PairR} (hv : IsCoprime v.1 v.2) :
    ∃ c : PairR, ∀ z, product (values v z) (values c z) = 1 := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨(a,b),fun z => ?_⟩
  have hc := congrArg (fun P => atC P z) h
  simpa [values,product,mul_comm] using hc

theorem no_common_zero {v : PairR} (hv : IsCoprime v.1 v.2) (z : ℂ) :
    atC v.1 z ≠ 0 ∨ atC v.2 z ≠ 0 := by
  obtain ⟨c,hc⟩ := bezout hv
  by_contra! h
  simpa [values,product,h.1,h.2] using hc z

theorem polynomial_admissible {v : PairR} {e : ℝ}
    (hc : IsCoprime v.1 v.2) (he : v.1.eval e ≠ 0) : Admissible e (values v) := by
  refine ⟨by simpa [values] using he, v.1, v.2, 1, univ, isOpen_univ, subset_univ _,
    fun z _ => ⟨by simp, no_common_zero hc z,?_⟩⟩
  simp [values]

theorem ambient_rows {p : ℕ} {e : ℝ} {V : Fin p → PairR} (hv : ProperRows e V) :
    Ambient e (rows V) := fun i => polynomial_admissible (hv i).1 (hv i).2

variable {e : ℝ} {w : Row}

theorem Admissible.nonzero (hw : Admissible e w) {z : ℂ} (hz : z ∈ E) :
    (w z).1 ≠ 0 ∨ (w z).2 ≠ 0 := by
  obtain ⟨_,D,N,Q,U,_,hs,hu⟩ := hw
  obtain ⟨hQ,h,hz'⟩ := hu z (hs (mem_closedBall_zero_iff.mp hz))
  rw [hz']
  exact h.imp (fun hd => div_ne_zero hd hQ) (fun hn => div_ne_zero hn hQ)

theorem Admissible.diff (hw : Admissible e w) : DifferentiableOn ℂ w E := by
  obtain ⟨_,D,N,Q,U,_,hs,hu⟩ := hw
  have hsub : E ⊆ U := fun _ hz => hs (mem_closedBall_zero_iff.mp hz)
  have hq : ∀ z ∈ E, atC Q z ≠ 0 := fun z hz => (hu z (hsub hz)).1
  exact (((atC_diff D).differentiableOn.div (atC_diff Q).differentiableOn hq).prodMk
    ((atC_diff N).differentiableOn.div (atC_diff Q).differentiableOn hq)).congr
      (fun z hz => (hu z (hsub hz)).2.2)

theorem Admissible.cont (hw : Admissible e w) : ContinuousOn w E := hw.diff.continuousOn

theorem Admissible.product_cont (hw : Admissible e w) (u : PairR) :
    ContinuousOn (fun z => product (w z) (values u z)) E :=
  (hw.cont.fst.mul (values_cont u).continuousOn.fst).add
    (hw.cont.snd.mul (values_cont u).continuousOn.snd)

/-- Clear the rational denominator. Its own logarithmic increment is zero. -/
theorem Admissible.avoid_of_inc (hw : Admissible e w) {u : PairR}
    (hn : ∀ z ∈ T, product (w z) (values u z) ≠ 0)
    (hi : Inc (fun z => product (w z) (values u z)) 0) :
    ∀ z ∈ E, product (w z) (values u z) ≠ 0 := by
  obtain ⟨_,D,N,Q,U,_,hs,hu⟩ := hw
  have hu' := fun z (hz : z ∈ E) => hu z (hs (mem_closedBall_zero_iff.mp hz))
  have hq : ∀ z ∈ E, atC Q z ≠ 0 := fun z hz => (hu' z hz).1
  let P := (D * u.1 + N * u.2).map (algebraMap ℝ ℂ)
  have he (z) (hz : z ∈ E) :
      product (w z) (values u z) * atC Q z = P.eval z := by
    rw [(hu' z hz).2.2]
    unfold P
    rw [eval_map]
    change _ = atC (D * u.1 + N * u.2) z
    simp only [product, values, atC_add, atC_mul]
    field_simp [hq z hz]
  have hp : ∀ z ∈ T, P.eval z ≠ 0 := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    rw [← he z hz']
    exact mul_ne_zero (hn z hz) (hq z hz')
  have hlog := (hi.mul_zero (inc_zero_of_disk (atC_cont Q).continuousOn hq)).congr
    (show EqOn _ (fun z => P.eval z) T from fun z hz => he z (sphere_subset_closedBall hz))
  intro z hz hh
  exact polynomial_nonzero P hp hlog z hz (by rw [← he z hz, hh, zero_mul])

end Boundary12
