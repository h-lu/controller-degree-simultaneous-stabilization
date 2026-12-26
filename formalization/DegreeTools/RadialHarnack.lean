module

public import DegreeTools.HalfPlane
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Harnack comparison along a radius, retaining the sharp ratio needed
when the distance to the boundary doubles. -/

@[expose] public section
noncomputable section
open Metric Set InnerProductSpace Excitation

namespace DiskBounds

variable {s r q : ℝ} {ξ c : ℂ} {H : ℂ → ℝ}

theorem toDisk_open {p : ℂ} (hp : p ∈ rightOpen) : ‖toDisk p‖ < 1 := by
  change 0 < p.re at hp
  rw [toDisk,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (plus_one_ne hp.le)),one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_one_sq,norm_add_one_sq]
  linarith

def chart (c : ℂ) (s : ℝ) (ξ p : ℂ) := c + s * toDisk p * ξ

theorem chart_mem (hs : 0 < s) (hξ : ‖ξ‖ = 1) {p : ℂ} (hp : p ∈ rightOpen) :
    chart c s ξ p ∈ ball c s := by
  rw [mem_ball,dist_eq_norm,chart,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hs.le,hξ,mul_one]
  exact mul_lt_of_lt_one_right hs (toDisk_open hp)

theorem chart_at (c ξ : ℂ) (hr : 0 ≤ r) (hrs : r < s) :
    chart c s ξ ((s+r)/(s-r)) = c + r*ξ := by
  have hs := hr.trans_lt hrs
  have h₁ : (s:ℂ) - r ≠ 0 := by exact_mod_cast (sub_pos.mpr hrs).ne'
  have h₂ : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold chart toDisk
  congr 2
  field_simp
  ring_nf
  field_simp

theorem harnack_ray (h : HarmonicOnNhd H (ball c s))
    (hp : ∀ z ∈ ball c s, 0 < H z) (hξ : ‖ξ‖ = 1) (hq : 0 ≤ q) (hqr : q ≤ r) (hrs : r < s) :
    H (c + r*ξ) ≤ (s+r)*(s-q)/((s-r)*(s+q)) * H (c + q*ξ) := by
  have hr := hq.trans hqr
  have hs := hr.trans_lt hrs
  have hqs := hqr.trans_lt hrs
  let a := (s+q)/(s-q)
  let b := (s+r)/(s-r)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hab : a ≤ b := (div_le_div_iff₀ (by linarith : 0 < s-q) (sub_pos.mpr hrs)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hqr hs.le])
  have hb := (one_le_div ha).mpr hab
  obtain ⟨g,hg,heg⟩ := h.exists_analyticOnNhd_ball_re_eq
  have he {z} (hz : z ∈ ball c s) : (g z).re = H z := heg hz
  let f := fun p : ℂ => chart c s ξ (a*p)
  have hpa (p) (ht : p ∈ rightOpen) : a*p ∈ rightOpen := by
    change 0 < ((a:ℂ)*p).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos ha ht
  have hf (p) (ht : p ∈ rightOpen) : f p ∈ ball c s := chart_mem hs hξ (hpa p ht)
  have hd : DifferentiableOn ℂ (g ∘ f) rightOpen := by
    intro p ht
    apply ((hg _ (hf p ht)).differentiableAt.comp p _).differentiableWithinAt
    have hn := plus_one_ne (show 0 < ((a:ℂ)*p).re from hpa p ht).le
    unfold f chart toDisk
    fun_prop (disch := exact hn)
  have hx := harnack_bound hd (fun p ht => by
    rw [Function.comp_apply,he (hf p ht)]; exact hp _ (hf p ht)) hb
  have hb' : ((b/a : ℝ) : ℂ) ∈ rightOpen := by
    change 0 < ((b/a : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; exact zero_lt_one.trans_le hb
  have ho : (1:ℂ) ∈ rightOpen := by simp [rightOpen]
  rw [Function.comp_apply,Function.comp_apply,he (hf _ hb'),he (hf _ ho)] at hx
  have he₁ : f 1 = c + q*ξ := by
    simp only [f,mul_one,a,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub]
    exact chart_at _ _ hq hqs
  have he₂ : f (b/a : ℝ) = c + r*ξ := by
    have he' : (a:ℂ) * ((b/a : ℝ) : ℂ) = b := by exact_mod_cast mul_div_cancel₀ b ha.ne'
    simp only [f,he']
    simp only [b,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub]
    exact chart_at _ _ hr hrs
  rw [he₁,he₂,show b/a = (s+r)*(s-q)/((s-r)*(s+q)) by unfold a b; rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_div_div]] at hx
  exact hx

end DiskBounds
