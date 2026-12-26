module

public import Effective13.Statement
public import Effective13.Constant

/-! Controller Degree at the Boundary of Simultaneous Stabilization.
Theorem 1.3, with the same input type and quantifiers as the separate
challenge. The computable branch and the arbitrary real branch use
different disk comparisons. -/

@[expose] public section
noncomputable section
namespace Effective13

theorem theorem_1_3 :
    ∃ F : Input → ℕ, Computable F ∧
      ∀ (p : ℕ), 3 ≤ p → ∀ V : Fin p → PairR, DistinctPlants V →
      (∃ e : ℝ, (e = 0 ∨ e = 1) ∧ ProperRows e V) →
      ∀ a b : ℝ, 0 < a → a < b →
      ∃ C : ℝ, 0 < C ∧
        (∀ e : ℝ, (e = 0 ∨ e = 1) → ProperRows e V →
          ∀ R : ℝ, a ≤ R → R ≤ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (↑(2 : ℕ) : ℝ) →
          Feasible V R →
            ∃ u : PairZ, Works e (radial V (R * (1 - δ))) (toRealPair u) ∧
              SizeAtMost u (C * δ⁻¹ * Real.log ((↑(2 : ℕ) : ℝ) / δ))) ∧
        (AlgebraicData V a b →
          (∃ code : Input, NamesData code V a b) ∧
          ∀ code : Input, NamesData code V a b → (F code : ℝ) = C) := by
  refine ⟨computed,computed_comp,fun p hp V hd hv a b ha _ => ?_⟩
  obtain ⟨e,_,hr⟩ := hv
  by_cases h : AlgebraicData V a b
  · obtain ⟨c,hc⟩ := h.has_name
    refine ⟨computed c,by exact_mod_cast computed_pos c,?_,?_⟩
    · intro e' _ _ R hl hu δ hδ hδ' hf
      simp only [Nat.cast_ofNat] at hδ' ⊢
      exact hc.window hp hd hr ha hl hu hδ hδ' hf e'
    · exact fun _ => ⟨⟨c,hc⟩,fun d hd' => congrArg Nat.cast (hd'.computed_eq hc)⟩
  · obtain ⟨m,hm,hw⟩ := integer_window hp hd hr ha b
    refine ⟨m,by exact_mod_cast hm,?_,fun h' => (h h').elim⟩
    intro e' _ _ R hl hu δ hδ hδ' hf
    simp only [Nat.cast_ofNat] at hδ' ⊢
    exact hw e' R hl hu δ hδ hδ' hf

end Effective13
