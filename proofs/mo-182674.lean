import OMAStatements.S_mo_182674

open OMA.S_mo_182674

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ 257 - 1, Polynomial.monic_X_pow_sub_C 1 (by norm_num), by
      simp [hζ.pow_eq_one]⟩
  haveI : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  let e : ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ})) ≃*
      (ZMod 257)ˣ :=
    IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ})
      (Polynomial.cyclotomic.irreducible_rat (n := 257) (by norm_num))
  haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out]
