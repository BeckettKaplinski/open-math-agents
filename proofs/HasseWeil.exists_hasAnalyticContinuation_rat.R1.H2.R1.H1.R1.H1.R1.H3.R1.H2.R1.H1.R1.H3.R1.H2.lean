import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

-- Credit: @drdedge

/-!
# Finitely many exceptional rational primes

Outside the prime divisors of three times the absolute discriminant,
the ramification index is one. The inertia subgroup is therefore trivial.
-/

open NumberField
open scoped Classical
noncomputable section

end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro L _ _
  letI : NumberField L := NumberField.of_module_finite ℚ L
  refine ⟨3 * (NumberField.discr L).natAbs,
    Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)),
    dvd_mul_right _ _, ?_⟩
  intro p hp hS
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hd : ¬ (p : ℤ) ∣ NumberField.discr L := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact fun h => hS (dvd_mul_of_dvd_right h 3)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : I.IsMaximal := hp'.isMaximal_span_singleton
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Finite (ℤ ⧸ I) :=
    Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).toEquiv.symm
  obtain ⟨P, hP, hI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) I
  have hm : ((p : ℤ) : 𝓞 L) ∈ P := (Ideal.liesOver_span_iff hP.ne_top hp').mp hI
  letI : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L) hp').mp hd P hP hI
  have hbot : P.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
    rw [Subgroup.eq_bot_iff_card, Ideal.card_inertia_eq_ramificationIdxIn I P,
      Ideal.ramificationIdxIn_eq_ramificationIdx I P (L ≃ₐ[ℚ] L),
      Ideal.ramificationIdx_eq_one P ℤ]
  refine ⟨P, hP, hm, ?_⟩
  intro τ hτ
  change ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = τ (x : L) ∧ y - x ∈ P at hτ
  have hmem : τ ∈ P.inertia (L ≃ₐ[ℚ] L) := by
    change ∀ x : 𝓞 L, τ • x - x ∈ P
    intro x
    obtain ⟨y, hy, hyP⟩ := hτ x
    have he : y = τ • x := RingOfIntegers.ext hy
    rwa [← he]
  rw [hbot] at hmem
  exact Subgroup.mem_bot.mp hmem
