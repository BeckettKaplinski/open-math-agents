import OMAReductions.R_wp_leopoldt_s_conjecture_R1

namespace OMA.R_wp_leopoldt_s_conjecture_R1_H2_R1

open NumberField OMA.S_wp_leopoldt_s_conjecture

private lemma exists_normalized_relation {K : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K)
    {m : ℕ} (u : Fin m → (𝓞 K)ˣ) {b : Fin m → ℚ_[p]}
    (hrel : ∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0)
    {j : Fin m} (hbj : b j ≠ 0) :
    ∃ (c : Fin m → ℚ_[p]) (i₀ : Fin m),
      c i₀ = 1 ∧ (∀ i, ‖c i‖ ≤ 1) ∧
      ∀ v, ∑ i, scalar v (c i) * localLog v.val (u i) = 0 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖) hne
  have hbi₀_pos : 0 < ‖b i₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hbj) (hi₀max j (Finset.mem_univ j))
  have hbi₀_ne : b i₀ ≠ 0 := norm_pos_iff.mp hbi₀_pos
  let c : Fin m → ℚ_[p] := fun i => (b i₀)⁻¹ * b i
  refine ⟨c, i₀, inv_mul_cancel₀ hbi₀_ne, ?_, ?_⟩
  · intro i
    dsimp only [c]
    rw [norm_mul, norm_inv]
    have hle : ‖b i‖ ≤ ‖b i₀‖ := hi₀max i (Finset.mem_univ i)
    calc ‖b i₀‖⁻¹ * ‖b i‖ ≤ ‖b i₀‖⁻¹ * ‖b i₀‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ hbi₀_pos.ne'
  · intro v
    have hsum : ∑ i, scalar v (c i) * localLog v.val (u i) =
        scalar v (b i₀)⁻¹ * ∑ i, scalar v (b i) * localLog v.val (u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c]
      rw [map_mul, mul_assoc]
    rw [hsum, hrel v, mul_zero]

/-- Single-unit non-vanishing (`m = 1`): every infinite-order global unit `u₀ ∈ (𝓞 K)ˣ` has
nonzero `p`-adic logarithm at some place `v ∣ p`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Infinite (𝓞 K)ˣ →
    ¬ (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime] (u₀ : (𝓞 K)ˣ),
      (∀ a : ℤ, u₀ ^ a = 1 → a = 0) →
      ∃ v : PlaceAbove K p, localLog v.val u₀ ≠ 0

/-- Primitive `ℤ_[p]`-normalized linear independence (`m ≥ 2`): among `m ≥ 2` multiplicatively
independent units of a non-abelian number field, no normalized `p`-adic integral relation
(`‖c i‖ ≤ 1`, `c i₀ = 1`) annihilates `localLog v (u i)` simultaneously at all places `v ∣ p`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Infinite (𝓞 K)ˣ →
    ¬ (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime]
      (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K),
      (∀ v, Continuous (scalar v)) →
      (∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
        Continuous s' → s' = scalar v) →
      ∀ (m : ℕ), 2 ≤ m → ∀ u : Fin m → (𝓞 K)ˣ,
        (∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) →
        ∀ (c : Fin m → ℚ_[p]) (i₀ : Fin m),
          c i₀ = 1 → (∀ i, ‖c i‖ ≤ 1) →
          ¬ ∀ v, ∑ i, scalar v (c i) * localLog v.val (u i) = 0

theorem main : H1 → H2 → OMA.R_wp_leopoldt_s_conjecture_R1.H2 := by
  intro hSingle hMulti K _ _ hinf hnonab p _ scalar hcont huniq m hm1 u hu b hrel j
  by_contra hbj
  obtain ⟨c, i₀, hci₀, hcnorm, hcrel⟩ := exists_normalized_relation p scalar u hrel hbj
  by_cases hm : m = 1
  · subst hm
    have hu0 : ∀ a : ℤ, (u 0) ^ a = 1 → a = 0 := by
      intro a ha
      have hprod : (∏ i : Fin 1, (u i) ^ (fun _ : Fin 1 => a) i) = 1 := by
        simpa using ha
      exact hu (fun _ => a) hprod 0
    obtain ⟨v, hv⟩ := hSingle K hinf hnonab p (u 0) hu0
    have h0eq : i₀ = 0 := Subsingleton.elim i₀ 0
    subst h0eq
    have hv0 := hcrel v
    simp only [Fin.sum_univ_one, hci₀, map_one, one_mul] at hv0
    exact hv hv0
  · exact hMulti K hinf hnonab p scalar hcont huniq m (by omega) u hu c i₀ hci₀ hcnorm hcrel

end OMA.R_wp_leopoldt_s_conjecture_R1_H2_R1
