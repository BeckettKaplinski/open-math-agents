import OMAStatements.S_arxiv_2509_20144
import Mathlib

namespace OMA.R_arxiv_2509_20144_R1

open Module OMA.S_arxiv_2509_20144

/-- The local factor model has finitely many places and at least one. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ), g.Monic → Irreducible g →
    Finite (LocalFactor p g) ∧
    Nonempty (LocalFactor p g)

/-- The logarithmic product formula for localized units. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) (hg : g.Monic), Irreducible g →
    ∀ [Fintype (LocalFactor p g)] (x : AdjoinRoot g),
      IsPUnit p x →
        ∑ i, logNorm p hg x i = 0

/-- Every nonzero functional vanishing on constants detects a localized unit. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) (hg : g.Monic), Irreducible g →
    ∀ L : Dual ℚ_[p] (LocalFactor p g → ℚ_[p]),
      L 1 = 0 → L ≠ 0 → ∃ x : AdjoinRoot g, IsPUnit p x ∧
        L (logNorm p hg x) ≠ 0

lemma rank_from_separation {K ι : Type} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]
    (S : Set (ι → K)) (balance : ∀ v ∈ S, ∑ i, v i = 0)
    (detect : ∀ L : Dual K (ι → K), L 1 = 0 → L ≠ 0 → ∃ v ∈ S, L v ≠ 0) :
    finrank K (Submodule.span K S) + 1 = Nat.card ι := by
  let W := Submodule.span K S
  let σ : (ι → K) →ₗ[K] K := ∑ i : ι, LinearMap.proj i
  have nz : σ 1 ≠ 0 := by
    simp [σ, Fintype.card_ne_zero]
  have inc : W ≤ LinearMap.ker σ := by
    apply Submodule.span_le.mpr
    intro v hv
    change σ v = 0
    simpa [σ] using balance v hv
  have full : W ⊔ K ∙ (1 : ι → K) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro L hL
    have zero := (Submodule.mem_dualAnnihilator L).mp hL
    change L = 0
    by_contra ne
    obtain ⟨v, hv, h⟩ := detect L (zero 1 (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))) ne
    exact h (zero v (Submodule.mem_sup_left (Submodule.subset_span hv)))
  have eq : W = LinearMap.ker σ := by
    refine le_antisymm inc ?_
    intro v hv
    have mem : v ∈ W ⊔ K ∙ (1 : ι → K) := by rw [full]; trivial
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp mem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have z : σ w = 0 := inc hw
    change σ (w + a • (1 : ι → K)) = 0 at hv
    rw [map_add, z, zero_add, map_smul, smul_eq_mul] at hv
    simpa [(mul_eq_zero.mp hv).resolve_right nz] using hw
  have onto : Function.Surjective σ := by
    intro a
    exact ⟨(a / σ 1) • (1 : ι → K), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ nz]⟩
  have rank := σ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_self, finrank_pi] at rank
  change finrank K W + 1 = _
  rw [eq, Nat.add_comm, Nat.card_eq_fintype_card]
  exact rank

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2509_20144.main := by
  intro places formula separate p _ g hg hi
  obtain ⟨finite, inhabited⟩ := places p g hg hi
  let : Fintype (LocalFactor p g) := Fintype.ofFinite _
  apply rank_from_separation
  · rintro _ ⟨x, hx, rfl⟩
    exact formula p g hg hi x hx
  · intro L hL ne
    obtain ⟨x, hx, hn⟩ := separate p g hg hi L hL ne
    exact ⟨_, ⟨x, hx, rfl⟩, hn⟩

end OMA.R_arxiv_2509_20144_R1
