import OMAStatements.S_e_lll_loglog_c2

-- Reduction e-lll-loglog-c2.R1 of Distributed Lovász Local Lemma in O(log log n) rounds
-- Credit: @adavidzh

namespace OMA.R_e_lll_loglog_c2_R1
open OMA.S_e_lll_loglog_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℕ), c % 2 = 0 ∧ 2 ≤ c ∧
      ∀ d : ℕ, 2 ≤ d →
        ∃ (K : ℕ) (out : LocalView → List ℕ),
          1 ≤ K ∧
          ∀ (n m : ℕ) (I : VarLLL n m) (id : Fin n → ℕ),
            4 ≤ n →
            Function.Injective id →
            (∀ i : Fin n, id i < n ^ 4) →
            HasMaxDegLE I d →
            (∀ i : Fin n, badProb I i * (d : ℝ) ^ c < (1 : ℝ) / 2) →
            let T := K * (Nat.log 2 (Nat.log 2 n + 1) + 1)
            let good : (Fin n → ℝ) → Prop := fun ρ =>
              let view := ballView (depGraph I) id (initInfo I id d ρ) T
              ∃ v : (j : Fin m) → Fin (I.dom j),
                ∀ i : Fin n,
                  badFor I i v = false ∧
                  out (view i) = (I.vars i).map (fun j => (v j).val)
            ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧
              (∀ ρ ∈ G, (∀ i : Fin n, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧ good ρ) ∧
              ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ MeasureTheory.volume G

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℕ), c % 2 ≠ 0 ∧ 2 ≤ c ∧
      ∀ d : ℕ, 2 ≤ d →
        ∃ (K : ℕ) (out : LocalView → List ℕ),
          1 ≤ K ∧
          ∀ (n m : ℕ) (I : VarLLL n m) (id : Fin n → ℕ),
            4 ≤ n →
            Function.Injective id →
            (∀ i : Fin n, id i < n ^ 4) →
            HasMaxDegLE I d →
            (∀ i : Fin n, badProb I i * (d : ℝ) ^ c < (1 : ℝ) / 2) →
            let T := K * (Nat.log 2 (Nat.log 2 n + 1) + 1)
            let good : (Fin n → ℝ) → Prop := fun ρ =>
              let view := ballView (depGraph I) id (initInfo I id d ρ) T
              ∃ v : (j : Fin m) → Fin (I.dom j),
                ∀ i : Fin n,
                  badFor I i v = false ∧
                  out (view i) = (I.vars i).map (fun j => (v j).val)
            ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧
              (∀ ρ ∈ G, (∀ i : Fin n, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧ good ρ) ∧
              ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ MeasureTheory.volume G

theorem main : H1 → H2 →
    type_of% @OMA.S_e_lll_loglog_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_e_lll_loglog_c2_R1
