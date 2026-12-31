import OMAStatements.S_mo_385724

-- Reduction mo-385724.R1 of Estimating the deficiency of a group from above
-- Credit: @adavidzh

namespace OMA.R_mo_385724_R1
open OMA.S_mo_385724

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ rels : Finset (FreeGroup (Fin n)),
    rels.card = n ∧ Nonempty (PresentedGroup (rels : Set (FreeGroup (Fin n))) ≃* ThompsonV)

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ rels : Finset (FreeGroup (Fin n)),
    rels.card = n ∧ Nonempty (PresentedGroup (rels : Set (FreeGroup (Fin n))) ≃* ThompsonV)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_385724.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_385724_R1
