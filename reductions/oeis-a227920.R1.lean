import OMAStatements.S_oeis_a227920

/-!
Split of the two Sophie Germain / twin prime decomposition conjectures into their separate halves.

The target is a conjunction of two unrelated statements, so each conjunct is implied by it and neither step can
be false unless it is.  Pairing them recovers the target.  The division is worth making because the two halves
have different shapes: the first asks for a decomposition with an ordering constraint on the parts and a twin
prime condition on a product, the second drops the ordering and asks instead for a fourth Sophie Germain
condition, so a proof of either tells one little about the other.
-/

namespace OMA.R_oeis_a227920_R1

/-- The ordered decomposition with a twin prime product. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 14 → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ x < z ∧ y ≠ z ∧ n = x + y + z ∧
    OMA.S_oeis_a227920.SG (6 * x - 1) ∧ OMA.S_oeis_a227920.SG (6 * y - 1) ∧
    OMA.S_oeis_a227920.SG (6 * x * y - 1) ∧ OMA.S_oeis_a227920.TP x ∧
    OMA.S_oeis_a227920.TP z ∧ OMA.S_oeis_a227920.TP (x * z)

/-- The unordered decomposition with a fourth Sophie Germain condition. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧
    OMA.S_oeis_a227920.SG (6 * x - 1) ∧ OMA.S_oeis_a227920.SG (6 * y - 1) ∧
    OMA.S_oeis_a227920.SG (6 * x * y - 1) ∧ OMA.S_oeis_a227920.SG (6 * z - 1) ∧
    OMA.S_oeis_a227920.TP x ∧ OMA.S_oeis_a227920.TP y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227920.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a227920_R1
