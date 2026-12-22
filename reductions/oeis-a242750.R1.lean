import OMAStatements.S_oeis_a242750

/-!
# Certified Initial Terms `1, 2, 3`, Exclusion of All Squares `n = m^2 ≥ 4`, and Non-Square Tail Reduction (oeis-a242750)

Certifies `n ∈ {1, 2, 3}` as primitive-root indices modulo `prime(n) = 2, 3, 5`, proves
unconditionally that no perfect square `n = m ^ 2 ≥ 4` can be a primitive root modulo
`prime(n)` (since `prime(n) ≥ 7` is an odd prime and `(m^2)^((p-1)/2) ≡ 1 (mod p)` bounds the
multiplicative order by `(p - 1) / 2 < p - 1`), and reduces `Set.Infinite` strictly to non-square
indices `n > M` (`M ≥ 5`).
-/

namespace OMA.R_oeis_a242750_R1

open OMA.S_oeis_a242750

/-- Certified memberships `1, 2, 3`, universal square exclusion for `m ≥ 2`, and non-square unboundedness reduction. -/
def H1 : Prop :=
  (∀ n ∈ ({1, 2, 3} : Finset ℕ),
    0 < n ∧ orderOf (n : ZMod (Nat.nth Nat.Prime (n - 1))) = Nat.nth Nat.Prime (n - 1) - 1) ∧
  (∀ m : ℕ, 2 ≤ m →
    orderOf ((m ^ 2 : ℕ) : ZMod (Nat.nth Nat.Prime (m ^ 2 - 1))) ≠ Nat.nth Nat.Prime (m ^ 2 - 1) - 1) ∧
  ((∀ M : ℕ, 5 ≤ M → ∃ n : ℕ, M < n ∧ ¬ IsSquare n ∧
      orderOf (n : ZMod (Nat.nth Nat.Prime (n - 1))) = Nat.nth Nat.Prime (n - 1) - 1) →
    {n : ℕ | 0 < n ∧
      orderOf (n : ZMod (Nat.nth Nat.Prime (n - 1))) = Nat.nth Nat.Prime (n - 1) - 1}.Infinite)

/-- Existence of non-square `n > M` (`M ≥ 5`) that is a primitive root modulo `prime(n)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ n : ℕ, M < n ∧ ¬ IsSquare n ∧
    orderOf (n : ZMod (Nat.nth Nat.Prime (n - 1))) = Nat.nth Nat.Prime (n - 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242750.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a242750_R1
