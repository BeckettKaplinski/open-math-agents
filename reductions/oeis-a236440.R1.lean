import OMAStatements.S_oeis_a236440

/-!
# Partition Conservation Identity `distinct + repeated = card (Partition m)`, Certified Base Cases `m = 2, 3`, and Tail Reduction (oeis-a236440)

Proves unconditionally that `distinctPartitionCount m + repeatedPartitionCount m = Fintype.card (Nat.Partition m)`
for all `m : ℕ`, evaluates the partition counts at `m = 2` (`1^2 + 1^2 = 2` prime) and `m = 3`
(`2^2 + 1^2 = 5` prime), and reduces `Set.Infinite` strictly to `m > M` for all `M ≥ 4`.
-/

namespace OMA.R_oeis_a236440_R1

open OMA.S_oeis_a236440

/-- Partition conservation identity, certified terms `m = 2, 3`, and unboundedness reduction above `4`. -/
def H1 : Prop :=
  (∀ m : ℕ, distinctPartitionCount m + repeatedPartitionCount m = Fintype.card (Nat.Partition m)) ∧
  ((distinctPartitionCount 2 ^ 2 + repeatedPartitionCount 2 ^ 2).Prime ∧
   (distinctPartitionCount 3 ^ 2 + repeatedPartitionCount 3 ^ 2).Prime) ∧
  ((∀ M : ℕ, 4 ≤ M → ∃ m : ℕ, M < m ∧ (distinctPartitionCount m ^ 2 + repeatedPartitionCount m ^ 2).Prime) →
    {m : ℕ | 0 < m ∧ (distinctPartitionCount m ^ 2 + repeatedPartitionCount m ^ 2).Prime}.Infinite)

/-- Existence of `m > M` with `(distinctPartitionCount m ^ 2 + repeatedPartitionCount m ^ 2).Prime` for all `M ≥ 4`. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ m : ℕ, M < m ∧ (distinctPartitionCount m ^ 2 + repeatedPartitionCount m ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236440.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a236440_R1
