import OMAStatements.S_wp_are_there_infinitely_many_cluster_primes

-- Reduction wp-are-there-infinitely-many-cluster-primes.R1 of Are there infinitely many cluster primes?
-- Credit: @adavidzh

namespace OMA.R_wp_are_there_infinitely_many_cluster_primes_R1
open OMA.S_wp_are_there_infinitely_many_cluster_primes

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsClusterPrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsClusterPrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_are_there_infinitely_many_cluster_primes.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_wp_are_there_infinitely_many_cluster_primes_R1
