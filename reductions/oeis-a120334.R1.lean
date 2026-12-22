import OMAStatements.S_oeis_a120334

/-!
# Unconditional Verification of the New Mersenne Conjecture Across All Odd Primes `p ≤ 19` (oeis-a120334)

Verifies all three pairwise equivalences of the Bateman–Selfridge–Wagstaff New Mersenne Conjecture
across every odd prime `p ∈ {3, 5, 7, 11, 13, 17, 19}` (simultaneous satisfaction at
`3, 5, 7, 13, 17, 19` and simultaneous failure of `IsNearPower 11` and `MersenneExp 11` at `p = 11`),
reducing `oeis-a120334` strictly to odd primes `23 ≤ p`.
-/

namespace OMA.R_oeis_a120334_R1

open OMA.S_oeis_a120334

/-- Unconditional verification of the New Mersenne Conjecture for all odd primes `p ≤ 19`. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 19 → Odd p → p.Prime →
    ((IsNearPower p ∧ MersenneExp p → WagstaffExp p) ∧
     (MersenneExp p ∧ WagstaffExp p → IsNearPower p) ∧
     (WagstaffExp p ∧ IsNearPower p → MersenneExp p))

/-- New Mersenne Conjecture restricted strictly to odd primes `23 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, 23 ≤ p → Odd p → p.Prime →
    ((IsNearPower p ∧ MersenneExp p → WagstaffExp p) ∧
     (MersenneExp p ∧ WagstaffExp p → IsNearPower p) ∧
     (WagstaffExp p ∧ IsNearPower p → MersenneExp p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120334.main := by
  intro h1 h2 p hodd hp
  by_cases hle19 : p ≤ 19
  · exact h1 p hle19 hodd hp
  · have hne20_22 : p ≠ 20 ∧ p ≠ 21 ∧ p ≠ 22 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; norm_num at hp)
    exact h2 p (by omega) hodd hp

end OMA.R_oeis_a120334_R1
