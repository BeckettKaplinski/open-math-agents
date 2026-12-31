import OMAReductions.R_oeis_a054414_R1
import Mathlib

open OMA.S_oeis_a054414

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a054414_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 1024 ≤ k → k % 486 ∈ ([22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476] : List ℕ) → k = 1024 → 0 ∈ Nat.digits 3 (2^k)
def H2 : Prop := ∀ k : ℕ, 1024 ≤ k → k % 486 ∈ ([22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476] : List ℕ) → k ≠ 1024 → 0 ∈ Nat.digits 3 (2^k)
theorem main : H1 → H2 → OMA.R_oeis_a054414_R1.H1 := by
  intro hA hB k
  intro h1
  intro h2
  by_cases h : k = 1024
  · exact hA k h1 h2 h
  · exact hB k h1 h2 h
end OMA.R_oeis_a054414_R1_H1_R1
