import OMAReductions.R_oeis_a324296_R1
import Mathlib
-- Credit: @yxchen-leo
-- A324296.R1.H1. The table starts at m = 2. Positions start at the units digit.

theorem OMA.solution : OMA.R_oeis_a324296_R1.H1 := fun m h h1 => by
  obtain ⟨k, a, b, i, -, c⟩ := ((by decide +kernel : ∀ m ≤ 200, m < 2 ∨ ∃ k < 17, 1 ≤ k ∧ ∃ i < 12,
    i + 1 < (Nat.digits 10 (m ^ k)).length ∧
      (Nat.digits 10 (m ^ k)).getD i 0 = (Nat.digits 10 (m ^ k)).getD (i + 1) 0) m h).resolve_left (by omega)
  exact ⟨k, b, by omega, i, c⟩
