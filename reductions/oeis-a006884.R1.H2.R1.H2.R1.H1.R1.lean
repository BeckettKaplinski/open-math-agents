import OMAReductions.R_oeis_a006884_R1_H2_R1_H2_R1
import Mathlib

/-!
Threshold split for H1 of oeis-a006884.R1.H2.R1.H2.R1 at j = 349.
For 250 ≤ j ≤ 349 an explicit number of Collatz steps reaches 1 from 729 * j + 161
(checked by kernel evaluation). The leftover is the same statement for j > 349.
-/

namespace OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a006884

def H1 : Prop :=
  ∀ j : ℕ, 250 ≤ j → j ≤ 349 → ∃ t : ℕ, collatz^[t] (729 * j + 161) = 1

def H2 : Prop :=
  ∀ j : ℕ, 349 < j → ∃ t : ℕ, collatz^[t] (729 * j + 161) = 1

theorem H1_holds : H1 := by
  intro j hlo hhi
  interval_cases j
  · exact ⟨240, by decide +kernel⟩
  · exact ⟨85, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨116, by decide +kernel⟩
  · exact ⟨139, by decide +kernel⟩
  · exact ⟨54, by decide +kernel⟩
  · exact ⟨85, by decide +kernel⟩
  · exact ⟨147, by decide +kernel⟩
  · exact ⟨147, by decide +kernel⟩
  · exact ⟨85, by decide +kernel⟩
  · exact ⟨41, by decide +kernel⟩
  · exact ⟨77, by decide +kernel⟩
  · exact ⟨103, by decide +kernel⟩
  · exact ⟨54, by decide +kernel⟩
  · exact ⟨191, by decide +kernel⟩
  · exact ⟨191, by decide +kernel⟩
  · exact ⟨129, by decide +kernel⟩
  · exact ⟨160, by decide +kernel⟩
  · exact ⟨98, by decide +kernel⟩
  · exact ⟨147, by decide +kernel⟩
  · exact ⟨85, by decide +kernel⟩
  · exact ⟨121, by decide +kernel⟩
  · exact ⟨142, by decide +kernel⟩
  · exact ⟨41, by decide +kernel⟩
  · exact ⟨67, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨111, by decide +kernel⟩
  · exact ⟨235, by decide +kernel⟩
  · exact ⟨160, by decide +kernel⟩
  · exact ⟨111, by decide +kernel⟩
  · exact ⟨160, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨173, by decide +kernel⟩
  · exact ⟨129, by decide +kernel⟩
  · exact ⟨129, by decide +kernel⟩
  · exact ⟨204, by decide +kernel⟩
  · exact ⟨85, by decide +kernel⟩
  · exact ⟨142, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨173, by decide +kernel⟩
  · exact ⟨248, by decide +kernel⟩
  · exact ⟨155, by decide +kernel⟩
  · exact ⟨217, by decide +kernel⟩
  · exact ⟨217, by decide +kernel⟩
  · exact ⟨72, by decide +kernel⟩
  · exact ⟨142, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨186, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨67, by decide +kernel⟩
  · exact ⟨155, by decide +kernel⟩
  · exact ⟨36, by decide +kernel⟩
  · exact ⟨124, by decide +kernel⟩
  · exact ⟨67, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨186, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨111, by decide +kernel⟩
  · exact ⟨62, by decide +kernel⟩
  · exact ⟨261, by decide +kernel⟩
  · exact ⟨62, by decide +kernel⟩
  · exact ⟨191, by decide +kernel⟩
  · exact ⟨54, by decide +kernel⟩
  · exact ⟨230, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨75, by decide +kernel⟩
  · exact ⟨106, by decide +kernel⟩
  · exact ⟨168, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨75, by decide +kernel⟩
  · exact ⟨124, by decide +kernel⟩
  · exact ⟨199, by decide +kernel⟩
  · exact ⟨106, by decide +kernel⟩
  · exact ⟨49, by decide +kernel⟩
  · exact ⟨124, by decide +kernel⟩
  · exact ⟨124, by decide +kernel⟩
  · exact ⟨75, by decide +kernel⟩
  · exact ⟨168, by decide +kernel⟩
  · exact ⟨67, by decide +kernel⟩
  · exact ⟨106, by decide +kernel⟩
  · exact ⟨75, by decide +kernel⟩
  · exact ⟨49, by decide +kernel⟩
  · exact ⟨212, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨150, by decide +kernel⟩
  · exact ⟨181, by decide +kernel⟩
  · exact ⟨119, by decide +kernel⟩
  · exact ⟨150, by decide +kernel⟩
  · exact ⟨93, by decide +kernel⟩
  · exact ⟨57, by decide +kernel⟩
  · exact ⟨119, by decide +kernel⟩
  · exact ⟨88, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨62, by decide +kernel⟩
  · exact ⟨181, by decide +kernel⟩
  · exact ⟨88, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨80, by decide +kernel⟩
  · exact ⟨57, by decide +kernel⟩

theorem main : H1 → H2 → OMA.R_oeis_a006884_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 349 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1
