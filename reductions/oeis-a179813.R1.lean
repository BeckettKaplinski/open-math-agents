import OMAStatements.S_oeis_a179813
import Mathlib

/-!
# Reduction R1 for oeis-a179813

Credit: @svengeboers

Collapses the 20 infinite record bounds using list monotonicity (`H1`) into 19 bounded
finite intervals plus a single tail `84 ≤ x` (`H2`).
-/

namespace OMA.R_oeis_a179813_R1

open OMA.S_oeis_a179813

def H1 : Prop :=
  ∀ i : ℕ, i < 19 →
    (records.getD i (0, 0)).1 ≤ (records.getD (i + 1) (0, 0)).1 ∧
    (records.getD i (0, 0)).2 ≤ (records.getD (i + 1) (0, 0)).2

def H2 : Prop :=
  (∀ i : ℕ, i < 19 → ∀ x y : ℕ,
    (records.getD i (0, 0)).1 ≤ x → x < (records.getD (i + 1) (0, 0)).1 →
    ¬ IsSquare x → y ^ 2 < x ^ 15 → (records.getD i (0, 0)).2 ≤ x ^ 15 - y ^ 2) ∧
  (∀ x y : ℕ, 84 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 15 → 30037885135088 ≤ x ^ 15 - y ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179813.main := by
  intro h1 h2
  have hlast : records.getD 19 (0, 0) = (84, 30037885135088) := rfl
  have hdown : ∀ k : ℕ, k ≤ 19 → ∀ x y : ℕ,
      (records.getD (19 - k) (0, 0)).1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 15 →
      (records.getD (19 - k) (0, 0)).2 ≤ x ^ 15 - y ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _ x y hx hns hxy
      rw [Nat.sub_zero, hlast] at hx ⊢
      exact h2.2 x y hx hns hxy
    | succ k ih =>
      intro hk x y hx hns hxy
      set i := 19 - (k + 1)
      have hi : i < 19 := by omega
      have hsucc : i + 1 = 19 - k := by omega
      by_cases hlt : x < (records.getD (i + 1) (0, 0)).1
      · exact h2.1 i hi x y hx hlt hns hxy
      · have hx' : (records.getD (19 - k) (0, 0)).1 ≤ x := by rw [← hsucc]; omega
        have hstep := ih (by omega) x y hx' hns hxy
        have hmono := (h1 i hi).2
        rw [hsucc] at hmono
        exact le_trans hmono hstep
  intro p hp x y hx hns hxy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hlen : records.length = 20 := rfl
  have hget : records[i] = records.getD i (0, 0) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget] at hx ⊢
  have hidx : 19 - (19 - i) = i := by omega
  have := hdown (19 - i) (by omega) x y (by rw [hidx]; exact hx) hns hxy
  rwa [hidx] at this

end OMA.R_oeis_a179813_R1
