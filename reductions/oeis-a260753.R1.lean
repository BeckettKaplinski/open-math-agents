import OMAStatements.S_oeis_a260753
import Mathlib

/-!
# Reduction R1 for oeis-a260753

Credit: @svengeboers

Eliminates `ℚ` by writing every positive rational as `(a : ℚ) / (b : ℚ)` (`H1`) and
cross-multiplying to the pure natural-number equation `a * n = b * m` (`H2`).
-/

namespace OMA.R_oeis_a260753_R1

open OMA.S_oeis_a260753

def H1 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r = (a : ℚ) / (b : ℚ)

def H2 : Prop :=
  ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ a b : ℕ, 0 < a → 0 < b → ∃ m ∈ S s t, ∃ n ∈ S s t, a * n = b * m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260753.main := by
  intro h1 h2 s t hs ht r hr
  obtain ⟨a, b, ha, hb, hr_eq⟩ := h1 r hr
  obtain ⟨m, hm, n, hn, hmul⟩ := h2 s t hs ht a b ha hb
  refine ⟨m, hm, n, hn, ?_⟩
  rw [hr_eq]
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : 0 < n := hn.1
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hb_ne hn_ne]
  have hmul_q : ((a * n : ℕ) : ℚ) = ((b * m : ℕ) : ℚ) := by exact_mod_cast hmul
  push_cast at hmul_q
  linarith

end OMA.R_oeis_a260753_R1
