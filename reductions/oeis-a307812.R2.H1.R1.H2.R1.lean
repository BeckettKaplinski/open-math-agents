import OMAReductions.R_oeis_a307812_R2_H1_R1
import Mathlib

/-!
# Splitting `oeis-a307812.R2.H1.R1.H2` by `5 ∣ n`

In `oeis-a307812.R2.H1.R1.H2`, we have `6 ≤ n`, `2 ∣ n`, `¬ 20 ∣ n`, `n ≠ 6`, and wish
to prove `(Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n`.

Unconditional facts proved in this file from `(Nat.digits 10 m).prod = n` with `0 < n`:
1. `no_zero_digit`: `0 ∉ Nat.digits 10 m`.
2. `smooth7_of_digits_prod`: every prime divisor `p ∣ n` satisfies
   `p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7`.
3. When `5 ∣ n`: `n % 20 = 10` and `(n * (n + 1) / 2) % 10 = 5`.
4. When `¬ (5 ∣ n)`: `5 ∉ Nat.digits 10 m`, and every prime divisor `p ∣ n` satisfies
   `p = 2 ∨ p = 3 ∨ p = 7`.

This splits `oeis-a307812.R2.H1.R1.H2` into the `5 ∣ n` case (`H1`) and the
`¬ (5 ∣ n)` case (`H2`).
-/

namespace OMA.R_oeis_a307812_R2_H1_R1_H2_R1

/-- The `5 ∣ n` case, forcing `n % 20 = 10`, `(n * (n + 1) / 2) % 10 = 5`, no zero
digit, and `7`-smoothness of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → 2 ∣ n → ¬ 20 ∣ n → n ≠ 6 → 5 ∣ n →
    n % 20 = 10 → (n * (n + 1) / 2) % 10 = 5 →
    0 ∉ Nat.digits 10 (n * (n + 1) / 2) →
    (∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- The `¬ (5 ∣ n)` case, forcing no `0` or `5` digit and `{2, 3, 7}`-smoothness of `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → 2 ∣ n → ¬ 20 ∣ n → n ≠ 6 → ¬ (5 ∣ n) →
    0 ∉ Nat.digits 10 (n * (n + 1) / 2) →
    5 ∉ Nat.digits 10 (n * (n + 1) / 2) →
    (∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 7) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

section Helpers

private lemma exists_mem_dvd_of_prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ d ∈ l, p ∣ d
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | a :: l, h => by
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩
    · obtain ⟨d, hd, hpd⟩ := exists_mem_dvd_of_prime_dvd_list_prod hp l hl
      exact ⟨d, List.mem_cons_of_mem a hd, hpd⟩

private lemma no_zero_digit {m n : ℕ} (hn : 0 < n) (hprod : (Nat.digits 10 m).prod = n) :
    0 ∉ Nat.digits 10 m := by
  intro h0
  have hdvd : 0 ∣ (Nat.digits 10 m).prod := List.dvd_prod h0
  rw [hprod] at hdvd
  have : n = 0 := zero_dvd_iff.mp hdvd
  omega

private lemma smooth7_of_digits_prod {m n : ℕ} (hn : 0 < n)
    (hprod : (Nat.digits 10 m).prod = n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  intro p hp hpd
  have h0 := no_zero_digit hn hprod
  rw [← hprod] at hpd
  obtain ⟨d, hd_mem, hp_dvd_d⟩ := exists_mem_dvd_of_prime_dvd_list_prod hp (Nat.digits 10 m) hpd
  have hd_lt : d < 10 := Nat.digits_lt_base (by decide : 1 < 10) hd_mem
  have hd_ne : d ≠ 0 := fun h => h0 (h ▸ hd_mem)
  have hp_le : p ≤ 9 := (Nat.le_of_dvd (by omega) hp_dvd_d).trans (by omega)
  exact (by decide : ∀ q ≤ 9, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) p hp_le hp

private lemma mod20_and_tri_mod10 {n : ℕ} (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h20 : ¬ 20 ∣ n) :
    n % 20 = 10 ∧ (n * (n + 1) / 2) % 10 = 5 := by
  have hmod : n % 20 = 10 := by omega
  refine ⟨hmod, ?_⟩
  set q := n / 20
  have hn_eq : n = 20 * q + 10 := by have := Nat.div_add_mod n 20; omega
  have htri : n * (n + 1) / 2 = 200 * q ^ 2 + 210 * q + 55 := by
    have hmul : n * (n + 1) = 2 * (200 * q ^ 2 + 210 * q + 55) := by
      rw [hn_eq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  rw [htri]
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a307812_R2_H1_R1.H2 := by
  intro h1 h2 n h6 h2d h20 hn6
  by_contra hne
  have hprod : (Nat.digits 10 (n * (n + 1) / 2)).prod = n := hne
  have hpos : 0 < n := by omega
  have h0 : 0 ∉ Nat.digits 10 (n * (n + 1) / 2) := no_zero_digit hpos hprod
  have hsm7 : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 :=
    smooth7_of_digits_prod hpos hprod
  by_cases h5 : 5 ∣ n
  · obtain ⟨hm20, hm10⟩ := mod20_and_tri_mod10 h2d h5 h20
    exact h1 n h6 h2d h20 hn6 h5 hm20 hm10 h0 hsm7 hprod
  · have hno5 : 5 ∉ Nat.digits 10 (n * (n + 1) / 2) := by
      intro hmem
      have hdvd : 5 ∣ (Nat.digits 10 (n * (n + 1) / 2)).prod := List.dvd_prod hmem
      rw [hprod] at hdvd
      exact h5 hdvd
    have hsm237 : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 7 := by
      intro p hp hpd
      rcases hsm7 p hp hpd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hpd h5
      · exact Or.inr (Or.inr rfl)
    exact h2 n h6 h2d h20 hn6 h5 h0 hno5 hsm237 hprod

end OMA.R_oeis_a307812_R2_H1_R1_H2_R1
