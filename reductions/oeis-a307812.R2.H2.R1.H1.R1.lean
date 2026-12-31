import OMAReductions.R_oeis_a307812_R2_H2_R1

/-!
# A307812. Removing the unique factor of five

Write the index as 5n. The units digit of its triangular number is 5,
so all the other digits must multiply to n. They represent the integer
part of n(5n+1)/4. Its nine lowest places depend only on two reduced
exponents. Dividing out the product of that block leaves a condition
on the digits above the block.
-/

namespace OMA.R_oeis_a307812_R2_H2_R1_H1_R1

private lemma quotient {n d q : ℕ} (hn : 0 < n) (h : d*q = n) : q = n / d := by
  have hd : 0 < d := by
    by_contra! hz
    rw [show d = 0 by omega, zero_mul] at h
    omega
  rw [← h, Nat.mul_div_cancel_left _ hd]

private lemma strip {n : ℕ} (h : n % 4 = 1)
    (eq : (Nat.digits 10 (5*n*(5*n+1)/2)).prod = 5*n) :
    (Nat.digits 10 (n*(5*n+1)/4)).prod = n := by
  have hm : 5*n % 20 = 5 := by omega
  have hz : (5*n*(5*n+1)) % 20 = 10 := by
    rw [Nat.mul_mod, Nat.add_mod, hm]
  have hi : 5*n*(5*n+1)/2 / 10 = n*(5*n+1)/4 := by
    rw [mul_assoc]
    omega
  have first : 5*n*(5*n+1)/2 % 10 = 5 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), List.prod_cons,
    first, hi] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) eq

private lemma lower {n : ℕ} (hn : 10731 < n) : 10^8 ≤ n*(5*n+1)/4 := by
  have := Nat.mul_le_mul (show 10732 ≤ n by omega) (show 53661 ≤ 5*n+1 by omega)
  omega

/-- Necessary conditions on the low block and the remaining product. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 2 ∣ n → ¬ 5 ∣ n → 10^8 ≤ n*(5*n+1)/4 →
    (Nat.digits 10 (n*(5*n+1)/4)).prod = n →
    ∃ a b : ℕ, n = 3^a * 7^b ∧
      let m : ℕ := 4 * 10^9
      let z := (3^(a % m.totient) * 7^(b % m.totient)) % m
      let ds := Nat.digits 10 (z*(5*z+1)/4 % 10^9)
      ds.length = 9 ∧ ds.prod ∣ n ∧
        ds.prod * (Nat.digits 10 (n*(5*n+1)/4 / 10^9)).prod = n

/-- After the residue test, the upper digits must avoid one product. -/
def H2 : Prop :=
  ∀ a b : ℕ,
    let n : ℕ := 3^a * 7^b
    let m : ℕ := 4 * 10^9
    let z := (3^(a % m.totient) * 7^(b % m.totient)) % m
    let ds := Nat.digits 10 (z*(5*z+1)/4 % 10^9)
    10731 < n → 21 ∣ n → n % 4 = 1 →
    ds.length = 9 → ds.prod ∣ n →
    (Nat.digits 10 (n*(5*n+1)/4 / 10^9)).prod ≠ n / ds.prod

theorem main : H1 → H2 → OMA.R_oeis_a307812_R2_H2_R1.H1 := by
  intro h₁ h₂ x hx h105 h20 h25 heq
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 5*n := dvd_trans (by decide : 5 ∣ 105) h105
  have hn : 10731 < n := by omega
  have div21 : 21 ∣ n := by omega
  have h4 : n % 4 = 1 := by omega
  have ho : ¬ 2 ∣ n := by omega
  have hf : ¬ 5 ∣ n := by omega
  have pos : 0 < n := by omega
  obtain ⟨a, b, rfl, len, div, mul⟩ := h₁ n ho hf (lower hn) (strip h4 heq)
  exact h₂ a b hn div21 h4 len div (quotient pos mul)

end OMA.R_oeis_a307812_R2_H2_R1_H1_R1
