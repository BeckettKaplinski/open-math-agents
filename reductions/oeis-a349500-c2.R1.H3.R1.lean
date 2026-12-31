import OMAReductions.R_oeis_a349500_c2_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @derek1403, #401027.
-- Source: https://oeis.org/A349500, comment on a(1).

namespace OMA.R_oeis_a349500_c2_R1_H3_R1

open OMA.S_oeis_a349500_c2 Finset

/-- Pairing divisors gives a strict bound on the common factor of n and σ(n).
The strict inequality comes from the pair (1,n), even when n is a square. -/
lemma large_gcd {n : ℕ} (hn : 1 < n) (h : IsHarmonic n) :
    n < (Nat.gcd n (∑ d ∈ n.divisors, d)) ^ 2 := by
  let s := ∑ d ∈ n.divisors, d
  let g := Nat.gcd n s
  have ub : s ≤ g * n.divisors.card := by
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left s h.1)
      (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩))
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h.2 (dvd_mul_right _ _)
  change n < g ^ 2
  by_contra! hsmall
  have pair (d : ℕ) (hd : d ∈ n.divisors) : 2 * g ≤ d + n / d := by
    have prod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have aux (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    have am := aux d (n / d)
    rw [prod] at am
    by_contra! bad
    nlinarith [Nat.mul_self_le_mul_self (show d + n / d + 1 ≤ 2 * g by omega)]
  have strict : 2 * g < 1 + n / 1 := by
    rw [Nat.div_one]
    zify at hn hsmall ⊢
    nlinarith [sq_nonneg ((g : ℤ) - 1)]
  have lt : (∑ _d ∈ n.divisors, 2 * g) < ∑ d ∈ n.divisors, (d + n / d) :=
    sum_lt_sum pair ⟨1, Nat.one_mem_divisors.mpr (by omega), strict⟩
  have flip : (∑ d ∈ n.divisors, n / d) = s :=
    Nat.sum_div_divisors n (fun d => d)
  rw [sum_const, smul_eq_mul, sum_add_distrib, flip] at lt
  change n.divisors.card * (2 * g) < s + s at lt
  nlinarith

/-- Odd harmonic number with an even successor, both passing the gcd bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n →
    n < (Nat.gcd n (∑ d ∈ n.divisors, d)) ^ 2 →
    n + 1 < (Nat.gcd (n + 1) (∑ d ∈ (n + 1).divisors, d)) ^ 2 →
    IsHarmonic n → ¬ IsHarmonic (n + 1)

/-- Odd harmonic number with an even predecessor, both passing the gcd bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n →
    n < (Nat.gcd n (∑ d ∈ n.divisors, d)) ^ 2 →
    n + 1 < (Nat.gcd (n + 1) (∑ d ∈ (n + 1).divisors, d)) ^ 2 →
    IsHarmonic n → ¬ IsHarmonic (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a349500_c2_R1.H3 := by
  intro oddCase evenCase n _ next _ h k
  have hn : 1 < n := by
    have := h.1
    have : n ≠ 1 := by
      rintro rfl
      exact next Nat.prime_two
    omega
  have a := large_gcd hn h
  have b := large_gcd (show 1 < n + 1 by omega) k
  rcases Nat.even_or_odd n with he | ho
  · exact evenCase n he a b h k
  · exact oddCase n ho a b h k

end OMA.R_oeis_a349500_c2_R1_H3_R1
