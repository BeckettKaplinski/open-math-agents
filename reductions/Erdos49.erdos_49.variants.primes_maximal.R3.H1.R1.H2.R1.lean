import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1
import Mathlib

/-!
Structural split of `Erdos49.erdos_49.variants.primes_maximal.R3.H1.R1.H2` by parity of `n`.

`H1` is the even case, proved below as `H1_holds`: for even `n = 2k` one has `2 φ(2k) ≤ 2k`
(strong induction with `totient_two_mul_of_even` / `totient_two_mul_of_odd`), so Bertrand's
postulate gives a prime `p` with `φ(n) < p ≤ 2 φ(n) ≤ n`, whence `π(φ(n)) < π(n)`.
`H2` is the open odd case.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1_H2_R1

private theorem tot_two_mul (k : ℕ) : 2 * Nat.totient (2 * k) ≤ 2 * k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk
    · subst hj
      by_cases h0 : j = 0
      · subst h0; simp
      · rw [show j + j = 2 * j by ring, Nat.totient_two_mul_of_even (even_two_mul j)]
        have := ih j (by omega)
        omega
    · rw [Nat.totient_two_mul_of_odd hk]
      have := Nat.totient_le k
      omega

private theorem pi_lt {a b p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : p ≤ b) :
    a.primeCounting < b.primeCounting := by
  simp only [Nat.primeCounting, Nat.primeCounting']
  calc Nat.count Nat.Prime (a + 1) ≤ Nat.count Nat.Prime p := Nat.count_monotone _ (by omega)
    _ < Nat.count Nat.Prime (p + 1) := by rw [Nat.count_succ]; simp [hp]
    _ ≤ Nat.count Nat.Prime (b + 1) := Nat.count_monotone _ (by omega)

def H1 : Prop := ∀ n : ℕ, 200 < n → 2 < n → ¬ n.Prime → Even n →
  n.totient.primeCounting < n.primeCounting

def H2 : Prop := ∀ n : ℕ, 200 < n → 2 < n → ¬ n.Prime → ¬ Even n →
  n.totient.primeCounting < n.primeCounting

theorem H1_holds : H1 := by
  rintro n hn _ _ ⟨k, rfl⟩
  have hb := tot_two_mul k
  rw [show k + k = 2 * k by ring] at *
  have hpos : 0 < Nat.totient (2 * k) := Nat.totient_pos.2 (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.totient (2 * k)) (by omega)
  exact pi_lt hp hlt (by omega)

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1.H2 := by
  intro h1 h2 n hn h2n hp
  by_cases he : Even n
  · exact h1 n hn h2n hp he
  · exact h2 n hn h2n hp he

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R3_H1_R1_H2_R1
