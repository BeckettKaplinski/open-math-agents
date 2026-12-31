import OMAReductions.R_oeis_a321576_R3_H2_R1_H1_R1_H1_R1
/-!
Write M(k) = 2^k - 1. If all the relevant prime divisors were 1 modulo pq,
the semiprime criterion would give the same congruence for every divisor
of M(p) and M(q). Select a divisor d of M(p). Then q must divide both
M(p) - 1 and d - 1. A small list of primes covers every such gcd, apart
from p itself. The congruence for M(q) modulo p leaves only six pairs.
For each of them a divisor of M(q) breaks the required congruence.
-/

namespace MersennePairCheck

private def firstDivisor (p : ℕ) : ℕ :=
  match p with
  | 11 => 23
  | 23 => 47
  | 29 => 233
  | 37 => 223
  | 41 => 13367
  | 43 => 431
  | 47 => 2351
  | 53 => 6361
  | 59 => 179951
  | 67 => 193707721
  | 71 => 228479
  | 73 => 439
  | _ => 2 ^ p - 1

private def candidates : List ℕ :=
  [2, 3, 5, 7, 11, 13, 31, 41, 73, 151, 257, 331, 1321]

-- The entry for 331 comes from the GIMPS exponent report at
-- https://www.mersenne.org/report_exponent/?exp_lo=331&exp_hi=331
-- Only divisibility and the residue are used, both checked below.
private def otherDivisor : ℕ → ℕ
  | 11 => 23
  | 73 => 439
  | 151 => 18121
  | 257 => 535006138814359
  | 331 => 16937389168607
  | 1321 => 7927
  | _ => 1

private def common (p : ℕ) : ℕ :=
  Nat.gcd (2 ^ p - 1 - 1) (firstDivisor p - 1)

set_option maxHeartbeats 2000000 in
private theorem check : ∀ i : Fin 76, i.val.Prime →
    firstDivisor i.val ∣ 2 ^ i.val - 1 ∧
    common i.val ∣ i.val * candidates.prod ^ 3 ∧
    ∀ q ∈ candidates, q ≠ i.val → q ∣ common i.val →
      2 ^ q - 1 ≡ 1 [MOD i.val] →
      otherDivisor q ∣ 2 ^ q - 1 ∧ ¬ (otherDivisor q ≡ 1 [MOD i.val * q]) := by
  decide +kernel

private theorem mem_of_dvd {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ x ∈ l, Nat.Prime x) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hl x (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) h))

end MersennePairCheck

open MersennePairCheck

theorem OMA.solution : OMA.R_oeis_a321576_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro p q hbound hp hq hne h₁ h₂
  by_contra bad
  have hall := (OMA.R_oeis_a321576_R3.semiprime_criterion hp hq).mpr
    (fun r hr hd => by
      by_contra hn
      exact bad ⟨r, hr, hd, hn⟩)
  obtain ⟨hd, hg, htest⟩ := check ⟨p, by omega⟩ hp
  have hd' := hall (firstDivisor p)
    (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q)))
  have hcommon : q ∣ common p := Nat.dvd_gcd
    ((dvd_mul_left q p).trans h₁.symm.dvd')
    ((dvd_mul_left q p).trans hd'.symm.dvd')
  have hprod : q ∣ candidates.prod := by
    rcases hq.dvd_mul.mp (hcommon.trans hg) with h | h
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).elim
    · exact hq.dvd_of_dvd_pow h
  have hmem := mem_of_dvd hq candidates (by decide +kernel) hprod
  obtain ⟨he, hnot⟩ := htest q hmem (Ne.symm hne) hcommon (h₂.of_dvd (dvd_mul_right p q))
  exact hnot (hall (otherDivisor q)
    (he.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))))
