import OMAStatements.S_oeis_a220815

-- Reduction oeis-a220815.R1 of A220815: The elements of the set P7 in ascending order.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a220815_R1

-- Extends the two-base argument in reductions/oeis-a220814.R1.lean.
-- Allowing a third exponent gives a family of shifted 5-smooth numbers.
open S_oeis_a220815
open scoped Classical

/- A sufficient sieve criterion. Work with the N by N by N box of exponents
   N ≤ a,b,c < 2N. First count the survivors after removing divisors up
   to m^(4/9). The only composite survivors have two prime factors, both
   between m^(4/9) and m^(5/9). Bounding this balanced bilinear count
   separately avoids asking either hypothesis to count primes directly.
   The two estimates below are hypotheses, not numerical assertions
   deduced from a finite computation. -/

/-- A lower bound for the sifted count along arbitrarily large boxes. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N ^ 2 < 3 * (((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter (fun ij =>
      let m := 2 ^ (N + ij.1) * 3 ^ (N + ij.2.1) * 5 ^ (N + ij.2.2) + 1
      m ^ 4 < Nat.minFac m ^ 9)).card

/-- An eventual upper bound on the balanced semiprime count. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    3 * (((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter (fun ij =>
      let m := 2 ^ (N + ij.1) * 3 ^ (N + ij.2.1) * 5 ^ (N + ij.2.2) + 1
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = m ∧ m ^ 4 < p ^ 9)).card ≤ N ^ 2

lemma balanced {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hr : m ^ 4 < m.minFac ^ 9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = m ∧ m ^ 4 < p ^ 9 := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hpq : p ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [hmul, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hc
  refine ⟨p, q, hp, ?_, hpq, hmul, hr⟩
  by_contra hq
  have hqpos : 0 < q := hp.pos.trans_le hpq
  have hd : q.minFac ∣ m := hmul ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hl : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by have := hp.two_le; omega)).two_le hd
  have hsq : p ^ 2 ≤ q :=
    (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self hqpos hq)
  have hcube : p ^ 3 ≤ m := by
    rw [pow_succ', ← hmul]
    exact Nat.mul_le_mul_left p hsq
  apply (not_le_of_gt hr)
  calc
    p ^ 9 = (p ^ 3) ^ 3 := pow_mul p 3 3
    _ ≤ m ^ 3 := Nat.pow_le_pow_left hcube 3
    _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)

lemma enters {a b c : ℕ} (h : (2 ^ a * 3 ^ b * 5 ^ c + 1).Prime)
    (h7 : 7 < 2 ^ a * 3 ^ b * 5 ^ c + 1) : InP7 (2 ^ a * 3 ^ b * 5 ^ c + 1) := by
  refine InP7.large h (ne_of_gt h7) h7 ?_
  intro r hr hd
  rw [Nat.add_sub_cancel] at hd
  rcases hr.dvd_mul.mp hd with h23 | h5
  · rcases hr.dvd_mul.mp h23 with h2 | h3
    · have hr2 := (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h2)).resolve_left hr.ne_one
      subst r
      exact InP7.small Nat.prime_two (by decide) (by decide)
    · have hr3 := (Nat.prime_three.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one
      subst r
      exact InP7.small Nat.prime_three (by decide) (by decide)
  · have hr5 := ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd r
      (hr.dvd_of_dvd_pow h5)).resolve_left hr.ne_one
    subst r
    exact InP7.small (by decide) (by decide) (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220815.main := by
  intro lower upper
  obtain ⟨B, hB⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨N, hN, hcount⟩ := lower (B + k + 8)
  have hle := hB N (by omega)
  by_contra hnone
  apply (not_le_of_gt hcount)
  refine le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_)) hle
  intro ij hij
  obtain ⟨hbox, hrough⟩ := Finset.mem_filter.mp hij
  refine Finset.mem_filter.mpr ⟨hbox, ?_⟩
  have hsize23 := (Nat.lt_two_pow_self (n := N + ij.1)).trans_le
    (Nat.le_mul_of_pos_right _ (show 0 < 3 ^ (N + ij.2.1) by positivity))
  have hsize := hsize23.trans_le
    (Nat.le_mul_of_pos_right _ (show 0 < 5 ^ (N + ij.2.2) by positivity))
  apply balanced (by omega) _ hrough
  intro hprime
  exact hnone ⟨_, enters hprime (by omega), by omega⟩

end OMA.R_oeis_a220815_R1
