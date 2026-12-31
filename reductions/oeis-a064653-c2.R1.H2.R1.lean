import OMAReductions.R_oeis_a064653_c2_R1

-- Source: https://oeis.org/A064653, corrected statement by @divmxnd0x.
-- Parity split: @adavidzh, #421814.
-- Credit: @ckpxgfnksd-max

namespace OMA.R_oeis_a064653_c2_R1_H2_R1

open OMA.S_oeis_a064653_c2

/-- After handling either occurrence of the prime 2, the remaining search
is exactly a search for a smaller square and a prime in the specified class. -/
lemma normalize (m r : ℕ) (hr : r = 1 ∨ r = 3)
    (left : ∀ q a : ℕ, q.Prime → 1 < a → 4 * m + r ≠ 2 + q * a ^ 2)
    (right : ∀ p a : ℕ, p.Prime → 1 < a → 4 * m + r ≠ p + 2 * a ^ 2) :
    IsRep (4 * m + r) ↔
      ∃ s q b : ℕ, (4 * s + r).Prime ∧ q.Prime ∧ q ≠ 2 ∧ 0 < b ∧ m = s + q * b ^ 2 := by
  constructor
  · rintro ⟨p, q, a, hp, hq, ha, e⟩
    have hp₂ : p ≠ 2 := fun h => left q a hq ha (by rw [e, h])
    have hq₂ : q ≠ 2 := fun h => right p a hp ha (by rw [e, h])
    have even : a % 2 = 0 := by
      by_contra hn
      have hh := congrArg (fun z : ℕ => z % 2) e
      change (4 * m + r) % 2 = (p + q * a ^ 2) % 2 at hh
      rw [show (4 * m + r) % 2 = 1 by omega, Nat.add_mod p, Nat.mul_mod q,
        Nat.pow_mod a, hp.eq_two_or_odd.resolve_left hp₂, hq.eq_two_or_odd.resolve_left hq₂,
        show a % 2 = 1 by omega] at hh
      norm_num at hh
    have eq : 4 * m + r = p + 4 * (q * (a / 2) ^ 2) := by
      calc
        _ = p + q * a ^ 2 := e
        _ = p + q * (2 * (a / 2)) ^ 2 := by rw [show 2 * (a / 2) = a by omega]
        _ = _ := by ring
    refine ⟨p / 4, q, a / 2, ?_, hq, hq₂, by omega, by omega⟩
    rwa [show 4 * (p / 4) + r = p by omega]
  · rintro ⟨s, q, b, hp, hq, _, hb, e⟩
    refine ⟨4 * s + r, q, 2 * b, hp, hq, by omega, ?_⟩
    rw [e]
    ring

/-- Each row gives the prime q for 16 consecutive odd numbers. Checking short
rows keeps the size of the kernel computations independent of the total range. -/
private lemma block (start : ℕ) (qs : List ℕ)
    (test : ∀ i : Fin 16,
      let q := qs.getD i.val 0
      q.Prime ∧ 4 * q ≤ start + 2 * i.val ∧ (start + 2 * i.val - 4 * q).Prime)
    (hstart : start % 2 = 1) (n : ℕ) (odd : n % 2 ≠ 0)
    (lo : start ≤ n) (hi : n < start + 32) : IsRep n := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 16, n = start + 2 * i.val :=
    ⟨⟨(n - start) / 2, by omega⟩, by dsimp; omega⟩
  let q := qs.getD i.val 0
  obtain ⟨hq, hle, hp⟩ := test i
  refine ⟨start + 2 * i.val - 4 * q, q, 2, hp, hq, by decide, ?_⟩
  rw [show q * 2 ^ 2 = 4 * q by ring]
  exact (Nat.sub_add_cancel hle).symm

set_option maxHeartbeats 2400000 in
private lemma initial (n : ℕ) (odd : n % 2 ≠ 0) (lo : 1260 < n) (hi : n < 1773) :
    IsRep n := by
  by_cases h0 : n < 1293
  · exact block 1261 [3, 19, 7, 2, 5, 3, 11, 11, 7, 5, 11, 13, 2, 2, 3, 2]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h1 : n < 1325
  · exact block 1293 [11, 3, 2, 2, 3, 3, 2, 7, 2, 2, 3, 2, 5, 3, 5, 5]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h2 : n < 1357
  · exact block 1325 [7, 2, 2, 3, 3, 2, 31, 3, 5, 13, 11, 5, 7, 11, 13, 7]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h3 : n < 1389
  · exact block 1357 [17, 13, 31, 11, 11, 19, 2, 11, 3, 2, 19, 3, 2, 19, 3, 5]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h4 : n < 1421
  · exact block 1389 [2, 67, 3, 7, 19, 23, 5, 19, 11, 2, 7, 3, 13, 31, 2, 5]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h5 : n < 1453
  · exact block 1421 [3, 29, 11, 7, 5, 2, 13, 2, 2, 3, 2, 5, 3, 2, 5, 3]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h6 : n < 1485
  · exact block 1453 [5, 2, 7, 2, 2, 3, 3, 2, 37, 3, 5, 7, 11, 2, 7, 3]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h7 : n < 1517
  · exact block 1485 [13, 7, 2, 2, 3, 2, 2, 3, 2, 5, 3, 2, 5, 3, 5, 7]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h8 : n < 1549
  · exact block 1517 [7, 2, 7, 3, 11, 7, 19, 2, 11, 3, 11, 2, 13, 3, 13, 19]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h9 : n < 1581
  · exact block 1549 [17, 2, 31, 3, 2, 7, 2, 5, 3, 2, 5, 3, 5, 2, 7, 2]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h10 : n < 1613
  · exact block 1581 [7, 3, 23, 2, 67, 2, 11, 3, 11, 5, 13, 5, 2, 7, 2, 7]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h11 : n < 1645
  · exact block 1613 [3, 2, 2, 3, 2, 11, 3, 2, 2, 3, 3, 2, 7, 3, 5, 19]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h12 : n < 1677
  · exact block 1645 [2, 5, 3, 11, 11, 7, 5, 13, 13, 11, 2, 31, 3, 2, 13, 2]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h13 : n < 1709
  · exact block 1677 [2, 3, 3, 5, 7, 5, 5, 7, 23, 7, 7, 23, 2, 19, 2, 2]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  by_cases h14 : n < 1741
  · exact block 1709 [3, 3, 5, 13, 2, 5, 3, 29, 7, 7, 2, 2, 3, 3, 7, 19]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)
  exact block 1741 [2, 5, 3, 41, 2, 7, 3, 2, 37, 3, 2, 73, 3, 2, 7, 3]
      (by decide +kernel) (by decide) n odd (by omega) (by omega)

/-- First prime congruent to one modulo four. -/
def H1 : Prop :=
  ∀ m : ℕ, 443 ≤ m →
    (∀ q a : ℕ, q.Prime → 1 < a → 4 * m + 1 ≠ 2 + q * a ^ 2) →
    (∀ p a : ℕ, p.Prime → 1 < a → 4 * m + 1 ≠ p + 2 * a ^ 2) →
    ∃ s q b : ℕ, (4 * s + 1).Prime ∧ q.Prime ∧ q ≠ 2 ∧ 0 < b ∧ m = s + q * b ^ 2

/-- First prime congruent to three modulo four. -/
def H2 : Prop :=
  ∀ m : ℕ, 443 ≤ m →
    (∀ q a : ℕ, q.Prime → 1 < a → 4 * m + 3 ≠ 2 + q * a ^ 2) →
    (∀ p a : ℕ, p.Prime → 1 < a → 4 * m + 3 ≠ p + 2 * a ^ 2) →
    ∃ s q b : ℕ, (4 * s + 3).Prime ∧ q.Prime ∧ q ≠ 2 ∧ 0 < b ∧ m = s + q * b ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a064653_c2_R1.H2 := by
  intro one three n odd lo
  by_cases hi : n < 1773
  · exact initial n odd lo hi
  by_contra bad
  have left (q a : ℕ) (h : q.Prime) (ha : 1 < a) (e : n = 2 + q * a ^ 2) : False :=
    bad ⟨2, q, a, Nat.prime_two, h, ha, e⟩
  have right (p a : ℕ) (h : p.Prime) (ha : 1 < a) (e : n = p + 2 * a ^ 2) : False :=
    bad ⟨p, 2, a, h, Nat.prime_two, ha, e⟩
  obtain ⟨m, hm, e⟩ : ∃ m : ℕ, 443 ≤ m ∧ (n = 4 * m + 1 ∨ n = 4 * m + 3) :=
    ⟨n / 4, by omega, by omega⟩
  rcases e with rfl | rfl
  · exact bad ((normalize m 1 (Or.inl rfl) left right).mpr (one m hm left right))
  · exact bad ((normalize m 3 (Or.inr rfl) left right).mpr (three m hm left right))

end OMA.R_oeis_a064653_c2_R1_H2_R1
