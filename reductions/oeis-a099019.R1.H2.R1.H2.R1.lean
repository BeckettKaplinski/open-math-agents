import OMAReductions.R_oeis_a099019_R1_H2_R1
import Mathlib

/-!
# Reduction oeis-a099019.R1.H2.R1.H2.R1

Split at `|n| = 5000`. `H1` is the finite range `-5000 ≤ n ≤ 5000`, proved below as `H1_holds`: for
each such `n` the kernel finds `a` with `-100 ≤ a < 100` such that `|6 * a + 1|` and
`|6 * (2 * n - a) + 1|` are prime, primality being checked by trial division by odd `d ≤ √v`
(sound by `Nat.minFac_sq_le_self`). The hypotheses on `12 * n - 1` and `12 * n + 5` are not
needed there. `H2` is the open tail `5000 < |n|`.
-/

namespace OMA.R_oeis_a099019_R1_H2_R1_H2_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Some `a = i - 100` with `i < 200` gives two signed primes. -/
private def good (n : ℤ) : Bool :=
  (List.range 200).any (fun i => tp (6 * ((i : ℤ) - 100) + 1).natAbs &&
    tp (6 * (2 * n - ((i : ℤ) - 100)) + 1).natAbs)

/-- The finite range `-5000 ≤ n ≤ 5000`. -/
def H1 : Prop :=
  ∀ n : ℤ, -5000 ≤ n → n ≤ 5000 → ¬ (12 * n - 1).natAbs.Prime → ¬ (12 * n + 5).natAbs.Prime →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (2 * n - a) + 1).natAbs.Prime

/-- The open tail `5000 < |n|`. -/
def H2 : Prop :=
  ∀ n : ℤ, (n < -5000 ∨ 5000 < n) → ¬ (12 * n - 1).natAbs.Prime → ¬ (12 * n + 5).natAbs.Prime →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (2 * n - a) + 1).natAbs.Prime

theorem tp_sound {v : ℕ} (h : tp v = true) : v.Prime := by
  simp only [tp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hodd, h3⟩, h⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hn
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.minFac_dvd v
  have hle : v.minFac ≤ Nat.sqrt v := Nat.le_sqrt.mpr (by nlinarith [hs])
  have h2 : v.minFac ≠ 2 := by
    intro e; rw [e] at hd; omega
  have hge := hp.two_le
  have hpodd : v.minFac % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · exact absurd e h2
    · exact e
  have key := h ((v.minFac - 3) / 2) (by omega)
  rw [show 2 * ((v.minFac - 3) / 2) + 3 = v.minFac by omega] at key
  exact key (Nat.mod_eq_zero_of_dvd hd)

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 1000, good (((i + 0 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 1000, good (((i + 1000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 1000, good (((i + 2000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 1000, good (((i + 3000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 1000, good (((i + 4000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 1000, good (((i + 5000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 1000, good (((i + 6000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 1000, good (((i + 7000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 1000, good (((i + 8000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 1000, good (((i + 9000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk10 : ∀ i < 1, good (((i + 10000 : ℕ) : ℤ) - 5000) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 10001) : good ((i : ℤ) - 5000) = true := by
  rcases Nat.lt_or_ge i 1000 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 2000 with h1 | h1
  · have := chunk1 (i - 1000) (by omega)
    rwa [show i - 1000 + 1000 = i by omega] at this
  rcases Nat.lt_or_ge i 3000 with h2 | h2
  · have := chunk2 (i - 2000) (by omega)
    rwa [show i - 2000 + 2000 = i by omega] at this
  rcases Nat.lt_or_ge i 4000 with h3 | h3
  · have := chunk3 (i - 3000) (by omega)
    rwa [show i - 3000 + 3000 = i by omega] at this
  rcases Nat.lt_or_ge i 5000 with h4 | h4
  · have := chunk4 (i - 4000) (by omega)
    rwa [show i - 4000 + 4000 = i by omega] at this
  rcases Nat.lt_or_ge i 6000 with h5 | h5
  · have := chunk5 (i - 5000) (by omega)
    rwa [show i - 5000 + 5000 = i by omega] at this
  rcases Nat.lt_or_ge i 7000 with h6 | h6
  · have := chunk6 (i - 6000) (by omega)
    rwa [show i - 6000 + 6000 = i by omega] at this
  rcases Nat.lt_or_ge i 8000 with h7 | h7
  · have := chunk7 (i - 7000) (by omega)
    rwa [show i - 7000 + 7000 = i by omega] at this
  rcases Nat.lt_or_ge i 9000 with h8 | h8
  · have := chunk8 (i - 8000) (by omega)
    rwa [show i - 8000 + 8000 = i by omega] at this
  rcases Nat.lt_or_ge i 10000 with h9 | h9
  · have := chunk9 (i - 9000) (by omega)
    rwa [show i - 9000 + 9000 = i by omega] at this
  have := chunk10 (i - 10000) (by omega)
  rwa [show i - 10000 + 10000 = i by omega] at this

theorem H1_holds : H1 := by
  intro n hlo hhi _ _
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + 5000 by omega)
  have hg := table k (by omega)
  rw [show ((k : ℕ) : ℤ) - 5000 = n by omega] at hg
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hg
  obtain ⟨i, -, h1, h2⟩ := hg
  exact ⟨(i : ℤ) - 100, tp_sound h1, tp_sound h2⟩

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hr : -5000 ≤ n ∧ n ≤ 5000
  · exact h1 n hr.1 hr.2
  · exact h2 n (by omega)

end OMA.R_oeis_a099019_R1_H2_R1_H2_R1
