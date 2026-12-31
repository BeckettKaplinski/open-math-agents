import OMAReductions.R_oeis_a078587_R1_H1_R1
import Mathlib

/-!
# Reduction oeis-a078587.R1.H1.R1.H2.R1

Split at `n = 10000`. `H1` is the finite range `n ≤ 10000`, proved below as `H1_holds`: for each such
`n` the kernel finds `p < 300`, `p ≤ n`, with `p` and `2 * n - p` prime, primality being checked
by trial division by odd `d ≤ √v` (sound by `Nat.minFac_sq_le_self`), or `v = 2`. `H2` is the
open tail `10000 < n`.
-/

namespace OMA.R_oeis_a078587_R1_H1_R1_H2_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Primality test: `2`, or odd trial division. -/
private def isP (v : ℕ) : Bool := v == 2 || tp v

/-- Some `p < 300` with `p ≤ n`, `p` and `2 * n - p` passing the test. -/
private def good (n : ℕ) : Bool :=
  (List.range 300).any (fun p => decide (p ≤ n) && isP p && isP (2 * n - p))

/-- The finite range `n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 4 → n ≤ 10000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- The open tail `10000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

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

theorem isP_sound {v : ℕ} (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · exact tp_sound h

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 500, good (i + 0 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 500, good (i + 500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 500, good (i + 1000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 500, good (i + 1500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 500, good (i + 2000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 500, good (i + 2500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 500, good (i + 3000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 500, good (i + 3500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 500, good (i + 4000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 500, good (i + 4500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk10 : ∀ i < 500, good (i + 5000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk11 : ∀ i < 500, good (i + 5500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk12 : ∀ i < 500, good (i + 6000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk13 : ∀ i < 500, good (i + 6500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk14 : ∀ i < 500, good (i + 7000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk15 : ∀ i < 500, good (i + 7500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk16 : ∀ i < 500, good (i + 8000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk17 : ∀ i < 500, good (i + 8500 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk18 : ∀ i < 500, good (i + 9000 + 5) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk19 : ∀ i < 496, good (i + 9500 + 5) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 9996) : good (i + 5) = true := by
  rcases Nat.lt_or_ge i 500 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 1000 with h1 | h1
  · have := chunk1 (i - 500) (by omega)
    rwa [show i - 500 + 500 = i by omega] at this
  rcases Nat.lt_or_ge i 1500 with h2 | h2
  · have := chunk2 (i - 1000) (by omega)
    rwa [show i - 1000 + 1000 = i by omega] at this
  rcases Nat.lt_or_ge i 2000 with h3 | h3
  · have := chunk3 (i - 1500) (by omega)
    rwa [show i - 1500 + 1500 = i by omega] at this
  rcases Nat.lt_or_ge i 2500 with h4 | h4
  · have := chunk4 (i - 2000) (by omega)
    rwa [show i - 2000 + 2000 = i by omega] at this
  rcases Nat.lt_or_ge i 3000 with h5 | h5
  · have := chunk5 (i - 2500) (by omega)
    rwa [show i - 2500 + 2500 = i by omega] at this
  rcases Nat.lt_or_ge i 3500 with h6 | h6
  · have := chunk6 (i - 3000) (by omega)
    rwa [show i - 3000 + 3000 = i by omega] at this
  rcases Nat.lt_or_ge i 4000 with h7 | h7
  · have := chunk7 (i - 3500) (by omega)
    rwa [show i - 3500 + 3500 = i by omega] at this
  rcases Nat.lt_or_ge i 4500 with h8 | h8
  · have := chunk8 (i - 4000) (by omega)
    rwa [show i - 4000 + 4000 = i by omega] at this
  rcases Nat.lt_or_ge i 5000 with h9 | h9
  · have := chunk9 (i - 4500) (by omega)
    rwa [show i - 4500 + 4500 = i by omega] at this
  rcases Nat.lt_or_ge i 5500 with h10 | h10
  · have := chunk10 (i - 5000) (by omega)
    rwa [show i - 5000 + 5000 = i by omega] at this
  rcases Nat.lt_or_ge i 6000 with h11 | h11
  · have := chunk11 (i - 5500) (by omega)
    rwa [show i - 5500 + 5500 = i by omega] at this
  rcases Nat.lt_or_ge i 6500 with h12 | h12
  · have := chunk12 (i - 6000) (by omega)
    rwa [show i - 6000 + 6000 = i by omega] at this
  rcases Nat.lt_or_ge i 7000 with h13 | h13
  · have := chunk13 (i - 6500) (by omega)
    rwa [show i - 6500 + 6500 = i by omega] at this
  rcases Nat.lt_or_ge i 7500 with h14 | h14
  · have := chunk14 (i - 7000) (by omega)
    rwa [show i - 7000 + 7000 = i by omega] at this
  rcases Nat.lt_or_ge i 8000 with h15 | h15
  · have := chunk15 (i - 7500) (by omega)
    rwa [show i - 7500 + 7500 = i by omega] at this
  rcases Nat.lt_or_ge i 8500 with h16 | h16
  · have := chunk16 (i - 8000) (by omega)
    rwa [show i - 8000 + 8000 = i by omega] at this
  rcases Nat.lt_or_ge i 9000 with h17 | h17
  · have := chunk17 (i - 8500) (by omega)
    rwa [show i - 8500 + 8500 = i by omega] at this
  rcases Nat.lt_or_ge i 9500 with h18 | h18
  · have := chunk18 (i - 9000) (by omega)
    rwa [show i - 9000 + 9000 = i by omega] at this
  have := chunk19 (i - 9500) (by omega)
  rwa [show i - 9500 + 9500 = i by omega] at this

theorem H1_holds : H1 := by
  intro n hlo h4 hle
  have hg := table (n - 5) (by omega)
  rw [show n - 5 + 5 = n by omega] at hg
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨p, -, ⟨hp, h1⟩, h2⟩ := hg
  exact ⟨p, 2 * n - p, isP_sound h1, isP_sound h2, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a078587_R1_H1_R1.H2 := by
  intro h1 h2 n hlo h4
  by_cases hle : n ≤ 10000
  · exact h1 n hlo h4 hle
  · exact h2 n (by omega)

end OMA.R_oeis_a078587_R1_H1_R1_H2_R1
