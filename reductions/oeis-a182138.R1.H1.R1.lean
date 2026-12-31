import OMAReductions.R_oeis_a182138_R1
import Mathlib

/-!
# Reduction oeis-a182138.R1.H1.R1

Split at `n = 10000`. `H1` is the finite range `n ≤ 10000`, proved below as `H1_holds`: for each
such `n` the kernel finds `p ≤ n`, `p < 300`, with `p` and `2 * n - p` prime, primality being checked by
trial division by odd `d ≤ √v` (sound by `Nat.minFac_sq_le_self`), or `v = 2`. `H2` is the open
tail `10000 < n`.
-/

namespace OMA.R_oeis_a182138_R1_H1_R1

open OMA.S_oeis_a182138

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
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → n ≤ 10000 → (row n).Nonempty

/-- The open tail `10000 < n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 10000 < n → (row n).Nonempty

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
theorem chunk0 : ∀ i < 250, good (2 * (i + 0) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 250, good (2 * (i + 250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 250, good (2 * (i + 500) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 250, good (2 * (i + 750) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 250, good (2 * (i + 1000) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 250, good (2 * (i + 1250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 250, good (2 * (i + 1500) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 250, good (2 * (i + 1750) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 250, good (2 * (i + 2000) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 250, good (2 * (i + 2250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk10 : ∀ i < 250, good (2 * (i + 2500) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk11 : ∀ i < 250, good (2 * (i + 2750) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk12 : ∀ i < 250, good (2 * (i + 3000) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk13 : ∀ i < 250, good (2 * (i + 3250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk14 : ∀ i < 250, good (2 * (i + 3500) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk15 : ∀ i < 250, good (2 * (i + 3750) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk16 : ∀ i < 250, good (2 * (i + 4000) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk17 : ∀ i < 250, good (2 * (i + 4250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk18 : ∀ i < 250, good (2 * (i + 4500) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk19 : ∀ i < 250, good (2 * (i + 4750) + 2) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 5000) : good (2 * i + 2) = true := by
  rcases Nat.lt_or_ge i 250 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 500 with h1 | h1
  · have := chunk1 (i - 250) (by omega)
    rwa [show i - 250 + 250 = i by omega] at this
  rcases Nat.lt_or_ge i 750 with h2 | h2
  · have := chunk2 (i - 500) (by omega)
    rwa [show i - 500 + 500 = i by omega] at this
  rcases Nat.lt_or_ge i 1000 with h3 | h3
  · have := chunk3 (i - 750) (by omega)
    rwa [show i - 750 + 750 = i by omega] at this
  rcases Nat.lt_or_ge i 1250 with h4 | h4
  · have := chunk4 (i - 1000) (by omega)
    rwa [show i - 1000 + 1000 = i by omega] at this
  rcases Nat.lt_or_ge i 1500 with h5 | h5
  · have := chunk5 (i - 1250) (by omega)
    rwa [show i - 1250 + 1250 = i by omega] at this
  rcases Nat.lt_or_ge i 1750 with h6 | h6
  · have := chunk6 (i - 1500) (by omega)
    rwa [show i - 1500 + 1500 = i by omega] at this
  rcases Nat.lt_or_ge i 2000 with h7 | h7
  · have := chunk7 (i - 1750) (by omega)
    rwa [show i - 1750 + 1750 = i by omega] at this
  rcases Nat.lt_or_ge i 2250 with h8 | h8
  · have := chunk8 (i - 2000) (by omega)
    rwa [show i - 2000 + 2000 = i by omega] at this
  rcases Nat.lt_or_ge i 2500 with h9 | h9
  · have := chunk9 (i - 2250) (by omega)
    rwa [show i - 2250 + 2250 = i by omega] at this
  rcases Nat.lt_or_ge i 2750 with h10 | h10
  · have := chunk10 (i - 2500) (by omega)
    rwa [show i - 2500 + 2500 = i by omega] at this
  rcases Nat.lt_or_ge i 3000 with h11 | h11
  · have := chunk11 (i - 2750) (by omega)
    rwa [show i - 2750 + 2750 = i by omega] at this
  rcases Nat.lt_or_ge i 3250 with h12 | h12
  · have := chunk12 (i - 3000) (by omega)
    rwa [show i - 3000 + 3000 = i by omega] at this
  rcases Nat.lt_or_ge i 3500 with h13 | h13
  · have := chunk13 (i - 3250) (by omega)
    rwa [show i - 3250 + 3250 = i by omega] at this
  rcases Nat.lt_or_ge i 3750 with h14 | h14
  · have := chunk14 (i - 3500) (by omega)
    rwa [show i - 3500 + 3500 = i by omega] at this
  rcases Nat.lt_or_ge i 4000 with h15 | h15
  · have := chunk15 (i - 3750) (by omega)
    rwa [show i - 3750 + 3750 = i by omega] at this
  rcases Nat.lt_or_ge i 4250 with h16 | h16
  · have := chunk16 (i - 4000) (by omega)
    rwa [show i - 4000 + 4000 = i by omega] at this
  rcases Nat.lt_or_ge i 4500 with h17 | h17
  · have := chunk17 (i - 4250) (by omega)
    rwa [show i - 4250 + 4250 = i by omega] at this
  rcases Nat.lt_or_ge i 4750 with h18 | h18
  · have := chunk18 (i - 4500) (by omega)
    rwa [show i - 4500 + 4500 = i by omega] at this
  have := chunk19 (i - 4750) (by omega)
  rwa [show i - 4750 + 4750 = i by omega] at this

theorem H1_holds : H1 := by
  intro n hpar hlo hle
  have hg := table ((n - 2) / 2) (by omega)
  rw [show 2 * ((n - 2) / 2) + 2 = n by omega] at hg
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨p, -, ⟨hp, h1⟩, h2⟩ := hg
  exact ⟨n - p, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), isP_sound h1, isP_sound h2⟩, rfl⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a182138_R1.H1 := by
  intro h1 h2 n hpar hlo
  by_cases hle : n ≤ 10000
  · exact h1 n hpar hlo hle
  · exact h2 n hpar (by omega)

end OMA.R_oeis_a182138_R1_H1_R1
