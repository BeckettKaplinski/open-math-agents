import OMAReductions.R_oeis_a094189_R1
import Mathlib

/-!
# Reduction oeis-a094189.R1.H2.R1

Split at `n = 2000`. `H1` is the finite range `n ≤ 2000`, proved below as `H1_holds`: for each
such `n` the kernel finds two primes `n * n - n + j < n * n - n + k` with `k ≤ n`, primality being
checked by trial division by odd `d ≤ √p` (sound by `Nat.minFac_sq_le_self`). `H2` is the open
tail `2000 < n`.
-/

namespace OMA.R_oeis_a094189_R1_H2_R1

open OMA.S_oeis_a094189

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Two indices `j < k ≤ n` give primes `n * n - n + j` and `n * n - n + k`. -/
private def good (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun j => tp (n * n - n + j) &&
    (List.range (n + 1)).any (fun k => decide (j < k) && tp (n * n - n + k)))

/-- The finite range `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 11 < n → n ≤ 2000 → 1 < oppermannCount n

/-- The open tail `2000 < n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2000 < n → 1 < oppermannCount n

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
theorem chunk0 : ∀ i < 100, good (2 * (i + 0) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 100, good (2 * (i + 100) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 100, good (2 * (i + 200) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 100, good (2 * (i + 300) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 100, good (2 * (i + 400) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 100, good (2 * (i + 500) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 100, good (2 * (i + 600) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 100, good (2 * (i + 700) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 100, good (2 * (i + 800) + 13) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 94, good (2 * (i + 900) + 13) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 994) : good (2 * i + 13) = true := by
  rcases Nat.lt_or_ge i 100 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 200 with h1 | h1
  · have := chunk1 (i - 100) (by omega)
    rwa [show i - 100 + 100 = i by omega] at this
  rcases Nat.lt_or_ge i 300 with h2 | h2
  · have := chunk2 (i - 200) (by omega)
    rwa [show i - 200 + 200 = i by omega] at this
  rcases Nat.lt_or_ge i 400 with h3 | h3
  · have := chunk3 (i - 300) (by omega)
    rwa [show i - 300 + 300 = i by omega] at this
  rcases Nat.lt_or_ge i 500 with h4 | h4
  · have := chunk4 (i - 400) (by omega)
    rwa [show i - 400 + 400 = i by omega] at this
  rcases Nat.lt_or_ge i 600 with h5 | h5
  · have := chunk5 (i - 500) (by omega)
    rwa [show i - 500 + 500 = i by omega] at this
  rcases Nat.lt_or_ge i 700 with h6 | h6
  · have := chunk6 (i - 600) (by omega)
    rwa [show i - 600 + 600 = i by omega] at this
  rcases Nat.lt_or_ge i 800 with h7 | h7
  · have := chunk7 (i - 700) (by omega)
    rwa [show i - 700 + 700 = i by omega] at this
  rcases Nat.lt_or_ge i 900 with h8 | h8
  · have := chunk8 (i - 800) (by omega)
    rwa [show i - 800 + 800 = i by omega] at this
  have := chunk9 (i - 900) (by omega)
  rwa [show i - 900 + 900 = i by omega] at this

theorem H1_holds : H1 := by
  intro n hpar hlo hle
  have hg := table ((n - 13) / 2) (by omega)
  rw [show 2 * ((n - 13) / 2) + 13 = n by omega] at hg
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨j, hj, hpj, k, hk, hjk, hpk⟩ := hg
  have hnn := Nat.le_mul_self n
  unfold oppermannCount
  refine Finset.one_lt_card.mpr ⟨n * n - n + j, ?_, n * n - n + k, ?_, by omega⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, tp_sound hpj⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, tp_sound hpk⟩

theorem main : H1 → H2 → OMA.R_oeis_a094189_R1.H2 := by
  intro h1 h2 n hpar hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hpar hlo hle
  · exact h2 n hpar (by omega)

end OMA.R_oeis_a094189_R1_H2_R1
