import OMAReductions.R_oeis_a263204_R1
import Mathlib

/-!
# Reduction oeis-a263204.R1.H1.R1

Split at `n = 1000`. `H1` is the finite range `n ≤ 1000`, proved below as `H1_holds`: for each
such `n ≠ 26` the kernel finds a twin pair `p, p + 2` with `n ^ 2 < p` and `p + 2 < (n + 2) ^ 2`,
primality being checked by trial division by odd `d ≤ √p` (sound by `Nat.minFac_sq_le_self`). For `n = 26` a divisor table shows that no twin pair lies between `676` and `784`.
`H2` is the open tail `1000 < n`.
-/

namespace OMA.R_oeis_a263204_R1_H1_R1

open OMA.S_oeis_a263204

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Some `p = n ^ 2 + 1 + j` with `j < 4 * n + 1` and `p + 2` both pass the trial division. -/
private def good (n : ℕ) : Bool :=
  (List.range (4 * n + 1)).any (fun j => tp (n ^ 2 + 1 + j) && tp (n ^ 2 + 3 + j))

/-- The table entry: `n = 26`, or a twin pair exists. -/
private def ok (n : ℕ) : Bool := n == 26 || good n

/-- The finite range `n ≤ 1000`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → n ≤ 1000 → (HasTwinPairBetween n ↔ n ≠ 26)

/-- The open tail `1000 < n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1000 < n → (HasTwinPairBetween n ↔ n ≠ 26)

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

theorem no26 : ∀ i < 105, (List.range 28).any (fun d => decide (2 ≤ d) &&
    ((677 + i) % d == 0 || (679 + i) % d == 0)) = true := by
  decide +kernel

theorem not_has_26 : ¬ HasTwinPairBetween 26 := by
  rintro ⟨p, h1, h2, hp, hp2⟩
  norm_num at h1 h2
  have hc := no26 (p - 677) (by omega)
  rw [show 677 + (p - 677) = p by omega, show 679 + (p - 677) = p + 2 by omega] at hc
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨d, hd, hd2, h | h⟩ := hc
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hd2 (by omega) hp
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hd2 (by omega) hp2

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 50, ok (2 * (i + 0) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 50, ok (2 * (i + 50) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 50, ok (2 * (i + 100) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 50, ok (2 * (i + 150) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 50, ok (2 * (i + 200) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 50, ok (2 * (i + 250) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 50, ok (2 * (i + 300) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 50, ok (2 * (i + 350) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 50, ok (2 * (i + 400) + 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 50, ok (2 * (i + 450) + 2) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 500) : ok (2 * i + 2) = true := by
  rcases Nat.lt_or_ge i 50 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 100 with h1 | h1
  · have := chunk1 (i - 50) (by omega)
    rwa [show i - 50 + 50 = i by omega] at this
  rcases Nat.lt_or_ge i 150 with h2 | h2
  · have := chunk2 (i - 100) (by omega)
    rwa [show i - 100 + 100 = i by omega] at this
  rcases Nat.lt_or_ge i 200 with h3 | h3
  · have := chunk3 (i - 150) (by omega)
    rwa [show i - 150 + 150 = i by omega] at this
  rcases Nat.lt_or_ge i 250 with h4 | h4
  · have := chunk4 (i - 200) (by omega)
    rwa [show i - 200 + 200 = i by omega] at this
  rcases Nat.lt_or_ge i 300 with h5 | h5
  · have := chunk5 (i - 250) (by omega)
    rwa [show i - 250 + 250 = i by omega] at this
  rcases Nat.lt_or_ge i 350 with h6 | h6
  · have := chunk6 (i - 300) (by omega)
    rwa [show i - 300 + 300 = i by omega] at this
  rcases Nat.lt_or_ge i 400 with h7 | h7
  · have := chunk7 (i - 350) (by omega)
    rwa [show i - 350 + 350 = i by omega] at this
  rcases Nat.lt_or_ge i 450 with h8 | h8
  · have := chunk8 (i - 400) (by omega)
    rwa [show i - 400 + 400 = i by omega] at this
  have := chunk9 (i - 450) (by omega)
  rwa [show i - 450 + 450 = i by omega] at this

theorem H1_holds : H1 := by
  intro n hpar hlo hle
  have hg := table ((n - 2) / 2) (by omega)
  rw [show 2 * ((n - 2) / 2) + 2 = n by omega] at hg
  simp only [ok, Bool.or_eq_true, beq_iff_eq] at hg
  by_cases h26 : n = 26
  · subst h26
    exact ⟨fun h => absurd h not_has_26, fun h => absurd rfl h⟩
  have hg := hg.resolve_left h26
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hg
  obtain ⟨j, hj, hp, hp2⟩ := hg
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  refine ⟨fun _ => h26, fun _ => ⟨n ^ 2 + 1 + j, by omega, by omega, tp_sound hp, ?_⟩⟩
  rw [show n ^ 2 + 1 + j + 2 = n ^ 2 + 3 + j by omega]
  exact tp_sound hp2

theorem main : H1 → H2 → OMA.R_oeis_a263204_R1.H1 := by
  intro h1 h2 n hpar hlo
  by_cases hle : n ≤ 1000
  · exact h1 n hpar hlo hle
  · exact h2 n hpar (by omega)

end OMA.R_oeis_a263204_R1_H1_R1
