import OMAReductions.R_oeis_a042978_c2_R1_H2_R1

/-!
# Reduction oeis-a042978-c2.R1.H2.R1.H2.R1

Threshold split of step `oeis-a042978-c2.R1.H2.R1.H2` (p ≢ 1 mod 4) at `p = 21500`.
`H1` is the finite range `1500 < p ≤ 21500`, proved below as `H1_holds`: for each such `p`
the kernel either finds `p` composite (`Nat.minFac p ≠ p`) or searches `b = 1, 2, ...` and
certifies `p - 2 b^2` prime by `Nat.minFac`. `H2` is the open range `p > 21500`.
-/

namespace OMA.R_oeis_a042978_c2_R1_H2_R1_H2_R1

open OMA.S_oeis_a042978_c2

/-- p - 2 b^2 is a certified prime. -/
private def check (p b : ℕ) : Bool :=
  2 * b ^ 2 + 2 ≤ p && (p - 2 * b ^ 2).minFac == p - 2 * b ^ 2

/-- Search , b + 1, ... with fuel . -/
private def srch (p b : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => check p b || srch p (b + 1) f

/-- p is composite, or a witness 1 ≤ b ≤ 100 exists. -/
private def good (p : ℕ) : Bool := p.minFac != p || srch p 1 100

private theorem exists_of_srch (p : ℕ) : ∀ f b : ℕ, 1 ≤ b → srch p b f = true →
    ∃ b', 1 ≤ b' ∧ check p b' = true
  | 0, _, _, h => by simp [srch] at h
  | f + 1, b, hb, h => by
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨b, hb, h⟩
    · exact exists_of_srch p f (b + 1) (by omega) h

private theorem not_stern_of_good (p : ℕ) (h : good p = true) : ¬ isSternPrime p := by
  rintro ⟨hp, hne⟩
  simp only [good, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · exact h hp.minFac_eq
  · obtain ⟨b, hb, hc⟩ := exists_of_srch p 100 1 le_rfl h
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨hle, hq⟩ := hc
    exact hne ⟨p - 2 * b ^ 2, b, Nat.prime_def_minFac.mpr ⟨by omega, hq⟩, hb, by omega⟩

set_option maxHeartbeats 4000000 in
private theorem chunk0 : ∀ i < 1000, good (1503 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk1 : ∀ i < 1000, good (5503 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk2 : ∀ i < 1000, good (9503 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk3 : ∀ i < 1000, good (13503 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk4 : ∀ i < 1000, good (17503 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem good_res (p : ℕ) (h1 : 1503 ≤ p) (h2 : p ≤ 21499) (hr : p % 4 = 3) :
    good p = true := by
  rcases Nat.lt_or_ge p 5503 with g | g
  · have t := chunk0 ((p - 1503) / 4) (by omega)
    rwa [show 1503 + 4 * ((p - 1503) / 4) = p by omega] at t
  rcases Nat.lt_or_ge p 9503 with g | g
  · have t := chunk1 ((p - 5503) / 4) (by omega)
    rwa [show 5503 + 4 * ((p - 5503) / 4) = p by omega] at t
  rcases Nat.lt_or_ge p 13503 with g | g
  · have t := chunk2 ((p - 9503) / 4) (by omega)
    rwa [show 9503 + 4 * ((p - 9503) / 4) = p by omega] at t
  rcases Nat.lt_or_ge p 17503 with g | g
  · have t := chunk3 ((p - 13503) / 4) (by omega)
    rwa [show 13503 + 4 * ((p - 13503) / 4) = p by omega] at t
  have t := chunk4 ((p - 17503) / 4) (by omega)
  rwa [show 17503 + 4 * ((p - 17503) / 4) = p by omega] at t

/-- The finite range `1500 < p ≤ 21500`. -/
def H1 : Prop := ∀ p : ℕ, 1500 < p → p ≤ 21500 → p % 4 ≠ 1 → ¬ isSternPrime p

/-- The open range `p > 21500`. -/
def H2 : Prop := ∀ p : ℕ, 21500 < p → p % 4 ≠ 1 → ¬ isSternPrime p

theorem H1_holds : H1 := by
  intro p hlo hhi hc
  by_cases he : p % 2 = 0
  · rintro ⟨hp, -⟩
    exact absurd (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he)) (by omega)
  exact not_stern_of_good p (good_res p (by omega) (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a042978_c2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hc
  by_cases hle : p ≤ 21500
  · exact h1 p hp hle hc
  · exact h2 p (by omega) hc

end OMA.R_oeis_a042978_c2_R1_H2_R1_H2_R1