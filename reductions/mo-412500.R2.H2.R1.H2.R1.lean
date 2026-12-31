import OMAReductions.R_mo_412500_R2_H2_R1
import Mathlib

/-!
# Further residue obstructions for the repunit square system

Source: https://mathoverflow.net/questions/412500

For `(p^r - 1)/(p - 1) = a^2` and `(p^r + 1)/2 = b^2` with `p` prime, `p ≡ 1 (mod 8)`,
and `r ≡ 1 (mod 4)`:

1. `(p^r + 1)/2 = b^2` gives `2 * b^2 ≡ p^r + 1 (mod M)`. Whenever `p^4 ≡ 1 (mod M)`,
   writing `r = 4k + 1` gives `p^r ≡ p (mod M)`, killing EVERY `r ≡ 1 (mod 4)` at once:
   - `M = 16, p ≡ 9 (mod 16)` (50% of all primes `p ≡ 1 (mod 8)`!): `2b^2 ≡ 10 (mod 16)`,
     i.e. `b^2 ≡ 5 (mod 8)`, impossible;
   - `M = 5, p ≡ 3 (mod 5)`: `2b^2 ≡ 4 (mod 5)`, impossible;
   - `M = 13, p ≡ 8 (mod 13)`: `2b^2 ≡ 9 (mod 13)`, impossible;
   - `M = 17, p ≡ 4 or 13 (mod 17)`: `2b^2 ≡ 5` or `14 (mod 17)`, impossible.

2. `(p^r - 1)/(p - 1) = a^2` gives `a^2 ≡ r (mod M)` whenever `p ≡ 1 (mod M)`:
   - `M = 16, r ≡ 13 (mod 16)` (and `p ≡ 1 (mod 16)` is now forced for all survivors!);
   - `M = 11, r % 11 ∈ {2, 6, 7, 8, 10}`;
   - `M = 13, r % 13 ∈ {2, 5, 6, 7, 8, 11}`.

All of these cases are settled unconditionally here (`theorem obstructions : H1`), leaving
only the much smaller surviving set `H2` (in particular forcing `p ≡ 1 (mod 16)` and
`r ≡ 1 or 9 (mod 16)`).
-/

namespace OMA.R_mo_412500_R2_H2_R1_H2_R1

private lemma gs {M p : ℕ} (hp : p % M = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % M = r % M := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 M).symm

private lemma sq_mod {M a t : ℕ} (hM : 0 < M) (h : (a * a) % M = t)
    (hbad : ∀ x < M, x * x % M ≠ t) : False :=
  hbad (a % M) (Nat.mod_lt _ hM) (by rw [← Nat.mul_mod]; exact h)

private lemma two_sq_mod {M b t : ℕ} (hM : 0 < M) (h : (2 * (b * b)) % M = t % M)
    (hbad : ∀ x < M, (2 * (x * x)) % M ≠ t % M) : False :=
  hbad (b % M) (Nat.mod_lt _ hM) (by
    rw [← h]
    simp [Nat.mul_mod])

private lemma pow_mod_of_r_mod4 {M p r : ℕ} (hr : r % 4 = 1) (hp4 : p ^ 4 % M = 1) :
    p ^ r % M = p % M := by
  have hdiv : r = 4 * (r / 4) + 1 := by omega
  rw [hdiv, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 4), hp4, one_pow]
  simp

/-- The further residue obstructions modulo `16`, `5`, `11`, `13` and `17`. -/
def H1 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    ¬ (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    (p % 16 = 9 ∨ p % 5 = 3 ∨ p % 13 = 8 ∨ p % 17 = 4 ∨ p % 17 = 13 ∨
      (p % 16 = 1 ∧ r % 16 = 13) ∨
      (p % 11 = 1 ∧ (r % 11 = 2 ∨ r % 11 = 6 ∨ r % 11 = 7 ∨ r % 11 = 8 ∨ r % 11 = 10)) ∨
      (p % 13 = 1 ∧ (r % 13 = 2 ∨ r % 13 = 5 ∨ r % 13 = 6 ∨ r % 13 = 7 ∨ r % 13 = 8 ∨ r % 13 = 11))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

/-- The cases surviving these obstructions (in particular `p ≡ 1 (mod 16)` and `r ≡ 1, 9 (mod 16)`). -/
def H2 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    ¬ (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    ¬ (p % 16 = 9 ∨ p % 5 = 3 ∨ p % 13 = 8 ∨ p % 17 = 4 ∨ p % 17 = 13 ∨
      (p % 16 = 1 ∧ r % 16 = 13) ∨
      (p % 11 = 1 ∧ (r % 11 = 2 ∨ r % 11 = 6 ∨ r % 11 = 7 ∨ r % 11 = 8 ∨ r % 11 = 10)) ∨
      (p % 13 = 1 ∧ (r % 13 = 2 ∨ r % 13 = 5 ∨ r % 13 = 6 ∨ r % 13 = 7 ∨ r % 13 = 8 ∨ r % 13 = 11))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

theorem obstructions : H1 := by
  intro p r hp hp8 hr4 _ _ _ _ _ _ _ hc ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [← Nat.geomSum_eq hp.two_le] at ha
  have hodd : Odd (p ^ r) := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  have hpr_add : 2 * (b * b) = p ^ r + 1 := by
    rw [← hb]
    have heven : 2 ∣ p ^ r + 1 := by
      rcases hodd with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    exact Nat.mul_div_cancel' heven
  have keyA : ∀ {M : ℕ}, p % M = 1 → (a * a) % M = r % M := fun hpM => by
    rw [← ha, gs hpM]
  have keyB : ∀ {M : ℕ}, p ^ 4 % M = 1 → (2 * (b * b)) % M = (p % M + 1) % M := fun hp4 => by
    rw [hpr_add, Nat.add_mod, pow_mod_of_r_mod4 hr4 hp4]
    simp [Nat.add_mod]
  rcases hc with h | h | h | h | h | ⟨hp16, hr16⟩ | ⟨hp11, hr11⟩ | ⟨hp13, hr13⟩
  · have hp4 : p ^ 4 % 16 = 1 := by rw [Nat.pow_mod, h]
    have hbb := keyB hp4; rw [h] at hbb
    exact two_sq_mod (M := 16) (by decide) hbb (by decide)
  · have hp4 : p ^ 4 % 5 = 1 := by rw [Nat.pow_mod, h]
    have hbb := keyB hp4; rw [h] at hbb
    exact two_sq_mod (M := 5) (by decide) hbb (by decide)
  · have hp4 : p ^ 4 % 13 = 1 := by rw [Nat.pow_mod, h]
    have hbb := keyB hp4; rw [h] at hbb
    exact two_sq_mod (M := 13) (by decide) hbb (by decide)
  · have hp4 : p ^ 4 % 17 = 1 := by rw [Nat.pow_mod, h]
    have hbb := keyB hp4; rw [h] at hbb
    exact two_sq_mod (M := 17) (by decide) hbb (by decide)
  · have hp4 : p ^ 4 % 17 = 1 := by rw [Nat.pow_mod, h]
    have hbb := keyB hp4; rw [h] at hbb
    exact two_sq_mod (M := 17) (by decide) hbb (by decide)
  · have haa := keyA hp16; rw [hr16] at haa
    exact sq_mod (M := 16) (by decide) haa (by decide)
  · have haa := keyA hp11
    rcases hr11 with h | h | h | h | h <;>
      (rw [h] at haa; exact sq_mod (M := 11) (by decide) haa (by decide))
  · have haa := keyA hp13
    rcases hr13 with h | h | h | h | h | h <;>
      (rw [h] at haa; exact sq_mod (M := 13) (by decide) haa (by decide))

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H2_R1.H2 := by
  intro h1 h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 hprev
  by_cases h : p % 16 = 9 ∨ p % 5 = 3 ∨ p % 13 = 8 ∨ p % 17 = 4 ∨ p % 17 = 13 ∨
      (p % 16 = 1 ∧ r % 16 = 13) ∨
      (p % 11 = 1 ∧ (r % 11 = 2 ∨ r % 11 = 6 ∨ r % 11 = 7 ∨ r % 11 = 8 ∨ r % 11 = 10)) ∨
      (p % 13 = 1 ∧ (r % 13 = 2 ∨ r % 13 = 5 ∨ r % 13 = 6 ∨ r % 13 = 7 ∨ r % 13 = 8 ∨ r % 13 = 11))
  · exact h1 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 hprev h
  · exact h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 hprev h

end OMA.R_mo_412500_R2_H2_R1_H2_R1
