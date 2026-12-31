import OMAReductions.R_mo_412500_R2
import Mathlib

/-!
# Residue obstructions for the repunit square

Source: https://mathoverflow.net/questions/412500

Step `mo-412500.R2.H2` asks that `(p^r - 1)/(p - 1)` and `(p^r + 1)/2` are not both squares. The
first number is `1 + p + ⋯ + p^(r-1)`. If `p ≡ 1 (mod M)` then it is `≡ r (mod M)`. So it is not
a square when `r` is a non-residue modulo `M`. This applies to `M = 8` (always, as `p ≡ 1 (mod 8)`)
when `r ≡ 5 (mod 8)`, and to `M = 3, 5, 7` when `p ≡ 1 (mod M)` and `r` is a non-residue modulo
`M`. These cases are settled here (`H1`, theorem `residues`). The remaining cases stay open as
`H2`.
-/

namespace OMA.R_mo_412500_R2_H2_R1

private lemma gs {M p : ℕ} (hp : p % M = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % M = r % M := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 M).symm

private lemma sq_mod {M a r : ℕ} (hM : 0 < M) (h : (a * a) % M = r % M)
    (hbad : ∀ x < M, x * x % M ≠ r % M) : False :=
  hbad (a % M) (Nat.mod_lt _ hM) (by rw [← Nat.mul_mod]; exact h)

/-- The residue obstructions modulo `8`, `3`, `5` and `7`. -/
def H1 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

/-- The cases without these obstructions. -/
def H2 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    ¬ (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

theorem residues : H1 := by
  intro p r hp hp8 _ _ _ _ _ _ _ hc ⟨⟨a, ha⟩, _⟩
  rw [← Nat.geomSum_eq hp.two_le] at ha
  have key : ∀ {M : ℕ}, p % M = 1 → (a * a) % M = r % M := fun hpM => by rw [← ha, gs hpM]
  rcases hc with h | ⟨h1, h⟩ | ⟨h1, h | h⟩ | ⟨h1, h | h | h⟩
  · exact sq_mod (by norm_num) (key hp8)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 8, x * x % 8 ≠ 5) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 3, x * x % 3 ≠ 2) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 5, x * x % 5 ≠ 2) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 5, x * x % 5 ≠ 3) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 3) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 5) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 6) x hx)

theorem main : H1 → H2 → OMA.R_mo_412500_R2.H2 := by
  intro h1 h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13
  by_cases h : r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))
  · exact h1 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 h
  · exact h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 h

end OMA.R_mo_412500_R2_H2_R1
