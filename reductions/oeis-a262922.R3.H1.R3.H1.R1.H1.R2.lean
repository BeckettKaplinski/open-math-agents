import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2`

Reduction of step `oeis-a262922.R3.H1.R3.H1.R1.H1` (the pure alternating
`D A D A …` leaf of `R1`: even `R`, sharp linear envelope, every even step
divides, every odd step adds, infinitely many even steps divide by at
least `3`) to a **one-dimensional arithmetic core** with no `u` and no
sequence.

## The one-dimensional core

Put `m k := a (2k+1) + R - 1` for the odd-index values (`a = sequence R u`).
In the regime every odd step adds and every even step divides, so with
`n k := 2k + 4`:

* (shift) `gcd (a (2k+2)) (2k+4) = gcd (m k) (2k+4)`, because
  `a (2k+2) = a (2k+1) + (2k+3) + R = m k + (2k+4)`;
* (recurrence) `m (k+1) = (m k + 2k+4) / gcd (m k) (2k+4) + (R-1)`.

So the whole two-step dynamics collapses to the 1-D recurrence
`m ↦ (m + n) / gcd m n + (R-1)` under the envelope `m k ≤ 2k + 2R - 2`,
the all-division constraint `2 ≤ gcd (m k) (2k+4)`, and the coprimality
constraint `gcd (m k - (R-1)) (2k+3) = 1`.

Numerically (Python, all even `R` in `4..46`, every starting point up to
`K = 10^6`, horizons up to `3·10^5`) this 1-D regime is self-contradictory:
every trajectory dies within about 25 steps by a coprimality failure
(either an odd core value `m` with `gcd (m) (2k+4) = 1`, or a collision
`gcd (m - (R-1)) (2k+3) ≥ 2`); the linear envelope is never the binding
constraint.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2

open OMA.S_oeis_a262922

/-- Under all-even-division, the even step after index `k` also divides:
`gcd (a (2k+2)) (2k+4) ≠ 1`. -/
private theorem even_step_div_ne {R u K k : ℕ}
    (hEven : ∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) (hk : K ≤ k) :
    (sequence R u (2 * k + 2)).gcd (2 * k + 4) ≠ 1 := by
  have h := hEven (k + 1) (by omega)
  simpa [show 2 * (k + 1) = 2 * k + 2 by omega,
         show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using h

/-- The addition step at the odd index, in core coordinates:
`a (2k+2) = mval k + (2k+4)`. -/
private theorem val_add {R u k : ℕ} (hR : 1 ≤ R)
    (hadd : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    sequence R u (2 * k + 2) = (sequence R u (2 * k + 1) + (R - 1)) + (2 * k + 4) := by
  have h1 : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
           show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
      OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add (R := R) (u := u) (n := 2 * k + 1) hadd
  omega

/-- **The gcd shift**: the even-step divisor depends only on the core value:
`gcd (a (2k+2)) (2k+4) = gcd (mval k) (2k+4)`. -/
private theorem gcd_shift {R u k : ℕ} (hR : 1 ≤ R)
    (hadd : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    (sequence R u (2 * k + 2)).gcd (2 * k + 4) = ((sequence R u (2 * k + 1) + (R - 1))).gcd (2 * k + 4) := by
  rw [val_add hR hadd, Nat.gcd_add_self_left]

/-- **The one-step recurrence of the core**: in the pure `D A D A …` regime the
core values obey `m (k+1) = (m k + 2k+4) / gcd (m k) (2k+4) + (R-1)`. -/
private theorem m_recurrence {R u k : ℕ} (hR : 1 ≤ R)
    (hadd : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1)
    (hdiv : (sequence R u (2 * k + 2)).gcd (2 * k + 4) ≠ 1) :
    (sequence R u (2 * (k + 1) + 1) + (R - 1))
      = ((sequence R u (2 * k + 1) + (R - 1)) + 2 * k + 4) / ((sequence R u (2 * k + 1) + (R - 1))).gcd (2 * k + 4) + (R - 1) := by
  have hstep : sequence R u (2 * k + 3)
      = sequence R u (2 * k + 2) / (sequence R u (2 * k + 2)).gcd (2 * k + 4) := by
    simpa [show 2 * k + 2 + 1 = 2 * k + 3 by omega,
           show 2 * k + 2 + 2 = 2 * k + 4 by omega] using
      OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div (R := R) (u := u) (n := 2 * k + 2) hdiv
  have hval : sequence R u (2 * k + 2) = (sequence R u (2 * k + 1) + (R - 1)) + 2 * k + 4 := val_add hR hadd
  have hD : ((sequence R u (2 * k + 1) + (R - 1))).gcd (2 * k + 4) = (sequence R u (2 * k + 2)).gcd (2 * k + 4) :=
    (gcd_shift hR hadd).symm
  have hkey : (sequence R u (2 * (k + 1) + 1) + (R - 1)) = sequence R u (2 * k + 3) + (R - 1) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  rw [hkey]
  calc sequence R u (2 * k + 3) + (R - 1)
      = ((sequence R u (2 * k + 1) + (R - 1)) + 2 * k + 4) / (sequence R u (2 * k + 2)).gcd (2 * k + 4) + (R - 1) := by
        rw [hstep, hval]
    _ = ((sequence R u (2 * k + 1) + (R - 1)) + 2 * k + 4) / ((sequence R u (2 * k + 1) + (R - 1))).gcd (2 * k + 4) + (R - 1) := by
        rw [hD]

/-- **The one-dimensional core.** A purely arithmetic statement: an
eventually-enveloped trajectory of the recurrence
`m ↦ (m + 2k+4) / gcd m (2k+4) + (R-1)` with everywhere-division,
everywhere-coprimality and infinitely many divisions by at least `3`
cannot exist. No `u`, no sequence — only the recurrence. -/
def H1 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 ≠ 2 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    False

def H2 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 = 2 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    False

/-- **The reduction**: the pure `D A D A …` leaf `H1` of `R1` follows from the
one-dimensional core `H1` above. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1.H1 := by
  intro h1 h2 R u K hR hReven _hu hEnv hEven hOddAdd hGe3
  by_cases hmod : R % 6 = 2
  · refine h2 R (fun k => sequence R u (2 * k + 1) + (R - 1)) K hR hReven hmod ?_ ?_ ?_ ?_ ?_
    · intro k hk; have h1 := hEnv k hk; omega
    · intro k hk
      have h1 := even_step_div_ne hEven (by omega : K ≤ k)
      have h2 := gcd_shift (by omega : 1 ≤ R) (hOddAdd k hk)
      have h3 : 0 < (sequence R u (2 * k + 2)).gcd (2 * k + 4) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    · intro k hk; have h1 := hOddAdd k hk; rw [Nat.add_sub_cancel]; exact h1
    · intro k hk
      exact m_recurrence (by omega : 1 ≤ R) (hOddAdd k hk) (even_step_div_ne hEven (by omega))
    · intro M
      obtain ⟨k, hkM, hk3⟩ := hGe3 (M + K)
      have hK : K ≤ k := by omega
      rw [gcd_shift (by omega : 1 ≤ R) (hOddAdd k hK)] at hk3
      exact ⟨k, by omega, hk3⟩
  · refine h1 R (fun k => sequence R u (2 * k + 1) + (R - 1)) K hR hReven hmod ?_ ?_ ?_ ?_ ?_
  · -- envelope
    intro k hk
    have h1 := hEnv k hk
    omega
  · -- division
    intro k hk
    have h1 := even_step_div_ne hEven (by omega : K ≤ k)
    have h2 := gcd_shift (by omega : 1 ≤ R) (hOddAdd k hk)
    have h3 : 0 < (sequence R u (2 * k + 2)).gcd (2 * k + 4) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  · -- coprimality
    intro k hk
    have h1 := hOddAdd k hk
    rw [Nat.add_sub_cancel]
    exact h1
  · -- recurrence
    intro k hk
    exact m_recurrence (by omega : 1 ≤ R) (hOddAdd k hk) (even_step_div_ne hEven (by omega))
  · -- infinitely many divisions by at least 3
    intro M
    obtain ⟨k, hkM, hk3⟩ := hGe3 (M + K)
    have hK : K ≤ k := by omega
    rw [gcd_shift (by omega : 1 ≤ R) (hOddAdd k hK)] at hk3
    exact ⟨k, by omega, hk3⟩

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2
