import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
A056777, shift 6. The small core r²s already leaves only five odd
multiples. No factorization of the unshifted number is needed.
-/
namespace SixShift

private theorem core {u r s j d : ℕ} (hu : u ≤ 300) (odd : Odd u)
    (hne : r ≠ s) (hr : r % 4 = 3) (hs : s % 8 = 3)
    (hj : 1 ≤ j) (hd : d % 4 = 1) (eq : u + 6 = r ^ (2*j) * s ^ d) :
    u + 6 = 99 ∨ u + 6 = 147 ∨ u + 6 = 171 ∨ u + 6 = 243 ∨ u + 6 = 297 := by
  have dvd : r^2 * s ∣ u + 6 := by
    rw [eq]
    exact Nat.mul_dvd_mul (pow_dvd_pow r (by omega))
      (dvd_pow_self s (show d ≠ 0 by omega))
  have bound := Nat.le_of_dvd (show 0 < u + 6 by omega) dvd
  have small : r < 11 := by
    by_contra! g
    have : 11^2 * 3 ≤ r^2 * s := by gcongr; omega
    omega
  obtain ⟨x,hx⟩ := odd
  rcases show r = 3 ∨ r = 7 by omega with h | h <;> subst r
  · norm_num at bound
    rcases show s = 11 ∨ s = 19 ∨ s = 27 by omega with h | h | h <;>
      subst s <;> norm_num at dvd <;> omega
  · norm_num at bound
    have : s = 3 := by omega
    subst s
    norm_num at dvd
    omega

end SixShift

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hu odd _ _ _ hne hr hs hj hd eq tot
  rcases SixShift.core hu odd hne hr hs hj hd eq with h | h | h | h | h
  · have : u = 93 := by omega
    subst u
    exact False.elim ((by decide +kernel : ¬ Nat.totient 99 = Nat.totient 93 + 12) tot)
  · have : u = 141 := by omega
    subst u
    exact False.elim ((by decide +kernel : ¬ Nat.totient 147 = Nat.totient 141 + 12) tot)
  · have : u = 165 := by omega
    subst u
    exact False.elim ((by decide +kernel : ¬ Nat.totient 171 = Nat.totient 165 + 12) tot)
  · have : u = 237 := by omega
    subst u
    exact False.elim ((by decide +kernel : ¬ Nat.totient 243 = Nat.totient 237 + 12) tot)
  · have : u = 291 := by omega
    subst u
    exact False.elim ((by decide +kernel : ¬ Nat.totient 297 = Nat.totient 291 + 12) tot)
