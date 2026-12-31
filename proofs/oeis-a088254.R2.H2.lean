import OMAReductions.R_oeis_a088254_R2
import Mathlib.Data.Int.ModEq

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A088254
-- @ledester's H2_holds in #415181 uses parity. Here we retain the
-- full fixed divisor of the consecutive three-factor product.

-- More precisely the value is always one modulo six. This also
-- rules out a root over either of the two small residue fields.
private theorem threeFactors (m : ℤ) : 6 ∣ m*(m+1)*(m+2) := by
  have t : m*(m+1)*(m+2) ≡ m%6*(m%6+1)*(m%6+2) [ZMOD 6] := by
    have e : m ≡ m%6 [ZMOD 6] := (show m%6 ≡ m [ZMOD 6] from Int.emod_emod _ _).symm
    exact (e.mul (e.add_right 1)).mul (e.add_right 2)
  have f : m%6*(m%6+1)*(m%6+2) ≡ 0 [ZMOD 6] := by
    have lo : 0 ≤ m%6 := by omega
    have hi : m%6 ≤ 5 := by omega
    interval_cases (m%6) <;> decide
  exact Int.modEq_zero_iff_dvd.mp (t.trans f)

private theorem cubicMod (z : ℤ) :
    6 ∣ z^3 + 6*z^2 + 11*z + 7 - 1 := by
  convert threeFactors (z+1) using 1
  ring

theorem OMA.solution : OMA.R_oeis_a088254_R2.H2 := by
  intro z h
  have t := cubicMod z
  rw [h] at t
  exact (by decide : ¬ (6 : ℤ) ∣ 0-1) t
