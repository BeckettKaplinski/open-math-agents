import OMAReductions.R_mo_289137_R1_H1_R1
import Mathlib

/-!
Threshold split of `mo-289137.R1.H1.R1.H3` at `n = 24002`.

`H1` is the finite range `n ≤ 24002`, proved below as `H1_holds`: writing `n = 6 j + 2`, every such
`n` is given explicitly as `a b - c d` with `a, b, c, d` prime. `H2` is the open range `n > 24002`.
-/

namespace OMA.R_mo_289137_R1_H1_R1_H3_R1

private theorem blk_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 49) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨2, 3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 29, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 37, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 43, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 53, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 61, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 67, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 73, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 79, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 61, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 89, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 29, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 97, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 29, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 103, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 109, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 83, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 53, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 131, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 127, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 137, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 139, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 23, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 23, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 151, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_50 (j : ℕ) (hlo : 50 ≤ j) (hhi : j ≤ 99) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 19, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 157, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 163, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 179, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 181, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 29, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 193, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 199, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 37, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 211, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 23, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 23, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 67, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 223, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 229, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 43, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 241, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 71, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 103, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 31, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 31, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 41, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 271, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 29, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 277, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 193, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 283, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 83, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 47, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 211, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 47, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 47, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_100 (j : ℕ) (hlo : 100 ≤ j) (hhi : j ≤ 149) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 47, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 307, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 313, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 29, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 61, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 223, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 61, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 331, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 337, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 53, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 349, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 31, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 43, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 43, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 367, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 373, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 379, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 41, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 41, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 397, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 409, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 281, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 419, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 37, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 421, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 37, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 431, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 79, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 433, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 53, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 439, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 47, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 47, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 31, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_150 (j : ℕ) (hlo : 150 ≤ j) (hhi : j ≤ 199) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 457, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 463, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 317, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 193, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 199, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 487, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 43, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 499, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 509, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 149, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 61, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 61, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 523, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 37, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 541, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 223, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 547, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 223, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 571, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 577, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 397, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 593, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 601, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_200 (j : ℕ) (hlo : 200 ≤ j) (hhi : j ≤ 249) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 607, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 43, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 613, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 619, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 41, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 631, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 41, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 641, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 433, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 643, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 193, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 653, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 269, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 661, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 673, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 683, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 197, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 691, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 709, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 47, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 719, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 293, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 47, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 47, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 727, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 733, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 79, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 739, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 89, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 503, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 139, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 751, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_250 (j : ℕ) (hlo : 250 ≤ j) (hhi : j ≤ 299) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨37, 41, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 757, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 769, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 521, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 313, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 313, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 83, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 787, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 547, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 547, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 541, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 809, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 233, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 811, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 53, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 823, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 829, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 853, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 157, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 859, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 47, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 47, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 877, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 43, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 883, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 79, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_300 (j : ℕ) (hlo : 300 ≤ j) (hhi : j ≤ 349) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨23, 79, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 907, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 59, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 919, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 269, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 937, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 379, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 953, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 101, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 149, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 967, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 977, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 53, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 397, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 397, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 991, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 997, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 673, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 47, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 47, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1009, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1021, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1031, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 701, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1033, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 191, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1039, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 701, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1049, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1051, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_350 (j : ℕ) (hlo : 350 ≤ j) (hhi : j ≤ 399) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨29, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1063, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 113, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1069, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1087, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1093, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 317, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 317, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1117, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 173, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1123, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 757, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1129, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 53, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 53, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 53, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1151, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 463, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1153, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 337, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 139, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1171, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 797, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1193, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 127, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 59, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 347, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1201, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_400 (j : ℕ) (hlo : 400 ≤ j) (hhi : j ≤ 449) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨3, 809, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 347, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 347, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1213, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1223, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1231, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1237, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1249, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 59, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 59, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 59, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 853, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1277, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1279, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 521, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1291, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 137, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1297, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1303, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 71, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1319, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1321, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1327, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 383, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 911, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 541, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 541, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_450 (j : ℕ) (hlo : 450 ≤ j) (hhi : j ≤ 499) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 389, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 389, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 547, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 67, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1381, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 401, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 53, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 563, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 401, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1399, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 401, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 149, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 409, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1423, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1429, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1439, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 977, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1447, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 101, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1453, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1459, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 419, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 419, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 227, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1471, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1481, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 103, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1483, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 271, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1489, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 601, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 601, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_500 (j : ℕ) (hlo : 500 ≤ j) (hhi : j ≤ 549) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 431, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 431, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 613, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1531, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1543, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1549, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 101, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1567, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 449, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 631, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1579, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 641, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1597, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 643, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 643, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 643, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1609, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 461, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1621, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 251, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1627, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 467, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 661, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 661, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_550 (j : ℕ) (hlo : 550 ≤ j) (hhi : j ≤ 599) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨31, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1657, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 197, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1663, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 257, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1669, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 479, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 479, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 673, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 673, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 307, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1693, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1699, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 263, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 263, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 491, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1723, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1733, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 701, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1741, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 269, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1747, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1753, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 503, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1759, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1181, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1777, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 509, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1783, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 211, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1789, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 61, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 61, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1801, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_600 (j : ℕ) (hlo : 600 ≤ j) (hhi : j ≤ 649) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨23, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1811, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 733, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1831, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 127, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 739, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 337, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 197, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1861, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1867, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1873, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 751, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1879, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 223, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1889, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 757, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 757, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1901, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 293, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 89, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 769, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1289, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1931, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1933, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1297, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1951, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_650 (j : ℕ) (hlo : 650 ≤ j) (hhi : j ≤ 699) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨31, 127, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 563, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 563, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 67, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 67, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 97, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1987, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 569, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1993, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 239, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1999, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 109, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2011, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 811, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2029, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1361, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2039, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 821, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 241, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2053, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1381, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2069, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 829, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 829, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 593, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2083, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2089, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 599, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 103, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2111, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_700 (j : ℕ) (hlo : 700 ≤ j) (hhi : j ≤ 749) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨41, 103, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 137, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2129, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 853, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2131, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1429, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2137, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 859, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2143, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 859, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 73, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 71, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 151, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 397, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2179, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 631, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1471, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 883, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2203, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 883, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2221, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1489, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 641, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2239, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 641, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2251, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_750 (j : ℕ) (hlo : 750 ≤ j) (hhi : j ≤ 799) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 647, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 647, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 907, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2269, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2281, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 653, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2287, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2293, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 919, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 659, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2311, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 79, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1553, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 79, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 79, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 79, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2339, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 937, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2341, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 89, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2347, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 163, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 677, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 677, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2371, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 71, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2377, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2383, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 683, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2389, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1601, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2399, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 283, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_800 (j : ℕ) (hlo : 800 ≤ j) (hhi : j ≤ 849) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2411, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 439, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 967, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1627, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 257, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2437, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2447, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 701, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 701, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 701, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2459, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1667, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2467, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2473, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 997, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 383, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 383, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 997, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 263, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 107, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2503, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 457, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 457, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 719, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1009, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2521, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 389, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1697, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2539, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 463, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1021, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2551, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_850 (j : ℕ) (hlo : 850 ≤ j) (hhi : j ≤ 899) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨19, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2557, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1721, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2579, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1033, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1033, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 73, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2593, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1039, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 401, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1747, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 751, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2617, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1051, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 757, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1061, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 113, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 409, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2647, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1063, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1063, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1063, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2659, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 761, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2671, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 487, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2677, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2683, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 491, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2689, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1801, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2699, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 773, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 773, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_900 (j : ℕ) (hlo : 900 ≤ j) (hhi : j ≤ 949) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 773, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2707, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2713, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1087, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2719, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 419, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2731, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 239, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2741, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1847, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2749, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1109, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1847, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2767, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 83, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 797, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 797, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2791, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2797, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 431, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2803, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1123, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1129, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1129, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 809, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 809, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 809, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2833, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 139, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2843, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2851, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_950 (j : ℕ) (hlo : 950 ≤ j) (hhi : j ≤ 999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨59, 97, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2857, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 821, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 821, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 821, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 443, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1153, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2887, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 827, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 827, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 449, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2903, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 307, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2909, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1181, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 449, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 449, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2917, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1171, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1171, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1171, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 839, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 839, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 839, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 137, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 311, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 311, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2953, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 541, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2971, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1997, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 461, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 461, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 461, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 857, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3001, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1000 (j : ℕ) (hlo : 1000 ≤ j) (hhi : j ≤ 1049) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 547, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 863, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 863, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3019, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 83, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 83, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1213, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 467, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3037, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 149, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1223, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 197, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3049, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3061, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 131, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3067, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3079, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 881, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1237, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 887, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 887, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 887, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 479, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3109, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 479, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3121, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2089, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 103, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 331, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3137, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 571, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 107, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 89, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2113, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 487, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1050 (j : ℕ) (hlo : 1050 ≤ j) (hhi : j ≤ 1099) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 373, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2111, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2113, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3163, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3169, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 911, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 277, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3181, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3187, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 491, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1279, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1279, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3209, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1291, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1291, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3229, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1297, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1297, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 89, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 929, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3253, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1303, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3259, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3271, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 83, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 83, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 599, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1319, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1321, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3301, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1100 (j : ℕ) (hlo : 1100 ≤ j) (hhi : j ≤ 1149) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 601, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3307, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3313, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1327, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3319, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2221, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3329, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 953, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3331, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 953, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3343, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 353, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3359, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 127, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3361, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 613, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 613, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3373, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 101, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1361, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3391, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 971, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 971, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 359, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 977, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 977, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 977, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2287, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2297, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2293, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3433, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1150 (j : ℕ) (hlo : 1150 ≤ j) (hhi : j ≤ 1199) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨3, 2309, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3457, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 409, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3463, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 631, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3469, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2333, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 241, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1399, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3491, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 241, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1399, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3499, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2341, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 227, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 89, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3511, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 89, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3517, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 191, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3527, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 307, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3529, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 643, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1013, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3541, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1013, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3547, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1423, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1423, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1423, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3559, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1019, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1019, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1429, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3571, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3583, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 313, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 313, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1031, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1200 (j : ℕ) (hlo : 1200 ≤ j) (hhi : j ≤ 1249) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 1031, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3607, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3613, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1447, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1039, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1453, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1453, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3631, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 661, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3637, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3643, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1459, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 103, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 563, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2447, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1049, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1049, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1049, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3673, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1471, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3691, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3697, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 673, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1483, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3709, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1061, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 173, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1489, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 439, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3727, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3733, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 577, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3739, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1511, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 443, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1250 (j : ℕ) (hlo : 1250 ≤ j) (hhi : j ≤ 1299) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨3, 2531, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3761, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2521, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3767, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2539, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3769, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2521, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3779, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 113, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2531, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1087, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3793, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 691, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 401, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 587, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 587, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1091, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1531, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3823, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1531, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1097, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1097, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1097, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 179, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3847, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 593, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3853, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1543, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3877, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 251, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3889, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 599, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 709, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1300 (j : ℕ) (hlo : 1300 ≤ j) (hhi : j ≤ 1349) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨73, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3907, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1567, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1567, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1567, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3919, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 271, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 271, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3931, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1129, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1579, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3943, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1579, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 193, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 419, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2647, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 109, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3967, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 613, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 419, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 419, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 419, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1597, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4003, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 617, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1609, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4021, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4027, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 733, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1619, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1621, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2699, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2711, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4049, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1621, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4051, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1350 (j : ℕ) (hlo : 1350 ≤ j) (hhi : j ≤ 1399) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨79, 103, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4057, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 739, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1627, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 263, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 431, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2729, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4091, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 431, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4093, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4099, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2753, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4111, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2749, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 113, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 751, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4129, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 487, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1657, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1663, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1187, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1187, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4153, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1663, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4159, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 757, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 641, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1669, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4177, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2801, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2803, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2797, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1201, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 227, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4201, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1400 (j : ℕ) (hlo : 1400 ≤ j) (hhi : j ≤ 1449) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 443, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 107, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4217, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 367, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4219, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 769, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4231, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4243, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1699, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1217, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1217, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4261, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 449, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4271, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4273, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 659, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 109, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4297, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1723, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1723, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 97, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 97, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4327, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2903, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4337, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2897, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4339, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 281, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4349, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1741, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1741, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1450 (j : ℕ) (hlo : 1450 ≤ j) (hhi : j ≤ 1499) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨31, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4357, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1747, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4363, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1747, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4373, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 461, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 461, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 461, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1753, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 677, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1259, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1259, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 239, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 167, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 239, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4423, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2957, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 467, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 467, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 467, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 683, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4441, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4447, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1783, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1789, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 191, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4481, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 101, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4483, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3001, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1500 (j : ℕ) (hlo : 1500 ≤ j) (hhi : j ≤ 1549) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨71, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4507, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1289, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4513, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4519, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 193, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 479, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4549, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1301, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 701, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 829, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4561, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4567, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1831, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4591, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 541, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4597, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 839, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4603, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 127, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 157, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4621, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 157, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4637, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 251, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4639, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 547, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4651, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1550 (j : ℕ) (hlo : 1550 ≤ j) (hhi : j ≤ 1599) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨3, 3109, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4657, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 491, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4663, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1867, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 719, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 719, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1873, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1873, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 853, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 853, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 853, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1879, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 557, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1889, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 727, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 179, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4721, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 859, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4723, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 499, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4729, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 863, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3163, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1901, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3167, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3169, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4751, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 257, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1361, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4759, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1361, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 503, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1913, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 503, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 503, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4783, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 331, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4789, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4801, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1600 (j : ℕ) (hlo : 1600 ≤ j) (hhi : j ≤ 1649) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 1373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 877, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4813, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 311, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 743, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 743, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4831, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 509, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 883, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 263, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4861, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4871, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1951, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1951, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1951, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 337, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 577, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 101, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 101, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 101, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 577, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4903, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 317, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4909, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4919, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1973, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 139, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1409, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4933, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 241, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 761, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 761, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4951, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1650 (j : ℕ) (hlo : 1650 ≤ j) (hhi : j ≤ 1699) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨47, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4957, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4969, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 269, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1993, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 907, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4987, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4993, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1999, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4999, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 233, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5011, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5021, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 773, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5023, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2011, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2017, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2017, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 439, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 919, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 919, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5059, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3389, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2029, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2029, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2029, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1451, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5077, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 443, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5087, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 167, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5099, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3413, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5101, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1700 (j : ℕ) (hlo : 1700 ≤ j) (hhi : j ≤ 1749) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 601, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5107, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 331, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5119, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 239, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2053, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2053, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2053, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3433, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5147, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 937, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 937, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 937, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 607, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 941, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3449, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5167, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 797, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5179, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1481, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 107, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 281, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5197, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2083, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5209, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1493, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2089, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2089, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2089, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1493, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5227, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 617, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5233, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 457, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 457, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1750 (j : ℕ) (hlo : 1750 ≤ j) (hhi : j ≤ 1799) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨23, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 809, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 127, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5281, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1511, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1511, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5297, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3547, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5303, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3541, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5309, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2129, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 967, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 967, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 967, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5323, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 821, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 821, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 563, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5347, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2143, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2143, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2143, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 631, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3583, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 827, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 827, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 827, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5387, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1543, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5393, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 251, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2161, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2161, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1800 (j : ℕ) (hlo : 1800 ≤ j) (hhi : j ≤ 1849) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨19, 569, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5407, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5413, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 293, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5419, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 131, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3623, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1553, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5431, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1553, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5437, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2179, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5443, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5449, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 839, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1559, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 643, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 643, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5477, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5479, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 997, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 647, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 379, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 379, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5503, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2203, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 107, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1579, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5519, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 257, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5521, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5527, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 853, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1009, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1009, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1009, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2221, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1850 (j : ℕ) (hlo : 1850 ≤ j) (hhi : j ≤ 1899) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨41, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5557, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 359, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5563, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 857, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5569, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 587, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2237, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5581, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 211, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1601, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 863, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 863, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1021, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1021, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 661, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1607, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5623, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 593, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 593, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5639, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1613, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5641, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1613, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5647, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5653, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5659, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2269, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1033, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5683, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 599, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5689, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2281, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5701, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1900 (j : ℕ) (hlo : 1900 ≤ j) (hhi : j ≤ 1949) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨5, 2287, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5711, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1039, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1039, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2287, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 673, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 881, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 881, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1637, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5737, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3833, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5743, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 311, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5749, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 887, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 887, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 887, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2311, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2311, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5779, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 173, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5791, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5807, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3877, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5813, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 113, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 113, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5821, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5827, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1667, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2341, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5839, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1063, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1063, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2341, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5851, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1950 (j : ℕ) (hlo : 1950 ≤ j) (hhi : j ≤ 1999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨19, 617, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5857, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5869, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1069, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1069, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5881, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3931, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3943, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5897, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 223, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5903, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 223, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3947, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 911, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 911, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 911, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5923, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2371, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 383, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1697, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2377, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 701, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2393, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2383, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5953, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 919, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3989, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2389, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2389, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1087, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1087, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5987, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1091, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 179, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1093, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 197, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2000 (j : ℕ) (hlo : 2000 ≤ j) (hhi : j ≤ 2049) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨61, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6007, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1093, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1721, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1721, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1721, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 929, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 929, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6037, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6043, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 419, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6053, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1103, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 199, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1733, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1733, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1733, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6067, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 283, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6073, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4057, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6079, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 641, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 641, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 641, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6091, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6101, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1753, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6113, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 941, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 941, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4093, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6121, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4099, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6131, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4093, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6133, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1117, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1117, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1117, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 947, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6151, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2050 (j : ℕ) (hlo : 2050 ≤ j) (hhi : j ≤ 2099) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 947, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2467, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6163, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2467, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6173, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1123, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1123, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2473, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 953, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 953, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 953, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 653, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6199, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 653, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1129, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1129, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6211, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 401, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 733, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6229, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1789, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 431, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1787, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1787, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2503, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6247, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1787, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1787, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 659, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 739, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6271, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 433, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6277, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6287, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 547, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 293, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6301, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2100 (j : ℕ) (hlo : 2100 ≤ j) (hhi : j ≤ 2149) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 971, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 971, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 971, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4217, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6323, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4229, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6329, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1153, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1811, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1811, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6337, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1153, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6343, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2539, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 977, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6359, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 439, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6361, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6367, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2551, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6373, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2551, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6379, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 751, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 983, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6397, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4273, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 313, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 127, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6421, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6427, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 677, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 757, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1171, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1171, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 349, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6449, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6451, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2150 (j : ℕ) (hlo : 2150 ≤ j) (hhi : j ≤ 2199) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 761, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 997, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6469, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 683, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2593, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2593, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6481, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 683, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 683, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 419, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 419, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4337, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4339, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 277, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6521, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1867, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 353, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6529, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 769, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2617, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1871, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6547, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4373, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6553, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 773, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6563, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 571, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6571, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6577, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1013, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1013, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4397, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 167, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1201, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2200 (j : ℕ) (hlo : 2200 ≤ j) (hhi : j ≤ 2249) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 1201, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6607, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1889, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2647, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6619, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1019, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 577, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 577, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 577, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6637, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2659, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1901, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 701, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 701, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6661, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1213, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1213, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1213, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6673, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2671, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6679, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 311, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 787, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6691, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1913, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1031, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1031, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6703, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2683, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6709, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2689, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1039, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 139, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4493, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6733, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 587, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 131, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2250 (j : ℕ) (hlo : 2250 ≤ j) (hhi : j ≤ 2299) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨59, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1931, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6763, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2707, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1231, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 331, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6779, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2713, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6781, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6791, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6793, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2719, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1237, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1237, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 593, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 317, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 317, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1049, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1949, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6823, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2731, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6829, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 193, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2741, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6841, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 193, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6857, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1249, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6863, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 443, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 443, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1249, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6871, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 599, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4591, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 811, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6883, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 811, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 811, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1061, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1973, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1973, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2300 (j : ℕ) (hlo : 2300 ≤ j) (hhi : j ≤ 2349) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 1973, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6907, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 601, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2767, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2767, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1979, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2777, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 479, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1069, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4639, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1987, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6947, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4637, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6949, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 449, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 449, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 449, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6961, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 191, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6967, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2791, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2791, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1997, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6991, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6997, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2803, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2803, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2803, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2003, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1279, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2011, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7027, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1279, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1279, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 239, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7039, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 829, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 829, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 613, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2350 (j : ℕ) (hlo : 2350 ≤ j) (hhi : j ≤ 2399) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨103, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7057, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7069, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4721, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7079, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2833, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2833, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1091, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1091, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2027, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1291, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1291, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 619, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 619, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2851, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2851, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2851, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7129, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2039, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 131, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2857, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 461, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7151, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1103, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7159, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1303, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1303, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1103, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 127, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 127, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7177, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7187, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 389, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4813, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2400 (j : ℕ) (hlo : 2400 ≤ j) (hhi : j ≤ 2449) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 1109, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7207, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 307, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7213, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2887, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7219, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 761, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7237, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2069, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7243, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 853, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 853, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 631, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1321, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1321, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1321, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2081, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 857, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7283, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2081, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2081, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2081, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2917, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1327, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7297, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 859, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2087, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4877, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7309, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4889, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 137, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2939, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7321, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4889, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7331, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 397, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7333, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 277, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 773, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2099, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 313, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7351, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2450 (j : ℕ) (hlo : 2450 ≤ j) (hhi : j ≤ 2499) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨47, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 641, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2113, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2957, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 509, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7369, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2111, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2953, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2953, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2953, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2111, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2111, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 643, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7393, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4937, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 179, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 401, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4943, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2969, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7411, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 401, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7417, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 479, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 479, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2971, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7433, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2129, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4967, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2129, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2129, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2129, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 347, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7459, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1151, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4987, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1151, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7477, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7487, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7489, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2141, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3001, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2500 (j : ℕ) (hlo : 2500 ≤ j) (hhi : j ≤ 2549) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 883, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7507, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7517, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 367, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 367, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7529, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2153, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2153, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2153, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7537, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3019, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7549, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1163, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7561, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 797, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 797, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 797, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7573, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 523, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 523, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7591, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1381, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 661, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 661, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7603, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 491, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 491, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5081, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3049, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3049, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7621, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5099, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5101, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 373, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3061, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7639, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3061, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3061, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2550 (j : ℕ) (hlo : 2550 ≤ j) (hhi : j ≤ 2599) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨61, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 229, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3067, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3067, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3067, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7669, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 809, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7681, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 809, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7687, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1399, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1399, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3079, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7699, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 907, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 907, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 907, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1187, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1187, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7717, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2207, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7723, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 137, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 911, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 673, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 673, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 673, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7741, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2213, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 419, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 419, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7753, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 379, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7759, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 379, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 379, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3119, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5197, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7789, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 503, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 821, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3121, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2600 (j : ℕ) (hlo : 2600 ≤ j) (hhi : j ≤ 2649) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨67, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 919, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 919, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7817, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2237, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7823, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1423, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1423, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2237, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 257, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 257, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 541, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2243, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2243, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 827, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1429, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 829, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2251, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7867, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1213, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7873, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 367, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7879, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 509, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 509, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 509, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 163, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3163, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7901, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3163, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1217, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3169, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7927, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7933, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5297, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 691, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 691, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7951, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2650 (j : ℕ) (hlo : 2650 ≤ j) (hhi : j ≤ 2699) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 2273, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1447, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 937, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7963, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3187, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 839, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 431, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5323, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1453, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1453, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7993, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 433, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 239, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8011, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 263, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1459, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1237, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3217, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2297, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2297, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3217, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 227, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 181, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8053, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3229, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8059, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5381, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8069, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2309, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8087, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1471, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8089, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 167, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8101, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2700 (j : ℕ) (hlo : 2700 ≤ j) (hhi : j ≤ 2749) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 1249, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8111, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5413, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8117, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3253, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 857, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3259, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3259, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 709, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1483, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2333, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2333, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8167, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3271, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8179, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1259, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2339, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1489, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8191, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 443, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 863, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5477, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8209, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 967, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 967, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 967, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8221, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2351, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2351, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8233, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 569, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8243, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2357, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2357, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2357, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3301, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2750 (j : ℕ) (hlo : 2750 ≤ j) (hhi : j ≤ 2799) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨83, 199, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3307, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8263, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8269, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 571, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 571, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8287, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 313, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8293, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3319, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 449, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 449, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3329, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8311, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8317, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3331, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8329, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2381, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 283, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 283, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3343, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8353, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3343, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 577, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 881, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2393, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2393, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8377, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 173, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8389, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2399, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2399, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3361, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2800 (j : ℕ) (hlo : 2800 ≤ j) (hhi : j ≤ 2849) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨67, 251, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 991, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1531, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1531, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8419, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 991, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 887, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 733, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8431, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2411, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2411, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 457, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8443, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2417, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1301, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1301, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1301, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2417, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8461, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 547, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8467, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 997, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 997, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3391, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2423, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1543, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1543, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1549, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8513, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1549, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1549, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8521, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 461, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8527, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8537, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2441, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8539, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2441, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5711, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 241, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2850 (j : ℕ) (hlo : 2850 ≤ j) (hhi : j ≤ 2899) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨71, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2447, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2447, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8563, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1319, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1009, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3433, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8581, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5741, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8597, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8599, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2459, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2459, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1567, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1567, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1567, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 401, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8623, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8629, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 751, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 467, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8641, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3463, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8647, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 911, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 911, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8663, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2477, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2477, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2477, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3469, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1021, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8677, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1579, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 137, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8689, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 137, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 137, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 757, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2900 (j : ℕ) (hlo : 2900 ≤ j) (hhi : j ≤ 2949) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨23, 757, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8707, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 601, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8713, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8719, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 563, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1031, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8731, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3499, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8737, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3499, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8753, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 373, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8761, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3511, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3511, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8779, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1597, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3517, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3517, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3517, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 607, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 607, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8803, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 263, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 569, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 569, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 569, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8821, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 929, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1039, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1039, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8837, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 769, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8839, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 769, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1361, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1609, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2950 (j : ℕ) (hlo : 2950 ≤ j) (hhi : j ≤ 2999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨89, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2531, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 479, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8863, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 433, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1367, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1367, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8887, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3559, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8893, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3559, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2543, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 379, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1621, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1621, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2549, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8923, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8929, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1051, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 941, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8941, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1627, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1627, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3583, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3583, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3583, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8963, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 619, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8971, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 439, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 383, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9001, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3000 (j : ℕ) (hlo : 3000 ≤ j) (hhi : j ≤ 3049) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨43, 419, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9007, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9013, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2579, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2579, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2579, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3613, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3613, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1063, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9041, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 953, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9043, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 787, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9049, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 953, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6053, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2591, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2591, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9067, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3631, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3631, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3631, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 491, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 491, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1069, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3637, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9091, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 587, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 587, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9103, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3643, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9109, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1657, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6091, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2609, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9137, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2609, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9127, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2609, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9133, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1663, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1663, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 631, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9151, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3050 (j : ℕ) (hlo : 3050 ≤ j) (hhi : j ≤ 3099) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 1409, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9157, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3671, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2621, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2621, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2621, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1669, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1669, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9181, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 593, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9187, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 593, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6143, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 233, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9199, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2633, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2633, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 971, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 971, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 313, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1087, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1087, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9241, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 191, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 191, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 431, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3709, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1427, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9277, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 977, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9283, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1093, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1093, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2657, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2657, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2657, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 503, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3100 (j : ℕ) (hlo : 3100 ≤ j) (hhi : j ≤ 3149) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨37, 503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1693, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1693, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9319, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 643, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3733, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 983, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9337, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1699, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9343, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9349, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2677, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 257, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 457, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 457, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 137, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9377, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 257, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 211, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9391, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6269, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9397, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2687, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9403, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 281, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 509, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3769, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9421, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2693, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1451, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9433, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 239, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9439, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2699, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2699, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 149, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1721, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3150 (j : ℕ) (hlo : 3150 ≤ j) (hhi : j ≤ 3199) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨127, 149, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9463, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6317, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9473, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1723, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1723, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3793, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3793, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2711, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1117, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6343, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 139, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9511, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 139, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 139, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 139, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 443, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 829, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 829, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 829, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9539, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1123, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1123, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1123, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9547, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2729, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 617, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 619, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1741, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1741, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1741, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 661, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 661, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 661, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2741, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2741, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2741, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1129, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9601, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3200 (j : ℕ) (hlo : 3200 ≤ j) (hhi : j ≤ 3249) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 1747, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1747, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9613, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3847, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9619, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1013, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1481, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3853, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9631, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2753, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1753, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9643, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 449, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9649, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 449, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 233, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1487, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9661, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1759, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1759, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1019, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9679, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9689, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3877, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6469, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9697, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1493, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1493, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2777, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3889, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2777, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2777, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2777, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9721, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6491, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1499, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9733, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1499, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9739, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 179, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3250 (j : ℕ) (hlo : 3250 ≤ j) (hhi : j ≤ 3299) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨109, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 673, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2789, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3907, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9769, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1777, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2797, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3917, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9781, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6529, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9787, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1031, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1031, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3919, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1153, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2801, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1783, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 853, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9811, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9817, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1511, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3931, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3931, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9829, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1789, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 857, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6569, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9851, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3943, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3943, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3943, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9859, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2819, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2819, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 373, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9871, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 859, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 859, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9883, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1523, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9901, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3300 (j : ℕ) (hlo : 3300 ≤ j) (hhi : j ≤ 3349) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 1801, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9907, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 461, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3967, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2837, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2837, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9931, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 641, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 337, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2843, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2843, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9949, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1171, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 157, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1049, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1049, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1049, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9967, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6653, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9973, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 487, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 487, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 487, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2857, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4001, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4003, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 241, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 241, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 241, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4003, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4003, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10009, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2861, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 691, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 647, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 647, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 379, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10037, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 467, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10039, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 283, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4021, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3350 (j : ℕ) (hlo : 3350 ≤ j) (hhi : j ≤ 3399) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨3, 6709, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10061, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4027, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4027, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4027, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10069, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2879, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2879, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1061, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 877, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 877, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10091, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1553, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10093, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6737, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10099, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 881, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 547, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4049, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10111, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 653, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 653, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 653, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4051, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4051, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1559, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1559, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2897, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2897, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10141, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 257, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 883, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2903, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10159, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6781, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10169, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 433, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 433, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10177, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2909, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 149, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6803, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1571, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1201, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3400 (j : ℕ) (hlo : 3400 ≤ j) (hhi : j ≤ 3449) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨17, 1201, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1201, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 659, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 499, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10223, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4093, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1861, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2927, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2927, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10243, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4099, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10253, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 709, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1867, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1867, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10267, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4111, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10273, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4111, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2939, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1583, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 349, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 349, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 479, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1873, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10303, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1213, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1213, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 439, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4129, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10321, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10331, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1879, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10333, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 151, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2957, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2957, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 149, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3450 (j : ℕ) (hlo : 3450 ≤ j) (hhi : j ≤ 3499) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨139, 149, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10357, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1091, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1091, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2963, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10369, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 263, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4153, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4153, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4153, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 263, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 263, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2969, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4159, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4159, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10399, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1601, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1601, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 563, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 563, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1097, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10427, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 907, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10429, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6961, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4177, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4177, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4177, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1607, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6971, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1231, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10453, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1231, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10459, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1231, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6983, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1613, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1103, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1103, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10477, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1613, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1613, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 677, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 677, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 677, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2999, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4201, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10501, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3500 (j : ℕ) (hlo : 3500 ≤ j) (hhi : j ≤ 3549) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨109, 193, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1237, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1237, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10513, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 397, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 569, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1109, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10531, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3011, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 727, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4219, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4219, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 491, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 491, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 491, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4229, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 919, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 919, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10567, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4231, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4231, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4231, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3023, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 683, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4241, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 167, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7069, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10597, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 167, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4243, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10613, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1249, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1249, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 269, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10627, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1933, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1637, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1637, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10639, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3041, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4261, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10651, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3550 (j : ℕ) (hlo : 3550 ≤ j) (hhi : j ≤ 3599) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨101, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10657, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 577, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10663, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 521, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 163, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4273, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4273, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7129, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10687, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 293, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 691, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3061, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 739, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10709, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 739, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10711, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 739, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 523, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 523, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10723, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1951, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10729, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 197, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7177, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 157, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10753, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7177, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 353, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 353, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 937, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10771, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 937, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10781, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7193, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3083, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3083, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10789, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7211, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10799, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3089, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7207, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3600 (j : ℕ) (hlo : 3600 ≤ j) (hhi : j ≤ 3649) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨7, 3089, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3089, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3089, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 503, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4327, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 367, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 367, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 367, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1667, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10831, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1667, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10837, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4339, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4339, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4339, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10853, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 587, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 587, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 587, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10861, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 701, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10867, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1279, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 463, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 463, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 463, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 751, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 751, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 751, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10891, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 307, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 307, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 193, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10903, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4363, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10909, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3119, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3119, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4373, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1987, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1987, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1987, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1151, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 509, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10939, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 509, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 359, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7307, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3650 (j : ℕ) (hlo : 3650 ≤ j) (hhi : j ≤ 3699) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨11, 1993, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10957, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1993, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 593, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 593, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 593, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1291, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 757, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 173, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 173, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10987, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1999, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10993, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 373, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 373, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 227, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1297, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7349, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1297, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1297, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1697, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1697, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7369, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1163, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4421, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1163, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1163, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11047, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4423, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4423, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4423, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11059, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1303, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11069, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1303, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11071, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1303, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 599, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 599, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11083, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 541, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 541, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2017, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 281, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 281, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4441, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3700 (j : ℕ) (hlo : 3700 ≤ j) (hhi : j ≤ 3749) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 1709, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 313, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4447, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11119, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4463, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7433, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4457, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11131, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2027, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 719, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 719, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 719, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 769, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11149, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 421, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 421, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2029, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 163, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3191, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1721, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11173, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 379, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 379, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1721, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1721, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4481, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 307, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 521, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11197, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 521, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4483, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4483, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3203, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 547, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1321, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1321, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1321, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3209, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 271, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 199, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11239, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 199, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 271, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 151, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11251, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3750 (j : ℕ) (hlo : 3750 ≤ j) (hhi : j ≤ 3799) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨101, 223, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11257, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1733, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4507, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3221, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3221, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1187, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1327, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4513, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11287, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2053, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4519, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4519, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11299, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7541, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 613, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1193, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11311, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7549, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11317, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1193, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7577, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1193, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11329, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 311, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 311, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1747, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 311, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 311, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 311, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11353, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7577, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 179, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 179, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4549, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3251, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3251, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1753, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11383, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 151, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11393, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 991, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 991, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4561, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3800 (j : ℕ) (hlo : 3800 ≤ j) (hhi : j ≤ 3849) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨29, 787, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 787, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 787, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 617, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4567, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11423, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7621, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 167, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 487, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2081, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3271, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11437, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 487, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11443, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 389, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2083, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2083, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2083, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 997, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 997, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 997, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11467, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 433, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 433, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4591, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11483, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2089, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2089, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2089, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11491, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11497, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4603, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11503, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4603, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 743, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 743, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 743, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3301, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7687, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 491, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11527, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2099, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3299, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1777, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3299, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3299, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3299, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4621, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11551, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3850 (j : ℕ) (hlo : 3850 ≤ j) (hhi : j ≤ 3899) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨19, 1217, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1217, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1217, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 317, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 293, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11579, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4637, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7727, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 239, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11587, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 239, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11593, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4639, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1009, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1009, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 167, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1787, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1787, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1787, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11617, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2113, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4651, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3323, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 439, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4657, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4657, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4657, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3329, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3329, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3329, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4663, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4663, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 631, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1229, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 383, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1229, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1229, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1229, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11677, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 383, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 227, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 227, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11689, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 157, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 157, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 571, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11701, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3900 (j : ℕ) (hlo : 3900 ≤ j) (hhi : j ≤ 3949) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨41, 571, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 397, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 397, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3347, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2131, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11719, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 499, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 499, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1021, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11731, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1381, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1381, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1021, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11743, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 331, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 331, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3359, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2141, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1811, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1811, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1811, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11777, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7867, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11779, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2143, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2143, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 761, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 761, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 761, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3371, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4723, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4723, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4723, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11813, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 353, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4729, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4729, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11821, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 353, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11827, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7901, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11833, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 173, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11839, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1823, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1823, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 181, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3950 (j : ℕ) (hlo : 3950 ≤ j) (hhi : j ≤ 3999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨131, 181, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 641, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3389, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11863, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1033, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7919, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1033, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1033, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1033, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2161, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2161, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11887, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1399, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4759, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4759, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11903, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7949, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11909, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 211, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3407, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 211, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 211, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 211, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11923, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 223, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 223, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 823, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11939, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3413, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11941, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3413, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1039, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4783, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11953, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4783, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11959, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 337, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 647, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 647, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11971, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 557, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 773, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 773, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2179, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 233, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4801, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 233, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 233, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 233, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4801, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4000 (j : ℕ) (hlo : 4000 ≤ j) (hhi : j ≤ 4000) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  interval_cases j
  · exact ⟨13, 1847, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem grp_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  rcases Nat.lt_or_ge j 50 with g49 | g49
  · exact blk_0 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 100 with g99 | g99
  · exact blk_50 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 150 with g149 | g149
  · exact blk_100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 200 with g199 | g199
  · exact blk_150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 250 with g249 | g249
  · exact blk_200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 300 with g299 | g299
  · exact blk_250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 350 with g349 | g349
  · exact blk_300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 400 with g399 | g399
  · exact blk_350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 450 with g449 | g449
  · exact blk_400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 500 with g499 | g499
  · exact blk_450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 550 with g549 | g549
  · exact blk_500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 600 with g599 | g599
  · exact blk_550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 650 with g649 | g649
  · exact blk_600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 700 with g699 | g699
  · exact blk_650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 750 with g749 | g749
  · exact blk_700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 800 with g799 | g799
  · exact blk_750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 850 with g849 | g849
  · exact blk_800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 900 with g899 | g899
  · exact blk_850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 950 with g949 | g949
  · exact blk_900 j (by omega) (by omega)
  exact blk_950 j (by omega) (by omega)

private theorem grp_1000 (j : ℕ) (hlo : 1000 ≤ j) (hhi : j ≤ 1999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  rcases Nat.lt_or_ge j 1050 with g1049 | g1049
  · exact blk_1000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1100 with g1099 | g1099
  · exact blk_1050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1150 with g1149 | g1149
  · exact blk_1100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1200 with g1199 | g1199
  · exact blk_1150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1250 with g1249 | g1249
  · exact blk_1200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1300 with g1299 | g1299
  · exact blk_1250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1350 with g1349 | g1349
  · exact blk_1300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1400 with g1399 | g1399
  · exact blk_1350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1450 with g1449 | g1449
  · exact blk_1400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1500 with g1499 | g1499
  · exact blk_1450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1550 with g1549 | g1549
  · exact blk_1500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1600 with g1599 | g1599
  · exact blk_1550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1650 with g1649 | g1649
  · exact blk_1600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1700 with g1699 | g1699
  · exact blk_1650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1750 with g1749 | g1749
  · exact blk_1700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1800 with g1799 | g1799
  · exact blk_1750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1850 with g1849 | g1849
  · exact blk_1800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1900 with g1899 | g1899
  · exact blk_1850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 1950 with g1949 | g1949
  · exact blk_1900 j (by omega) (by omega)
  exact blk_1950 j (by omega) (by omega)

private theorem grp_2000 (j : ℕ) (hlo : 2000 ≤ j) (hhi : j ≤ 2999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  rcases Nat.lt_or_ge j 2050 with g2049 | g2049
  · exact blk_2000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2100 with g2099 | g2099
  · exact blk_2050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2150 with g2149 | g2149
  · exact blk_2100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2200 with g2199 | g2199
  · exact blk_2150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2250 with g2249 | g2249
  · exact blk_2200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2300 with g2299 | g2299
  · exact blk_2250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2350 with g2349 | g2349
  · exact blk_2300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2400 with g2399 | g2399
  · exact blk_2350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2450 with g2449 | g2449
  · exact blk_2400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2500 with g2499 | g2499
  · exact blk_2450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2550 with g2549 | g2549
  · exact blk_2500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2600 with g2599 | g2599
  · exact blk_2550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2650 with g2649 | g2649
  · exact blk_2600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2700 with g2699 | g2699
  · exact blk_2650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2750 with g2749 | g2749
  · exact blk_2700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2800 with g2799 | g2799
  · exact blk_2750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2850 with g2849 | g2849
  · exact blk_2800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2900 with g2899 | g2899
  · exact blk_2850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2950 with g2949 | g2949
  · exact blk_2900 j (by omega) (by omega)
  exact blk_2950 j (by omega) (by omega)

private theorem grp_3000 (j : ℕ) (hlo : 3000 ≤ j) (hhi : j ≤ 3999) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  rcases Nat.lt_or_ge j 3050 with g3049 | g3049
  · exact blk_3000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3100 with g3099 | g3099
  · exact blk_3050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3150 with g3149 | g3149
  · exact blk_3100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3200 with g3199 | g3199
  · exact blk_3150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3250 with g3249 | g3249
  · exact blk_3200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3300 with g3299 | g3299
  · exact blk_3250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3350 with g3349 | g3349
  · exact blk_3300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3400 with g3399 | g3399
  · exact blk_3350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3450 with g3449 | g3449
  · exact blk_3400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3500 with g3499 | g3499
  · exact blk_3450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3550 with g3549 | g3549
  · exact blk_3500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3600 with g3599 | g3599
  · exact blk_3550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3650 with g3649 | g3649
  · exact blk_3600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3700 with g3699 | g3699
  · exact blk_3650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3750 with g3749 | g3749
  · exact blk_3700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3800 with g3799 | g3799
  · exact blk_3750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3850 with g3849 | g3849
  · exact blk_3800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3900 with g3899 | g3899
  · exact blk_3850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3950 with g3949 | g3949
  · exact blk_3900 j (by omega) (by omega)
  exact blk_3950 j (by omega) (by omega)

private theorem grp_4000 (j : ℕ) (hlo : 4000 ≤ j) (hhi : j ≤ 4000) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  exact blk_4000 j (by omega) (by omega)

private theorem small (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 4000) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ ((6*j+2 : ℕ) : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
  rcases Nat.lt_or_ge j 1000 with g999 | g999
  · exact grp_0 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2000 with g1999 | g1999
  · exact grp_1000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3000 with g2999 | g2999
  · exact grp_2000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4000 with g3999 | g3999
  · exact grp_3000 j (by omega) (by omega)
  exact grp_4000 j (by omega) (by omega)

/-- The finite range `n ≤ 24002` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 24002 → n % 3 = 2 → 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d → ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

/-- The open range `n > 24002`. -/
def H2 : Prop :=
  ∀ n : ℕ, 24002 < n → n % 3 = 2 → 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d → ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

theorem H1_holds : H1 := by
  intro n hle h3 h0 h2 _
  obtain ⟨j, rfl⟩ : ∃ j, n = 6*j+2 := ⟨n / 6, by omega⟩
  exact small j (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_mo_289137_R1_H1_R1.H3 := by
  intro h1 h2 n h3 h0 h2' hr
  by_cases hle : n ≤ 24002
  · exact h1 n hle h3 h0 h2' hr
  · exact h2 n (by omega) h3 h0 h2' hr

end OMA.R_mo_289137_R1_H1_R1_H3_R1
