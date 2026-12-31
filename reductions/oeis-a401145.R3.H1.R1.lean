import OMAReductions.R_oeis_a401145_R3
import Mathlib

/-!
Threshold split of `oeis-a401145.R3.H1` at `n = 5500`.

`H1` is the range `3 ≤ n ≤ 5500`, proved below as `H1_holds` with the least `a` for each `n`.
`H2` is the remaining range `5500 < n < 100000000`.
-/

namespace OMA.R_oeis_a401145_R3_H1_R1

private theorem blk_3 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 52) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 44, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_53 (n : ℕ) (hlo : 53 ≤ n) (hhi : n ≤ 102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 68, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_103 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 132, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_153 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 164, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 170, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_203 (n : ℕ) (hlo : 203 ≤ n) (hhi : n ≤ 252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 206, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 210, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 221, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 221, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 224, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 236, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 238, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 242, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_253 (n : ℕ) (hlo : 253 ≤ n) (hhi : n ≤ 302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 268, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 280, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_303 (n : ℕ) (hlo : 303 ≤ n) (hhi : n ≤ 352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 308, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 320, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 320, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 326, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 330, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 328, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 350, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_353 (n : ℕ) (hlo : 353 ≤ n) (hhi : n ≤ 402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 358, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 362, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 386, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_403 (n : ℕ) (hlo : 403 ≤ n) (hhi : n ≤ 452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 410, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 414, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 416, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 440, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 442, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 447, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_453 (n : ℕ) (hlo : 453 ≤ n) (hhi : n ≤ 502) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 456, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 462, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 468, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 482, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 488, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 498, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_503 (n : ℕ) (hlo : 503 ≤ n) (hhi : n ≤ 552) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 504, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 510, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 516, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 517, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 520, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 524, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 524, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 530, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 537, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 546, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 548, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 551, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_553 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 602) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 550, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 554, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 555, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 558, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 565, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 566, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 573, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 576, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 576, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 574, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 584, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 586, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 590, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 588, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 596, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 600, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_603 (n : ℕ) (hlo : 603 ≤ n) (hhi : n ≤ 652) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 606, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 608, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 614, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 608, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 624, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 636, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 644, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 644, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 650, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_653 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 702) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 652, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 660, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 656, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 666, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 670, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 676, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 678, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 682, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 681, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 690, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 685, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_703 (n : ℕ) (hlo : 703 ≤ n) (hhi : n ≤ 752) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 710, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 735, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 735, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 737, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 744, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 746, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 749, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_753 (n : ℕ) (hlo : 753 ≤ n) (hhi : n ≤ 802) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 752, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 752, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 754, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 766, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 774, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 778, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 786, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 790, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 798, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_803 (n : ℕ) (hlo : 803 ≤ n) (hhi : n ≤ 852) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 804, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 817, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 830, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 826, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 848, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_853 (n : ℕ) (hlo : 853 ≤ n) (hhi : n ≤ 902) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 854, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 852, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 878, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 894, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 900, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 897, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_903 (n : ℕ) (hlo : 903 ≤ n) (hhi : n ≤ 952) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 914, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 916, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 922, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 936, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 944, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 943, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_953 (n : ℕ) (hlo : 953 ≤ n) (hhi : n ≤ 1002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 956, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 962, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 966, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 968, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 974, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 973, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 976, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 982, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 986, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 985, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 996, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 998, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1003 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1052) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1000, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1004, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 985, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1008, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1008, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1010, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1016, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1022, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1026, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1028, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1034, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1034, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1040, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1044, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1044, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1047, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1053 (n : ℕ) (hlo : 1053 ≤ n) (hhi : n ≤ 1102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 1045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1052, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1056, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1052, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1060, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1068, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1070, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1070, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1076, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1082, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1086, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1090, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1101, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1103 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 1094, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1126, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1130, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1138, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 1111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1146, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1139, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1153 (n : ℕ) (hlo : 1153 ≤ n) (hhi : n ≤ 1202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1154, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1154, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1172, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1180, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1199, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1203 (n : ℕ) (hlo : 1203 ≤ n) (hhi : n ≤ 1252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 1198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1218, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1214, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1236, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1253 (n : ℕ) (hlo : 1253 ≤ n) (hhi : n ≤ 1302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1254, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1262, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1280, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1303 (n : ℕ) (hlo : 1303 ≤ n) (hhi : n ≤ 1352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1310, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1328, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1330, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1353 (n : ℕ) (hlo : 1353 ≤ n) (hhi : n ≤ 1402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1356, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1364, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1400, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1403 (n : ℕ) (hlo : 1403 ≤ n) (hhi : n ≤ 1452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨14, 1389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1416, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1418, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1425, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1422, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1432, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1434, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1453 (n : ℕ) (hlo : 1453 ≤ n) (hhi : n ≤ 1502) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1454, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1458, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1456, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1466, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1476, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1478, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1476, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1480, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1484, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1497, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1503 (n : ℕ) (hlo : 1503 ≤ n) (hhi : n ≤ 1552) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1506, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1510, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1497, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1520, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1514, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1517, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1524, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1522, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1532, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1534, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1536, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1540, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1544, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1553 (n : ℕ) (hlo : 1553 ≤ n) (hhi : n ≤ 1602) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1550, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1554, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1562, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1565, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1562, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1565, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1573, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1574, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1576, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1584, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1590, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1589, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1589, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1574, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1603 (n : ℕ) (hlo : 1603 ≤ n) (hhi : n ≤ 1652) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨13, 1590, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1604, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1608, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1598, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1573, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1614, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1614, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1626, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1622, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1636, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1650, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1653 (n : ℕ) (hlo : 1653 ≤ n) (hhi : n ≤ 1702) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 1645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1656, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1656, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1664, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1664, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1664, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1690, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1694, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1694, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1695, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1703 (n : ℕ) (hlo : 1703 ≤ n) (hhi : n ≤ 1752) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1698, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1708, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1720, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1728, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1730, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1734, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1736, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1737, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1753 (n : ℕ) (hlo : 1753 ≤ n) (hhi : n ≤ 1802) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 1744, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1754, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1758, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1760, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1764, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1766, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1766, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1775, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1778, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1772, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1774, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1790, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 1769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1796, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1797, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1793, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1803 (n : ℕ) (hlo : 1803 ≤ n) (hhi : n ≤ 1852) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 1799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1802, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1805, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1818, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1814, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1817, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1828, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1836, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1838, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1842, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1848, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1850, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1853 (n : ℕ) (hlo : 1853 ≤ n) (hhi : n ≤ 1902) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 1848, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1854, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1852, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1853, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1853, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1868, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1874, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1876, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1880, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1880, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1884, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1886, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1868, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1896, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1890, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1903 (n : ℕ) (hlo : 1903 ≤ n) (hhi : n ≤ 1952) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 1900, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1916, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1914, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1922, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1926, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1916, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1930, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 1903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1940, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1944, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1937, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1953 (n : ℕ) (hlo : 1953 ≤ n) (hhi : n ≤ 2002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1958, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1964, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1970, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1976, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1982, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1985, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1985, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1990, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1994, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1985, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1994, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2000, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2001, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2003 (n : ℕ) (hlo : 2003 ≤ n) (hhi : n ≤ 2052) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 1994, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2006, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2010, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1988, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2016, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2024, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2028, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2030, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2036, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2037, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2037, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2030, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2046, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2046, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2053 (n : ℕ) (hlo : 2053 ≤ n) (hhi : n ≤ 2102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 2045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2054, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2060, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2064, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2066, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2066, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2068, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2076, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2078, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2070, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2078, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2088, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2090, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2096, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2093, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2103 (n : ℕ) (hlo : 2103 ≤ n) (hhi : n ≤ 2152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2126, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2130, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2126, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2144, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 2119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2153 (n : ℕ) (hlo : 2153 ≤ n) (hhi : n ≤ 2202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 2148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2152, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2166, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2164, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2174, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2174, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57, 2123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2177, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2197, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2203 (n : ℕ) (hlo : 2203 ≤ n) (hhi : n ≤ 2252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 2200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2201, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2204, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2204, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 2183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2204, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2210, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2218, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2228, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2232, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 2185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2232, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2242, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2244, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2249, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2253 (n : ℕ) (hlo : 2253 ≤ n) (hhi : n ≤ 2302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2256, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2264, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2264, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2268, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2274, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2280, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2270, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2288, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2292, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2301, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2303 (n : ℕ) (hlo : 2303 ≤ n) (hhi : n ≤ 2352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 2300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 2279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2318, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2320, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2324, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2328, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2330, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2336, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2342, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2353 (n : ℕ) (hlo : 2353 ≤ n) (hhi : n ≤ 2402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 2350, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2342, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2361, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2358, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2364, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2361, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2384, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2386, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 2373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2394, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2400, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2397, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2403 (n : ℕ) (hlo : 2403 ≤ n) (hhi : n ≤ 2452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 2395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2408, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2410, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2414, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2408, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2436, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2444, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2442, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 2405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2451, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2453 (n : ℕ) (hlo : 2453 ≤ n) (hhi : n ≤ 2502) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 2450, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2454, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2458, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2462, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2466, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2468, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2460, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2468, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2478, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2480, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2484, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2486, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2496, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 2469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2501, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2503 (n : ℕ) (hlo : 2503 ≤ n) (hhi : n ≤ 2552) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨20, 2483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2504, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2510, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2508, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2516, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2517, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2522, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2528, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2538, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2537, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2540, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2540, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2540, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2547, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2553 (n : ℕ) (hlo : 2553 ≤ n) (hhi : n ≤ 2602) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2552, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2556, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2555, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2555, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2564, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2566, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2573, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2576, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2564, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2582, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2582, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2589, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2584, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 2561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2594, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2598, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2596, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2599, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2603 (n : ℕ) (hlo : 2603 ≤ n) (hhi : n ≤ 2652) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨24, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2604, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2616, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 2597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 2599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2630, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2636, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2634, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2630, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2651, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2653 (n : ℕ) (hlo : 2653 ≤ n) (hhi : n ≤ 2702) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 2649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2654, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2656, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2662, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2666, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2666, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 2641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2672, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2672, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2674, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2681, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2684, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2690, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2684, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2696, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2694, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2703 (n : ℕ) (hlo : 2703 ≤ n) (hhi : n ≤ 2752) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2708, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2708, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 2669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2718, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2720, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2720, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2726, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2735, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2734, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2735, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2750, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2751, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2753 (n : ℕ) (hlo : 2753 ≤ n) (hhi : n ≤ 2802) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 2750, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2753, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2760, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 2729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2778, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2778, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2784, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2786, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2790, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2792, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2792, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2797, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2803 (n : ℕ) (hlo : 2803 ≤ n) (hhi : n ≤ 2852) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 2799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2777, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2796, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2812, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2814, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2826, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2828, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2822, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2834, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2836, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2841, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2838, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2825, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2844, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2846, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2850, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2849, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2853 (n : ℕ) (hlo : 2853 ≤ n) (hhi : n ≤ 2902) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 2849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2852, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2852, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 2827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2868, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2874, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2874, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 2855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2894, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65, 2833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2900, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2897, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2903 (n : ℕ) (hlo : 2903 ≤ n) (hhi : n ≤ 2952) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 2898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2894, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2906, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2924, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2924, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2915, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2928, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2930, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2928, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2934, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2934, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2940, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2937, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 2917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2948, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2951, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2953 (n : ℕ) (hlo : 2953 ≤ n) (hhi : n ≤ 3002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 2945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2956, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2957, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 2941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 2945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2960, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2966, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2964, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2976, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2980, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2984, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2990, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2992, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2996, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2997, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3003 (n : ℕ) (hlo : 3003 ≤ n) (hhi : n ≤ 3052) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 2993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3002, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3010, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3014, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3012, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3018, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3026, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3026, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3026, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3036, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3024, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3040, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3044, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3044, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3047, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3053 (n : ℕ) (hlo : 3053 ≤ n) (hhi : n ≤ 3102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 3050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3056, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3060, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3062, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3066, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3037, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 3039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3086, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3086, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3094, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3098, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3101, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3103 (n : ℕ) (hlo : 3103 ≤ n) (hhi : n ≤ 3152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3098, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 3077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3128, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3138, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 3125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3144, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3137, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3153 (n : ℕ) (hlo : 3153 ≤ n) (hhi : n ≤ 3202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 3149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3164, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3166, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3176, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3177, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3180, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3182, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3199, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3203 (n : ℕ) (hlo : 3203 ≤ n) (hhi : n ≤ 3252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨20, 3183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3201, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3197, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3210, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3214, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3224, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3226, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3234, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3236, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3238, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3244, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3241, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3253 (n : ℕ) (hlo : 3253 ≤ n) (hhi : n ≤ 3302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 3250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 3209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3264, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3276, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3284, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3288, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3292, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3296, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3293, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3303 (n : ℕ) (hlo : 3303 ≤ n) (hhi : n ≤ 3352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3304, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3308, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3314, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3318, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3318, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3322, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3326, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3324, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3330, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3332, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3336, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3336, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3350, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3351, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3353 (n : ℕ) (hlo : 3353 ≤ n) (hhi : n ≤ 3402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 3345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3368, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3361, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3368, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 3353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3382, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 3369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3388, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3401, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3403 (n : ℕ) (hlo : 3403 ≤ n) (hhi : n ≤ 3452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3398, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 3374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3414, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 3377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3416, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3425, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3434, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3425, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3440, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3449, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3453 (n : ℕ) (hlo : 3453 ≤ n) (hhi : n ≤ 3502) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3452, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3458, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3450, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3474, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3480, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3478, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3482, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3488, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3486, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3490, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3498, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3499, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3503 (n : ℕ) (hlo : 3503 ≤ n) (hhi : n ≤ 3552) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 3494, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3497, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3502, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3506, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3512, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3520, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3515, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3528, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3510, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3534, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3537, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3536, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3551, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3553 (n : ℕ) (hlo : 3553 ≤ n) (hhi : n ≤ 3602) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 3549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3554, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3555, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51, 3509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3564, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 3539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3562, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3588, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3596, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3596, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3597, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3603 (n : ℕ) (hlo : 3603 ≤ n) (hhi : n ≤ 3652) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 3595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3602, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3606, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3605, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3594, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3614, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3626, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 3611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3636, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3622, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3645, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3653 (n : ℕ) (hlo : 3653 ≤ n) (hhi : n ≤ 3702) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3654, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3660, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3666, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3662, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3670, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3657, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3674, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3674, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3684, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3681, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3692, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3696, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3692, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3695, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3703 (n : ℕ) (hlo : 3703 ≤ n) (hhi : n ≤ 3752) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3698, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 3683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3708, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3710, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3712, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3728, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3729, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3720, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3730, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3724, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3734, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3737, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3740, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3744, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3737, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3746, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3735, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3753 (n : ℕ) (hlo : 3753 ≤ n) (hhi : n ≤ 3802) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 3749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3753, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3753, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3758, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3754, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3764, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3758, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3768, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3774, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3786, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3760, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3794, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3797, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3801, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3803 (n : ℕ) (hlo : 3803 ≤ n) (hhi : n ≤ 3852) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨15, 3788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3802, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3816, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3814, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3824, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3824, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3828, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3834, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3836, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3840, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3830, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3851, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3853 (n : ℕ) (hlo : 3853 ≤ n) (hhi : n ≤ 3902) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 3849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3841, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3852, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 3803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3862, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 3835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3853, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 3851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3876, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3878, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3872, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3874, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 3839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3886, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3888, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3894, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 3869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3896, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3894, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3891, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3903 (n : ℕ) (hlo : 3903 ≤ n) (hhi : n ≤ 3952) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨19, 3884, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3908, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3900, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3914, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3907, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3908, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 3899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3916, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3920, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3920, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3926, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3936, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 3925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3946, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3947, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_3953 (n : ℕ) (hlo : 3953 ≤ n) (hhi : n ≤ 4002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 3950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3956, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3957, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3958, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3956, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 3931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3966, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 3933, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3968, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3968, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3974, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 3935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3980, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3984, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 3977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3996, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3996, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3991, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4003 (n : ℕ) (hlo : 4003 ≤ n) (hhi : n ≤ 4052) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 3998, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4004, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4008, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 3969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4012, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4016, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4018, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4026, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4034, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4037, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4040, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4029, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4044, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4046, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4035, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4053 (n : ℕ) (hlo : 4053 ≤ n) (hhi : n ≤ 4102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 4049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4058, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4052, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4065, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4060, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4068, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4084, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4090, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 4073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4084, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4093, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4103 (n : ℕ) (hlo : 4103 ≤ n) (hhi : n ≤ 4152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4098, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 4115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4134, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4146, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4129, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4153 (n : ℕ) (hlo : 4153 ≤ n) (hhi : n ≤ 4202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 4150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4154, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4155, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 4133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4164, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4152, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4172, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4176, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4184, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4182, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4188, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4194, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4185, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4203 (n : ℕ) (hlo : 4203 ≤ n) (hhi : n ≤ 4252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨10, 4193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4204, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4210, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 4175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4214, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4221, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4224, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4232, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4235, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4238, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4244, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 4229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4245, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4253 (n : ℕ) (hlo : 4253 ≤ n) (hhi : n ≤ 4302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨14, 4239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4252, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4256, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4256, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4268, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4274, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4276, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4280, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4286, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4288, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4295, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4303 (n : ℕ) (hlo : 4303 ≤ n) (hhi : n ≤ 4352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 4300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4304, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4297, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 4279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4304, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4314, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 4275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4320, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4322, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4324, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 4310, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4329, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4334, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4340, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 4317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4341, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4353 (n : ℕ) (hlo : 4353 ≤ n) (hhi : n ≤ 4402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 4345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4356, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 4343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4356, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4341, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4358, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4362, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4368, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4376, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4384, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, 4319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4386, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4388, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4394, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4401, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4403 (n : ℕ) (hlo : 4403 ≤ n) (hhi : n ≤ 4452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4398, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4410, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4400, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4414, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4418, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4424, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 4373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4426, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4413, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4432, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4447, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4453 (n : ℕ) (hlo : 4453 ≤ n) (hhi : n ≤ 4502) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4456, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4450, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4454, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4466, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4474, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4476, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4480, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4484, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4478, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4492, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4496, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4497, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4503 (n : ℕ) (hlo : 4503 ≤ n) (hhi : n ≤ 4552) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4498, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4494, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4506, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 4479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4497, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 4487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4510, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4514, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4514, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4495, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4517, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4520, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4524, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4517, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4532, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4537, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4542, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4551, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4553 (n : ℕ) (hlo : 4553 ≤ n) (hhi : n ≤ 4602) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨14, 4539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4554, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4555, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4554, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4566, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4573, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4572, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4578, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4586, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4590, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4594, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 4539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4586, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4601, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4603 (n : ℕ) (hlo : 4603 ≤ n) (hhi : n ≤ 4652) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨9, 4594, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4604, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4601, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4602, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4585, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4606, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4614, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4620, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 4613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4625, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4630, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4633, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4638, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4634, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4646, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4645, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4646, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4644, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4643, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4653 (n : ℕ) (hlo : 4653 ≤ n) (hhi : n ≤ 4702) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4648, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4649, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4656, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4658, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4652, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4655, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4668, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4670, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4664, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4674, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4681, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4695, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4693, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4698, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4696, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4701, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4703 (n : ℕ) (hlo : 4703 ≤ n) (hhi : n ≤ 4752) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 4700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4704, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4710, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4716, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4713, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4718, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4717, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 4685, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4730, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4725, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4728, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4736, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4736, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4737, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4745, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4744, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4748, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4745, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4753 (n : ℕ) (hlo : 4753 ≤ n) (hhi : n ≤ 4802) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4748, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4748, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4755, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4752, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 4733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4760, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 4749, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4762, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4766, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4764, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4760, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4775, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4775, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4775, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4784, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4781, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4785, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4790, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4800, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4793, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4803 (n : ℕ) (hlo : 4803 ≤ n) (hhi : n ≤ 4852) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 4798, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 4765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4805, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4814, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4815, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 4793, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4816, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4816, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4817, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4824, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4817, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4824, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4830, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4838, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4838, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4844, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4845, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4848, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4845, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4853 (n : ℕ) (hlo : 4853 ≤ n) (hhi : n ≤ 4902) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 4850, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4853, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4849, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4856, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4855, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4866, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4874, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4873, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4869, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4865, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4884, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4880, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 4837, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4890, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4888, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4892, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4901, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4903 (n : ℕ) (hlo : 4903 ≤ n) (hhi : n ≤ 4952) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 4900, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4908, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4904, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4908, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4914, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 4887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4916, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4917, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4913, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4924, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4928, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4920, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4928, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4934, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4925, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4937, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4937, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4940, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 4905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4936, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4950, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 4931, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_4953 (n : ℕ) (hlo : 4953 ≤ n) (hhi : n ≤ 5002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 4949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4945, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4952, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4960, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4964, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4966, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4970, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4974, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 4949, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4972, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4968, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4973, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4978, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4986, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4982, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4989, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4990, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4982, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4994, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 4969, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5003 (n : ℕ) (hlo : 5003 ≤ n) (hhi : n ≤ 5052) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 4995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5004, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5001, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5004, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5004, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5005, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5012, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5018, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5018, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5018, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5025, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5030, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5017, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5030, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5034, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5036, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5037, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 5033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5046, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5053 (n : ℕ) (hlo : 5053 ≤ n) (hhi : n ≤ 5102) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 5048, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5045, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5054, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5056, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5055, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5053, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5066, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5064, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5070, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5064, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5084, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5082, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 5069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5088, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5090, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5084, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5082, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5096, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5103 (n : ℕ) (hlo : 5103 ≤ n) (hhi : n ≤ 5152) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 5098, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5098, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 5075, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5126, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5128, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5135, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5144, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 5095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5141, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5151, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5153 (n : ℕ) (hlo : 5153 ≤ n) (hhi : n ≤ 5202) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 5148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5156, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5145, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5160, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 5151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5166, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5169, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5168, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 5143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5177, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5174, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5184, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5180, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5192, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5191, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5203 (n : ℕ) (hlo : 5203 ≤ n) (hhi : n ≤ 5252) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 5199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5201, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5192, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5209, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5208, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5214, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5205, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5213, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5214, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5221, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5226, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5225, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5228, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5224, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5234, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 5219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5238, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5237, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5244, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5241, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5253 (n : ℕ) (hlo : 5253 ≤ n) (hhi : n ≤ 5302) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨4, 5249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5256, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5256, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5264, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5265, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5264, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5261, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 5267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5273, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5276, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5275, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5277, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5284, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 5263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5286, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5290, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5294, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5295, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 5239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5297, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5303 (n : ℕ) (hlo : 5303 ≤ n) (hhi : n ≤ 5352) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨5, 5298, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5302, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5289, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 5294, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5310, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5320, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5325, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5321, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5328, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 5317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5330, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5336, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 5317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5344, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5340, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5345, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5353 (n : ℕ) (hlo : 5353 ≤ n) (hhi : n ≤ 5402) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨18, 5335, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5357, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5356, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5361, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5354, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5364, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5369, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5372, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5376, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5365, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5380, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5375, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5374, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5385, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5382, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5384, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5394, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5403 (n : ℕ) (hlo : 5403 ≤ n) (hhi : n ≤ 5452) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨8, 5395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5402, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5395, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5404, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5415, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 5397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5418, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5409, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5414, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5417, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5426, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5421, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5425, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5434, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5438, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5444, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5435, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5451, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_5453 (n : ℕ) (hlo : 5453 ≤ n) (hhi : n ≤ 5500) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  interval_cases n
  · exact ⟨3, 5450, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5454, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5452, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5453, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 5401, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 5451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5462, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5464, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5468, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5466, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 5465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5474, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5478, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 5463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5473, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5486, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5484, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5482, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5485, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5496, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5497, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5497, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem grp_3 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 1002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 53 with g52 | g52
  · exact blk_3 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 103 with g102 | g102
  · exact blk_53 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 153 with g152 | g152
  · exact blk_103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 203 with g202 | g202
  · exact blk_153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 253 with g252 | g252
  · exact blk_203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 303 with g302 | g302
  · exact blk_253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 353 with g352 | g352
  · exact blk_303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 403 with g402 | g402
  · exact blk_353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 453 with g452 | g452
  · exact blk_403 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 503 with g502 | g502
  · exact blk_453 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 553 with g552 | g552
  · exact blk_503 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 603 with g602 | g602
  · exact blk_553 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 653 with g652 | g652
  · exact blk_603 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 703 with g702 | g702
  · exact blk_653 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 753 with g752 | g752
  · exact blk_703 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 803 with g802 | g802
  · exact blk_753 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 853 with g852 | g852
  · exact blk_803 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 903 with g902 | g902
  · exact blk_853 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 953 with g952 | g952
  · exact blk_903 n (by omega) (by omega)
  exact blk_953 n (by omega) (by omega)

private theorem grp_1003 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 2002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 1053 with g1052 | g1052
  · exact blk_1003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1103 with g1102 | g1102
  · exact blk_1053 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1153 with g1152 | g1152
  · exact blk_1103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1203 with g1202 | g1202
  · exact blk_1153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1253 with g1252 | g1252
  · exact blk_1203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1303 with g1302 | g1302
  · exact blk_1253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1353 with g1352 | g1352
  · exact blk_1303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1403 with g1402 | g1402
  · exact blk_1353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1453 with g1452 | g1452
  · exact blk_1403 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1503 with g1502 | g1502
  · exact blk_1453 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1553 with g1552 | g1552
  · exact blk_1503 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1603 with g1602 | g1602
  · exact blk_1553 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1653 with g1652 | g1652
  · exact blk_1603 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1703 with g1702 | g1702
  · exact blk_1653 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1753 with g1752 | g1752
  · exact blk_1703 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1803 with g1802 | g1802
  · exact blk_1753 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1853 with g1852 | g1852
  · exact blk_1803 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1903 with g1902 | g1902
  · exact blk_1853 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1953 with g1952 | g1952
  · exact blk_1903 n (by omega) (by omega)
  exact blk_1953 n (by omega) (by omega)

private theorem grp_2003 (n : ℕ) (hlo : 2003 ≤ n) (hhi : n ≤ 3002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 2053 with g2052 | g2052
  · exact blk_2003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2103 with g2102 | g2102
  · exact blk_2053 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2153 with g2152 | g2152
  · exact blk_2103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2203 with g2202 | g2202
  · exact blk_2153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2253 with g2252 | g2252
  · exact blk_2203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2303 with g2302 | g2302
  · exact blk_2253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2353 with g2352 | g2352
  · exact blk_2303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2403 with g2402 | g2402
  · exact blk_2353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2453 with g2452 | g2452
  · exact blk_2403 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2503 with g2502 | g2502
  · exact blk_2453 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2553 with g2552 | g2552
  · exact blk_2503 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2603 with g2602 | g2602
  · exact blk_2553 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2653 with g2652 | g2652
  · exact blk_2603 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2703 with g2702 | g2702
  · exact blk_2653 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2753 with g2752 | g2752
  · exact blk_2703 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2803 with g2802 | g2802
  · exact blk_2753 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2853 with g2852 | g2852
  · exact blk_2803 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2903 with g2902 | g2902
  · exact blk_2853 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2953 with g2952 | g2952
  · exact blk_2903 n (by omega) (by omega)
  exact blk_2953 n (by omega) (by omega)

private theorem grp_3003 (n : ℕ) (hlo : 3003 ≤ n) (hhi : n ≤ 4002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 3053 with g3052 | g3052
  · exact blk_3003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3103 with g3102 | g3102
  · exact blk_3053 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3153 with g3152 | g3152
  · exact blk_3103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3203 with g3202 | g3202
  · exact blk_3153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3253 with g3252 | g3252
  · exact blk_3203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3303 with g3302 | g3302
  · exact blk_3253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3353 with g3352 | g3352
  · exact blk_3303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3403 with g3402 | g3402
  · exact blk_3353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3453 with g3452 | g3452
  · exact blk_3403 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3503 with g3502 | g3502
  · exact blk_3453 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3553 with g3552 | g3552
  · exact blk_3503 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3603 with g3602 | g3602
  · exact blk_3553 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3653 with g3652 | g3652
  · exact blk_3603 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3703 with g3702 | g3702
  · exact blk_3653 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3753 with g3752 | g3752
  · exact blk_3703 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3803 with g3802 | g3802
  · exact blk_3753 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3853 with g3852 | g3852
  · exact blk_3803 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3903 with g3902 | g3902
  · exact blk_3853 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3953 with g3952 | g3952
  · exact blk_3903 n (by omega) (by omega)
  exact blk_3953 n (by omega) (by omega)

private theorem grp_4003 (n : ℕ) (hlo : 4003 ≤ n) (hhi : n ≤ 5002) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 4053 with g4052 | g4052
  · exact blk_4003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4103 with g4102 | g4102
  · exact blk_4053 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4153 with g4152 | g4152
  · exact blk_4103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4203 with g4202 | g4202
  · exact blk_4153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4253 with g4252 | g4252
  · exact blk_4203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4303 with g4302 | g4302
  · exact blk_4253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4353 with g4352 | g4352
  · exact blk_4303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4403 with g4402 | g4402
  · exact blk_4353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4453 with g4452 | g4452
  · exact blk_4403 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4503 with g4502 | g4502
  · exact blk_4453 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4553 with g4552 | g4552
  · exact blk_4503 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4603 with g4602 | g4602
  · exact blk_4553 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4653 with g4652 | g4652
  · exact blk_4603 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4703 with g4702 | g4702
  · exact blk_4653 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4753 with g4752 | g4752
  · exact blk_4703 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4803 with g4802 | g4802
  · exact blk_4753 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4853 with g4852 | g4852
  · exact blk_4803 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4903 with g4902 | g4902
  · exact blk_4853 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4953 with g4952 | g4952
  · exact blk_4903 n (by omega) (by omega)
  exact blk_4953 n (by omega) (by omega)

private theorem grp_5003 (n : ℕ) (hlo : 5003 ≤ n) (hhi : n ≤ 5500) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 5053 with g5052 | g5052
  · exact blk_5003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5103 with g5102 | g5102
  · exact blk_5053 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5153 with g5152 | g5152
  · exact blk_5103 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5203 with g5202 | g5202
  · exact blk_5153 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5253 with g5252 | g5252
  · exact blk_5203 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5303 with g5302 | g5302
  · exact blk_5253 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5353 with g5352 | g5352
  · exact blk_5303 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5403 with g5402 | g5402
  · exact blk_5353 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5453 with g5452 | g5452
  · exact blk_5403 n (by omega) (by omega)
  exact blk_5453 n (by omega) (by omega)

private theorem small (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 5500) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b) := by
  rcases Nat.lt_or_ge n 1003 with g1002 | g1002
  · exact grp_3 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2003 with g2002 | g2002
  · exact grp_1003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 3003 with g3002 | g3002
  · exact grp_2003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 4003 with g4002 | g4002
  · exact grp_3003 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 5003 with g5002 | g5002
  · exact grp_4003 n (by omega) (by omega)
  exact grp_5003 n (by omega) (by omega)

/-- The range `3 ≤ n ≤ 5500` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 5500 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b)

/-- The range `5500 < n < 100000000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5500 < n → n < 100000000 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b)

theorem H1_holds : H1 := fun n h3 hle => small n h3 hle

theorem main : H1 → H2 → OMA.R_oeis_a401145_R3.H1 := by
  intro h1 h2 n h3 hlt
  by_cases hle : n ≤ 5500
  · exact h1 n h3 hle
  · exact h2 n (by omega) hlt

end OMA.R_oeis_a401145_R3_H1_R1
