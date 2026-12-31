import OMAReductions.R_OeisA110475_conjecture_R3
import Mathlib

/-!
Threshold split of `OeisA110475.conjecture.R3.H1` at `k = 8000`.

`H1` is the finite range `k ≤ 8000`, proved below as `H1_holds` with an explicit Goldbach partition
of every even `4 ≤ k ≤ 8000` (`gold`). `H2` is the open range `k > 8000`.
-/

namespace OMA.R_OeisA110475_conjecture_R3_H1_R1

private theorem blk_4 (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 53) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_54 (k : ℕ) (hlo : 54 ≤ k) (hhi : k ≤ 103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_104 (k : ℕ) (hlo : 104 ≤ k) (hhi : k ≤ 153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_154 (k : ℕ) (hlo : 154 ≤ k) (hhi : k ≤ 203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_204 (k : ℕ) (hlo : 204 ≤ k) (hhi : k ≤ 253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_254 (k : ℕ) (hlo : 254 ≤ k) (hhi : k ≤ 303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_304 (k : ℕ) (hlo : 304 ≤ k) (hhi : k ≤ 353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_354 (k : ℕ) (hlo : 354 ≤ k) (hhi : k ≤ 403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_404 (k : ℕ) (hlo : 404 ≤ k) (hhi : k ≤ 453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_454 (k : ℕ) (hlo : 454 ≤ k) (hhi : k ≤ 503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_504 (k : ℕ) (hlo : 504 ≤ k) (hhi : k ≤ 553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_554 (k : ℕ) (hlo : 554 ≤ k) (hhi : k ≤ 603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_604 (k : ℕ) (hlo : 604 ≤ k) (hhi : k ≤ 653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_654 (k : ℕ) (hlo : 654 ≤ k) (hhi : k ≤ 703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_704 (k : ℕ) (hlo : 704 ≤ k) (hhi : k ≤ 753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_754 (k : ℕ) (hlo : 754 ≤ k) (hhi : k ≤ 803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_804 (k : ℕ) (hlo : 804 ≤ k) (hhi : k ≤ 853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_854 (k : ℕ) (hlo : 854 ≤ k) (hhi : k ≤ 903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨31, 823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_904 (k : ℕ) (hlo : 904 ≤ k) (hhi : k ≤ 953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_954 (k : ℕ) (hlo : 954 ≤ k) (hhi : k ≤ 1003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨73, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1004 (k : ℕ) (hlo : 1004 ≤ k) (hhi : k ≤ 1053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1054 (k : ℕ) (hlo : 1054 ≤ k) (hhi : k ≤ 1103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1104 (k : ℕ) (hlo : 1104 ≤ k) (hhi : k ≤ 1153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1154 (k : ℕ) (hlo : 1154 ≤ k) (hhi : k ≤ 1203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1204 (k : ℕ) (hlo : 1204 ≤ k) (hhi : k ≤ 1253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1254 (k : ℕ) (hlo : 1254 ≤ k) (hhi : k ≤ 1303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1304 (k : ℕ) (hlo : 1304 ≤ k) (hhi : k ≤ 1353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1354 (k : ℕ) (hlo : 1354 ≤ k) (hhi : k ≤ 1403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨47, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1404 (k : ℕ) (hlo : 1404 ≤ k) (hhi : k ≤ 1453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1454 (k : ℕ) (hlo : 1454 ≤ k) (hhi : k ≤ 1503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1504 (k : ℕ) (hlo : 1504 ≤ k) (hhi : k ≤ 1553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1554 (k : ℕ) (hlo : 1554 ≤ k) (hhi : k ≤ 1603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1604 (k : ℕ) (hlo : 1604 ≤ k) (hhi : k ≤ 1653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1654 (k : ℕ) (hlo : 1654 ≤ k) (hhi : k ≤ 1703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1704 (k : ℕ) (hlo : 1704 ≤ k) (hhi : k ≤ 1753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1754 (k : ℕ) (hlo : 1754 ≤ k) (hhi : k ≤ 1803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1804 (k : ℕ) (hlo : 1804 ≤ k) (hhi : k ≤ 1853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1854 (k : ℕ) (hlo : 1854 ≤ k) (hhi : k ≤ 1903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨67, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1904 (k : ℕ) (hlo : 1904 ≤ k) (hhi : k ≤ 1953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_1954 (k : ℕ) (hlo : 1954 ≤ k) (hhi : k ≤ 2003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2004 (k : ℕ) (hlo : 2004 ≤ k) (hhi : k ≤ 2053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2054 (k : ℕ) (hlo : 2054 ≤ k) (hhi : k ≤ 2103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨37, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2104 (k : ℕ) (hlo : 2104 ≤ k) (hhi : k ≤ 2153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2154 (k : ℕ) (hlo : 2154 ≤ k) (hhi : k ≤ 2203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2204 (k : ℕ) (hlo : 2204 ≤ k) (hhi : k ≤ 2253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨43, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2254 (k : ℕ) (hlo : 2254 ≤ k) (hhi : k ≤ 2303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2304 (k : ℕ) (hlo : 2304 ≤ k) (hhi : k ≤ 2353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2354 (k : ℕ) (hlo : 2354 ≤ k) (hhi : k ≤ 2403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2404 (k : ℕ) (hlo : 2404 ≤ k) (hhi : k ≤ 2453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2454 (k : ℕ) (hlo : 2454 ≤ k) (hhi : k ≤ 2503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2504 (k : ℕ) (hlo : 2504 ≤ k) (hhi : k ≤ 2553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨31, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2554 (k : ℕ) (hlo : 2554 ≤ k) (hhi : k ≤ 2603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2604 (k : ℕ) (hlo : 2604 ≤ k) (hhi : k ≤ 2653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨103, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2654 (k : ℕ) (hlo : 2654 ≤ k) (hhi : k ≤ 2703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 2647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2704 (k : ℕ) (hlo : 2704 ≤ k) (hhi : k ≤ 2753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 2699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2754 (k : ℕ) (hlo : 2754 ≤ k) (hhi : k ≤ 2803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 2749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2804 (k : ℕ) (hlo : 2804 ≤ k) (hhi : k ≤ 2853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 2801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2854 (k : ℕ) (hlo : 2854 ≤ k) (hhi : k ≤ 2903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 2851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2904 (k : ℕ) (hlo : 2904 ≤ k) (hhi : k ≤ 2953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 2897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_2954 (k : ℕ) (hlo : 2954 ≤ k) (hhi : k ≤ 3003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨37, 2917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 2953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 2971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 2999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3004 (k : ℕ) (hlo : 3004 ≤ k) (hhi : k ≤ 3053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 3001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 2999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3054 (k : ℕ) (hlo : 3054 ≤ k) (hhi : k ≤ 3103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 3049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 3023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3104 (k : ℕ) (hlo : 3104 ≤ k) (hhi : k ≤ 3153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨37, 3067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3154 (k : ℕ) (hlo : 3154 ≤ k) (hhi : k ≤ 3203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 3121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3204 (k : ℕ) (hlo : 3204 ≤ k) (hhi : k ≤ 3253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 3191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3254 (k : ℕ) (hlo : 3254 ≤ k) (hhi : k ≤ 3303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 3251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3304 (k : ℕ) (hlo : 3304 ≤ k) (hhi : k ≤ 3353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 3301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3354 (k : ℕ) (hlo : 3354 ≤ k) (hhi : k ≤ 3403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 3347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3404 (k : ℕ) (hlo : 3404 ≤ k) (hhi : k ≤ 3453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3454 (k : ℕ) (hlo : 3454 ≤ k) (hhi : k ≤ 3503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 3449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨67, 3391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3504 (k : ℕ) (hlo : 3504 ≤ k) (hhi : k ≤ 3553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 3499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 3467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3554 (k : ℕ) (hlo : 3554 ≤ k) (hhi : k ≤ 3603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 3547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3604 (k : ℕ) (hlo : 3604 ≤ k) (hhi : k ≤ 3653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 3593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3654 (k : ℕ) (hlo : 3654 ≤ k) (hhi : k ≤ 3703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3704 (k : ℕ) (hlo : 3704 ≤ k) (hhi : k ≤ 3753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 3701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3754 (k : ℕ) (hlo : 3754 ≤ k) (hhi : k ≤ 3803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨53, 3701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 3733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3804 (k : ℕ) (hlo : 3804 ≤ k) (hhi : k ≤ 3853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 3797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨79, 3739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨79, 3769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3854 (k : ℕ) (hlo : 3854 ≤ k) (hhi : k ≤ 3903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 3851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3904 (k : ℕ) (hlo : 3904 ≤ k) (hhi : k ≤ 3953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨23, 3881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_3954 (k : ℕ) (hlo : 3954 ≤ k) (hhi : k ≤ 4003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 3931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 3929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 3947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 3989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 3989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 3989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 3967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 3989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 3989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4004 (k : ℕ) (hlo : 4004 ≤ k) (hhi : k ≤ 4053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4054 (k : ℕ) (hlo : 4054 ≤ k) (hhi : k ≤ 4103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4104 (k : ℕ) (hlo : 4104 ≤ k) (hhi : k ≤ 4153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 4079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4154 (k : ℕ) (hlo : 4154 ≤ k) (hhi : k ≤ 4203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨43, 4111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 4139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 4159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4204 (k : ℕ) (hlo : 4204 ≤ k) (hhi : k ≤ 4253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 4157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4254 (k : ℕ) (hlo : 4254 ≤ k) (hhi : k ≤ 4303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 4243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4304 (k : ℕ) (hlo : 4304 ≤ k) (hhi : k ≤ 4353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 4283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 4289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4354 (k : ℕ) (hlo : 4354 ≤ k) (hhi : k ≤ 4403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 4349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4404 (k : ℕ) (hlo : 4404 ≤ k) (hhi : k ≤ 4453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 4397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 4363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4454 (k : ℕ) (hlo : 4454 ≤ k) (hhi : k ≤ 4503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4504 (k : ℕ) (hlo : 4504 ≤ k) (hhi : k ≤ 4553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 4493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4554 (k : ℕ) (hlo : 4554 ≤ k) (hhi : k ≤ 4603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 4549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 4523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4604 (k : ℕ) (hlo : 4604 ≤ k) (hhi : k ≤ 4653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 4597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨71, 4547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 4583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4654 (k : ℕ) (hlo : 4654 ≤ k) (hhi : k ≤ 4703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 4663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4704 (k : ℕ) (hlo : 4704 ≤ k) (hhi : k ≤ 4753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 4691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4754 (k : ℕ) (hlo : 4754 ≤ k) (hhi : k ≤ 4803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 4723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4804 (k : ℕ) (hlo : 4804 ≤ k) (hhi : k ≤ 4853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 4799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4854 (k : ℕ) (hlo : 4854 ≤ k) (hhi : k ≤ 4903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨23, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 4831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 4817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨73, 4813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4904 (k : ℕ) (hlo : 4904 ≤ k) (hhi : k ≤ 4953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨43, 4861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 4889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_4954 (k : ℕ) (hlo : 4954 ≤ k) (hhi : k ≤ 5003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 4951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 4943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 4973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 4973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 4969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 4993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 4993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 4999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5004 (k : ℕ) (hlo : 5004 ≤ k) (hhi : k ≤ 5053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 4999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5054 (k : ℕ) (hlo : 5054 ≤ k) (hhi : k ≤ 5103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5104 (k : ℕ) (hlo : 5104 ≤ k) (hhi : k ≤ 5153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 5099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 5099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5154 (k : ℕ) (hlo : 5154 ≤ k) (hhi : k ≤ 5203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 5147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 5107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5204 (k : ℕ) (hlo : 5204 ≤ k) (hhi : k ≤ 5253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 5197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 5171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5254 (k : ℕ) (hlo : 5254 ≤ k) (hhi : k ≤ 5303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5304 (k : ℕ) (hlo : 5304 ≤ k) (hhi : k ≤ 5353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 5297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨67, 5281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5354 (k : ℕ) (hlo : 5354 ≤ k) (hhi : k ≤ 5403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨139, 5233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5404 (k : ℕ) (hlo : 5404 ≤ k) (hhi : k ≤ 5453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 5399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 5347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5454 (k : ℕ) (hlo : 5454 ≤ k) (hhi : k ≤ 5503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5504 (k : ℕ) (hlo : 5504 ≤ k) (hhi : k ≤ 5553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5554 (k : ℕ) (hlo : 5554 ≤ k) (hhi : k ≤ 5603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨23, 5531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5604 (k : ℕ) (hlo : 5604 ≤ k) (hhi : k ≤ 5653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 5591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5654 (k : ℕ) (hlo : 5654 ≤ k) (hhi : k ≤ 5703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5704 (k : ℕ) (hlo : 5704 ≤ k) (hhi : k ≤ 5753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5754 (k : ℕ) (hlo : 5754 ≤ k) (hhi : k ≤ 5803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 5717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5804 (k : ℕ) (hlo : 5804 ≤ k) (hhi : k ≤ 5853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5854 (k : ℕ) (hlo : 5854 ≤ k) (hhi : k ≤ 5903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 5851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5904 (k : ℕ) (hlo : 5904 ≤ k) (hhi : k ≤ 5953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 5897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨67, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_5954 (k : ℕ) (hlo : 5954 ≤ k) (hhi : k ≤ 6003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨31, 5923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 5927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨97, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 5939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 5953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨79, 5923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6004 (k : ℕ) (hlo : 6004 ≤ k) (hhi : k ≤ 6053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 5987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨127, 5881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6054 (k : ℕ) (hlo : 6054 ≤ k) (hhi : k ≤ 6103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 6047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 6047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6104 (k : ℕ) (hlo : 6104 ≤ k) (hhi : k ≤ 6153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6154 (k : ℕ) (hlo : 6154 ≤ k) (hhi : k ≤ 6203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 6151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6204 (k : ℕ) (hlo : 6204 ≤ k) (hhi : k ≤ 6253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 6199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6254 (k : ℕ) (hlo : 6254 ≤ k) (hhi : k ≤ 6303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 6247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 6203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6304 (k : ℕ) (hlo : 6304 ≤ k) (hhi : k ≤ 6353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6354 (k : ℕ) (hlo : 6354 ≤ k) (hhi : k ≤ 6403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 6343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6404 (k : ℕ) (hlo : 6404 ≤ k) (hhi : k ≤ 6453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 6379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 6389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6454 (k : ℕ) (hlo : 6454 ≤ k) (hhi : k ≤ 6503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6504 (k : ℕ) (hlo : 6504 ≤ k) (hhi : k ≤ 6553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 6473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 6469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6554 (k : ℕ) (hlo : 6554 ≤ k) (hhi : k ≤ 6603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6604 (k : ℕ) (hlo : 6604 ≤ k) (hhi : k ≤ 6653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 6581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 6599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6654 (k : ℕ) (hlo : 6654 ≤ k) (hhi : k ≤ 6703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 6637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6704 (k : ℕ) (hlo : 6704 ≤ k) (hhi : k ≤ 6753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 6701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6754 (k : ℕ) (hlo : 6754 ≤ k) (hhi : k ≤ 6803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨17, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨67, 6691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6804 (k : ℕ) (hlo : 6804 ≤ k) (hhi : k ≤ 6853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6854 (k : ℕ) (hlo : 6854 ≤ k) (hhi : k ≤ 6903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6904 (k : ℕ) (hlo : 6904 ≤ k) (hhi : k ≤ 6953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 6899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 6871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 6907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_6954 (k : ℕ) (hlo : 6954 ≤ k) (hhi : k ≤ 7003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 6949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 6949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 6991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 6997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 6997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7004 (k : ℕ) (hlo : 7004 ≤ k) (hhi : k ≤ 7053) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 6997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 6997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7054 (k : ℕ) (hlo : 7054 ≤ k) (hhi : k ≤ 7103) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 7019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7104 (k : ℕ) (hlo : 7104 ≤ k) (hhi : k ≤ 7153) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨47, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7154 (k : ℕ) (hlo : 7154 ≤ k) (hhi : k ≤ 7203) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 7127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 7159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7204 (k : ℕ) (hlo : 7204 ≤ k) (hhi : k ≤ 7253) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 7193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7254 (k : ℕ) (hlo : 7254 ≤ k) (hhi : k ≤ 7303) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 7247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 7243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨73, 7219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 7237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7304 (k : ℕ) (hlo : 7304 ≤ k) (hhi : k ≤ 7353) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨7, 7297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7354 (k : ℕ) (hlo : 7354 ≤ k) (hhi : k ≤ 7403) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 7331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 7351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨53, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7404 (k : ℕ) (hlo : 7404 ≤ k) (hhi : k ≤ 7453) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨173, 7253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨83, 7349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7454 (k : ℕ) (hlo : 7454 ≤ k) (hhi : k ≤ 7503) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7504 (k : ℕ) (hlo : 7504 ≤ k) (hhi : k ≤ 7553) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 7499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7554 (k : ℕ) (hlo : 7554 ≤ k) (hhi : k ≤ 7603) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 7549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7604 (k : ℕ) (hlo : 7604 ≤ k) (hhi : k ≤ 7653) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 7591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7654 (k : ℕ) (hlo : 7654 ≤ k) (hhi : k ≤ 7703) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43, 7621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7681, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7681, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7681, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7704 (k : ℕ) (hlo : 7704 ≤ k) (hhi : k ≤ 7753) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨5, 7699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7754 (k : ℕ) (hlo : 7754 ≤ k) (hhi : k ≤ 7803) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 7741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7804 (k : ℕ) (hlo : 7804 ≤ k) (hhi : k ≤ 7853) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨11, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 7753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨79, 7759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7854 (k : ℕ) (hlo : 7854 ≤ k) (hhi : k ≤ 7903) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨13, 7841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨73, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨79, 7789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7904 (k : ℕ) (hlo : 7904 ≤ k) (hhi : k ≤ 7953) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 7879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨61, 7867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)

private theorem blk_7954 (k : ℕ) (hlo : 7954 ≤ k) (hhi : k ≤ 8000) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  interval_cases k
  · exact ⟨3, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨47, 7937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, 7951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 7949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 7963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 7993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 7993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 7993, by norm_num, by norm_num, by norm_num⟩

private theorem grp_4 (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 1003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 54 with g53 | g53
  · exact blk_4 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 104 with g103 | g103
  · exact blk_54 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 154 with g153 | g153
  · exact blk_104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 204 with g203 | g203
  · exact blk_154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 254 with g253 | g253
  · exact blk_204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 304 with g303 | g303
  · exact blk_254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 354 with g353 | g353
  · exact blk_304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 404 with g403 | g403
  · exact blk_354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 454 with g453 | g453
  · exact blk_404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 504 with g503 | g503
  · exact blk_454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 554 with g553 | g553
  · exact blk_504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 604 with g603 | g603
  · exact blk_554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 654 with g653 | g653
  · exact blk_604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 704 with g703 | g703
  · exact blk_654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 754 with g753 | g753
  · exact blk_704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 804 with g803 | g803
  · exact blk_754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 854 with g853 | g853
  · exact blk_804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 904 with g903 | g903
  · exact blk_854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 954 with g953 | g953
  · exact blk_904 k (by omega) (by omega) he
  exact blk_954 k (by omega) (by omega) he

private theorem grp_1004 (k : ℕ) (hlo : 1004 ≤ k) (hhi : k ≤ 2003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 1054 with g1053 | g1053
  · exact blk_1004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1104 with g1103 | g1103
  · exact blk_1054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1154 with g1153 | g1153
  · exact blk_1104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1204 with g1203 | g1203
  · exact blk_1154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1254 with g1253 | g1253
  · exact blk_1204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1304 with g1303 | g1303
  · exact blk_1254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1354 with g1353 | g1353
  · exact blk_1304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1404 with g1403 | g1403
  · exact blk_1354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1454 with g1453 | g1453
  · exact blk_1404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1504 with g1503 | g1503
  · exact blk_1454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1554 with g1553 | g1553
  · exact blk_1504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1604 with g1603 | g1603
  · exact blk_1554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1654 with g1653 | g1653
  · exact blk_1604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1704 with g1703 | g1703
  · exact blk_1654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1754 with g1753 | g1753
  · exact blk_1704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1804 with g1803 | g1803
  · exact blk_1754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1854 with g1853 | g1853
  · exact blk_1804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1904 with g1903 | g1903
  · exact blk_1854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 1954 with g1953 | g1953
  · exact blk_1904 k (by omega) (by omega) he
  exact blk_1954 k (by omega) (by omega) he

private theorem grp_2004 (k : ℕ) (hlo : 2004 ≤ k) (hhi : k ≤ 3003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 2054 with g2053 | g2053
  · exact blk_2004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2104 with g2103 | g2103
  · exact blk_2054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2154 with g2153 | g2153
  · exact blk_2104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2204 with g2203 | g2203
  · exact blk_2154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2254 with g2253 | g2253
  · exact blk_2204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2304 with g2303 | g2303
  · exact blk_2254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2354 with g2353 | g2353
  · exact blk_2304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2404 with g2403 | g2403
  · exact blk_2354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2454 with g2453 | g2453
  · exact blk_2404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2504 with g2503 | g2503
  · exact blk_2454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2554 with g2553 | g2553
  · exact blk_2504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2604 with g2603 | g2603
  · exact blk_2554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2654 with g2653 | g2653
  · exact blk_2604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2704 with g2703 | g2703
  · exact blk_2654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2754 with g2753 | g2753
  · exact blk_2704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2804 with g2803 | g2803
  · exact blk_2754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2854 with g2853 | g2853
  · exact blk_2804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2904 with g2903 | g2903
  · exact blk_2854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2954 with g2953 | g2953
  · exact blk_2904 k (by omega) (by omega) he
  exact blk_2954 k (by omega) (by omega) he

private theorem grp_3004 (k : ℕ) (hlo : 3004 ≤ k) (hhi : k ≤ 4003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 3054 with g3053 | g3053
  · exact blk_3004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3104 with g3103 | g3103
  · exact blk_3054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3154 with g3153 | g3153
  · exact blk_3104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3204 with g3203 | g3203
  · exact blk_3154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3254 with g3253 | g3253
  · exact blk_3204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3304 with g3303 | g3303
  · exact blk_3254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3354 with g3353 | g3353
  · exact blk_3304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3404 with g3403 | g3403
  · exact blk_3354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3454 with g3453 | g3453
  · exact blk_3404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3504 with g3503 | g3503
  · exact blk_3454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3554 with g3553 | g3553
  · exact blk_3504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3604 with g3603 | g3603
  · exact blk_3554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3654 with g3653 | g3653
  · exact blk_3604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3704 with g3703 | g3703
  · exact blk_3654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3754 with g3753 | g3753
  · exact blk_3704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3804 with g3803 | g3803
  · exact blk_3754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3854 with g3853 | g3853
  · exact blk_3804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3904 with g3903 | g3903
  · exact blk_3854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3954 with g3953 | g3953
  · exact blk_3904 k (by omega) (by omega) he
  exact blk_3954 k (by omega) (by omega) he

private theorem grp_4004 (k : ℕ) (hlo : 4004 ≤ k) (hhi : k ≤ 5003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 4054 with g4053 | g4053
  · exact blk_4004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4104 with g4103 | g4103
  · exact blk_4054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4154 with g4153 | g4153
  · exact blk_4104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4204 with g4203 | g4203
  · exact blk_4154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4254 with g4253 | g4253
  · exact blk_4204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4304 with g4303 | g4303
  · exact blk_4254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4354 with g4353 | g4353
  · exact blk_4304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4404 with g4403 | g4403
  · exact blk_4354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4454 with g4453 | g4453
  · exact blk_4404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4504 with g4503 | g4503
  · exact blk_4454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4554 with g4553 | g4553
  · exact blk_4504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4604 with g4603 | g4603
  · exact blk_4554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4654 with g4653 | g4653
  · exact blk_4604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4704 with g4703 | g4703
  · exact blk_4654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4754 with g4753 | g4753
  · exact blk_4704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4804 with g4803 | g4803
  · exact blk_4754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4854 with g4853 | g4853
  · exact blk_4804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4904 with g4903 | g4903
  · exact blk_4854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4954 with g4953 | g4953
  · exact blk_4904 k (by omega) (by omega) he
  exact blk_4954 k (by omega) (by omega) he

private theorem grp_5004 (k : ℕ) (hlo : 5004 ≤ k) (hhi : k ≤ 6003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 5054 with g5053 | g5053
  · exact blk_5004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5104 with g5103 | g5103
  · exact blk_5054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5154 with g5153 | g5153
  · exact blk_5104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5204 with g5203 | g5203
  · exact blk_5154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5254 with g5253 | g5253
  · exact blk_5204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5304 with g5303 | g5303
  · exact blk_5254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5354 with g5353 | g5353
  · exact blk_5304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5404 with g5403 | g5403
  · exact blk_5354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5454 with g5453 | g5453
  · exact blk_5404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5504 with g5503 | g5503
  · exact blk_5454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5554 with g5553 | g5553
  · exact blk_5504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5604 with g5603 | g5603
  · exact blk_5554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5654 with g5653 | g5653
  · exact blk_5604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5704 with g5703 | g5703
  · exact blk_5654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5754 with g5753 | g5753
  · exact blk_5704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5804 with g5803 | g5803
  · exact blk_5754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5854 with g5853 | g5853
  · exact blk_5804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5904 with g5903 | g5903
  · exact blk_5854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5954 with g5953 | g5953
  · exact blk_5904 k (by omega) (by omega) he
  exact blk_5954 k (by omega) (by omega) he

private theorem grp_6004 (k : ℕ) (hlo : 6004 ≤ k) (hhi : k ≤ 7003) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 6054 with g6053 | g6053
  · exact blk_6004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6104 with g6103 | g6103
  · exact blk_6054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6154 with g6153 | g6153
  · exact blk_6104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6204 with g6203 | g6203
  · exact blk_6154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6254 with g6253 | g6253
  · exact blk_6204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6304 with g6303 | g6303
  · exact blk_6254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6354 with g6353 | g6353
  · exact blk_6304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6404 with g6403 | g6403
  · exact blk_6354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6454 with g6453 | g6453
  · exact blk_6404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6504 with g6503 | g6503
  · exact blk_6454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6554 with g6553 | g6553
  · exact blk_6504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6604 with g6603 | g6603
  · exact blk_6554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6654 with g6653 | g6653
  · exact blk_6604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6704 with g6703 | g6703
  · exact blk_6654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6754 with g6753 | g6753
  · exact blk_6704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6804 with g6803 | g6803
  · exact blk_6754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6854 with g6853 | g6853
  · exact blk_6804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6904 with g6903 | g6903
  · exact blk_6854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6954 with g6953 | g6953
  · exact blk_6904 k (by omega) (by omega) he
  exact blk_6954 k (by omega) (by omega) he

private theorem grp_7004 (k : ℕ) (hlo : 7004 ≤ k) (hhi : k ≤ 8000) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 7054 with g7053 | g7053
  · exact blk_7004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7104 with g7103 | g7103
  · exact blk_7054 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7154 with g7153 | g7153
  · exact blk_7104 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7204 with g7203 | g7203
  · exact blk_7154 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7254 with g7253 | g7253
  · exact blk_7204 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7304 with g7303 | g7303
  · exact blk_7254 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7354 with g7353 | g7353
  · exact blk_7304 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7404 with g7403 | g7403
  · exact blk_7354 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7454 with g7453 | g7453
  · exact blk_7404 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7504 with g7503 | g7503
  · exact blk_7454 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7554 with g7553 | g7553
  · exact blk_7504 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7604 with g7603 | g7603
  · exact blk_7554 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7654 with g7653 | g7653
  · exact blk_7604 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7704 with g7703 | g7703
  · exact blk_7654 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7754 with g7753 | g7753
  · exact blk_7704 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7804 with g7803 | g7803
  · exact blk_7754 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7854 with g7853 | g7853
  · exact blk_7804 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7904 with g7903 | g7903
  · exact blk_7854 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7954 with g7953 | g7953
  · exact blk_7904 k (by omega) (by omega) he
  exact blk_7954 k (by omega) (by omega) he

private theorem gold (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 8000) (he : Even k) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q := by
  rcases Nat.lt_or_ge k 1004 with g1003 | g1003
  · exact grp_4 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 2004 with g2003 | g2003
  · exact grp_1004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 3004 with g3003 | g3003
  · exact grp_2004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 4004 with g4003 | g4003
  · exact grp_3004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 5004 with g5003 | g5003
  · exact grp_4004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 6004 with g6003 | g6003
  · exact grp_5004 k (by omega) (by omega) he
  rcases Nat.lt_or_ge k 7004 with g7003 | g7003
  · exact grp_6004 k (by omega) (by omega) he
  exact grp_7004 k (by omega) (by omega) he

/-- The finite range `k ≤ 8000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 8000 → 4 ≤ k → Even k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q

/-- The open range `k > 8000`. -/
def H2 : Prop :=
  ∀ k : ℕ, 8000 < k → 4 ≤ k → Even k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q

theorem H1_holds : H1 := fun k hle h4 he => gold k h4 hle he

theorem main : H1 → H2 → OMA.R_OeisA110475_conjecture_R3.H1 := by
  intro h1 h2 k h4 he
  by_cases hle : k ≤ 8000
  · exact h1 k hle h4 he
  · exact h2 k (by omega) h4 he

end OMA.R_OeisA110475_conjecture_R3_H1_R1
