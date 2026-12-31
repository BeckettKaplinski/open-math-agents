import OMAReductions.R_oeis_a282972_R1_H3_R1
import Mathlib

/-!
Threshold split of `oeis-a282972.R1.H3.R1.H4` at `n = 7000`.

`H1` is the finite range `n ≤ 7000`, proved below as `H1_holds` with an explicit representation
for every `¬ 4 ∣ n` up to `7000`; the remaining inputs contradict a hypothesis (a fourth-power
divisor or a square). `H2` is the open range `n > 7000`.
-/

namespace OMA.R_oeis_a282972_R1_H3_R1_H4_R1

private theorem blk_1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 50)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 0, 1, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 1, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 3, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 3, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 3, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 4, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 5, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 5, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 5, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 5, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 5, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 7, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 7, by norm_num, by norm_num⟩

private theorem blk_51 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 7, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 7, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 7, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 6, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 7, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 8, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 7, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 9, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 9, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 9, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 7, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_101 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 1, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 11, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 11, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 11, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 2, 10, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 12, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 11, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 10, by norm_num, by norm_num⟩

private theorem blk_151 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 5, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 12, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 12, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 11, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 13, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 10, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 13, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 12, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 13, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_201 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 4, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 11, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 8, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 13, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 14, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 15, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 15, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 15, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 6, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 15, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 15, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 11, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 15, by norm_num, by norm_num⟩

private theorem blk_251 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 11, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 6, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 16, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 13, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 3, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 16, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 13, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 17, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 17, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_301 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨157, by decide, 0, 1, 12, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 17, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 17, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 2, 16, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 17, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 14, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 17, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 16, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 7, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 10, by norm_num, by norm_num⟩

private theorem blk_351 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 5, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 16, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 2, 19, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 3, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 15, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 19, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 12, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 19, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 15, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 15, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 17, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 15, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 19, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 18, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_401 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 18, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 17, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 20, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 3, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 17, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 6, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 21, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 21, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 21, by norm_num, by norm_num⟩

private theorem blk_451 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 21, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 19, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 3, 1, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 12, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 12, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 3, 1, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 21, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 21, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 19, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_501 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 1, 4, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 21, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 21, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 17, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 20, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 21, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 23, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 10, by norm_num, by norm_num⟩

private theorem blk_551 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 15, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 4, 3, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 23, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 19, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 21, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 14, 19, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 24, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 24, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 20, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 21, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_601 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 5, 24, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 22, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 23, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 16, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 2, 22, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 1, 22, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 25, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 18, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 25, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 21, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 4, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 25, by norm_num, by norm_num⟩

private theorem blk_651 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 22, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 2, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 21, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 13, 22, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 17, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 25, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_701 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 5, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 17, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 22, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 4, 13, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 18, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 9, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 19, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 27, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 26, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 10, by norm_num, by norm_num⟩

private theorem blk_751 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 1, 5, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 27, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 20, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 27, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 12, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 27, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 28, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 22, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 26, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_801 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 15, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 26, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 2, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 23, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 25, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 27, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 3, 5, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 28, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 16, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 29, by norm_num, by norm_num⟩

private theorem blk_851 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 23, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 29, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 15, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 6, 20, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 2, 1, 29, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 3, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 27, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 28, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 29, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 8, 16, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 27, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_901 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 29, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 25, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 20, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 7, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 30, by norm_num, by norm_num⟩

private theorem blk_951 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 1000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 5, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 27, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 31, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 26, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 31, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 19, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 31, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 12, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 2, 31, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 2, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 24, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 30, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 30, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 13, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 5, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 32, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 14, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 3, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 31, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 12, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 32, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 32, by norm_num, by norm_num⟩

private theorem blk_1051 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 21, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 8, 15, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 30, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 3, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 20, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 21, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 13, 30, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 5, 10, 19, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 9, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1101 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 10, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 33, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 33, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 22, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 1, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 2, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 26, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 27, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 31, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 18, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 32, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 14, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 30, by norm_num, by norm_num⟩

private theorem blk_1151 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 5, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 33, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 18, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 18, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 1, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 33, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 32, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 32, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 27, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1201 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 24, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 5, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 27, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 16, 31, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 34, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 35, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 35, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 32, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 35, by norm_num, by norm_num⟩

private theorem blk_1251 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 25, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 32, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 18, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 34, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 15, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨290, by decide, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 35, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1301 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 25, 26, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 26, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 9, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 36, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 32, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 4, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 35, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 23, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 6, 36, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨202, by decide, 0, 2, 23, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 30, by norm_num, by norm_num⟩

private theorem blk_1351 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 15, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 27, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 27, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 32, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 4, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 10, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 37, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 37, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 6, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1401 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 4, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 31, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 37, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 28, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 33, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 33, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 35, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 18, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 35, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 30, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 15, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 28, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 14, 35, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 3, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 6, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 37, by norm_num, by norm_num⟩

private theorem blk_1451 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 19, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 27, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 29, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 16, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 2, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 37, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1501 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 3, 6, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 3, 3, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 21, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 35, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 34, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 38, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 39, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 26, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 5, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 19, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 8, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 19, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 39, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 35, by norm_num, by norm_num⟩

private theorem blk_1551 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 1, 5, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 32, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 32, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 39, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 2, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 38, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 30, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 26, 15, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 2, 38, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 23, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 17, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 10, 17, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 5, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 37, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 34, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 31, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1601 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 39, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 40, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 38, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 40, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 30, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 27, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 5, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 4, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 36, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 31, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 39, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 40, by norm_num, by norm_num⟩

private theorem blk_1651 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 9, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 2, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 37, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 7, 32, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 32, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 9, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 2, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 8, 29, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 18, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 25, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 37, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1701 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 1, 10, 40, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 6, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 2, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 40, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 22, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 21, 36, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 17, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 38, by norm_num, by norm_num⟩

private theorem blk_1751 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 1, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 32, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 35, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 22, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 40, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 16, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 41, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 26, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 40, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 41, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1801 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 24, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 2, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 19, 38, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 34, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 24, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 23, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 10, 23, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 13, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 32, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 37, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 42, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 42, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 43, by norm_num, by norm_num⟩

private theorem blk_1851 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 22, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 13, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 39, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 40, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 11, 18, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_1901 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 26, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 26, 35, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 3, 3, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 17, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 12, 42, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 13, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 26, 35, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 3, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 31, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 43, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 26, by norm_num, by norm_num⟩

private theorem blk_1951 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 2000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 1, 7, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 9, 30, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 35, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 16, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 21, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 38, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 15, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 8, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 30, 10, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 9, 34, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 5, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 42, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 18, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2001 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨122, by decide, 0, 4, 7, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 4, 7, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 35, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 29, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 45, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 17, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 14, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 45, by norm_num, by norm_num⟩

private theorem blk_2051 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 11, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 42, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 42, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 44, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 28, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 6, 45, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 5, 3, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 35, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 45, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 40, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 2, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 11, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2101 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 3, 16, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 2, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 32, 33, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 4, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 46, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 45, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 30, by norm_num, by norm_num⟩

private theorem blk_2151 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 25, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 28, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 42, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 44, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 45, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 8, 1, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 46, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 45, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 46, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 25, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2201 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 0, 8, 37, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 8, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 47, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 45, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 47, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 28, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 25, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 46, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 47, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 46, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 45, by norm_num, by norm_num⟩

private theorem blk_2251 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 21, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 33, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 37, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 26, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 16, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 25, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 42, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 44, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2301 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 2, 13, 46, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 11, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 48, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 4, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 47, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 2, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 10, by norm_num, by norm_num⟩

private theorem blk_2351 (n : ℕ) (hlo : 2351 ≤ n) (hhi : n ≤ 2400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 15, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 48, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 18, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 47, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 4, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 47, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 34, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 11, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 42, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 37, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 48, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 34, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2401 (n : ℕ) (hlo : 2401 ≤ n) (hhi : n ≤ 2450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 0, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 18, 42, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 49, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 37, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 34, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 47, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 6, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 40, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 10, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 6, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 49, by norm_num, by norm_num⟩

private theorem blk_2451 (n : ℕ) (hlo : 2451 ≤ n) (hhi : n ≤ 2500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 5, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 6, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 37, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 5, 1, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 32, 38, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 27, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 46, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 5, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 49, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 3, 10, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 22, 39, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 42, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 26, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 3, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2501 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 49, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 36, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 36, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 45, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 2, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 38, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 50, by norm_num, by norm_num⟩

private theorem blk_2551 (n : ℕ) (hlo : 2551 ≤ n) (hhi : n ≤ 2600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 5, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 46, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 19, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 7, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 14, 25, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 44, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 44, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 7, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2601 (n : ℕ) (hlo : 2601 ≤ n) (hhi : n ≤ 2650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 0, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 51, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 51, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 26, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 51, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 51, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 48, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 5, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 28, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 21, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 30, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 51, by norm_num, by norm_num⟩

private theorem blk_2651 (n : ℕ) (hlo : 2651 ≤ n) (hhi : n ≤ 2700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 5, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 51, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 4, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 51, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 50, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 13, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 51, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 34, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 7, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 10, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 13, 50, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 3, 2, 51, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 7, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 49, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 49, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2701 (n : ℕ) (hlo : 2701 ≤ n) (hhi : n ≤ 2750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 10, 51, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 3, 36, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 3, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 52, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 51, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 50, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 49, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 22, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 2, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 39, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 50, by norm_num, by norm_num⟩

private theorem blk_2751 (n : ℕ) (hlo : 2751 ≤ n) (hhi : n ≤ 2800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 5, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 45, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 50, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 30, 31, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 46, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 10, 13, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 13, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 35, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 44, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 2, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 9, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 52, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 50, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 6, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 49, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2801 (n : ℕ) (hlo : 2801 ≤ n) (hhi : n ≤ 2850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 20, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 52, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 15, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 33, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 40, by norm_num, by norm_num⟩

private theorem blk_2851 (n : ℕ) (hlo : 2851 ≤ n) (hhi : n ≤ 2900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 15, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 49, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 6, 49, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 9, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 19, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 3, 42, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 11, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 22, 49, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 44, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 12, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_2901 (n : ℕ) (hlo : 2901 ≤ n) (hhi : n ≤ 2950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 1, 14, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 6, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 53, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 3, 1, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 16, 49, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 14, 31, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 14, 31, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 37, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 4, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 50, by norm_num, by norm_num⟩

private theorem blk_2951 (n : ℕ) (hlo : 2951 ≤ n) (hhi : n ≤ 3000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 15, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 46, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 46, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 5, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 40, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 29, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 41, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 10, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 27, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 50, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 31, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 44, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3001 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 20, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 20, 51, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 53, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 3, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 4, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 4, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 2, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 3, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 11, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 2, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 15, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 55, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 55, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 38, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 55, by norm_num, by norm_num⟩

private theorem blk_3051 (n : ℕ) (hlo : 3051 ≤ n) (hhi : n ≤ 3100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 11, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 6, 46, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 2, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 5, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 40, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 37, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 53, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 6, 51, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 7, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 6, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 16, 53, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 14, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 34, 44, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 53, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3101 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 2, 13, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 17, 14, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 7, 1, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 54, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 40, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 39, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 51, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 56, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 30, by norm_num, by norm_num⟩

private theorem blk_3151 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 15, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 56, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 15, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 56, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 1, 56, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 11, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 24, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 45, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 23, 46, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 7, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 6, 23, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 55, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 34, 45, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 34, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3201 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 54, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 34, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 51, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 50, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 27, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 15, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 56, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 30, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 10, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 57, by norm_num, by norm_num⟩

private theorem blk_3251 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 4, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 57, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 57, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 24, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 13, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 21, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 32, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 54, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 54, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 3, 1, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 57, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 33, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 53, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3301 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 30, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 30, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 19, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 56, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 55, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 20, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 4, 37, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 39, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 36, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 11, 42, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 14, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 41, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 8, 41, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 30, by norm_num, by norm_num⟩

private theorem blk_3351 (n : ℕ) (hlo : 3351 ≤ n) (hhi : n ≤ 3400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 35, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 13, 34, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 52, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 54, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 21, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 5, 15, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 56, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 37, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 4, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 41, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3401 (n : ℕ) (hlo : 3401 ≤ n) (hhi : n ≤ 3450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 20, 51, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 2, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 4, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 3, 18, 10, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 43, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 52, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 42, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 43, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 40, by norm_num, by norm_num⟩

private theorem blk_3451 (n : ℕ) (hlo : 3451 ≤ n) (hhi : n ≤ 3500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 0, 5, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 2, 2, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 44, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 39, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 12, 45, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 38, 45, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 18, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 4, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 31, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 41, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 59, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3501 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 30, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 30, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 11, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 59, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 55, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 30, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 3, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 59, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 52, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 6, 59, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 3, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 40, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 32, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 58, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 22, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 5, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 54, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 7, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 45, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 13, 58, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 15, 25, by norm_num, by norm_num⟩

private theorem blk_3551 (n : ℕ) (hlo : 3551 ≤ n) (hhi : n ≤ 3600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 1, 15, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 55, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 59, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 22, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 59, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 54, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 58, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 43, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 28, 53, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 10, 14, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 59, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3601 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 42, 43, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 49, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 42, 10, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 22, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 60, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 57, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 59, by norm_num, by norm_num⟩

private theorem blk_3651 (n : ℕ) (hlo : 3651 ≤ n) (hhi : n ≤ 3700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 25, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 58, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 34, 50, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 2, 7, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 1, 2, 58, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 55, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 1, 4, 34, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 48, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 14, 59, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 3, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 60, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 28, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 4, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 14, 59, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3701 (n : ℕ) (hlo : 3701 ≤ n) (hhi : n ≤ 3750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 26, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 10, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 24, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 56, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 43, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 9, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 7, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 6, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 38, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 50, by norm_num, by norm_num⟩

private theorem blk_3751 (n : ℕ) (hlo : 3751 ≤ n) (hhi : n ≤ 3800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 25, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 55, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 61, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 1, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 60, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 20, 58, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 15, 29, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 15, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 61, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 4, 58, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 61, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 56, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 42, 45, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 33, 52, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3801 (n : ℕ) (hlo : 3801 ≤ n) (hhi : n ≤ 3850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨122, by decide, 0, 4, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 59, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 28, 55, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 26, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 36, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 36, 35, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 61, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 3, 38, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 15, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 25, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 61, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 61, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 60, by norm_num, by norm_num⟩

private theorem blk_3851 (n : ℕ) (hlo : 3851 ≤ n) (hhi : n ≤ 3900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 25, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 57, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 41, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 59, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 22, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 57, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_3901 (n : ℕ) (hlo : 3901 ≤ n) (hhi : n ≤ 3950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 0, 10, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 10, 51, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 3, 11, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 40, 48, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 62, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 34, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 12, 13, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 52, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 61, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 62, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 14, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 20, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 60, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 62, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 59, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 18, by norm_num, by norm_num⟩

private theorem blk_3951 (n : ℕ) (hlo : 3951 ≤ n) (hhi : n ≤ 4000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨74, by decide, 1, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 1, 4, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 19, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 46, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 63, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 2, 62, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 58, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 9, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 63, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 6, 62, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 2, 1, 63, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 3, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4001 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 40, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 40, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 12, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 61, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 43, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 10, 55, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 13, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 30, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 60, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 44, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 63, by norm_num, by norm_num⟩

private theorem blk_4051 (n : ℕ) (hlo : 4051 ≤ n) (hhi : n ≤ 4100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 45, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 44, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 45, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 18, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 17, 34, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 1, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 29, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 52, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 34, 42, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 55, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 1, 2, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4101 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 1, 2, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 11, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 43, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 22, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 7, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 55, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 59, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 51, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 60, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 62, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 62, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 54, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 0, 1, 49, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 64, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 10, by norm_num, by norm_num⟩

private theorem blk_4151 (n : ℕ) (hlo : 4151 ≤ n) (hhi : n ≤ 4200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 45, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 43, 48, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 48, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 59, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 46, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 61, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 63, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨202, by decide, 1, 2, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 37, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 6, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 64, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 4, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4201 (n : ℕ) (hlo : 4201 ≤ n) (hhi : n ≤ 4250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 40, 51, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 62, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 34, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 5, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 35, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 64, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 15, 36, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 45, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 65, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 1, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 65, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 7, 60, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 4, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 10, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 65, by norm_num, by norm_num⟩

private theorem blk_4251 (n : ℕ) (hlo : 4251 ≤ n) (hhi : n ≤ 4300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 38, 53, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 5, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 41, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 64, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 54, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 2, 1, 5, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 13, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 65, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 7, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 41, 51, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 65, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 61, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4301 (n : ℕ) (hlo : 4301 ≤ n) (hhi : n ≤ 4350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 30, 50, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 57, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 40, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 18, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 14, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 44, 21, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 44, 21, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 14, 62, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 21, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 17, 24, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 6, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 65, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 43, 50, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 50, by norm_num, by norm_num⟩

private theorem blk_4351 (n : ℕ) (hlo : 4351 ≤ n) (hhi : n ≤ 4400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨74, by decide, 1, 5, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 65, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 40, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 65, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 52, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 26, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 21, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 32, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 6, 1, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 65, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 1, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 61, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 13, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4401 (n : ℕ) (hlo : 4401 ≤ n) (hhi : n ≤ 4450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 24, 57, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 64, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 26, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 9, 58, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 47, 47, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 66, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 13, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 66, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 18, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 65, by norm_num, by norm_num⟩

private theorem blk_4451 (n : ℕ) (hlo : 4451 ≤ n) (hhi : n ≤ 4500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 41, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 64, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 8, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 14, 50, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 12, 55, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 12, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 62, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 62, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 66, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4501 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 0, 13, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 37, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 47, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 46, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 67, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 30, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 7, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 46, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 45, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 50, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 65, by norm_num, by norm_num⟩

private theorem blk_4551 (n : ℕ) (hlo : 4551 ≤ n) (hhi : n ≤ 4600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 1, 5, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 48, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 66, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 66, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 4, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 38, 41, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 8, 49, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 8, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 66, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 54, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 3, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 28, 55, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4601 (n : ℕ) (hlo : 4601 ≤ n) (hhi : n ≤ 4650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 26, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 26, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 30, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 67, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 57, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 30, 61, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 3, 1, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 51, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 20, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 5, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 68, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 59, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 58, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 66, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 67, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 68, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 68, by norm_num, by norm_num⟩

private theorem blk_4651 (n : ℕ) (hlo : 4651 ≤ n) (hhi : n ≤ 4700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 9, 60, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 6, 68, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 65, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 9, 60, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 21, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 16, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 66, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 61, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 14, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 5, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 60, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 38, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 63, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4701 (n : ℕ) (hlo : 4701 ≤ n) (hhi : n ≤ 4750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 2, 14, 67, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 19, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 22, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 11, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 34, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 31, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 45, 52, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 45, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 18, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 16, 65, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 47, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 68, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 64, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 64, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 50, by norm_num, by norm_num⟩

private theorem blk_4751 (n : ℕ) (hlo : 4751 ≤ n) (hhi : n ≤ 4800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 15, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 65, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 14, 47, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 23, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 23, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 26, 64, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 59, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 34, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 7, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 42, 55, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 26, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 68, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 20, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 51, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4801 (n : ℕ) (hlo : 4801 ≤ n) (hhi : n ≤ 4850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 24, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 49, 49, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 10, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 67, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 67, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 5, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 64, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 18, 67, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 2, 5, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 15, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 18, 25, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 20, 29, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 69, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 10, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 67, by norm_num, by norm_num⟩

private theorem blk_4851 (n : ℕ) (hlo : 4851 ≤ n) (hhi : n ≤ 4900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 21, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 37, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 32, 53, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 68, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 46, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 18, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 55, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 61, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 66, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 5, 31, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 5, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 20, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 34, 61, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 42, 37, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 28, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_4901 (n : ℕ) (hlo : 4901 ≤ n) (hhi : n ≤ 4950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 64, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 68, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 69, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 36, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 70, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨290, by decide, 0, 4, 17, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 45, 54, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 62, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 6, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 70, by norm_num, by norm_num⟩

private theorem blk_4951 (n : ℕ) (hlo : 4951 ≤ n) (hhi : n ≤ 5000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 65, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 69, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 54, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 68, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 5, 70, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 3, 5, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 60, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 67, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 12, 9, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 35, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 22, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 36, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 30, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5001 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 16, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 18, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 28, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 42, 57, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 30, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 63, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 20, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 70, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 7, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 50, 6, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 2, 9, 63, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 3, 1, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 71, by norm_num, by norm_num⟩

private theorem blk_5051 (n : ℕ) (hlo : 5051 ≤ n) (hhi : n ≤ 5100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 35, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 17, 36, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 4, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 70, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 13, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 68, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 59, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 44, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 44, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 18, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 38, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5101 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 50, 51, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 68, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 50, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 3, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 48, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 67, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 71, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 41, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 8, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 46, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 15, 47, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 15, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 18, 67, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 32, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 71, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 2, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 9, 64, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 70, by norm_num, by norm_num⟩

private theorem blk_5151 (n : ℕ) (hlo : 5151 ≤ n) (hhi : n ≤ 5200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 64, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 11, 60, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 25, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 16, 43, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 28, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 26, 67, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 31, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 70, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 66, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 71, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5201 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n ≤ 5250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 4, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 50, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 45, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 14, 11, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 5, 36, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 55, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 40, 45, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 40, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 6, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 47, 55, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 69, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 5, 14, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 5, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 68, by norm_num, by norm_num⟩

private theorem blk_5251 (n : ℕ) (hlo : 5251 ≤ n) (hhi : n ≤ 5300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 39, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 32, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 50, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 12, 19, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 70, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 46, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 34, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 19, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 10, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 69, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 23, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5301 (n : ℕ) (hlo : 5301 ≤ n) (hhi : n ≤ 5350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 0, 3, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 72, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 64, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 50, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 65, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 47, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 22, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 6, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 23, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 2, 73, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 9, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨202, by decide, 1, 4, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 70, by norm_num, by norm_num⟩

private theorem blk_5351 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 15, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 73, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 9, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 4, 73, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 35, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 73, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 14, 53, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 42, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 24, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 65, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 3, 63, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 3, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 5, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 10, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 51, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5401 (n : ℕ) (hlo : 5401 ≤ n) (hhi : n ≤ 5450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 6, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 30, 67, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 58, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 73, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 38, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 59, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 14, 18, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 19, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 19, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 15, 50, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 49, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 15, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 71, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 72, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 41, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 73, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 43, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 73, by norm_num, by norm_num⟩

private theorem blk_5451 (n : ℕ) (hlo : 5451 ≤ n) (hhi : n ≤ 5500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨122, by decide, 0, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 26, 69, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 3, 66, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 3, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 47, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 33, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 43, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 68, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 1, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 38, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 58, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 9, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 73, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 6, 33, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 38, 51, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 4, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 14, 20, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 73, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5501 (n : ℕ) (hlo : 5501 ≤ n) (hhi : n ≤ 5550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 5, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 40, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 33, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 5, 72, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 32, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 51, 54, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 51, 54, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 17, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 72, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 10, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 51, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 62, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 49, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 49, 56, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 72, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 70, by norm_num, by norm_num⟩

private theorem blk_5551 (n : ℕ) (hlo : 5551 ≤ n) (hhi : n ≤ 5600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 1, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 48, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 74, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 38, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 69, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 44, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 2, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 47, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 66, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 66, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 3, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 56, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 47, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 74, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 37, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 74, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 74, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5601 (n : ℕ) (hlo : 5601 ≤ n) (hhi : n ≤ 5650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 40, 49, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 25, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 10, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 10, 47, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 2, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 12, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 66, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 7, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 75, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 50, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 75, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 50, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨290, by decide, 0, 2, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 75, by norm_num, by norm_num⟩

private theorem blk_5651 (n : ℕ) (hlo : 5651 ≤ n) (hhi : n ≤ 5700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 29, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 37, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 44, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 75, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 62, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 3, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 38, 65, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 54, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 9, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 71, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 28, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 51, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 73, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 43, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 62, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 6, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5701 (n : ℕ) (hlo : 5701 ≤ n) (hhi : n ≤ 5750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 15, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 49, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 1, 10, 48, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 75, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 26, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 35, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 75, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 20, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 42, 63, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 15, 53, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 15, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 51, 56, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 51, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 75, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 50, 57, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 70, by norm_num, by norm_num⟩

private theorem blk_5751 (n : ℕ) (hlo : 5751 ≤ n) (hhi : n ≤ 5800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 1, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 75, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 52, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 29, 70, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 21, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 10, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 73, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 5, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 6, 11, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 22, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 23, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 9, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 28, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 75, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 6, 73, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 65, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5801 (n : ℕ) (hlo : 5801 ≤ n) (hhi : n ≤ 5850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 5, 76, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 1, 76, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 38, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 72, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 76, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 76, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 2, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 14, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 3, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 25, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 5, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 48, 35, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 53, 55, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 38, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 13, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 16, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 53, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 2, 1, 40, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 10, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 13, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 35, 68, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 75, by norm_num, by norm_num⟩

private theorem blk_5851 (n : ℕ) (hlo : 5851 ≤ n) (hhi : n ≤ 5900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 39, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 19, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 38, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 73, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 41, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨290, by decide, 0, 4, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 45, 62, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 45, 62, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 5, 5, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 8, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 26, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 51, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 45, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 15, 6, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 15, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 65, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 76, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 13, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 76, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_5901 (n : ℕ) (hlo : 5901 ≤ n) (hhi : n ≤ 5950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 50, 30, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 21, 13, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 21, 13, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 41, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 1, 6, 16, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 41, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 75, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 74, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 61, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 32, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 2, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 21, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 53, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 53, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 77, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 5, 75, by norm_num, by norm_num⟩

private theorem blk_5951 (n : ℕ) (hlo : 5951 ≤ n) (hhi : n ≤ 6000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨13, by decide, 1, 5, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 52, 57, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 77, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 2, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 23, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 4, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 2, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 2, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 14, 76, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 58, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 1, 3, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 18, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 50, 59, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 2, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 7, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 6, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 70, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 33, 70, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 3, 1, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 63, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 46, 42, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 9, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6001 (n : ℕ) (hlo : 6001 ≤ n) (hhi : n ≤ 6050)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 15, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 31, 71, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 9, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 74, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 15, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 6, 19, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 6, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 7, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 8, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 33, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 75, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 77, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 6, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 9, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 34, 61, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 5, 72, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 10, 71, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 8, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 29, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 10, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 18, 53, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 77, by norm_num, by norm_num⟩

private theorem blk_6051 (n : ℕ) (hlo : 6051 ≤ n) (hhi : n ≤ 6100)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 19, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 47, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 53, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 11, 67, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 11, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 75, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 38, 68, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 18, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 13, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 2, 10, 69, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 10, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 7, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 44, 47, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 51, 59, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 51, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 40, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 1, 78, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6101 (n : ℕ) (hlo : 6101 ≤ n) (hhi : n ≤ 6150)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 25, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 8, 37, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 15, 16, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 4, 78, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 78, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 45, 64, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 49, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 49, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 77, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 5, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 5, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 9, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 76, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 12, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 14, 77, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 3, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 72, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 70, by norm_num, by norm_num⟩

private theorem blk_6151 (n : ℕ) (hlo : 6151 ≤ n) (hhi : n ≤ 6200)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 25, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 8, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 77, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 7, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 78, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 49, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 44, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 46, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 45, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 4, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 29, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 53, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 0, 4, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 47, 63, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 6, 23, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 77, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 56, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 13, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 2, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 30, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 23, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 24, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 53, 24, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 53, 24, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6201 (n : ℕ) (hlo : 6201 ≤ n) (hhi : n ≤ 6250)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 24, 75, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 78, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 5, 66, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 5, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 20, 47, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 3, 60, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 46, 64, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 19, 39, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 19, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 50, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 50, 61, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 3, 3, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 40, 55, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 76, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 73, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 46, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 4, 61, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 16, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 9, 72, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 72, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 17, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 79, by norm_num, by norm_num⟩

private theorem blk_6251 (n : ℕ) (hlo : 6251 ≤ n) (hhi : n ≤ 6300)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 1, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 17, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 22, 76, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 70, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 37, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 23, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 55, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 15, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 66, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 31, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 34, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 39, 69, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 17, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 10, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 30, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 35, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 22, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 22, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6301 (n : ℕ) (hlo : 6301 ≤ n) (hhi : n ≤ 6350)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 26, 75, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 18, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 7, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 68, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 3, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 78, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 78, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 11, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 79, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 68, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 74, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 78, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 3, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 14, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 39, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 15, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 77, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 44, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 29, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 43, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 10, 79, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 7, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 79, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 46, 46, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 25, 10, by norm_num, by norm_num⟩

private theorem blk_6351 (n : ℕ) (hlo : 6351 ≤ n) (hhi : n ≤ 6400)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 1, 25, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 75, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 19, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 20, 34, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 21, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 40, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 79, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 0, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨1741, by decide, 1, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 9, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 8, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 21, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 17, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 18, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 55, 18, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 2, 79, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 20, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 45, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 9, 73, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 9, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 12, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 55, 58, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 78, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 3, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 71, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 72, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 54, 59, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 1, 79, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6401 (n : ℕ) (hlo : 6401 ≤ n) (hhi : n ≤ 6450)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 2, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 39, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 80, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 22, 77, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 5, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 12, 39, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 13, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 80, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 22, 77, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 5, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 25, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨202, by decide, 0, 2, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 47, 65, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 79, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 47, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 10, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 41, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 34, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 23, 34, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 80, by norm_num, by norm_num⟩

private theorem blk_6451 (n : ℕ) (hlo : 6451 ≤ n) (hhi : n ≤ 6500)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 45, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 26, 76, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 0, 3, 71, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 3, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 48, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 17, 52, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 21, 27, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 21, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 14, 37, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 15, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 50, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 50, 63, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 3, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 43, 68, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 14, 78, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 22, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 9, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 80, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 34, 73, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 39, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 18, 57, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 21, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 6, 29, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 0, 5, 38, by norm_num, by norm_num⟩
  · exact ⟨202, by decide, 1, 5, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 57, 57, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 71, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6501 (n : ℕ) (hlo : 6501 ≤ n) (hhi : n ≤ 6550)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 1, 10, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 2, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 57, 2, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 24, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 55, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 54, 26, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 58, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 58, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 4, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 45, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 23, 35, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 3, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 53, 30, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 53, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 80, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 54, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 19, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 48, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 79, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 48, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 15, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 32, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 32, 67, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 1, 14, 38, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 19, 43, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 19, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 12, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 31, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 7, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 52, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 50, by norm_num, by norm_num⟩

private theorem blk_6551 (n : ℕ) (hlo : 6551 ≤ n) (hhi : n ≤ 6600)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 45, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 37, 72, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, 1, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 3, 9, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 42, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 49, 42, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 13, 80, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 37, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨122, by decide, 1, 2, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 7, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 41, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 29, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 29, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨74, by decide, 0, 8, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 81, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 3, 54, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 70, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 13, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 4, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 4, 81, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 10, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 57, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6601 (n : ℕ) (hlo : 6601 ≤ n) (hhi : n ≤ 6650)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨10, by decide, 0, 2, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 79, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 7, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 15, 66, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 15, 66, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 28, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 54, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 43, 54, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 29, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 29, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 11, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 26, 77, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 2, 15, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 19, 43, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 49, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 47, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 10, 73, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 49, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 6, 81, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 80, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 19, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 54, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 54, 61, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 5, 7, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 9, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 14, 64, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 38, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 51, 38, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 32, 75, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 80, by norm_num, by norm_num⟩

private theorem blk_6651 (n : ℕ) (hlo : 6651 ≤ n) (hhi : n ≤ 6700)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 19, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 53, 62, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 7, 26, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 7, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 4, 79, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 27, 77, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 17, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 81, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 67, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 34, 66, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 26, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 9, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 52, 63, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 52, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 35, 65, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 30, 76, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 3, 81, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 3, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 26, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 11, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 3, 18, 58, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 74, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 11, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 17, 80, by norm_num, by norm_num⟩
  · exact ⟨290, by decide, 0, 1, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 15, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 16, 58, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 14, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 57, 14, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 37, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6701 (n : ℕ) (hlo : 6701 ≤ n) (hhi : n ≤ 6750)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 0, 35, 74, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 35, 74, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 5, 7, 10, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 12, 81, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 3, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 37, 63, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 25, 78, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 25, 78, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 3, 1, 49, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 28, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 33, 75, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 35, 74, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 19, 45, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 19, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 4, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 41, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 20, 77, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 13, 81, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 7, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 3, 82, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 31, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 80, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨157, by decide, 0, 6, 33, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 3, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 12, 43, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 55, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 55, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 5, 82, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 82, by norm_num, by norm_num⟩

private theorem blk_6751 (n : ℕ) (hlo : 6751 ≤ n) (hhi : n ≤ 6800)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 16, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 45, 52, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 14, 81, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 19, 80, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 7, 56, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 39, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 50, 42, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 2, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 3, 11, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 12, 73, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 23, 79, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 5, 61, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 7, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 5, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 24, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 53, 63, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 27, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 34, 75, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 17, 55, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 17, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 16, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 15, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 73, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 8, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 5, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 45, 46, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 48, 67, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 48, 67, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 3, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 6, 82, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6801 (n : ℕ) (hlo : 6801 ≤ n) (hhi : n ≤ 6850)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 34, 67, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 33, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 9, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 78, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 19, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 32, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 32, 69, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 21, 77, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 27, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 82, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 3, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 16, 81, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 11, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 13, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 7, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 10, 65, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 51, 65, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 49, 45, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 30, 77, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 0, 1, 51, by norm_num, by norm_num⟩
  · exact ⟨4229, by decide, 1, 1, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 47, 68, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 23, 76, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 44, 70, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 2, 7, 82, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 3, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 21, 80, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 21, 80, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 41, 59, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 11, 82, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 0, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 1, 1, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 57, 60, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 17, 81, by norm_num, by norm_num⟩

private theorem blk_6851 (n : ℕ) (hlo : 6851 ≤ n) (hhi : n ≤ 6900)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨290, by decide, 0, 1, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 8, 82, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 3, 7, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 3, 5, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 56, 61, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 56, 61, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 45, 53, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 1, 14, 70, by norm_num, by norm_num⟩
  · exact ⟨122, by decide, 2, 1, 82, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 3, 17, 55, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 33, 76, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 25, 79, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 9, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 55, 62, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 55, 62, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 5, 9, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 1, 58, 12, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 13, 72, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 25, 75, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 46, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 7, 79, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 7, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 8, 79, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 8, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 51, 41, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 18, 81, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 9, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 9, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 0, 83, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 1, 83, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 1, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 2, 83, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 9, 78, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 9, 78, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2, by decide, 0, 2, 83, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 3, 83, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 13, 81, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem blk_6901 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 6950)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨1, by decide, 2, 18, 81, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 1, 83, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 1, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 4, 83, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 4, 83, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 3, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 2, 2, 83, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 21, 50, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 21, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 12, 71, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 5, 83, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 1, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 26, 79, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 47, 50, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 47, 50, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 36, 75, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 19, 81, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, 0, 1, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 6, 83, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 25, 26, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 25, 26, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 23, 80, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 23, 80, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 2, 1, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨4229, by decide, 0, 1, 52, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 27, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 27, 74, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨34, by decide, 0, 8, 69, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 7, 83, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 5, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 0, 2, 83, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 0, 1, 70, by norm_num, by norm_num⟩
  · exact ⟨2042, by decide, 1, 1, 70, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 14, 43, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 14, 43, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 43, 57, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 15, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 55, 30, by norm_num, by norm_num⟩

private theorem blk_6951 (n : ℕ) (hlo : 6951 ≤ n) (hhi : n ≤ 7000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 55, 30, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 8, 83, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 1, 8, 83, by norm_num, by norm_num⟩
  · exact ⟨74, by decide, 0, 9, 31, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 51, 66, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 0, 13, 69, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, 1, 13, 69, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 20, 81, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 59, 59, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 19, 79, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 0, 2, 1, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 11, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 11, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨13, by decide, 1, 22, 26, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 9, 83, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 59, 3, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1741, by decide, 0, 2, 3, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 5, 82, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 1, 5, 82, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 44, 71, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 17, 80, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 3, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 1, 16, 82, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 57, 22, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 57, 22, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨10, by decide, 0, 24, 35, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, 0, 11, 76, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 7, 83, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 10, 83, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 11, 62, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 1, 11, 62, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨26, by decide, 0, 2, 83, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, 0, 37, 75, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, 0, 13, 51, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1, by decide, 0, 39, 74, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 0, 59, 6, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, 1, 59, 6, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm

private theorem grp_1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 1000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 51 with g50 | g50
  · exact blk_1 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 101 with g100 | g100
  · exact blk_51 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 151 with g150 | g150
  · exact blk_101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 201 with g200 | g200
  · exact blk_151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 251 with g250 | g250
  · exact blk_201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 301 with g300 | g300
  · exact blk_251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 351 with g350 | g350
  · exact blk_301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 401 with g400 | g400
  · exact blk_351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 451 with g450 | g450
  · exact blk_401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 501 with g500 | g500
  · exact blk_451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 551 with g550 | g550
  · exact blk_501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 601 with g600 | g600
  · exact blk_551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 651 with g650 | g650
  · exact blk_601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 701 with g700 | g700
  · exact blk_651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 751 with g750 | g750
  · exact blk_701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 801 with g800 | g800
  · exact blk_751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 851 with g850 | g850
  · exact blk_801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 901 with g900 | g900
  · exact blk_851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 951 with g950 | g950
  · exact blk_901 n (by omega) (by omega) hm hs hc
  exact blk_951 n (by omega) (by omega) hm hs hc

private theorem grp_1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 2000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1051 with g1050 | g1050
  · exact blk_1001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1101 with g1100 | g1100
  · exact blk_1051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1151 with g1150 | g1150
  · exact blk_1101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1201 with g1200 | g1200
  · exact blk_1151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1251 with g1250 | g1250
  · exact blk_1201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1301 with g1300 | g1300
  · exact blk_1251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1351 with g1350 | g1350
  · exact blk_1301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1401 with g1400 | g1400
  · exact blk_1351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1451 with g1450 | g1450
  · exact blk_1401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1501 with g1500 | g1500
  · exact blk_1451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1551 with g1550 | g1550
  · exact blk_1501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1601 with g1600 | g1600
  · exact blk_1551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1651 with g1650 | g1650
  · exact blk_1601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1701 with g1700 | g1700
  · exact blk_1651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1751 with g1750 | g1750
  · exact blk_1701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1801 with g1800 | g1800
  · exact blk_1751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1851 with g1850 | g1850
  · exact blk_1801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1901 with g1900 | g1900
  · exact blk_1851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 1951 with g1950 | g1950
  · exact blk_1901 n (by omega) (by omega) hm hs hc
  exact blk_1951 n (by omega) (by omega) hm hs hc

private theorem grp_2001 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 3000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 2051 with g2050 | g2050
  · exact blk_2001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2101 with g2100 | g2100
  · exact blk_2051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2151 with g2150 | g2150
  · exact blk_2101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2201 with g2200 | g2200
  · exact blk_2151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2251 with g2250 | g2250
  · exact blk_2201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2301 with g2300 | g2300
  · exact blk_2251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2351 with g2350 | g2350
  · exact blk_2301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2401 with g2400 | g2400
  · exact blk_2351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2451 with g2450 | g2450
  · exact blk_2401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2501 with g2500 | g2500
  · exact blk_2451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2551 with g2550 | g2550
  · exact blk_2501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2601 with g2600 | g2600
  · exact blk_2551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2651 with g2650 | g2650
  · exact blk_2601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2701 with g2700 | g2700
  · exact blk_2651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2751 with g2750 | g2750
  · exact blk_2701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2801 with g2800 | g2800
  · exact blk_2751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2851 with g2850 | g2850
  · exact blk_2801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2901 with g2900 | g2900
  · exact blk_2851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2951 with g2950 | g2950
  · exact blk_2901 n (by omega) (by omega) hm hs hc
  exact blk_2951 n (by omega) (by omega) hm hs hc

private theorem grp_3001 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 4000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 3051 with g3050 | g3050
  · exact blk_3001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3101 with g3100 | g3100
  · exact blk_3051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3151 with g3150 | g3150
  · exact blk_3101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3201 with g3200 | g3200
  · exact blk_3151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3251 with g3250 | g3250
  · exact blk_3201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3301 with g3300 | g3300
  · exact blk_3251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3351 with g3350 | g3350
  · exact blk_3301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3401 with g3400 | g3400
  · exact blk_3351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3451 with g3450 | g3450
  · exact blk_3401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3501 with g3500 | g3500
  · exact blk_3451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3551 with g3550 | g3550
  · exact blk_3501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3601 with g3600 | g3600
  · exact blk_3551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3651 with g3650 | g3650
  · exact blk_3601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3701 with g3700 | g3700
  · exact blk_3651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3751 with g3750 | g3750
  · exact blk_3701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3801 with g3800 | g3800
  · exact blk_3751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3851 with g3850 | g3850
  · exact blk_3801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3901 with g3900 | g3900
  · exact blk_3851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3951 with g3950 | g3950
  · exact blk_3901 n (by omega) (by omega) hm hs hc
  exact blk_3951 n (by omega) (by omega) hm hs hc

private theorem grp_4001 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 5000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 4051 with g4050 | g4050
  · exact blk_4001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4101 with g4100 | g4100
  · exact blk_4051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4151 with g4150 | g4150
  · exact blk_4101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4201 with g4200 | g4200
  · exact blk_4151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4251 with g4250 | g4250
  · exact blk_4201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4301 with g4300 | g4300
  · exact blk_4251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4351 with g4350 | g4350
  · exact blk_4301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4401 with g4400 | g4400
  · exact blk_4351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4451 with g4450 | g4450
  · exact blk_4401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4501 with g4500 | g4500
  · exact blk_4451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4551 with g4550 | g4550
  · exact blk_4501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4601 with g4600 | g4600
  · exact blk_4551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4651 with g4650 | g4650
  · exact blk_4601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4701 with g4700 | g4700
  · exact blk_4651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4751 with g4750 | g4750
  · exact blk_4701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4801 with g4800 | g4800
  · exact blk_4751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4851 with g4850 | g4850
  · exact blk_4801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4901 with g4900 | g4900
  · exact blk_4851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4951 with g4950 | g4950
  · exact blk_4901 n (by omega) (by omega) hm hs hc
  exact blk_4951 n (by omega) (by omega) hm hs hc

private theorem grp_5001 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 6000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 5051 with g5050 | g5050
  · exact blk_5001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5101 with g5100 | g5100
  · exact blk_5051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5151 with g5150 | g5150
  · exact blk_5101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5201 with g5200 | g5200
  · exact blk_5151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5251 with g5250 | g5250
  · exact blk_5201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5301 with g5300 | g5300
  · exact blk_5251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5351 with g5350 | g5350
  · exact blk_5301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5401 with g5400 | g5400
  · exact blk_5351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5451 with g5450 | g5450
  · exact blk_5401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5501 with g5500 | g5500
  · exact blk_5451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5551 with g5550 | g5550
  · exact blk_5501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5601 with g5600 | g5600
  · exact blk_5551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5651 with g5650 | g5650
  · exact blk_5601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5701 with g5700 | g5700
  · exact blk_5651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5751 with g5750 | g5750
  · exact blk_5701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5801 with g5800 | g5800
  · exact blk_5751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5851 with g5850 | g5850
  · exact blk_5801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5901 with g5900 | g5900
  · exact blk_5851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5951 with g5950 | g5950
  · exact blk_5901 n (by omega) (by omega) hm hs hc
  exact blk_5951 n (by omega) (by omega) hm hs hc

private theorem grp_6001 (n : ℕ) (hlo : 6001 ≤ n) (hhi : n ≤ 7000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 6051 with g6050 | g6050
  · exact blk_6001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6101 with g6100 | g6100
  · exact blk_6051 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6151 with g6150 | g6150
  · exact blk_6101 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6201 with g6200 | g6200
  · exact blk_6151 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6251 with g6250 | g6250
  · exact blk_6201 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6301 with g6300 | g6300
  · exact blk_6251 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6351 with g6350 | g6350
  · exact blk_6301 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6401 with g6400 | g6400
  · exact blk_6351 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6451 with g6450 | g6450
  · exact blk_6401 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6501 with g6500 | g6500
  · exact blk_6451 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6551 with g6550 | g6550
  · exact blk_6501 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6601 with g6600 | g6600
  · exact blk_6551 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6651 with g6650 | g6650
  · exact blk_6601 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6701 with g6700 | g6700
  · exact blk_6651 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6751 with g6750 | g6750
  · exact blk_6701 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6801 with g6800 | g6800
  · exact blk_6751 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6851 with g6850 | g6850
  · exact blk_6801 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6901 with g6900 | g6900
  · exact blk_6851 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6951 with g6950 | g6950
  · exact blk_6901 n (by omega) (by omega) hm hs hc
  exact blk_6951 n (by omega) (by omega) hm hs hc

private theorem small (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 7000)
    (hm : ¬ 4 ∣ n) (hs : ¬ IsSquare n) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1001 with g1000 | g1000
  · exact grp_1 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 2001 with g2000 | g2000
  · exact grp_1001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 3001 with g3000 | g3000
  · exact grp_2001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 4001 with g4000 | g4000
  · exact grp_3001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 5001 with g5000 | g5000
  · exact grp_4001 n (by omega) (by omega) hm hs hc
  rcases Nat.lt_or_ge n 6001 with g6000 | g6000
  · exact grp_5001 n (by omega) (by omega) hm hs hc
  exact grp_6001 n (by omega) (by omega) hm hs hc

/-- The finite range `n ≤ 7000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 7000 → 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n

/-- The open range `n > 7000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7000 < n → 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=n

theorem H1_holds : H1 := fun n hle hn hm hs hc => small n hn hle hm hs hc

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H3_R1.H4 := by
  intro h1 h2 n hn hm hs hc
  by_cases hle : n ≤ 7000
  · exact h1 n hle hn hm hs hc
  · exact h2 n (by omega) hn hm hs hc

end OMA.R_oeis_a282972_R1_H3_R1_H4_R1
