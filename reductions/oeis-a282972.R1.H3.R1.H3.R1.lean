import OMAReductions.R_oeis_a282972_R1_H3_R1
import Mathlib

/-!
Threshold split of `oeis-a282972.R1.H3.R1.H3` at `n = 9000`.

`H1` is the finite range `n ≤ 9000`, proved below as `H1_holds` with an explicit representation
for every `n ≡ 7 (mod 8)` up to `9000`; the remaining inputs contradict a hypothesis (a fourth-power
divisor or a square). `H2` is the open range `n > 9000`.
-/

namespace OMA.R_oeis_a282972_R1_H3_R1_H3_R1

private theorem blk_7 (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 56)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_57 (n : ℕ) (hlo : 57 ≤ n) (hhi : n ≤ 106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_107 (n : ℕ) (hlo : 107 ≤ n) (hhi : n ≤ 156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_157 (n : ℕ) (hlo : 157 ≤ n) (hhi : n ≤ 206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_207 (n : ℕ) (hlo : 207 ≤ n) (hhi : n ≤ 256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 0, 1, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_257 (n : ℕ) (hlo : 257 ≤ n) (hhi : n ≤ 306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_307 (n : ℕ) (hlo : 307 ≤ n) (hhi : n ≤ 356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_357 (n : ℕ) (hlo : 357 ≤ n) (hhi : n ≤ 406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_407 (n : ℕ) (hlo : 407 ≤ n) (hhi : n ≤ 456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_457 (n : ℕ) (hlo : 457 ≤ n) (hhi : n ≤ 506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_507 (n : ℕ) (hlo : 507 ≤ n) (hhi : n ≤ 556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_557 (n : ℕ) (hlo : 557 ≤ n) (hhi : n ≤ 606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_607 (n : ℕ) (hlo : 607 ≤ n) (hhi : n ≤ 656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_657 (n : ℕ) (hlo : 657 ≤ n) (hhi : n ≤ 706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_707 (n : ℕ) (hlo : 707 ≤ n) (hhi : n ≤ 756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 7, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_757 (n : ℕ) (hlo : 757 ≤ n) (hhi : n ≤ 806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 15, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_807 (n : ℕ) (hlo : 807 ≤ n) (hhi : n ≤ 856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_857 (n : ℕ) (hlo : 857 ≤ n) (hhi : n ≤ 906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 5, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_907 (n : ℕ) (hlo : 907 ≤ n) (hhi : n ≤ 956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 9, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_957 (n : ℕ) (hlo : 957 ≤ n) (hhi : n ≤ 1006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1007 (n : ℕ) (hlo : 1007 ≤ n) (hhi : n ≤ 1056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_1057 (n : ℕ) (hlo : 1057 ≤ n) (hhi : n ≤ 1106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1107 (n : ℕ) (hlo : 1107 ≤ n) (hhi : n ≤ 1156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1157 (n : ℕ) (hlo : 1157 ≤ n) (hhi : n ≤ 1206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 9, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1207 (n : ℕ) (hlo : 1207 ≤ n) (hhi : n ≤ 1256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 11, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_1257 (n : ℕ) (hlo : 1257 ≤ n) (hhi : n ≤ 1306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1307 (n : ℕ) (hlo : 1307 ≤ n) (hhi : n ≤ 1356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1357 (n : ℕ) (hlo : 1357 ≤ n) (hhi : n ≤ 1406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 1, 1, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1407 (n : ℕ) (hlo : 1407 ≤ n) (hhi : n ≤ 1456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_1457 (n : ℕ) (hlo : 1457 ≤ n) (hhi : n ≤ 1506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1507 (n : ℕ) (hlo : 1507 ≤ n) (hhi : n ≤ 1556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 1, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1557 (n : ℕ) (hlo : 1557 ≤ n) (hhi : n ≤ 1606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1607 (n : ℕ) (hlo : 1607 ≤ n) (hhi : n ≤ 1656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_1657 (n : ℕ) (hlo : 1657 ≤ n) (hhi : n ≤ 1706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 1, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1707 (n : ℕ) (hlo : 1707 ≤ n) (hhi : n ≤ 1756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1757 (n : ℕ) (hlo : 1757 ≤ n) (hhi : n ≤ 1806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 25, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1807 (n : ℕ) (hlo : 1807 ≤ n) (hhi : n ≤ 1856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_1857 (n : ℕ) (hlo : 1857 ≤ n) (hhi : n ≤ 1906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1907 (n : ℕ) (hlo : 1907 ≤ n) (hhi : n ≤ 1956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1957 (n : ℕ) (hlo : 1957 ≤ n) (hhi : n ≤ 2006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 1, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 15, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2007 (n : ℕ) (hlo : 2007 ≤ n) (hhi : n ≤ 2056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 31, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_2057 (n : ℕ) (hlo : 2057 ≤ n) (hhi : n ≤ 2106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2107 (n : ℕ) (hlo : 2107 ≤ n) (hhi : n ≤ 2156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 5, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2157 (n : ℕ) (hlo : 2157 ≤ n) (hhi : n ≤ 2206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2207 (n : ℕ) (hlo : 2207 ≤ n) (hhi : n ≤ 2256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 33, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_2257 (n : ℕ) (hlo : 2257 ≤ n) (hhi : n ≤ 2306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2307 (n : ℕ) (hlo : 2307 ≤ n) (hhi : n ≤ 2356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 3, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2357 (n : ℕ) (hlo : 2357 ≤ n) (hhi : n ≤ 2406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 1, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 1, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2407 (n : ℕ) (hlo : 2407 ≤ n) (hhi : n ≤ 2456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_2457 (n : ℕ) (hlo : 2457 ≤ n) (hhi : n ≤ 2506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2507 (n : ℕ) (hlo : 2507 ≤ n) (hhi : n ≤ 2556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2557 (n : ℕ) (hlo : 2557 ≤ n) (hhi : n ≤ 2606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 1, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 11, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 5, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2607 (n : ℕ) (hlo : 2607 ≤ n) (hhi : n ≤ 2656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 1, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_2657 (n : ℕ) (hlo : 2657 ≤ n) (hhi : n ≤ 2706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2707 (n : ℕ) (hlo : 2707 ≤ n) (hhi : n ≤ 2756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 9, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2757 (n : ℕ) (hlo : 2757 ≤ n) (hhi : n ≤ 2806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2807 (n : ℕ) (hlo : 2807 ≤ n) (hhi : n ≤ 2856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 33, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_2857 (n : ℕ) (hlo : 2857 ≤ n) (hhi : n ≤ 2906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 13, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2907 (n : ℕ) (hlo : 2907 ≤ n) (hhi : n ≤ 2956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2957 (n : ℕ) (hlo : 2957 ≤ n) (hhi : n ≤ 3006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 1, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 35, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3007 (n : ℕ) (hlo : 3007 ≤ n) (hhi : n ≤ 3056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2042, by decide, 0, 1, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3057 (n : ℕ) (hlo : 3057 ≤ n) (hhi : n ≤ 3106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3107 (n : ℕ) (hlo : 3107 ≤ n) (hhi : n ≤ 3156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 17, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 5, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3157 (n : ℕ) (hlo : 3157 ≤ n) (hhi : n ≤ 3206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3207 (n : ℕ) (hlo : 3207 ≤ n) (hhi : n ≤ 3256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 29, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 5, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 9, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3257 (n : ℕ) (hlo : 3257 ≤ n) (hhi : n ≤ 3306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3307 (n : ℕ) (hlo : 3307 ≤ n) (hhi : n ≤ 3356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3357 (n : ℕ) (hlo : 3357 ≤ n) (hhi : n ≤ 3406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 1, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 5, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3407 (n : ℕ) (hlo : 3407 ≤ n) (hhi : n ≤ 3456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 33, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 2, 21, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 5, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3457 (n : ℕ) (hlo : 3457 ≤ n) (hhi : n ≤ 3506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3507 (n : ℕ) (hlo : 3507 ≤ n) (hhi : n ≤ 3556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 29, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3557 (n : ℕ) (hlo : 3557 ≤ n) (hhi : n ≤ 3606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3607 (n : ℕ) (hlo : 3607 ≤ n) (hhi : n ≤ 3656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3657 (n : ℕ) (hlo : 3657 ≤ n) (hhi : n ≤ 3706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 1, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3707 (n : ℕ) (hlo : 3707 ≤ n) (hhi : n ≤ 3756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3757 (n : ℕ) (hlo : 3757 ≤ n) (hhi : n ≤ 3806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 31, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3807 (n : ℕ) (hlo : 3807 ≤ n) (hhi : n ≤ 3856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 41, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3857 (n : ℕ) (hlo : 3857 ≤ n) (hhi : n ≤ 3906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3907 (n : ℕ) (hlo : 3907 ≤ n) (hhi : n ≤ 3956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 9, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3957 (n : ℕ) (hlo : 3957 ≤ n) (hhi : n ≤ 4006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4007 (n : ℕ) (hlo : 4007 ≤ n) (hhi : n ≤ 4056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 39, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_4057 (n : ℕ) (hlo : 4057 ≤ n) (hhi : n ≤ 4106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4107 (n : ℕ) (hlo : 4107 ≤ n) (hhi : n ≤ 4156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4157 (n : ℕ) (hlo : 4157 ≤ n) (hhi : n ≤ 4206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 27, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 23, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4207 (n : ℕ) (hlo : 4207 ≤ n) (hhi : n ≤ 4256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 19, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_4257 (n : ℕ) (hlo : 4257 ≤ n) (hhi : n ≤ 4306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4307 (n : ℕ) (hlo : 4307 ≤ n) (hhi : n ≤ 4356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 5, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4357 (n : ℕ) (hlo : 4357 ≤ n) (hhi : n ≤ 4406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 13, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4407 (n : ℕ) (hlo : 4407 ≤ n) (hhi : n ≤ 4456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 13, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_4457 (n : ℕ) (hlo : 4457 ≤ n) (hhi : n ≤ 4506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4507 (n : ℕ) (hlo : 4507 ≤ n) (hhi : n ≤ 4556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4557 (n : ℕ) (hlo : 4557 ≤ n) (hhi : n ≤ 4606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 5, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4607 (n : ℕ) (hlo : 4607 ≤ n) (hhi : n ≤ 4656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 21, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_4657 (n : ℕ) (hlo : 4657 ≤ n) (hhi : n ≤ 4706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4707 (n : ℕ) (hlo : 4707 ≤ n) (hhi : n ≤ 4756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 43, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4757 (n : ℕ) (hlo : 4757 ≤ n) (hhi : n ≤ 4806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4807 (n : ℕ) (hlo : 4807 ≤ n) (hhi : n ≤ 4856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 5, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_4857 (n : ℕ) (hlo : 4857 ≤ n) (hhi : n ≤ 4906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 17, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 5, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4907 (n : ℕ) (hlo : 4907 ≤ n) (hhi : n ≤ 4956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 7, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4957 (n : ℕ) (hlo : 4957 ≤ n) (hhi : n ≤ 5006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5007 (n : ℕ) (hlo : 5007 ≤ n) (hhi : n ≤ 5056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 11, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_5057 (n : ℕ) (hlo : 5057 ≤ n) (hhi : n ≤ 5106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 1, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5107 (n : ℕ) (hlo : 5107 ≤ n) (hhi : n ≤ 5156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5157 (n : ℕ) (hlo : 5157 ≤ n) (hhi : n ≤ 5206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 2, 3, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 5, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5207 (n : ℕ) (hlo : 5207 ≤ n) (hhi : n ≤ 5256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_5257 (n : ℕ) (hlo : 5257 ≤ n) (hhi : n ≤ 5306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 19, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5307 (n : ℕ) (hlo : 5307 ≤ n) (hhi : n ≤ 5356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 23, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5357 (n : ℕ) (hlo : 5357 ≤ n) (hhi : n ≤ 5406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 1, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5407 (n : ℕ) (hlo : 5407 ≤ n) (hhi : n ≤ 5456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 29, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_5457 (n : ℕ) (hlo : 5457 ≤ n) (hhi : n ≤ 5506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 47, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5507 (n : ℕ) (hlo : 5507 ≤ n) (hhi : n ≤ 5556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 23, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2042, by decide, 0, 1, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5557 (n : ℕ) (hlo : 5557 ≤ n) (hhi : n ≤ 5606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 13, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 45, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5607 (n : ℕ) (hlo : 5607 ≤ n) (hhi : n ≤ 5656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 11, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 5, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_5657 (n : ℕ) (hlo : 5657 ≤ n) (hhi : n ≤ 5706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5707 (n : ℕ) (hlo : 5707 ≤ n) (hhi : n ≤ 5756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5757 (n : ℕ) (hlo : 5757 ≤ n) (hhi : n ≤ 5806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 13, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 13, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5807 (n : ℕ) (hlo : 5807 ≤ n) (hhi : n ≤ 5856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 19, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 9, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_5857 (n : ℕ) (hlo : 5857 ≤ n) (hhi : n ≤ 5906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 51, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5907 (n : ℕ) (hlo : 5907 ≤ n) (hhi : n ≤ 5956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5957 (n : ℕ) (hlo : 5957 ≤ n) (hhi : n ≤ 6006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6007 (n : ℕ) (hlo : 6007 ≤ n) (hhi : n ≤ 6056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨34, by decide, 0, 9, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6057 (n : ℕ) (hlo : 6057 ≤ n) (hhi : n ≤ 6106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 19, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6107 (n : ℕ) (hlo : 6107 ≤ n) (hhi : n ≤ 6156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 13, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 2, 9, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 55, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6157 (n : ℕ) (hlo : 6157 ≤ n) (hhi : n ≤ 6206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 13, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 5, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6207 (n : ℕ) (hlo : 6207 ≤ n) (hhi : n ≤ 6256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6257 (n : ℕ) (hlo : 6257 ≤ n) (hhi : n ≤ 6306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 55, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6307 (n : ℕ) (hlo : 6307 ≤ n) (hhi : n ≤ 6356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6357 (n : ℕ) (hlo : 6357 ≤ n) (hhi : n ≤ 6406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 1, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6407 (n : ℕ) (hlo : 6407 ≤ n) (hhi : n ≤ 6456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 9, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6457 (n : ℕ) (hlo : 6457 ≤ n) (hhi : n ≤ 6506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 31, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 55, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6507 (n : ℕ) (hlo : 6507 ≤ n) (hhi : n ≤ 6556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 23, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 5, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6557 (n : ℕ) (hlo : 6557 ≤ n) (hhi : n ≤ 6606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 3, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6607 (n : ℕ) (hlo : 6607 ≤ n) (hhi : n ≤ 6656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 49, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6657 (n : ℕ) (hlo : 6657 ≤ n) (hhi : n ≤ 6706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 15, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6707 (n : ℕ) (hlo : 6707 ≤ n) (hhi : n ≤ 6756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 51, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6757 (n : ℕ) (hlo : 6757 ≤ n) (hhi : n ≤ 6806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 9, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 55, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6807 (n : ℕ) (hlo : 6807 ≤ n) (hhi : n ≤ 6856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 11, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 1, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6857 (n : ℕ) (hlo : 6857 ≤ n) (hhi : n ≤ 6906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6907 (n : ℕ) (hlo : 6907 ≤ n) (hhi : n ≤ 6956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 5, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6957 (n : ℕ) (hlo : 6957 ≤ n) (hhi : n ≤ 7006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 59, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7007 (n : ℕ) (hlo : 7007 ≤ n) (hhi : n ≤ 7056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 23, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 11, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 59, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_7057 (n : ℕ) (hlo : 7057 ≤ n) (hhi : n ≤ 7106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 9, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 7, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7107 (n : ℕ) (hlo : 7107 ≤ n) (hhi : n ≤ 7156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7157 (n : ℕ) (hlo : 7157 ≤ n) (hhi : n ≤ 7206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 11, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 41, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 1, 1, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 59, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7207 (n : ℕ) (hlo : 7207 ≤ n) (hhi : n ≤ 7256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 49, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_7257 (n : ℕ) (hlo : 7257 ≤ n) (hhi : n ≤ 7306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 1, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7307 (n : ℕ) (hlo : 7307 ≤ n) (hhi : n ≤ 7356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 7, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7357 (n : ℕ) (hlo : 7357 ≤ n) (hhi : n ≤ 7406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 2, 7, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 45, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7407 (n : ℕ) (hlo : 7407 ≤ n) (hhi : n ≤ 7456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 49, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 13, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_7457 (n : ℕ) (hlo : 7457 ≤ n) (hhi : n ≤ 7506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 2, 33, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7507 (n : ℕ) (hlo : 7507 ≤ n) (hhi : n ≤ 7556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 27, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7557 (n : ℕ) (hlo : 7557 ≤ n) (hhi : n ≤ 7606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7607 (n : ℕ) (hlo : 7607 ≤ n) (hhi : n ≤ 7656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 51, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 29, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 11, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_7657 (n : ℕ) (hlo : 7657 ≤ n) (hhi : n ≤ 7706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 3, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 17, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 59, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7707 (n : ℕ) (hlo : 7707 ≤ n) (hhi : n ≤ 7756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 9, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 17, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 3, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7757 (n : ℕ) (hlo : 7757 ≤ n) (hhi : n ≤ 7806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 21, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 21, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 11, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 9, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7807 (n : ℕ) (hlo : 7807 ≤ n) (hhi : n ≤ 7856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 17, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 5, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_7857 (n : ℕ) (hlo : 7857 ≤ n) (hhi : n ≤ 7906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨202, by decide, 0, 5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7907 (n : ℕ) (hlo : 7907 ≤ n) (hhi : n ≤ 7956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 27, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7957 (n : ℕ) (hlo : 7957 ≤ n) (hhi : n ≤ 8006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 17, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 5, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8007 (n : ℕ) (hlo : 8007 ≤ n) (hhi : n ≤ 8056)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨122, by decide, 0, 7, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 2, 49, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 9, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 17, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_8057 (n : ℕ) (hlo : 8057 ≤ n) (hhi : n ≤ 8106)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 15, 21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8107 (n : ℕ) (hlo : 8107 ≤ n) (hhi : n ≤ 8156)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 13, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 41, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8157 (n : ℕ) (hlo : 8157 ≤ n) (hhi : n ≤ 8206)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 15, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8207 (n : ℕ) (hlo : 8207 ≤ n) (hhi : n ≤ 8256)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨74, by decide, 0, 9, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 0, 1, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_8257 (n : ℕ) (hlo : 8257 ≤ n) (hhi : n ≤ 8306)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 19, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8307 (n : ℕ) (hlo : 8307 ≤ n) (hhi : n ≤ 8356)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 1, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 23, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 3, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 11, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8357 (n : ℕ) (hlo : 8357 ≤ n) (hhi : n ≤ 8406)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 17, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 37, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 47, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8407 (n : ℕ) (hlo : 8407 ≤ n) (hhi : n ≤ 8456)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 41, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 7, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 11, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 21, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_8457 (n : ℕ) (hlo : 8457 ≤ n) (hhi : n ≤ 8506)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 43, 69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 31, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 15, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8507 (n : ℕ) (hlo : 8507 ≤ n) (hhi : n ≤ 8556)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 43, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 17, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 45, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 51, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8557 (n : ℕ) (hlo : 8557 ≤ n) (hhi : n ≤ 8606)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 9, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8607 (n : ℕ) (hlo : 8607 ≤ n) (hhi : n ≤ 8656)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨26, by decide, 0, 17, 33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 15, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 21, 65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_8657 (n : ℕ) (hlo : 8657 ≤ n) (hhi : n ≤ 8706)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 1, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 3, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 65, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 27, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 35, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 5, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8707 (n : ℕ) (hlo : 8707 ≤ n) (hhi : n ≤ 8756)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 1, 9, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 1, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 15, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 33, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 7, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8757 (n : ℕ) (hlo : 8757 ≤ n) (hhi : n ≤ 8806)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 11, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 9, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 49, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 63, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨122, by decide, 0, 7, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 25, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8807 (n : ℕ) (hlo : 8807 ≤ n) (hhi : n ≤ 8856)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 0, 21, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 9, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 25, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 2, 3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 17, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 7, 87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 25, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_8857 (n : ℕ) (hlo : 8857 ≤ n) (hhi : n ≤ 8906)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 17, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 53, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 15, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 3, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 11, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 57, 49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8907 (n : ℕ) (hlo : 8907 ≤ n) (hhi : n ≤ 8956)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 29, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 13, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 51, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 5, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 0, 19, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 0, 3, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8957 (n : ℕ) (hlo : 8957 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 0, 3, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 61, 39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 39, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 23, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 13, 93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 0, 9, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem grp_7 (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 1006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 57 with g56 | g56
  · exact blk_7 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 107 with g106 | g106
  · exact blk_57 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 157 with g156 | g156
  · exact blk_107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 207 with g206 | g206
  · exact blk_157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 257 with g256 | g256
  · exact blk_207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 307 with g306 | g306
  · exact blk_257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 357 with g356 | g356
  · exact blk_307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 407 with g406 | g406
  · exact blk_357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 457 with g456 | g456
  · exact blk_407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 507 with g506 | g506
  · exact blk_457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 557 with g556 | g556
  · exact blk_507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 607 with g606 | g606
  · exact blk_557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 657 with g656 | g656
  · exact blk_607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 707 with g706 | g706
  · exact blk_657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 757 with g756 | g756
  · exact blk_707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 807 with g806 | g806
  · exact blk_757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 857 with g856 | g856
  · exact blk_807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 907 with g906 | g906
  · exact blk_857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 957 with g956 | g956
  · exact blk_907 n (by omega) (by omega) hm hc
  exact blk_957 n (by omega) (by omega) hm hc

private theorem grp_1007 (n : ℕ) (hlo : 1007 ≤ n) (hhi : n ≤ 2006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1057 with g1056 | g1056
  · exact blk_1007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1107 with g1106 | g1106
  · exact blk_1057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1157 with g1156 | g1156
  · exact blk_1107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1207 with g1206 | g1206
  · exact blk_1157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1257 with g1256 | g1256
  · exact blk_1207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1307 with g1306 | g1306
  · exact blk_1257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1357 with g1356 | g1356
  · exact blk_1307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1407 with g1406 | g1406
  · exact blk_1357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1457 with g1456 | g1456
  · exact blk_1407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1507 with g1506 | g1506
  · exact blk_1457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1557 with g1556 | g1556
  · exact blk_1507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1607 with g1606 | g1606
  · exact blk_1557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1657 with g1656 | g1656
  · exact blk_1607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1707 with g1706 | g1706
  · exact blk_1657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1757 with g1756 | g1756
  · exact blk_1707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1807 with g1806 | g1806
  · exact blk_1757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1857 with g1856 | g1856
  · exact blk_1807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1907 with g1906 | g1906
  · exact blk_1857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1957 with g1956 | g1956
  · exact blk_1907 n (by omega) (by omega) hm hc
  exact blk_1957 n (by omega) (by omega) hm hc

private theorem grp_2007 (n : ℕ) (hlo : 2007 ≤ n) (hhi : n ≤ 3006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 2057 with g2056 | g2056
  · exact blk_2007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2107 with g2106 | g2106
  · exact blk_2057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2157 with g2156 | g2156
  · exact blk_2107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2207 with g2206 | g2206
  · exact blk_2157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2257 with g2256 | g2256
  · exact blk_2207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2307 with g2306 | g2306
  · exact blk_2257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2357 with g2356 | g2356
  · exact blk_2307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2407 with g2406 | g2406
  · exact blk_2357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2457 with g2456 | g2456
  · exact blk_2407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2507 with g2506 | g2506
  · exact blk_2457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2557 with g2556 | g2556
  · exact blk_2507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2607 with g2606 | g2606
  · exact blk_2557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2657 with g2656 | g2656
  · exact blk_2607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2707 with g2706 | g2706
  · exact blk_2657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2757 with g2756 | g2756
  · exact blk_2707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2807 with g2806 | g2806
  · exact blk_2757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2857 with g2856 | g2856
  · exact blk_2807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2907 with g2906 | g2906
  · exact blk_2857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2957 with g2956 | g2956
  · exact blk_2907 n (by omega) (by omega) hm hc
  exact blk_2957 n (by omega) (by omega) hm hc

private theorem grp_3007 (n : ℕ) (hlo : 3007 ≤ n) (hhi : n ≤ 4006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 3057 with g3056 | g3056
  · exact blk_3007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3107 with g3106 | g3106
  · exact blk_3057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3157 with g3156 | g3156
  · exact blk_3107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3207 with g3206 | g3206
  · exact blk_3157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3257 with g3256 | g3256
  · exact blk_3207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3307 with g3306 | g3306
  · exact blk_3257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3357 with g3356 | g3356
  · exact blk_3307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3407 with g3406 | g3406
  · exact blk_3357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3457 with g3456 | g3456
  · exact blk_3407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3507 with g3506 | g3506
  · exact blk_3457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3557 with g3556 | g3556
  · exact blk_3507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3607 with g3606 | g3606
  · exact blk_3557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3657 with g3656 | g3656
  · exact blk_3607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3707 with g3706 | g3706
  · exact blk_3657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3757 with g3756 | g3756
  · exact blk_3707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3807 with g3806 | g3806
  · exact blk_3757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3857 with g3856 | g3856
  · exact blk_3807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3907 with g3906 | g3906
  · exact blk_3857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3957 with g3956 | g3956
  · exact blk_3907 n (by omega) (by omega) hm hc
  exact blk_3957 n (by omega) (by omega) hm hc

private theorem grp_4007 (n : ℕ) (hlo : 4007 ≤ n) (hhi : n ≤ 5006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 4057 with g4056 | g4056
  · exact blk_4007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4107 with g4106 | g4106
  · exact blk_4057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4157 with g4156 | g4156
  · exact blk_4107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4207 with g4206 | g4206
  · exact blk_4157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4257 with g4256 | g4256
  · exact blk_4207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4307 with g4306 | g4306
  · exact blk_4257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4357 with g4356 | g4356
  · exact blk_4307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4407 with g4406 | g4406
  · exact blk_4357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4457 with g4456 | g4456
  · exact blk_4407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4507 with g4506 | g4506
  · exact blk_4457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4557 with g4556 | g4556
  · exact blk_4507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4607 with g4606 | g4606
  · exact blk_4557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4657 with g4656 | g4656
  · exact blk_4607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4707 with g4706 | g4706
  · exact blk_4657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4757 with g4756 | g4756
  · exact blk_4707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4807 with g4806 | g4806
  · exact blk_4757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4857 with g4856 | g4856
  · exact blk_4807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4907 with g4906 | g4906
  · exact blk_4857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4957 with g4956 | g4956
  · exact blk_4907 n (by omega) (by omega) hm hc
  exact blk_4957 n (by omega) (by omega) hm hc

private theorem grp_5007 (n : ℕ) (hlo : 5007 ≤ n) (hhi : n ≤ 6006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 5057 with g5056 | g5056
  · exact blk_5007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5107 with g5106 | g5106
  · exact blk_5057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5157 with g5156 | g5156
  · exact blk_5107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5207 with g5206 | g5206
  · exact blk_5157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5257 with g5256 | g5256
  · exact blk_5207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5307 with g5306 | g5306
  · exact blk_5257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5357 with g5356 | g5356
  · exact blk_5307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5407 with g5406 | g5406
  · exact blk_5357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5457 with g5456 | g5456
  · exact blk_5407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5507 with g5506 | g5506
  · exact blk_5457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5557 with g5556 | g5556
  · exact blk_5507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5607 with g5606 | g5606
  · exact blk_5557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5657 with g5656 | g5656
  · exact blk_5607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5707 with g5706 | g5706
  · exact blk_5657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5757 with g5756 | g5756
  · exact blk_5707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5807 with g5806 | g5806
  · exact blk_5757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5857 with g5856 | g5856
  · exact blk_5807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5907 with g5906 | g5906
  · exact blk_5857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5957 with g5956 | g5956
  · exact blk_5907 n (by omega) (by omega) hm hc
  exact blk_5957 n (by omega) (by omega) hm hc

private theorem grp_6007 (n : ℕ) (hlo : 6007 ≤ n) (hhi : n ≤ 7006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 6057 with g6056 | g6056
  · exact blk_6007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6107 with g6106 | g6106
  · exact blk_6057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6157 with g6156 | g6156
  · exact blk_6107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6207 with g6206 | g6206
  · exact blk_6157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6257 with g6256 | g6256
  · exact blk_6207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6307 with g6306 | g6306
  · exact blk_6257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6357 with g6356 | g6356
  · exact blk_6307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6407 with g6406 | g6406
  · exact blk_6357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6457 with g6456 | g6456
  · exact blk_6407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6507 with g6506 | g6506
  · exact blk_6457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6557 with g6556 | g6556
  · exact blk_6507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6607 with g6606 | g6606
  · exact blk_6557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6657 with g6656 | g6656
  · exact blk_6607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6707 with g6706 | g6706
  · exact blk_6657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6757 with g6756 | g6756
  · exact blk_6707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6807 with g6806 | g6806
  · exact blk_6757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6857 with g6856 | g6856
  · exact blk_6807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6907 with g6906 | g6906
  · exact blk_6857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6957 with g6956 | g6956
  · exact blk_6907 n (by omega) (by omega) hm hc
  exact blk_6957 n (by omega) (by omega) hm hc

private theorem grp_7007 (n : ℕ) (hlo : 7007 ≤ n) (hhi : n ≤ 8006)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 7057 with g7056 | g7056
  · exact blk_7007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7107 with g7106 | g7106
  · exact blk_7057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7157 with g7156 | g7156
  · exact blk_7107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7207 with g7206 | g7206
  · exact blk_7157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7257 with g7256 | g7256
  · exact blk_7207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7307 with g7306 | g7306
  · exact blk_7257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7357 with g7356 | g7356
  · exact blk_7307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7407 with g7406 | g7406
  · exact blk_7357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7457 with g7456 | g7456
  · exact blk_7407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7507 with g7506 | g7506
  · exact blk_7457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7557 with g7556 | g7556
  · exact blk_7507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7607 with g7606 | g7606
  · exact blk_7557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7657 with g7656 | g7656
  · exact blk_7607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7707 with g7706 | g7706
  · exact blk_7657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7757 with g7756 | g7756
  · exact blk_7707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7807 with g7806 | g7806
  · exact blk_7757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7857 with g7856 | g7856
  · exact blk_7807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7907 with g7906 | g7906
  · exact blk_7857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7957 with g7956 | g7956
  · exact blk_7907 n (by omega) (by omega) hm hc
  exact blk_7957 n (by omega) (by omega) hm hc

private theorem grp_8007 (n : ℕ) (hlo : 8007 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 8057 with g8056 | g8056
  · exact blk_8007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8107 with g8106 | g8106
  · exact blk_8057 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8157 with g8156 | g8156
  · exact blk_8107 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8207 with g8206 | g8206
  · exact blk_8157 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8257 with g8256 | g8256
  · exact blk_8207 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8307 with g8306 | g8306
  · exact blk_8257 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8357 with g8356 | g8356
  · exact blk_8307 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8407 with g8406 | g8406
  · exact blk_8357 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8457 with g8456 | g8456
  · exact blk_8407 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8507 with g8506 | g8506
  · exact blk_8457 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8557 with g8556 | g8556
  · exact blk_8507 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8607 with g8606 | g8606
  · exact blk_8557 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8657 with g8656 | g8656
  · exact blk_8607 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8707 with g8706 | g8706
  · exact blk_8657 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8757 with g8756 | g8756
  · exact blk_8707 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8807 with g8806 | g8806
  · exact blk_8757 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8857 with g8856 | g8856
  · exact blk_8807 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8907 with g8906 | g8906
  · exact blk_8857 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8957 with g8956 | g8956
  · exact blk_8907 n (by omega) (by omega) hm hc
  exact blk_8957 n (by omega) (by omega) hm hc

private theorem small (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=7) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1007 with g1006 | g1006
  · exact grp_7 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2007 with g2006 | g2006
  · exact grp_1007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3007 with g3006 | g3006
  · exact grp_2007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4007 with g4006 | g4006
  · exact grp_3007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5007 with g5006 | g5006
  · exact grp_4007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6007 with g6006 | g6006
  · exact grp_5007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7007 with g7006 | g7006
  · exact grp_6007 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8007 with g8006 | g8006
  · exact grp_7007 n (by omega) (by omega) hm hc
  exact grp_8007 n (by omega) (by omega) hm hc

/-- The finite range `n ≤ 9000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 9000 → n%8=7 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n

/-- The open range `n > 9000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9000 < n → n%8=7 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n

theorem H1_holds : H1 := fun n hle hm hc => small n (by omega) hle hm hc

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H3_R1.H3 := by
  intro h1 h2 n hm hc
  by_cases hle : n ≤ 9000
  · exact h1 n hle hm hc
  · exact h2 n (by omega) hm hc

end OMA.R_oeis_a282972_R1_H3_R1_H3_R1
