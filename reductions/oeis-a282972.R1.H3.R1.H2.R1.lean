import OMAReductions.R_oeis_a282972_R1_H3_R1
import Mathlib

/-!
Threshold split of `oeis-a282972.R1.H3.R1.H2` at `n = 9000`.

`H1` is the finite range `n ≤ 9000`, proved below as `H1_holds` with an explicit representation
for every `n ≡ 3 (mod 8)` up to `9000`; the remaining inputs contradict a hypothesis (a fourth-power
divisor or a square). `H2` is the open range `n > 9000`.
-/

namespace OMA.R_oeis_a282972_R1_H3_R1_H2_R1

private theorem blk_3 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 52)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_53 (n : ℕ) (hlo : 53 ≤ n) (hhi : n ≤ 102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_103 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_153 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_203 (n : ℕ) (hlo : 203 ≤ n) (hhi : n ≤ 252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_253 (n : ℕ) (hlo : 253 ≤ n) (hhi : n ≤ 302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_303 (n : ℕ) (hlo : 303 ≤ n) (hhi : n ≤ 352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_353 (n : ℕ) (hlo : 353 ≤ n) (hhi : n ≤ 402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_403 (n : ℕ) (hlo : 403 ≤ n) (hhi : n ≤ 452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_453 (n : ℕ) (hlo : 453 ≤ n) (hhi : n ≤ 502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_503 (n : ℕ) (hlo : 503 ≤ n) (hhi : n ≤ 552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_553 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_603 (n : ℕ) (hlo : 603 ≤ n) (hhi : n ≤ 652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_653 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_703 (n : ℕ) (hlo : 703 ≤ n) (hhi : n ≤ 752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 3, 25, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_753 (n : ℕ) (hlo : 753 ≤ n) (hhi : n ≤ 802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 1, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_803 (n : ℕ) (hlo : 803 ≤ n) (hhi : n ≤ 852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_853 (n : ℕ) (hlo : 853 ≤ n) (hhi : n ≤ 902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_903 (n : ℕ) (hlo : 903 ≤ n) (hhi : n ≤ 952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 3, 29, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_953 (n : ℕ) (hlo : 953 ≤ n) (hhi : n ≤ 1002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1003 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1053 (n : ℕ) (hlo : 1053 ≤ n) (hhi : n ≤ 1102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1103 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1153 (n : ℕ) (hlo : 1153 ≤ n) (hhi : n ≤ 1202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 1, 33, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_1203 (n : ℕ) (hlo : 1203 ≤ n) (hhi : n ≤ 1252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1253 (n : ℕ) (hlo : 1253 ≤ n) (hhi : n ≤ 1302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1303 (n : ℕ) (hlo : 1303 ≤ n) (hhi : n ≤ 1352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1353 (n : ℕ) (hlo : 1353 ≤ n) (hhi : n ≤ 1402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 13, 31, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_1403 (n : ℕ) (hlo : 1403 ≤ n) (hhi : n ≤ 1452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1453 (n : ℕ) (hlo : 1453 ≤ n) (hhi : n ≤ 1502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1503 (n : ℕ) (hlo : 1503 ≤ n) (hhi : n ≤ 1552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1553 (n : ℕ) (hlo : 1553 ≤ n) (hhi : n ≤ 1602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1603 (n : ℕ) (hlo : 1603 ≤ n) (hhi : n ≤ 1652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1653 (n : ℕ) (hlo : 1653 ≤ n) (hhi : n ≤ 1702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1703 (n : ℕ) (hlo : 1703 ≤ n) (hhi : n ≤ 1752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1753 (n : ℕ) (hlo : 1753 ≤ n) (hhi : n ≤ 1802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 5, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_1803 (n : ℕ) (hlo : 1803 ≤ n) (hhi : n ≤ 1852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1853 (n : ℕ) (hlo : 1853 ≤ n) (hhi : n ≤ 1902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1903 (n : ℕ) (hlo : 1903 ≤ n) (hhi : n ≤ 1952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_1953 (n : ℕ) (hlo : 1953 ≤ n) (hhi : n ≤ 2002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 5, 43, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 31, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2003 (n : ℕ) (hlo : 2003 ≤ n) (hhi : n ≤ 2052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2053 (n : ℕ) (hlo : 2053 ≤ n) (hhi : n ≤ 2102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2103 (n : ℕ) (hlo : 2103 ≤ n) (hhi : n ≤ 2152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2153 (n : ℕ) (hlo : 2153 ≤ n) (hhi : n ≤ 2202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2203 (n : ℕ) (hlo : 2203 ≤ n) (hhi : n ≤ 2252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2253 (n : ℕ) (hlo : 2253 ≤ n) (hhi : n ≤ 2302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2303 (n : ℕ) (hlo : 2303 ≤ n) (hhi : n ≤ 2352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2353 (n : ℕ) (hlo : 2353 ≤ n) (hhi : n ≤ 2402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 7, 25, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨122, by decide, 1, 3, 35, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_2403 (n : ℕ) (hlo : 2403 ≤ n) (hhi : n ≤ 2452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2453 (n : ℕ) (hlo : 2453 ≤ n) (hhi : n ≤ 2502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2503 (n : ℕ) (hlo : 2503 ≤ n) (hhi : n ≤ 2552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2553 (n : ℕ) (hlo : 2553 ≤ n) (hhi : n ≤ 2602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 3, 49, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 29, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 35, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_2603 (n : ℕ) (hlo : 2603 ≤ n) (hhi : n ≤ 2652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2653 (n : ℕ) (hlo : 2653 ≤ n) (hhi : n ≤ 2702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2703 (n : ℕ) (hlo : 2703 ≤ n) (hhi : n ≤ 2752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 5, 51, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_2753 (n : ℕ) (hlo : 2753 ≤ n) (hhi : n ≤ 2802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2803 (n : ℕ) (hlo : 2803 ≤ n) (hhi : n ≤ 2852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2853 (n : ℕ) (hlo : 2853 ≤ n) (hhi : n ≤ 2902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 33, 25, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_2903 (n : ℕ) (hlo : 2903 ≤ n) (hhi : n ≤ 2952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_2953 (n : ℕ) (hlo : 2953 ≤ n) (hhi : n ≤ 3002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨34, by decide, 1, 9, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 19, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3003 (n : ℕ) (hlo : 3003 ≤ n) (hhi : n ≤ 3052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3053 (n : ℕ) (hlo : 3053 ≤ n) (hhi : n ≤ 3102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3103 (n : ℕ) (hlo : 3103 ≤ n) (hhi : n ≤ 3152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 3, 55, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_3153 (n : ℕ) (hlo : 3153 ≤ n) (hhi : n ≤ 3202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3203 (n : ℕ) (hlo : 3203 ≤ n) (hhi : n ≤ 3252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 17, 51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 1, 57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_3253 (n : ℕ) (hlo : 3253 ≤ n) (hhi : n ≤ 3302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3303 (n : ℕ) (hlo : 3303 ≤ n) (hhi : n ≤ 3352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3353 (n : ℕ) (hlo : 3353 ≤ n) (hhi : n ≤ 3402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 31, 37, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 39, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_3403 (n : ℕ) (hlo : 3403 ≤ n) (hhi : n ≤ 3452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 13, 55, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_3453 (n : ℕ) (hlo : 3453 ≤ n) (hhi : n ≤ 3502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3503 (n : ℕ) (hlo : 3503 ≤ n) (hhi : n ≤ 3552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 23, 49, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_3553 (n : ℕ) (hlo : 3553 ≤ n) (hhi : n ≤ 3602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3603 (n : ℕ) (hlo : 3603 ≤ n) (hhi : n ≤ 3652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3653 (n : ℕ) (hlo : 3653 ≤ n) (hhi : n ≤ 3702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3703 (n : ℕ) (hlo : 3703 ≤ n) (hhi : n ≤ 3752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3753 (n : ℕ) (hlo : 3753 ≤ n) (hhi : n ≤ 3802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 15, 57, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_3803 (n : ℕ) (hlo : 3803 ≤ n) (hhi : n ≤ 3852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3853 (n : ℕ) (hlo : 3853 ≤ n) (hhi : n ≤ 3902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_3903 (n : ℕ) (hlo : 3903 ≤ n) (hhi : n ≤ 3952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨26, by decide, 1, 7, 51, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_3953 (n : ℕ) (hlo : 3953 ≤ n) (hhi : n ≤ 4002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4003 (n : ℕ) (hlo : 4003 ≤ n) (hhi : n ≤ 4052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 1, 63, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_4053 (n : ℕ) (hlo : 4053 ≤ n) (hhi : n ≤ 4102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4103 (n : ℕ) (hlo : 4103 ≤ n) (hhi : n ≤ 4152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4153 (n : ℕ) (hlo : 4153 ≤ n) (hhi : n ≤ 4202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 17, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 9, 37, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_4203 (n : ℕ) (hlo : 4203 ≤ n) (hhi : n ≤ 4252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4253 (n : ℕ) (hlo : 4253 ≤ n) (hhi : n ≤ 4302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4303 (n : ℕ) (hlo : 4303 ≤ n) (hhi : n ≤ 4352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4353 (n : ℕ) (hlo : 4353 ≤ n) (hhi : n ≤ 4402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 3, 65, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_4403 (n : ℕ) (hlo : 4403 ≤ n) (hhi : n ≤ 4452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4453 (n : ℕ) (hlo : 4453 ≤ n) (hhi : n ≤ 4502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4503 (n : ℕ) (hlo : 4503 ≤ n) (hhi : n ≤ 4552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4553 (n : ℕ) (hlo : 4553 ≤ n) (hhi : n ≤ 4602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 9, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4603 (n : ℕ) (hlo : 4603 ≤ n) (hhi : n ≤ 4652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4653 (n : ℕ) (hlo : 4653 ≤ n) (hhi : n ≤ 4702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4703 (n : ℕ) (hlo : 4703 ≤ n) (hhi : n ≤ 4752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨26, by decide, 1, 13, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_4753 (n : ℕ) (hlo : 4753 ≤ n) (hhi : n ≤ 4802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4803 (n : ℕ) (hlo : 4803 ≤ n) (hhi : n ≤ 4852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_4853 (n : ℕ) (hlo : 4853 ≤ n) (hhi : n ≤ 4902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 17, 65, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_4903 (n : ℕ) (hlo : 4903 ≤ n) (hhi : n ≤ 4952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨34, by decide, 1, 11, 27, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_4953 (n : ℕ) (hlo : 4953 ≤ n) (hhi : n ≤ 5002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5003 (n : ℕ) (hlo : 5003 ≤ n) (hhi : n ≤ 5052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5053 (n : ℕ) (hlo : 5053 ≤ n) (hhi : n ≤ 5102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨26, by decide, 1, 13, 25, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5103 (n : ℕ) (hlo : 5103 ≤ n) (hhi : n ≤ 5152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5153 (n : ℕ) (hlo : 5153 ≤ n) (hhi : n ≤ 5202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨26, by decide, 1, 13, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5203 (n : ℕ) (hlo : 5203 ≤ n) (hhi : n ≤ 5252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5253 (n : ℕ) (hlo : 5253 ≤ n) (hhi : n ≤ 5302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 9, 71, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5303 (n : ℕ) (hlo : 5303 ≤ n) (hhi : n ≤ 5352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5353 (n : ℕ) (hlo : 5353 ≤ n) (hhi : n ≤ 5402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 1, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5403 (n : ℕ) (hlo : 5403 ≤ n) (hhi : n ≤ 5452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5453 (n : ℕ) (hlo : 5453 ≤ n) (hhi : n ≤ 5502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 29, 61, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5503 (n : ℕ) (hlo : 5503 ≤ n) (hhi : n ≤ 5552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5553 (n : ℕ) (hlo : 5553 ≤ n) (hhi : n ≤ 5602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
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
  · exact ⟨2, by decide, 1, 49, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_5603 (n : ℕ) (hlo : 5603 ≤ n) (hhi : n ≤ 5652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨202, by decide, 1, 3, 61, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5653 (n : ℕ) (hlo : 5653 ≤ n) (hhi : n ≤ 5702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5703 (n : ℕ) (hlo : 5703 ≤ n) (hhi : n ≤ 5752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5753 (n : ℕ) (hlo : 5753 ≤ n) (hhi : n ≤ 5802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5803 (n : ℕ) (hlo : 5803 ≤ n) (hhi : n ≤ 5852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 25, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 11, 51, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5853 (n : ℕ) (hlo : 5853 ≤ n) (hhi : n ≤ 5902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 23, 69, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_5903 (n : ℕ) (hlo : 5903 ≤ n) (hhi : n ≤ 5952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_5953 (n : ℕ) (hlo : 5953 ≤ n) (hhi : n ≤ 6002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6003 (n : ℕ) (hlo : 6003 ≤ n) (hhi : n ≤ 6052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6053 (n : ℕ) (hlo : 6053 ≤ n) (hhi : n ≤ 6102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 3, 77, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6103 (n : ℕ) (hlo : 6103 ≤ n) (hhi : n ≤ 6152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 53, 21, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6153 (n : ℕ) (hlo : 6153 ≤ n) (hhi : n ≤ 6202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 55, 9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6203 (n : ℕ) (hlo : 6203 ≤ n) (hhi : n ≤ 6252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6253 (n : ℕ) (hlo : 6253 ≤ n) (hhi : n ≤ 6302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6303 (n : ℕ) (hlo : 6303 ≤ n) (hhi : n ≤ 6352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6353 (n : ℕ) (hlo : 6353 ≤ n) (hhi : n ≤ 6402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6403 (n : ℕ) (hlo : 6403 ≤ n) (hhi : n ≤ 6452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6453 (n : ℕ) (hlo : 6453 ≤ n) (hhi : n ≤ 6502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 9, 79, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6503 (n : ℕ) (hlo : 6503 ≤ n) (hhi : n ≤ 6552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6553 (n : ℕ) (hlo : 6553 ≤ n) (hhi : n ≤ 6602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 55, 21, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6603 (n : ℕ) (hlo : 6603 ≤ n) (hhi : n ≤ 6652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 3, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 0, 19, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)

private theorem blk_6653 (n : ℕ) (hlo : 6653 ≤ n) (hhi : n ≤ 6702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 19, 55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6703 (n : ℕ) (hlo : 6703 ≤ n) (hhi : n ≤ 6752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 23, 75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_6753 (n : ℕ) (hlo : 6753 ≤ n) (hhi : n ≤ 6802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 15, 79, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6803 (n : ℕ) (hlo : 6803 ≤ n) (hhi : n ≤ 6852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6853 (n : ℕ) (hlo : 6853 ≤ n) (hhi : n ≤ 6902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_6903 (n : ℕ) (hlo : 6903 ≤ n) (hhi : n ≤ 6952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨26, by decide, 1, 9, 69, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_6953 (n : ℕ) (hlo : 6953 ≤ n) (hhi : n ≤ 7002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7003 (n : ℕ) (hlo : 7003 ≤ n) (hhi : n ≤ 7052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact ⟨2, by decide, 1, 5, 83, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 59, 3, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7053 (n : ℕ) (hlo : 7053 ≤ n) (hhi : n ≤ 7102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨26, by decide, 1, 13, 51, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7103 (n : ℕ) (hlo : 7103 ≤ n) (hhi : n ≤ 7152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7153 (n : ℕ) (hlo : 7153 ≤ n) (hhi : n ≤ 7202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 19, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨290, by decide, 1, 3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨74, by decide, 1, 7, 59, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7203 (n : ℕ) (hlo : 7203 ≤ n) (hhi : n ≤ 7252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7253 (n : ℕ) (hlo : 7253 ≤ n) (hhi : n ≤ 7302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7303 (n : ℕ) (hlo : 7303 ≤ n) (hhi : n ≤ 7352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7353 (n : ℕ) (hlo : 7353 ≤ n) (hhi : n ≤ 7402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨10, by decide, 1, 15, 71, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 41, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_7403 (n : ℕ) (hlo : 7403 ≤ n) (hhi : n ≤ 7452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7453 (n : ℕ) (hlo : 7453 ≤ n) (hhi : n ≤ 7502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 43, 61, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7503 (n : ℕ) (hlo : 7503 ≤ n) (hhi : n ≤ 7552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7553 (n : ℕ) (hlo : 7553 ≤ n) (hhi : n ≤ 7602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7603 (n : ℕ) (hlo : 7603 ≤ n) (hhi : n ≤ 7652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 13, 85, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7653 (n : ℕ) (hlo : 7653 ≤ n) (hhi : n ≤ 7702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7703 (n : ℕ) (hlo : 7703 ≤ n) (hhi : n ≤ 7752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 53, 45, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7753 (n : ℕ) (hlo : 7753 ≤ n) (hhi : n ≤ 7802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 59, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 27, 79, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 57, 35, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_7803 (n : ℕ) (hlo : 7803 ≤ n) (hhi : n ≤ 7852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7853 (n : ℕ) (hlo : 7853 ≤ n) (hhi : n ≤ 7902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7903 (n : ℕ) (hlo : 7903 ≤ n) (hhi : n ≤ 7952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_7953 (n : ℕ) (hlo : 7953 ≤ n) (hhi : n ≤ 8002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8003 (n : ℕ) (hlo : 8003 ≤ n) (hhi : n ≤ 8052)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 63, 5, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_8053 (n : ℕ) (hlo : 8053 ≤ n) (hhi : n ≤ 8102)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8103 (n : ℕ) (hlo : 8103 ≤ n) (hhi : n ≤ 8152)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8153 (n : ℕ) (hlo : 8153 ≤ n) (hhi : n ≤ 8202)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨10, by decide, 1, 21, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8203 (n : ℕ) (hlo : 8203 ≤ n) (hhi : n ≤ 8252)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8253 (n : ℕ) (hlo : 8253 ≤ n) (hhi : n ≤ 8302)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨74, by decide, 1, 9, 47, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_8303 (n : ℕ) (hlo : 8303 ≤ n) (hhi : n ≤ 8352)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8353 (n : ℕ) (hlo : 8353 ≤ n) (hhi : n ≤ 8402)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8403 (n : ℕ) (hlo : 8403 ≤ n) (hhi : n ≤ 8452)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8453 (n : ℕ) (hlo : 8453 ≤ n) (hhi : n ≤ 8502)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8503 (n : ℕ) (hlo : 8503 ≤ n) (hhi : n ≤ 8552)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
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
  · exact ⟨2, by decide, 1, 31, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8553 (n : ℕ) (hlo : 8553 ≤ n) (hhi : n ≤ 8602)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8603 (n : ℕ) (hlo : 8603 ≤ n) (hhi : n ≤ 8652)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8653 (n : ℕ) (hlo : 8653 ≤ n) (hhi : n ≤ 8702)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8703 (n : ℕ) (hlo : 8703 ≤ n) (hhi : n ≤ 8752)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 1, 1, 93, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_8753 (n : ℕ) (hlo : 8753 ≤ n) (hhi : n ≤ 8802)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 35, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 5, 93, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by decide, 1, 15, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem blk_8803 (n : ℕ) (hlo : 8803 ≤ n) (hhi : n ≤ 8852)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact ⟨2, by decide, 2, 17, 85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact ⟨2, by decide, 1, 49, 63, by norm_num, by norm_num, by norm_num⟩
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

private theorem blk_8853 (n : ℕ) (hlo : 8853 ≤ n) (hhi : n ≤ 8902)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8903 (n : ℕ) (hlo : 8903 ≤ n) (hhi : n ≤ 8952)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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

private theorem blk_8953 (n : ℕ) (hlo : 8953 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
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
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

private theorem grp_3 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 1002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 53 with g52 | g52
  · exact blk_3 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 103 with g102 | g102
  · exact blk_53 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 153 with g152 | g152
  · exact blk_103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 203 with g202 | g202
  · exact blk_153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 253 with g252 | g252
  · exact blk_203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 303 with g302 | g302
  · exact blk_253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 353 with g352 | g352
  · exact blk_303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 403 with g402 | g402
  · exact blk_353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 453 with g452 | g452
  · exact blk_403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 503 with g502 | g502
  · exact blk_453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 553 with g552 | g552
  · exact blk_503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 603 with g602 | g602
  · exact blk_553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 653 with g652 | g652
  · exact blk_603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 703 with g702 | g702
  · exact blk_653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 753 with g752 | g752
  · exact blk_703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 803 with g802 | g802
  · exact blk_753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 853 with g852 | g852
  · exact blk_803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 903 with g902 | g902
  · exact blk_853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 953 with g952 | g952
  · exact blk_903 n (by omega) (by omega) hm hc
  exact blk_953 n (by omega) (by omega) hm hc

private theorem grp_1003 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 2002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1053 with g1052 | g1052
  · exact blk_1003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1103 with g1102 | g1102
  · exact blk_1053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1153 with g1152 | g1152
  · exact blk_1103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1203 with g1202 | g1202
  · exact blk_1153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1253 with g1252 | g1252
  · exact blk_1203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1303 with g1302 | g1302
  · exact blk_1253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1353 with g1352 | g1352
  · exact blk_1303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1403 with g1402 | g1402
  · exact blk_1353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1453 with g1452 | g1452
  · exact blk_1403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1503 with g1502 | g1502
  · exact blk_1453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1553 with g1552 | g1552
  · exact blk_1503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1603 with g1602 | g1602
  · exact blk_1553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1653 with g1652 | g1652
  · exact blk_1603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1703 with g1702 | g1702
  · exact blk_1653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1753 with g1752 | g1752
  · exact blk_1703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1803 with g1802 | g1802
  · exact blk_1753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1853 with g1852 | g1852
  · exact blk_1803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1903 with g1902 | g1902
  · exact blk_1853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 1953 with g1952 | g1952
  · exact blk_1903 n (by omega) (by omega) hm hc
  exact blk_1953 n (by omega) (by omega) hm hc

private theorem grp_2003 (n : ℕ) (hlo : 2003 ≤ n) (hhi : n ≤ 3002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 2053 with g2052 | g2052
  · exact blk_2003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2103 with g2102 | g2102
  · exact blk_2053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2153 with g2152 | g2152
  · exact blk_2103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2203 with g2202 | g2202
  · exact blk_2153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2253 with g2252 | g2252
  · exact blk_2203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2303 with g2302 | g2302
  · exact blk_2253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2353 with g2352 | g2352
  · exact blk_2303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2403 with g2402 | g2402
  · exact blk_2353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2453 with g2452 | g2452
  · exact blk_2403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2503 with g2502 | g2502
  · exact blk_2453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2553 with g2552 | g2552
  · exact blk_2503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2603 with g2602 | g2602
  · exact blk_2553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2653 with g2652 | g2652
  · exact blk_2603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2703 with g2702 | g2702
  · exact blk_2653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2753 with g2752 | g2752
  · exact blk_2703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2803 with g2802 | g2802
  · exact blk_2753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2853 with g2852 | g2852
  · exact blk_2803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2903 with g2902 | g2902
  · exact blk_2853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2953 with g2952 | g2952
  · exact blk_2903 n (by omega) (by omega) hm hc
  exact blk_2953 n (by omega) (by omega) hm hc

private theorem grp_3003 (n : ℕ) (hlo : 3003 ≤ n) (hhi : n ≤ 4002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 3053 with g3052 | g3052
  · exact blk_3003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3103 with g3102 | g3102
  · exact blk_3053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3153 with g3152 | g3152
  · exact blk_3103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3203 with g3202 | g3202
  · exact blk_3153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3253 with g3252 | g3252
  · exact blk_3203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3303 with g3302 | g3302
  · exact blk_3253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3353 with g3352 | g3352
  · exact blk_3303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3403 with g3402 | g3402
  · exact blk_3353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3453 with g3452 | g3452
  · exact blk_3403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3503 with g3502 | g3502
  · exact blk_3453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3553 with g3552 | g3552
  · exact blk_3503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3603 with g3602 | g3602
  · exact blk_3553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3653 with g3652 | g3652
  · exact blk_3603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3703 with g3702 | g3702
  · exact blk_3653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3753 with g3752 | g3752
  · exact blk_3703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3803 with g3802 | g3802
  · exact blk_3753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3853 with g3852 | g3852
  · exact blk_3803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3903 with g3902 | g3902
  · exact blk_3853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3953 with g3952 | g3952
  · exact blk_3903 n (by omega) (by omega) hm hc
  exact blk_3953 n (by omega) (by omega) hm hc

private theorem grp_4003 (n : ℕ) (hlo : 4003 ≤ n) (hhi : n ≤ 5002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 4053 with g4052 | g4052
  · exact blk_4003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4103 with g4102 | g4102
  · exact blk_4053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4153 with g4152 | g4152
  · exact blk_4103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4203 with g4202 | g4202
  · exact blk_4153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4253 with g4252 | g4252
  · exact blk_4203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4303 with g4302 | g4302
  · exact blk_4253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4353 with g4352 | g4352
  · exact blk_4303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4403 with g4402 | g4402
  · exact blk_4353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4453 with g4452 | g4452
  · exact blk_4403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4503 with g4502 | g4502
  · exact blk_4453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4553 with g4552 | g4552
  · exact blk_4503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4603 with g4602 | g4602
  · exact blk_4553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4653 with g4652 | g4652
  · exact blk_4603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4703 with g4702 | g4702
  · exact blk_4653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4753 with g4752 | g4752
  · exact blk_4703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4803 with g4802 | g4802
  · exact blk_4753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4853 with g4852 | g4852
  · exact blk_4803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4903 with g4902 | g4902
  · exact blk_4853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4953 with g4952 | g4952
  · exact blk_4903 n (by omega) (by omega) hm hc
  exact blk_4953 n (by omega) (by omega) hm hc

private theorem grp_5003 (n : ℕ) (hlo : 5003 ≤ n) (hhi : n ≤ 6002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 5053 with g5052 | g5052
  · exact blk_5003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5103 with g5102 | g5102
  · exact blk_5053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5153 with g5152 | g5152
  · exact blk_5103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5203 with g5202 | g5202
  · exact blk_5153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5253 with g5252 | g5252
  · exact blk_5203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5303 with g5302 | g5302
  · exact blk_5253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5353 with g5352 | g5352
  · exact blk_5303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5403 with g5402 | g5402
  · exact blk_5353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5453 with g5452 | g5452
  · exact blk_5403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5503 with g5502 | g5502
  · exact blk_5453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5553 with g5552 | g5552
  · exact blk_5503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5603 with g5602 | g5602
  · exact blk_5553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5653 with g5652 | g5652
  · exact blk_5603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5703 with g5702 | g5702
  · exact blk_5653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5753 with g5752 | g5752
  · exact blk_5703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5803 with g5802 | g5802
  · exact blk_5753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5853 with g5852 | g5852
  · exact blk_5803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5903 with g5902 | g5902
  · exact blk_5853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5953 with g5952 | g5952
  · exact blk_5903 n (by omega) (by omega) hm hc
  exact blk_5953 n (by omega) (by omega) hm hc

private theorem grp_6003 (n : ℕ) (hlo : 6003 ≤ n) (hhi : n ≤ 7002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 6053 with g6052 | g6052
  · exact blk_6003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6103 with g6102 | g6102
  · exact blk_6053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6153 with g6152 | g6152
  · exact blk_6103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6203 with g6202 | g6202
  · exact blk_6153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6253 with g6252 | g6252
  · exact blk_6203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6303 with g6302 | g6302
  · exact blk_6253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6353 with g6352 | g6352
  · exact blk_6303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6403 with g6402 | g6402
  · exact blk_6353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6453 with g6452 | g6452
  · exact blk_6403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6503 with g6502 | g6502
  · exact blk_6453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6553 with g6552 | g6552
  · exact blk_6503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6603 with g6602 | g6602
  · exact blk_6553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6653 with g6652 | g6652
  · exact blk_6603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6703 with g6702 | g6702
  · exact blk_6653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6753 with g6752 | g6752
  · exact blk_6703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6803 with g6802 | g6802
  · exact blk_6753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6853 with g6852 | g6852
  · exact blk_6803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6903 with g6902 | g6902
  · exact blk_6853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6953 with g6952 | g6952
  · exact blk_6903 n (by omega) (by omega) hm hc
  exact blk_6953 n (by omega) (by omega) hm hc

private theorem grp_7003 (n : ℕ) (hlo : 7003 ≤ n) (hhi : n ≤ 8002)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 7053 with g7052 | g7052
  · exact blk_7003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7103 with g7102 | g7102
  · exact blk_7053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7153 with g7152 | g7152
  · exact blk_7103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7203 with g7202 | g7202
  · exact blk_7153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7253 with g7252 | g7252
  · exact blk_7203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7303 with g7302 | g7302
  · exact blk_7253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7353 with g7352 | g7352
  · exact blk_7303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7403 with g7402 | g7402
  · exact blk_7353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7453 with g7452 | g7452
  · exact blk_7403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7503 with g7502 | g7502
  · exact blk_7453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7553 with g7552 | g7552
  · exact blk_7503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7603 with g7602 | g7602
  · exact blk_7553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7653 with g7652 | g7652
  · exact blk_7603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7703 with g7702 | g7702
  · exact blk_7653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7753 with g7752 | g7752
  · exact blk_7703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7803 with g7802 | g7802
  · exact blk_7753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7853 with g7852 | g7852
  · exact blk_7803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7903 with g7902 | g7902
  · exact blk_7853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7953 with g7952 | g7952
  · exact blk_7903 n (by omega) (by omega) hm hc
  exact blk_7953 n (by omega) (by omega) hm hc

private theorem grp_8003 (n : ℕ) (hlo : 8003 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 8053 with g8052 | g8052
  · exact blk_8003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8103 with g8102 | g8102
  · exact blk_8053 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8153 with g8152 | g8152
  · exact blk_8103 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8203 with g8202 | g8202
  · exact blk_8153 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8253 with g8252 | g8252
  · exact blk_8203 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8303 with g8302 | g8302
  · exact blk_8253 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8353 with g8352 | g8352
  · exact blk_8303 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8403 with g8402 | g8402
  · exact blk_8353 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8453 with g8452 | g8452
  · exact blk_8403 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8503 with g8502 | g8502
  · exact blk_8453 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8553 with g8552 | g8552
  · exact blk_8503 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8603 with g8602 | g8602
  · exact blk_8553 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8653 with g8652 | g8652
  · exact blk_8603 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8703 with g8702 | g8702
  · exact blk_8653 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8753 with g8752 | g8752
  · exact blk_8703 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8803 with g8802 | g8802
  · exact blk_8753 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8853 with g8852 | g8852
  · exact blk_8803 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8903 with g8902 | g8902
  · exact blk_8853 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8953 with g8952 | g8952
  · exact blk_8903 n (by omega) (by omega) hm hc
  exact blk_8953 n (by omega) (by omega) hm hc

private theorem small (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 9000)
    (hm : n%8=3) (hc : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) :
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 1003 with g1002 | g1002
  · exact grp_3 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 2003 with g2002 | g2002
  · exact grp_1003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 3003 with g3002 | g3002
  · exact grp_2003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 4003 with g4002 | g4002
  · exact grp_3003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 5003 with g5002 | g5002
  · exact grp_4003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 6003 with g6002 | g6002
  · exact grp_5003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 7003 with g7002 | g7002
  · exact grp_6003 n (by omega) (by omega) hm hc
  rcases Nat.lt_or_ge n 8003 with g8002 | g8002
  · exact grp_7003 n (by omega) (by omega) hm hc
  exact grp_8003 n (by omega) (by omega) hm hc

/-- The finite range `n ≤ 9000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 9000 → n%8=3 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n

/-- The open range `n > 9000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9000 < n → n%8=3 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n

theorem H1_holds : H1 := fun n hle hm hc => small n (by omega) hle hm hc

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H3_R1.H2 := by
  intro h1 h2 n hm hc
  by_cases hle : n ≤ 9000
  · exact h1 n hle hm hc
  · exact h2 n (by omega) hm hc

end OMA.R_oeis_a282972_R1_H3_R1_H2_R1
