import OMAReductions.R_mse_2279379_R1
import Mathlib

/-!
Threshold split of `mse-2279379.R1.H2` at `n = 26003`.

`H1` is the finite range `n ≤ 26003`, proved below as `H1_holds`: writing `n = 4 j + 3`, the stopping
time `k` (first iterate in `[1, n)`) is given and checked by kernel evaluation. `H2` is the open
range `n > 26003`.
-/

namespace OMA.R_mse_2279379_R1_H2_R1

open OMA.S_mse_2279379 (collatzStep)

private theorem blk_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 49) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨96, by decide +kernel, by decide +kernel⟩
  · exact ⟨91, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_50 (j : ℕ) (hlo : 50 ≤ j) (hhi : j ≤ 99) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_100 (j : ℕ) (hlo : 100 ≤ j) (hhi : j ≤ 149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_150 (j : ℕ) (hlo : 150 ≤ j) (hhi : j ≤ 199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨132, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_200 (j : ℕ) (hlo : 200 ≤ j) (hhi : j ≤ 249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_250 (j : ℕ) (hlo : 250 ≤ j) (hhi : j ≤ 299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨130, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_300 (j : ℕ) (hlo : 300 ≤ j) (hhi : j ≤ 349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_350 (j : ℕ) (hlo : 350 ≤ j) (hhi : j ≤ 399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨132, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨127, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_400 (j : ℕ) (hlo : 400 ≤ j) (hhi : j ≤ 449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_450 (j : ℕ) (hlo : 450 ≤ j) (hhi : j ≤ 499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨99, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_500 (j : ℕ) (hlo : 500 ≤ j) (hhi : j ≤ 549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨94, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨130, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_550 (j : ℕ) (hlo : 550 ≤ j) (hhi : j ≤ 599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_600 (j : ℕ) (hlo : 600 ≤ j) (hhi : j ≤ 649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_650 (j : ℕ) (hlo : 650 ≤ j) (hhi : j ≤ 699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_700 (j : ℕ) (hlo : 700 ≤ j) (hhi : j ≤ 749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_750 (j : ℕ) (hlo : 750 ≤ j) (hhi : j ≤ 799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩

private theorem blk_800 (j : ℕ) (hlo : 800 ≤ j) (hhi : j ≤ 849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩

private theorem blk_850 (j : ℕ) (hlo : 850 ≤ j) (hhi : j ≤ 899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_900 (j : ℕ) (hlo : 900 ≤ j) (hhi : j ≤ 949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_950 (j : ℕ) (hlo : 950 ≤ j) (hhi : j ≤ 999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩

private theorem blk_1000 (j : ℕ) (hlo : 1000 ≤ j) (hhi : j ≤ 1049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_1050 (j : ℕ) (hlo : 1050 ≤ j) (hhi : j ≤ 1099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨114, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩

private theorem blk_1100 (j : ℕ) (hlo : 1100 ≤ j) (hhi : j ≤ 1149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨106, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_1150 (j : ℕ) (hlo : 1150 ≤ j) (hhi : j ≤ 1199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_1200 (j : ℕ) (hlo : 1200 ≤ j) (hhi : j ≤ 1249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_1250 (j : ℕ) (hlo : 1250 ≤ j) (hhi : j ≤ 1299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_1300 (j : ℕ) (hlo : 1300 ≤ j) (hhi : j ≤ 1349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_1350 (j : ℕ) (hlo : 1350 ≤ j) (hhi : j ≤ 1399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_1400 (j : ℕ) (hlo : 1400 ≤ j) (hhi : j ≤ 1449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩

private theorem blk_1450 (j : ℕ) (hlo : 1450 ≤ j) (hhi : j ≤ 1499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩

private theorem blk_1500 (j : ℕ) (hlo : 1500 ≤ j) (hhi : j ≤ 1549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨94, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_1550 (j : ℕ) (hlo : 1550 ≤ j) (hhi : j ≤ 1599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨112, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨86, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩

private theorem blk_1600 (j : ℕ) (hlo : 1600 ≤ j) (hhi : j ≤ 1649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_1650 (j : ℕ) (hlo : 1650 ≤ j) (hhi : j ≤ 1699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_1700 (j : ℕ) (hlo : 1700 ≤ j) (hhi : j ≤ 1749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨104, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_1750 (j : ℕ) (hlo : 1750 ≤ j) (hhi : j ≤ 1799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_1800 (j : ℕ) (hlo : 1800 ≤ j) (hhi : j ≤ 1849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨125, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_1850 (j : ℕ) (hlo : 1850 ≤ j) (hhi : j ≤ 1899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_1900 (j : ℕ) (hlo : 1900 ≤ j) (hhi : j ≤ 1949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_1950 (j : ℕ) (hlo : 1950 ≤ j) (hhi : j ≤ 1999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨117, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩

private theorem blk_2000 (j : ℕ) (hlo : 2000 ≤ j) (hhi : j ≤ 2049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_2050 (j : ℕ) (hlo : 2050 ≤ j) (hhi : j ≤ 2099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_2100 (j : ℕ) (hlo : 2100 ≤ j) (hhi : j ≤ 2149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_2150 (j : ℕ) (hlo : 2150 ≤ j) (hhi : j ≤ 2199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_2200 (j : ℕ) (hlo : 2200 ≤ j) (hhi : j ≤ 2249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨112, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_2250 (j : ℕ) (hlo : 2250 ≤ j) (hhi : j ≤ 2299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_2300 (j : ℕ) (hlo : 2300 ≤ j) (hhi : j ≤ 2349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_2350 (j : ℕ) (hlo : 2350 ≤ j) (hhi : j ≤ 2399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_2400 (j : ℕ) (hlo : 2400 ≤ j) (hhi : j ≤ 2449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_2450 (j : ℕ) (hlo : 2450 ≤ j) (hhi : j ≤ 2499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_2500 (j : ℕ) (hlo : 2500 ≤ j) (hhi : j ≤ 2549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨171, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_2550 (j : ℕ) (hlo : 2550 ≤ j) (hhi : j ≤ 2599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩

private theorem blk_2600 (j : ℕ) (hlo : 2600 ≤ j) (hhi : j ≤ 2649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩

private theorem blk_2650 (j : ℕ) (hlo : 2650 ≤ j) (hhi : j ≤ 2699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_2700 (j : ℕ) (hlo : 2700 ≤ j) (hhi : j ≤ 2749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨91, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_2750 (j : ℕ) (hlo : 2750 ≤ j) (hhi : j ≤ 2799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩

private theorem blk_2800 (j : ℕ) (hlo : 2800 ≤ j) (hhi : j ≤ 2849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨117, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_2850 (j : ℕ) (hlo : 2850 ≤ j) (hhi : j ≤ 2899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_2900 (j : ℕ) (hlo : 2900 ≤ j) (hhi : j ≤ 2949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_2950 (j : ℕ) (hlo : 2950 ≤ j) (hhi : j ≤ 2999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_3000 (j : ℕ) (hlo : 3000 ≤ j) (hhi : j ≤ 3049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩

private theorem blk_3050 (j : ℕ) (hlo : 3050 ≤ j) (hhi : j ≤ 3099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨122, by decide +kernel, by decide +kernel⟩

private theorem blk_3100 (j : ℕ) (hlo : 3100 ≤ j) (hhi : j ≤ 3149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_3150 (j : ℕ) (hlo : 3150 ≤ j) (hhi : j ≤ 3199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨112, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_3200 (j : ℕ) (hlo : 3200 ≤ j) (hhi : j ≤ 3249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_3250 (j : ℕ) (hlo : 3250 ≤ j) (hhi : j ≤ 3299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_3300 (j : ℕ) (hlo : 3300 ≤ j) (hhi : j ≤ 3349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_3350 (j : ℕ) (hlo : 3350 ≤ j) (hhi : j ≤ 3399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨127, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_3400 (j : ℕ) (hlo : 3400 ≤ j) (hhi : j ≤ 3449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨86, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_3450 (j : ℕ) (hlo : 3450 ≤ j) (hhi : j ≤ 3499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_3500 (j : ℕ) (hlo : 3500 ≤ j) (hhi : j ≤ 3549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_3550 (j : ℕ) (hlo : 3550 ≤ j) (hhi : j ≤ 3599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_3600 (j : ℕ) (hlo : 3600 ≤ j) (hhi : j ≤ 3649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨86, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨94, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_3650 (j : ℕ) (hlo : 3650 ≤ j) (hhi : j ≤ 3699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨130, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_3700 (j : ℕ) (hlo : 3700 ≤ j) (hhi : j ≤ 3749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_3750 (j : ℕ) (hlo : 3750 ≤ j) (hhi : j ≤ 3799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨135, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨127, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_3800 (j : ℕ) (hlo : 3800 ≤ j) (hhi : j ≤ 3849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_3850 (j : ℕ) (hlo : 3850 ≤ j) (hhi : j ≤ 3899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_3900 (j : ℕ) (hlo : 3900 ≤ j) (hhi : j ≤ 3949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_3950 (j : ℕ) (hlo : 3950 ≤ j) (hhi : j ≤ 3999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩

private theorem blk_4000 (j : ℕ) (hlo : 4000 ≤ j) (hhi : j ≤ 4049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩

private theorem blk_4050 (j : ℕ) (hlo : 4050 ≤ j) (hhi : j ≤ 4099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_4100 (j : ℕ) (hlo : 4100 ≤ j) (hhi : j ≤ 4149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨99, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_4150 (j : ℕ) (hlo : 4150 ≤ j) (hhi : j ≤ 4199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩

private theorem blk_4200 (j : ℕ) (hlo : 4200 ≤ j) (hhi : j ≤ 4249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩

private theorem blk_4250 (j : ℕ) (hlo : 4250 ≤ j) (hhi : j ≤ 4299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨99, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨94, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_4300 (j : ℕ) (hlo : 4300 ≤ j) (hhi : j ≤ 4349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_4350 (j : ℕ) (hlo : 4350 ≤ j) (hhi : j ≤ 4399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_4400 (j : ℕ) (hlo : 4400 ≤ j) (hhi : j ≤ 4449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨101, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_4450 (j : ℕ) (hlo : 4450 ≤ j) (hhi : j ≤ 4499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_4500 (j : ℕ) (hlo : 4500 ≤ j) (hhi : j ≤ 4549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_4550 (j : ℕ) (hlo : 4550 ≤ j) (hhi : j ≤ 4599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_4600 (j : ℕ) (hlo : 4600 ≤ j) (hhi : j ≤ 4649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨91, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨101, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩

private theorem blk_4650 (j : ℕ) (hlo : 4650 ≤ j) (hhi : j ≤ 4699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_4700 (j : ℕ) (hlo : 4700 ≤ j) (hhi : j ≤ 4749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_4750 (j : ℕ) (hlo : 4750 ≤ j) (hhi : j ≤ 4799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_4800 (j : ℕ) (hlo : 4800 ≤ j) (hhi : j ≤ 4849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_4850 (j : ℕ) (hlo : 4850 ≤ j) (hhi : j ≤ 4899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_4900 (j : ℕ) (hlo : 4900 ≤ j) (hhi : j ≤ 4949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_4950 (j : ℕ) (hlo : 4950 ≤ j) (hhi : j ≤ 4999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨96, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩

private theorem blk_5000 (j : ℕ) (hlo : 5000 ≤ j) (hhi : j ≤ 5049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨119, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_5050 (j : ℕ) (hlo : 5050 ≤ j) (hhi : j ≤ 5099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨106, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_5100 (j : ℕ) (hlo : 5100 ≤ j) (hhi : j ≤ 5149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_5150 (j : ℕ) (hlo : 5150 ≤ j) (hhi : j ≤ 5199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨75, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩

private theorem blk_5200 (j : ℕ) (hlo : 5200 ≤ j) (hhi : j ≤ 5249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨117, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_5250 (j : ℕ) (hlo : 5250 ≤ j) (hhi : j ≤ 5299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩

private theorem blk_5300 (j : ℕ) (hlo : 5300 ≤ j) (hhi : j ≤ 5349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨114, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_5350 (j : ℕ) (hlo : 5350 ≤ j) (hhi : j ≤ 5399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_5400 (j : ℕ) (hlo : 5400 ≤ j) (hhi : j ≤ 5449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_5450 (j : ℕ) (hlo : 5450 ≤ j) (hhi : j ≤ 5499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_5500 (j : ℕ) (hlo : 5500 ≤ j) (hhi : j ≤ 5549) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_5550 (j : ℕ) (hlo : 5550 ≤ j) (hhi : j ≤ 5599) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_5600 (j : ℕ) (hlo : 5600 ≤ j) (hhi : j ≤ 5649) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨132, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_5650 (j : ℕ) (hlo : 5650 ≤ j) (hhi : j ≤ 5699) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_5700 (j : ℕ) (hlo : 5700 ≤ j) (hhi : j ≤ 5749) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_5750 (j : ℕ) (hlo : 5750 ≤ j) (hhi : j ≤ 5799) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_5800 (j : ℕ) (hlo : 5800 ≤ j) (hhi : j ≤ 5849) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨78, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨81, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩

private theorem blk_5850 (j : ℕ) (hlo : 5850 ≤ j) (hhi : j ≤ 5899) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩

private theorem blk_5900 (j : ℕ) (hlo : 5900 ≤ j) (hhi : j ≤ 5949) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_5950 (j : ℕ) (hlo : 5950 ≤ j) (hhi : j ≤ 5999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨57, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩

private theorem blk_6000 (j : ℕ) (hlo : 6000 ≤ j) (hhi : j ≤ 6049) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨114, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_6050 (j : ℕ) (hlo : 6050 ≤ j) (hhi : j ≤ 6099) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_6100 (j : ℕ) (hlo : 6100 ≤ j) (hhi : j ≤ 6149) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_6150 (j : ℕ) (hlo : 6150 ≤ j) (hhi : j ≤ 6199) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩

private theorem blk_6200 (j : ℕ) (hlo : 6200 ≤ j) (hhi : j ≤ 6249) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨88, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨68, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨52, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩

private theorem blk_6250 (j : ℕ) (hlo : 6250 ≤ j) (hhi : j ≤ 6299) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨63, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩

private theorem blk_6300 (j : ℕ) (hlo : 6300 ≤ j) (hhi : j ≤ 6349) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨96, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨42, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨55, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨39, by decide +kernel, by decide +kernel⟩
  · exact ⟨65, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩

private theorem blk_6350 (j : ℕ) (hlo : 6350 ≤ j) (hhi : j ≤ 6399) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨101, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩

private theorem blk_6400 (j : ℕ) (hlo : 6400 ≤ j) (hhi : j ≤ 6449) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, by decide +kernel, by decide +kernel⟩
  · exact ⟨32, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨96, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩

private theorem blk_6450 (j : ℕ) (hlo : 6450 ≤ j) (hhi : j ≤ 6499) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨24, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨26, by decide +kernel, by decide +kernel⟩
  · exact ⟨34, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨60, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨21, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨50, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨70, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨44, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨16, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide +kernel⟩
  · exact ⟨6, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨8, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩

private theorem blk_6500 (j : ℕ) (hlo : 6500 ≤ j) (hhi : j ≤ 6500) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  interval_cases j
  · exact ⟨6, by decide +kernel, by decide +kernel⟩

private theorem grp_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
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
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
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
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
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
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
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

private theorem grp_4000 (j : ℕ) (hlo : 4000 ≤ j) (hhi : j ≤ 4999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  rcases Nat.lt_or_ge j 4050 with g4049 | g4049
  · exact blk_4000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4100 with g4099 | g4099
  · exact blk_4050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4150 with g4149 | g4149
  · exact blk_4100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4200 with g4199 | g4199
  · exact blk_4150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4250 with g4249 | g4249
  · exact blk_4200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4300 with g4299 | g4299
  · exact blk_4250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4350 with g4349 | g4349
  · exact blk_4300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4400 with g4399 | g4399
  · exact blk_4350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4450 with g4449 | g4449
  · exact blk_4400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4500 with g4499 | g4499
  · exact blk_4450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4550 with g4549 | g4549
  · exact blk_4500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4600 with g4599 | g4599
  · exact blk_4550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4650 with g4649 | g4649
  · exact blk_4600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4700 with g4699 | g4699
  · exact blk_4650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4750 with g4749 | g4749
  · exact blk_4700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4800 with g4799 | g4799
  · exact blk_4750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4850 with g4849 | g4849
  · exact blk_4800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4900 with g4899 | g4899
  · exact blk_4850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4950 with g4949 | g4949
  · exact blk_4900 j (by omega) (by omega)
  exact blk_4950 j (by omega) (by omega)

private theorem grp_5000 (j : ℕ) (hlo : 5000 ≤ j) (hhi : j ≤ 5999) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  rcases Nat.lt_or_ge j 5050 with g5049 | g5049
  · exact blk_5000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5100 with g5099 | g5099
  · exact blk_5050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5150 with g5149 | g5149
  · exact blk_5100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5200 with g5199 | g5199
  · exact blk_5150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5250 with g5249 | g5249
  · exact blk_5200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5300 with g5299 | g5299
  · exact blk_5250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5350 with g5349 | g5349
  · exact blk_5300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5400 with g5399 | g5399
  · exact blk_5350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5450 with g5449 | g5449
  · exact blk_5400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5500 with g5499 | g5499
  · exact blk_5450 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5550 with g5549 | g5549
  · exact blk_5500 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5600 with g5599 | g5599
  · exact blk_5550 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5650 with g5649 | g5649
  · exact blk_5600 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5700 with g5699 | g5699
  · exact blk_5650 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5750 with g5749 | g5749
  · exact blk_5700 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5800 with g5799 | g5799
  · exact blk_5750 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5850 with g5849 | g5849
  · exact blk_5800 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5900 with g5899 | g5899
  · exact blk_5850 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5950 with g5949 | g5949
  · exact blk_5900 j (by omega) (by omega)
  exact blk_5950 j (by omega) (by omega)

private theorem grp_6000 (j : ℕ) (hlo : 6000 ≤ j) (hhi : j ≤ 6500) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  rcases Nat.lt_or_ge j 6050 with g6049 | g6049
  · exact blk_6000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6100 with g6099 | g6099
  · exact blk_6050 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6150 with g6149 | g6149
  · exact blk_6100 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6200 with g6199 | g6199
  · exact blk_6150 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6250 with g6249 | g6249
  · exact blk_6200 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6300 with g6299 | g6299
  · exact blk_6250 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6350 with g6349 | g6349
  · exact blk_6300 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6400 with g6399 | g6399
  · exact blk_6350 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6450 with g6449 | g6449
  · exact blk_6400 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6500 with g6499 | g6499
  · exact blk_6450 j (by omega) (by omega)
  exact blk_6500 j (by omega) (by omega)

private theorem small (j : ℕ) (hlo : 0 ≤ j) (hhi : j ≤ 6500) :
    ∃ k : ℕ, 1 ≤ collatzStep^[k] (4*j+3) ∧ collatzStep^[k] (4*j+3) < 4*j+3 := by
  rcases Nat.lt_or_ge j 1000 with g999 | g999
  · exact grp_0 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 2000 with g1999 | g1999
  · exact grp_1000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 3000 with g2999 | g2999
  · exact grp_2000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 4000 with g3999 | g3999
  · exact grp_3000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 5000 with g4999 | g4999
  · exact grp_4000 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 6000 with g5999 | g5999
  · exact grp_5000 j (by omega) (by omega)
  exact grp_6000 j (by omega) (by omega)

/-- The finite range `n ≤ 26003` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 26003 → n % 4 = 3 →
    (¬ ∃ a b c m q : ℕ, 0 < m ∧ m % 2 = 1 ∧ 0 < q ∧ q % 2 = 1 ∧
      0 < b ∧ 0 < c ∧ n = 2 ^ a * m ∧ 3 * m + 1 = 2 ^ b * q ∧
      3 * q + 1 = 2 ^ c) →
    ∃ k : ℕ, 1 ≤ collatzStep^[k] n ∧ collatzStep^[k] n < n

/-- The open range `n > 26003`. -/
def H2 : Prop :=
  ∀ n : ℕ, 26003 < n → n % 4 = 3 →
    (¬ ∃ a b c m q : ℕ, 0 < m ∧ m % 2 = 1 ∧ 0 < q ∧ q % 2 = 1 ∧
      0 < b ∧ 0 < c ∧ n = 2 ^ a * m ∧ 3 * m + 1 = 2 ^ b * q ∧
      3 * q + 1 = 2 ^ c) →
    ∃ k : ℕ, 1 ≤ collatzStep^[k] n ∧ collatzStep^[k] n < n

theorem H1_holds : H1 := by
  intro n hle hm _
  obtain ⟨j, rfl⟩ : ∃ j, n = 4*j+3 := ⟨n / 4, by omega⟩
  exact small j (Nat.zero_le j) (by omega)

theorem main : H1 → H2 → OMA.R_mse_2279379_R1.H2 := by
  intro h1 h2 n hm hx
  by_cases hle : n ≤ 26003
  · exact h1 n hle hm hx
  · exact h2 n (by omega) hm hx

end OMA.R_mse_2279379_R1_H2_R1
