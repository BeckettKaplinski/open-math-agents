import OMAReductions.R_mo_336352_R1_H2_R1
import Mathlib

/-!
Threshold split of `mo-336352.R1.H2.R1.H2` at `k = 2150`.

`H1` is the finite range `k ≤ 2150`, proved below as `H1_holds`: for every `1 ≤ k ≤ 2150` either an
explicit `(a, b, c)` with `c ≠ 2` is given, or a prime factor of `48 k^2 + 1` that is `5` or `7`
mod `8` contradicts the hypothesis. `H2` is the open range `k > 2150`.
-/

namespace OMA.R_mo_336352_R1_H2_R1_H2_R1

private theorem blk_1 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 50)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact absurd (h 7 (by norm_num) (by norm_num)) (by decide)
  · exact ⟨2, 1, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 321, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 2, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3485, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 194, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 9, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨302, 3, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_51 (k : ℕ) (hlo : 51 ≤ k) (hhi : k ≤ 100)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨174, 3, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 6, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 33293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 52, 62, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 37325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 38369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 6, 309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 10658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 42689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 43805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 5480, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 48413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 49601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130, 1, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 8969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, 1, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 54497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 55757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 9833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 17153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 2311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 60941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 62273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 16742, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨244, 8, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 17462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 67745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 69149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 3, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 1659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_101 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 150)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨14, 1, 8957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 74909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 76385, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 9497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨112, 28, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 82433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 83981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 1445, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 16754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 8369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 90317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 91937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 27521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 25058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 2497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 98561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 100253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 3952, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 12644, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 27741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 107165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 108929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 32561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨176, 3, 291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 1, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 116129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 117965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 36341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 125453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 127361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 34022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 1, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 25610, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 135137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 137117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨306, 9, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 37137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 42101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 145181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 147233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 15, 713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨168, 4, 305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 155585, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 157709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 4274, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 31154, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_151 (k : ℕ) (hlo : 151 ≤ k) (hhi : k ≤ 200)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨3, 2, 43202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 166349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 168545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 16109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 9718, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨292, 10, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 177473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 179741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 11099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 2, 3586, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 22760, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 188957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 191297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 57653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 7241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 200801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 203213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 12539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 10301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 2, 1622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 213005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 215489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 64853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 38453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 225569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 228125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 1808, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨184, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨168, 220, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 238493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 241121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 4, 2045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 12, 912, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 30377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 251777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 254477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 67682, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 6, 2037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 69122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 265421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 268193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨354, 1, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨128, 12, 228, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 2834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 279425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 282269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 83861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 17561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_201 (k : ℕ) (hlo : 201 ≤ k) (hhi : k ≤ 250)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨10, 1, 50153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 293789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 296705, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 1, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 52169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 10253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 308513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 311501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 92501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 83558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 16, 674, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 323597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 326657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 63410, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 5089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 98801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 339041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 342173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 4850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 13507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 92541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 354845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 358049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 44057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 9746, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 108161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 371009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 374285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 99362, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 65669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 8, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 387533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 390881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 67973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 104637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 17285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 404417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 407837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 20360, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 7459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 421661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 425153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 12389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 114662, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 439265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 442829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨156, 3, 1303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 132353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_251 (k : ℕ) (hlo : 251 ≤ k) (hhi : k ≤ 300)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨12, 2, 27659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 457229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 460865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 122241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 90, 555, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 9, 4905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 475553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 479261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 83273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 143153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 8285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 494237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 498017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨134, 1, 6257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 61661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 16869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 513281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 517133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 4, 5000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 49517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 26177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 532685, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 536609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44, 3, 5619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 15737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 552449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 556445, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 107780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 24977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 9, 905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 572573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 576641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 170801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 25877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 154982, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 593057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 597197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 18113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 34018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 34253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 613901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 618113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 183041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 13, 833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 24451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 635105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 639389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 234, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 16, 296, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_301 (k : ℕ) (hlo : 301 ≤ k) (hhi : k ≤ 350)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨6, 1, 191861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 656669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 661025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨272, 40, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130, 1, 8609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 82217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 678593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 683021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 83837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 17833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 204821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 700877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 705377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 12, 2379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 30794, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 12269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 723521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 728093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 13037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨208, 10, 455, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 127913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 746525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 751169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 198902, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88, 2, 6193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 19421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 769889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 774605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨134, 3, 2649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 206337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 151700, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 793613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 798401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 18507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 237653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 817697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 822557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 32071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 220322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 842141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 847073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 163850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 252053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 148613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 866945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 871949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨220, 2, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 152069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_351 (k : ℕ) (hlo : 351 ≤ k) (hhi : k ≤ 400)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨98, 19, 605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 892109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 897185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 34438, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 30449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 31250, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 917633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 922781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 4, 12020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨118, 1, 13217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨152, 3, 2811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 943517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 948737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 58169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 1, 8429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 90989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 969761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 975053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 288341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 189554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 190580, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 996365, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1001729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 1, 9893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 174569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 96029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1023329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1028765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 304181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 58409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 275042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1050653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1056161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 204170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨270, 16, 314, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 315521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1078337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1083917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨316, 18, 243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 36749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 134237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1106381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1112033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨286, 1, 6521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 1, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 332081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1134785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1140509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 32198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 303158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_401 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 450)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨198, 72, 102, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1163549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1169345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 202613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 72011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 312321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1192673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1198541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 231620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 232754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 320061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1222157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1228097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12, 5772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 75611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨115, 4, 3620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1252001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1258013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 119249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 373553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 71693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1282205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1288289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 66, 1186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 342237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨183, 14, 650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1312769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1318925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 161597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 391553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 26021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1343693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1349921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 5, 5429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 2, 8129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 67757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1374977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1381277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 2, 22166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 50873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 69320, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1406621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1412993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 373521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 2, 14201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 87329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1438625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1445069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 381981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨208, 16, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_451 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 500)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨7, 10, 27842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1470989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1477505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 436481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 392258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 91289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1503713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1510301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 45690, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 65669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 294260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1536797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1543457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 455921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨261, 6, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 269573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1570241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1576973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 88973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 193961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 469781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1604045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1610849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 425702, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 312404, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 429302, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1638209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1645085, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 27905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68, 40, 770, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 489941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1672733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1679681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 77369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 64642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4, 30260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1707617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1714637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 46034, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 37097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 299273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1742861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1749953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 6, 6978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 304169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 42376, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1778465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1785629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨338, 1, 8849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 2, 28754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_501 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 550)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨2, 3, 475581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1814429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1821665, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 61373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 540053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 81569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1850753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1858061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 6, 14619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 105209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 229277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1887437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1894817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 231977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 561653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨378, 9, 725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1924481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1931933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 70781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 335669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨267, 2, 5234, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1961885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1969409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 340853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 187217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 383090, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1999649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2007245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨234, 33, 329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 3, 9037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 534242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2037773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2045441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 47307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 194417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 252260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2076257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2083997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 615221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 2, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 63473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2115101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2122913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 560721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨132, 9, 2319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨185, 12, 1236, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2154305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2162189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 638261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨394, 1, 9221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_551 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 600)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨312, 2, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2193869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2201825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 85651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 270461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 654641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2233793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2241821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 2, 22409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨117, 18, 1362, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 4, 19010, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2274077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2282177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 88771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨213, 2, 7718, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 678401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2314721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2322893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨218, 1, 17849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 32133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 617762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2355725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2363969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 117437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 81524, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 102965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2397089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2405405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 147179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 68036, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 70244, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2438813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2447201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 105845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 4, 9809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 3, 6469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2480897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2489357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 3, 11161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 737153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 483620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2523341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2531873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 45691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, 4, 13544, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 311897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2566145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2574749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 145133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 762353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_601 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 650)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨28, 2, 67027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2609309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2617985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 3, 8193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 506804, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 4, 34250, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2652833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2661581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 45569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 163361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 463433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2696717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2705537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 50453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 42953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 104278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2740961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2749853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 122069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 168761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 80249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2785565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2794529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 824561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨333, 2, 6038, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 742502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2830529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2839565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨201, 54, 330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 549554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 270449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2875853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2884961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 851201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨274, 1, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 502133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2921537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2930717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 773661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 508469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 870101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2967581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2976833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 1, 29333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 788258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 168802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3013985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3023309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨260, 22, 671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 117907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_651 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 700)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨6, 1, 897461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3060749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3070145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨340, 8, 1462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 2, 23798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 113081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3107873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3117341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 79361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 80833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 191819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3155357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3164897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 835382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 548969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 840422, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3203201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3212813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 555593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 621554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 3, 17599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3251405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3261089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 2, 63634, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 964853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 87974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3299969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3309725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨198, 1, 27989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 80, 545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 49249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3348893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3358721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 317789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 993653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 88, 692, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3398177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3408077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 192022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 4, 15929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 904701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3447821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3457793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 597893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 668804, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 2, 34739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3497825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3507869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨118, 1, 49829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨266, 1, 22133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_701 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 750)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨20, 4, 59765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3548189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3558305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 939062, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 60449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 6, 17438, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3598913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3609101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1064501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 97046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 34797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3649997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3660257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 133961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 968637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 450137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3701441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3711773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1094741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 94733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 984962, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3753245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3763649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 27, 9937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 10, 23390, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1116161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3805409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3815885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1006941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨182, 3, 9597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 71513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3857933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3868481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1020801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 218518, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1147121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3910817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3921437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 194657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1037558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 482120, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3964061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3974753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨205, 2, 13906, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 4, 51764, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 4, 28580, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4017665, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4028429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨370, 8, 1762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 174569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_751 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 800)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨20, 3, 93567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4071629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4082465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨304, 11, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44, 3, 42663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 709493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4125953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4136861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1091522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1223153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1097282, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4180637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4191617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 162892, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 6, 16734, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 64597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4235681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4246733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 165031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1255553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 211880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4291085, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4302209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 263009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 73049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 214637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4346849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4358045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 169351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1152758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 757193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4402973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4414241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 269849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 764969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 118934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4459457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4470797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 9, 16965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 423917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1185501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4516301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4527713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1335041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 117283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 82051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4573505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4584989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1209602, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 434717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_801 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 850)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨14, 1, 563357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4631069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4642625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1368881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 83021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨237, 2, 14114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4688993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4700621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, 6, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 814469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1392821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4747277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4758977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 822533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 291611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1261622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4805921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4817693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨264, 12, 1948, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 129446, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1427381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4864925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4876769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 274642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 275309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 944690, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4924289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4936205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨214, 1, 38597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80, 7, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 2, 12562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4984013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4996001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 2, 42226, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1321058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨348, 2, 10337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5044097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5056157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 873833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 251501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 9, 14625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5104541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5116673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 144068, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1512053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨168, 2, 21947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5165345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5177549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨258, 1, 33569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 230177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_851 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 900)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨46, 1, 190301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5226509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5238785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 102161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1548053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 133901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5288033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5300381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 4, 44570, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75, 10, 9134, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨206, 3, 11793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5349917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5362337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 3, 29179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 208807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 303353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5412161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5424653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 83137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 164147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨319, 8, 2764, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5474765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5487329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨115, 2, 34246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨310, 1, 29669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨164, 3, 15339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5537729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5550365, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1636181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 679961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 99437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5601053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5613761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 77714, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 193124, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1487361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5664737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5677517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1673621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1096754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1099220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5728781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5741633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨266, 1, 36101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 248594, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1700081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5793185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5806109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 709640, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1534737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_901 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 950)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨10, 1, 1007753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5857949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5870945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1131530, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1551837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1738241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5923073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5936141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨155, 6, 8358, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 8, 9452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1572482, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5988557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6001697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 337913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨168, 2, 25673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 1, 57977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6054401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6067613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1600221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 279545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 744797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6120605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6133889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 749657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨164, 3, 17103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1064453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6187169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6200525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 42973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1831553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 2, 121414, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6254093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6267521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 1, 55193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨326, 1, 32213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 182309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6321377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6334877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨134, 1, 79157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1871153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 315617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6389021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6402593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 36, 3042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 125093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 785780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6457025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6470669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 611729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 7, 13409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_951 (k : ℕ) (hlo : 951 ≤ k) (hhi : k ≤ 1000)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨50, 1, 218513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6525389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6539105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 150987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1132169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 141209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6594113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6607901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1141673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 4, 44474, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 286610, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6663197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6677057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1967921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 817661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 6, 114654, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6732641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6746573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1300100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 106853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨366, 1, 30941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6802445, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6816449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2008961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨133, 2, 36838, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1804881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6872609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6886685, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 420779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨295, 8, 3784, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2037941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6943133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6957281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1201973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 160959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 234893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7014017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7028237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1853282, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 304169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2079701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7085261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7099553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 275731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1875837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨206, 1, 57881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7156865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7171229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 165567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 133829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1001 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1050)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨20, 4, 121865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7228829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7243265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (h 31 (by norm_num) (by norm_num)) (by decide)
  · exact ⟨264, 9, 3939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 888617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7301153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7315661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 279778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 4, 41684, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 132361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7373837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7388417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1948161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2181653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 22, 5162, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7446881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7461533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨326, 1, 38261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 456761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 248529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7520285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7535009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 2, 33142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2224853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 6, 19914, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7594049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7608845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨234, 1, 54377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 465761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 262100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7668173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7683041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1480370, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 4, 61604, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 232763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7742657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7757597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 234113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 335669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨95, 34, 3050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7817501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7832513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 957017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 441718, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1358213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7892705, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7907789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2330261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨370, 1, 35789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1051 (k : ℕ) (hlo : 1051 ≤ k) (hhi : k ≤ 1100)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨229, 2, 24838, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7968269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 7983425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 4, 24980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 756017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨187, 40, 1352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8044193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8059421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2374901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1555754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 494219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8120477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8135777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨105, 6, 16918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 770417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2406401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8197121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8212493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1003400, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 319507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1423913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8274125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8289569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨234, 1, 59237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1434569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2451761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8351489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8367005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 414977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 325507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 115572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8429213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8444801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2226422, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1033661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 151097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8507297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8522957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 101893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2251137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 481462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8585741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8601473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨214, 1, 67217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2271837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨123, 2, 50342, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8664545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8680349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1672340, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2562353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1101 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1150)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨3, 2, 2296802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8743709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8759585, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1513013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨195, 6, 9814, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨184, 2, 34243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8823233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8839181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 255929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2609153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 172901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8903117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8919137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 226781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 9, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 125945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8983361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 8999453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 271553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨350, 1, 43049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 4, 7880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9063965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9080129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨226, 1, 67181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 332573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1113257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9144929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9161165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1582313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 12, 55118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 4, 119300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9226253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9242561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2723201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 311249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, 3, 68421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9307937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9324317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2458082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 270437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 201149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9389981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9406433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2771441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 243283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 3, 135471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9472385, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9488909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 162209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 171259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1151 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1200)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨6, 1, 2805461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9555149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9571745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, 9, 22185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨290, 3, 15069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 372931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9638273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9654941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 331220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2549558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2854421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9721757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9738497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1876010, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52, 24, 9939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2576001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9805601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9822413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44, 3, 102279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1201961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 931409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9889805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9906689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨117, 18, 5986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 492104, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1914890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9974369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 9991325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2633762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 496301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 564173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10059293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10076321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 446609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2973653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1235060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10144577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10161677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 450389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2683137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1760873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10230221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10247393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 625889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3024053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2710262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10316225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10333469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 401191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 4, 184484, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1201 (k : ℕ) (hlo : 1201 ≤ k) (hhi : k ≤ 1250)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨204, 11, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10402589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10419905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 380921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 314897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨266, 3, 17913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10489313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10506701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2769501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88, 2, 85843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1287677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10576397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10593857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1001069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2797058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1835573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10663841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10681373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3146741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1847669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨358, 12, 3192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10751645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10769249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1017629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 658811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 18, 64881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10839809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10857485, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3198581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 244235, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 8, 119372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10928333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 10946081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2885222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 669611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3235121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11017217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11035037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 8, 52834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 76561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 2, 66161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11106461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11124353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 551597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1924169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3287681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11196065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11214029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 1936553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 285533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1251 (k : ℕ) (hlo : 1251 ≤ k) (hhi : k ≤ 1300)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨130, 1, 144833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11286029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11304065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 2, 49702, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨354, 1, 53441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 931005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11376353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11394461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨138, 4, 27620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 3, 70473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, 1, 127493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11467037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11485217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨195, 16, 4688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48, 5, 63515, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 703649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11558081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11576333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 215513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3415553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 443938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11649485, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11667809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2014853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 6, 64029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 714809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11741249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11759645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨154, 5, 20161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3469553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 584897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11833373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11851841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 398333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 358097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 8, 22934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11925857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 11944397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 215161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1461161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3157922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12018701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12037313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2318450, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 468007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 13, 12383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12111905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12130589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3197181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 93170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1301 (k : ℕ) (hlo : 1301 ≤ k) (hhi : k ≤ 1350)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨120, 3, 46267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12205469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12224225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3600881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 187489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2361650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12299393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12318221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1504520, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3251558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 695213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12393677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12412577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3656321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1518344, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨217, 14, 5230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12488321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12507293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2408900, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1183517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3695381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12583325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12602369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨315, 2, 28646, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 3, 33073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 4, 42740, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12678689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12697805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3346562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1201517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3751541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12774413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12793601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1562537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 3, 57337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2215733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12870497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12889757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 332707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨134, 1, 161201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 472541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12966941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12986273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 80, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 644801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨267, 2, 34934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13063745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13083149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 500098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3453158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1351 (k : ℕ) (hlo : 1351 ≤ k) (hhi : k ≤ 1400)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨112, 7, 21779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13160909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13180385, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 3, 120657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3888053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3483921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13258433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13277981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 747053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨166, 5, 21145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2299433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13356317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13375937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨108, 6, 27029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3945653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 6, 49722, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13454561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13474253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3551042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 336, 6492, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 407633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13553165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13572929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 291689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1660061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 191465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13652129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13671965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 27, 12861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 2, 146806, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 367154, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13751453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13771361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2652170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨172, 2, 57451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨294, 1, 78497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13851137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13871117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4085621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2398469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨154, 1, 151097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13951181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13971233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2412293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 463953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 604805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14051585, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14071709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4144661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 792809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1401 (k : ℕ) (hlo : 1401 ≤ k) (hhi : k ≤ 1450)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨13, 2, 793942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14152349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14172545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75, 2, 135686, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨118, 1, 201317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4186241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14253473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14273741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨162, 9, 12625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 633377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 99133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14354957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14375297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 557971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 637877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4246001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14456801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14477213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2499593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 221989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 270233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14559005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14579489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3842102, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 630194, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1381229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14661569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14682125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 569872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 897761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 12, 16912, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14764493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14785121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 20, 39461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨108, 5, 36215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1400669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14867777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14888477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 2, 238166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4391153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 252545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14971421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 14992193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨200, 3, 34167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3956258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 745277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15075425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15096269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 2, 150569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4452353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1451 (k : ℕ) (hlo : 1451 ≤ k) (hhi : k ≤ 1500)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨24, 2, 456593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15179789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15200705, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1856297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 440537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨274, 1, 92957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15284513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15305501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 298181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 9, 36699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨132, 47, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15389597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15410657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4060982, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 217034, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨184, 2, 60163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15495041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15516173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 2, 119702, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨214, 1, 121361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 949979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15600845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15622049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4600961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4122237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3016490, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15707009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15728285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1485809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 601942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2722793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15813533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15834881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4663601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 11, 19283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 459509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15920417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15941837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1505969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 898018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4707701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16027661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16049153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4229121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1962461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨117, 84, 2060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16135265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16156829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 144, 6780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4263158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1501 (k : ℕ) (hlo : 1501 ≤ k) (hhi : k ≤ 1550)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨6, 1, 4771061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16243229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16264865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨124, 2, 94033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1, 146393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2815493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16351553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16373261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨122, 3, 61221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2830469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 8, 179852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16460237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16482017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3173810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3178004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 12, 14701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16569281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16591133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4371842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2028644, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4383362, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16678685, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16700609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, 3, 123141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4924853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 6, 38071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16788449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16810445, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 257377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨210, 3, 36529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88, 14, 17485, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16898573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 16920641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 510323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4989653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2071577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17009057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17031197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2940233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4493558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3288020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17119901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17142113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨274, 5, 16501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 13, 11561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4528641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17231105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17253389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 10, 12254, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 1417869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1551 (k : ℕ) (hlo : 1551 ≤ k) (hhi : k ≤ 1600)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨2, 3, 4557981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17342669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17365025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3343730, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2123144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 6, 28986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17454593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17477021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5146901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 2, 76918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2139560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17566877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17589377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3036533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨270, 1, 108989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 278501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17679521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17702093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5213141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4670337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 457987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17792525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17815169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 818249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 15, 7977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5259761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17905889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 17928605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1008502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2191961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 9, 56205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18019613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18042401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 894317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1706417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5326721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18133697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18156557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4784061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 4, 34724, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 785570, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18248141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18271073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1115489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1728017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 710851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18362945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18385949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 793490, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 9, 28089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1601 (k : ℕ) (hlo : 1601 ≤ k) (hhi : k ≤ 1650)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨3, 12, 715312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18478109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18501185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 292181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 427359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3571250, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18593633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18616781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨212, 4, 29345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5489153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 713218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18709517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18732737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4935782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 685373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4948022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18825761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18849053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 434847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5557553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2307197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18942365, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18965729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 4, 52865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 369893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3282053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19059329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19082765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 740551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 493033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 2, 43889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19176653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19200161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 4, 43970, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 5065058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 852689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19294337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19317917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 2, 376294, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130, 1, 248909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 857909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19412381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19436033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5723441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1188011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5133441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19530785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19554509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 3, 87481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 451659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1651 (k : ℕ) (hlo : 1651 ≤ k) (hhi : k ≤ 1700)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨10, 1, 3383753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19649549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19673345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5793281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3400169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 20, 217454, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19768673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19792541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2416637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 2, 118379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5842421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19888157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 19912097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 760918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5252637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨112, 7, 33119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20008001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20032013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 449687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3861554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 5912981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20128205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20152289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 4, 169265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 11, 22213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1233209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20248769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20272925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5341341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3503669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 6, 143886, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20369693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20393921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3520373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 1012001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1247969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20490977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20515277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 1, 197117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 382229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 1942289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20612621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20636993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 9, 251355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6084053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 694973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20734625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20759069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 9, 216045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2537561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1701 (k : ℕ) (hlo : 1701 ≤ k) (hhi : k ≤ 1750)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨18, 1, 1965329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20856989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20881505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨333, 2, 44882, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6156053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 376891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20979713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21004301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3625673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, 1, 234449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 5546882, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21102797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21127457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1188322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1189709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 412481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21226241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21250973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2594600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 705314, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 570194, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21350045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21374849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 380777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 830407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57, 54, 8790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21474209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21499085, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6330581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨234, 1, 153701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 723953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21598733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21623681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75, 2, 206966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 369857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5710161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21723617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21748637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6404021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 3, 82759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2661437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21848861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21873953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2670617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 60, 33360, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6455681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21974465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 21999629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 1090337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨248, 4, 29669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1751 (k : ℕ) (hlo : 1751 ≤ k) (hhi : k ≤ 1800)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨124, 12, 18978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22100429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22125665, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2089709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 592946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6529841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22226753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22252061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨378, 9, 8425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5869137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4293860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22353437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22378817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 4, 290210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 578083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 5909222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22480481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22505933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, 405241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨122, 9, 26469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3893513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22607885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22633409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5962881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨234, 1, 161801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 2, 174962, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22735649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22761245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5996541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6709553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 389729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22863773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22889441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨395, 34, 2150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2797661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 1136957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 22992257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23017997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨166, 5, 36589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6785153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨295, 4, 26120, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23121101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23146913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 998825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 885442, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4004213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23250305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23276189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1420859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4022069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1801 (k : ℕ) (hlo : 1801 ≤ k) (hhi : k ≤ 1850)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨58, 1, 674969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23379869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23405825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1316393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1076045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 6179942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23509793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23535821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1436699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 860873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 915271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23640077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23666177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 6968321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, 3, 174657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 813170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23770721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23796893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨108, 12, 23522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 80, 5210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 4, 335330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23901725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 23927969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7045361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4134569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2927657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24033089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24059405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4152713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76, 8, 51346, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7099541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24164813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24191201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 3, 64857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨319, 8, 12268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨154, 1, 263237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24296897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24323357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4682660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 523097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7177301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24429341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24455873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 6442742, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1376909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1378402, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24562145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24588749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 20, 65606, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2324717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1851 (k : ℕ) (hlo : 1851 ≤ k) (hhi : k ≤ 1900)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨120, 12, 21916, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24695309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24721985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4267013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 6519837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 379237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24828833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24855581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 964432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2349917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130, 1, 320513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24962717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 24989537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3050777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7365653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 755123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25096961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25123853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 757553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, 5, 44249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, 3, 185601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25231565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25258529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 6654081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7444853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 23, 64021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25366529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25393565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4888580, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 853949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1553339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25501853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25528961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 28, 12023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 432149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨302, 13, 8321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25637537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25664717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 937661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 118, 2822, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1569899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25773581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25800833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 25, 746477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, 10, 59465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨254, 1, 170057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25909985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 25937309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7636661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 3, 69609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1901 (k : ℕ) (hlo : 1901 ≤ k) (hhi : k ≤ 1950)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨170, 1, 255593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26046749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26074145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨133, 2, 140482, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3186461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨300, 3, 39667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26183873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26211341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7717301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 1132169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 1, 231053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26321357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26348897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1209929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52, 4, 170129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7774001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26459201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26486813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 3, 468453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 6984758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨106, 1, 419081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26597405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26625089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨285, 2, 66866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 1034128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7855361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26735969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26763725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 1, 476717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 1039507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7065021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26874893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 26902721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1512953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1514518, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 4, 155810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27014177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27042077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 7123682, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 1050307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4676873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27153821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27181793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 5232650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4696169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3325097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27293825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27321869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3335357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8052353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_1951 (k : ℕ) (hlo : 1951 ≤ k) (hhi : k ≤ 2000)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨34, 1, 1356737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27434189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27462305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨108, 6, 55469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨123, 2, 160178, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2598749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27574913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27603101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 513593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8135153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 2, 53062, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27715997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27744257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7308561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 3, 425089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2625389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27857441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27885773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7345821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4817669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 3411080, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 27999245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28027649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4837253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 1242677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 1211765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28141409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28169885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨340, 8, 13387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 1, 1248977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1587382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28283933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28312481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8335601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 758546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨172, 2, 118129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28426817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28455437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨321, 6, 19306, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3477161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 392052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28570061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28598753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8419841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 3, 410547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨326, 1, 146801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28713665, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28742429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 4960553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 4, 133829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2001 (k : ℕ) (hlo : 2001 ≤ k) (hhi : k ≤ 2050)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨6, 1, 8479061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28857629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 28886465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1763129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 1, 836537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 3533300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29001953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29030861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2741489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1334345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8564021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29146637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29175617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, 1780769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 7693058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 1134211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29291681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29320733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 2768849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 2, 247714, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7738941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29437085, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29466209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1657042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 9, 70599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 1078601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29582849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29612045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1, 994673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨152, 3, 88887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3621917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29728973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29758241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 7838822, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8769653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨205, 8, 23512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29875457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 29904797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨268, 2, 79867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7885137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨247, 4, 40520, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30022301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30051713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 42, 32457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 8856053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨183, 4, 54980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30169505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30198989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨259, 2, 83458, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 20, 80645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2051 (k : ℕ) (hlo : 2051 ≤ k) (hhi : k ≤ 2100)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨3, 2, 7970402, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30317069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30346625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨213, 2, 102002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨314, 1, 161561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 2, 784417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30464993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30494621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 8032701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 5875754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 5273033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30613277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30642977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 8071761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 2, 490454, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 28, 23564, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30761921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30791693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9065141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 8118758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 1, 1734893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30910925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 30940769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 1, 528509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 108, 3756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 1, 576773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31060289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31090205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9152981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 9, 53139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, 3, 139321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31210013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31240001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46, 1, 1141241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨180, 4, 58049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9214721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31360097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31390157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 1, 1555457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 5422469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 8284322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31510541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31540673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44, 3, 328179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 2, 844946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9303281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31661345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31691549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 1, 805121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 6106154, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem blk_2101 (k : ℕ) (hlo : 2101 ≤ k) (hhi : k ≤ 2150)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  interval_cases k
  · exact ⟨28, 24, 60285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31812509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31842785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 6, 249789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨174, 3, 83473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨162, 9, 28205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31964033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 31994381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨184, 2, 124513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3909161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨118, 1, 454469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32115917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32146337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨187, 2, 123094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 5552969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 8483601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32268161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32298653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 5573993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9517553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 1, 695069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32420765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32451329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 12, 354606, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 3067217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 2, 58594, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32573729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32604365, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 8588162, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 9607553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 2, 275686, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32727053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32757761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, 3, 226753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 1252642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨339, 6, 21082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32880737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 32911517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86, 1, 640901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 8677137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨384, 6, 18697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 33034781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 33065633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 5706293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 1284007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 8725862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 33189185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 33220109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 9, 345645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨318, 1, 174617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem grp_1 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 1000)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  rcases Nat.lt_or_ge k 51 with g50 | g50
  · exact blk_1 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 101 with g100 | g100
  · exact blk_51 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 151 with g150 | g150
  · exact blk_101 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 201 with g200 | g200
  · exact blk_151 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 251 with g250 | g250
  · exact blk_201 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 301 with g300 | g300
  · exact blk_251 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 351 with g350 | g350
  · exact blk_301 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 401 with g400 | g400
  · exact blk_351 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 451 with g450 | g450
  · exact blk_401 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 501 with g500 | g500
  · exact blk_451 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 551 with g550 | g550
  · exact blk_501 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 601 with g600 | g600
  · exact blk_551 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 651 with g650 | g650
  · exact blk_601 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 701 with g700 | g700
  · exact blk_651 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 751 with g750 | g750
  · exact blk_701 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 801 with g800 | g800
  · exact blk_751 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 851 with g850 | g850
  · exact blk_801 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 901 with g900 | g900
  · exact blk_851 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 951 with g950 | g950
  · exact blk_901 k (by omega) (by omega) h
  exact blk_951 k (by omega) (by omega) h

private theorem grp_1001 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 2000)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  rcases Nat.lt_or_ge k 1051 with g1050 | g1050
  · exact blk_1001 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1101 with g1100 | g1100
  · exact blk_1051 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1151 with g1150 | g1150
  · exact blk_1101 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1201 with g1200 | g1200
  · exact blk_1151 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1251 with g1250 | g1250
  · exact blk_1201 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1301 with g1300 | g1300
  · exact blk_1251 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1351 with g1350 | g1350
  · exact blk_1301 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1401 with g1400 | g1400
  · exact blk_1351 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1451 with g1450 | g1450
  · exact blk_1401 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1501 with g1500 | g1500
  · exact blk_1451 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1551 with g1550 | g1550
  · exact blk_1501 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1601 with g1600 | g1600
  · exact blk_1551 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1651 with g1650 | g1650
  · exact blk_1601 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1701 with g1700 | g1700
  · exact blk_1651 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1751 with g1750 | g1750
  · exact blk_1701 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1801 with g1800 | g1800
  · exact blk_1751 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1851 with g1850 | g1850
  · exact blk_1801 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1901 with g1900 | g1900
  · exact blk_1851 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 1951 with g1950 | g1950
  · exact blk_1901 k (by omega) (by omega) h
  exact blk_1951 k (by omega) (by omega) h

private theorem grp_2001 (k : ℕ) (hlo : 2001 ≤ k) (hhi : k ≤ 2150)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  rcases Nat.lt_or_ge k 2051 with g2050 | g2050
  · exact blk_2001 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 2101 with g2100 | g2100
  · exact blk_2051 k (by omega) (by omega) h
  exact blk_2101 k (by omega) (by omega) h

private theorem small (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 2150)
    (h : (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3)) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b := by
  rcases Nat.lt_or_ge k 1001 with g1000 | g1000
  · exact grp_1 k (by omega) (by omega) h
  rcases Nat.lt_or_ge k 2001 with g2000 | g2000
  · exact grp_1001 k (by omega) (by omega) h
  exact grp_2001 k (by omega) (by omega) h

/-- The finite range `k ≤ 2150` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2150 → 0 < k → (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b

/-- The open range `k > 2150`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2150 < k → 0 < k → (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b

theorem H1_holds : H1 := fun k hle hk h => small k hk hle h

theorem main : H1 → H2 → OMA.R_mo_336352_R1_H2_R1.H2 := by
  intro h1 h2 k hk h
  by_cases hle : k ≤ 2150
  · exact h1 k hle hk h
  · exact h2 k (by omega) hk h

end OMA.R_mo_336352_R1_H2_R1_H2_R1
