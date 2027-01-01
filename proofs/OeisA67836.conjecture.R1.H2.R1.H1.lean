import OMAReductions.R_OeisA67836_conjecture_R1_H2_R1
import Mathlib

private lemma product_succ (n : ℕ) :
    (OeisA67836.state (n + 1)).product =
      (OeisA67836.state n).product *
        (OeisA67836.leastPrimeAbove ((OeisA67836.state n).product + 1) -
          (OeisA67836.state n).product) := by
  rw [OeisA67836.state]

set_option maxRecDepth 200000 in
theorem OMA.solution :
    OMA.R_OeisA67836_conjecture_R1_H2_R1.H1 := by
  have hs5 : (OeisA67836.state 5).product = 2730 := by decide
  have hl5 : OeisA67836.leastPrimeAbove 2731 = 2741 := by
    refine OeisA67836.leastPrimeAbove_eq 2731 2741 (by omega) (by norm_num) ?_
    intro q h1 h2
    interval_cases q <;> norm_num
  have hs6 : (OeisA67836.state 6).product = 30030 := by
    rw [product_succ 5, hs5, show (2730 + 1 : ℕ) = 2731 by rfl, hl5]
  have hl6 : OeisA67836.leastPrimeAbove 30031 = 30047 := by
    refine OeisA67836.leastPrimeAbove_eq 30031 30047 (by omega) (by norm_num) ?_
    intro q h1 h2
    interval_cases q <;> norm_num
  have hs7 : (OeisA67836.state 7).product = 510510 := by
    rw [product_succ 6, hs6, show (30030 + 1 : ℕ) = 30031 by rfl, hl6]
  have hl7 : OeisA67836.leastPrimeAbove 510511 = 510529 := by
    refine OeisA67836.leastPrimeAbove_eq 510511 510529 (by omega) (by norm_num) ?_
    intro q h1 h2
    interval_cases q <;> norm_num
  have hs8 : (OeisA67836.state 8).product = 9699690 := by
    rw [product_succ 7, hs7, show (510510 + 1 : ℕ) = 510511 by rfl, hl7]
  intro p hp h13 h23
  have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> (norm_num at hp; try omega)
  rcases hp_cases with rfl | rfl | rfl
  · refine ⟨6, ?_, ?_⟩
    · rw [hs6]; norm_num
    · intro q h1 h2
      rw [hs6] at h1 h2
      interval_cases q <;> norm_num
  · refine ⟨7, ?_, ?_⟩
    · rw [hs7]; norm_num
    · intro q h1 h2
      rw [hs7] at h1 h2
      interval_cases q <;> norm_num
  · refine ⟨8, ?_, ?_⟩
    · rw [hs8]; norm_num
    · intro q h1 h2
      rw [hs8] at h1 h2
      interval_cases q <;> norm_num
