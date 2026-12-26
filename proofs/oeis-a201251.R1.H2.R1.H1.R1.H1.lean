import OMAReductions.R_oeis_a201251_R1_H2_R1_H1_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a201251_R1_H2_R1_H1_R1.H1`:
No `p ≤ 300` is a prime septuplet start `(p, p+2, p+8, p+12, p+14, p+18, p+20)`
(the least prime septuplet start is `5639`), so the hypothesis `p ≤ 300 ∧ IsSeptStart p`
is vacuously false, certified by `decide +kernel`.
-/

open OMA.S_oeis_a201251

private lemma no_septStart_le_300 :
    ∀ p ∈ Finset.range 301,
      ¬ (p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧
         (p + 14).Prime ∧ (p + 18).Prime ∧ (p + 20).Prime) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a201251_R1_H2_R1_H1_R1.H1 := by
  intro p _ hp300 hsept _ _ _ _
  exact False.elim (no_septStart_le_300 p (Finset.mem_range.mpr (by omega)) hsept)
