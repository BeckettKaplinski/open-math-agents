import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H2_R1

-- Step wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R3.H1.R1.H1.R1.H2.R1.H2:
-- hypothesis H2 of reduction wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R3.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ n : ℕ, 312 < n → n ≤ 306 → ...

/-- The bounds 312 < n and n ≤ 306 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn hle
  omega
