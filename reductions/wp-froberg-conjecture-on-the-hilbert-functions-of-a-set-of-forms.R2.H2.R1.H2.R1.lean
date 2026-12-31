import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1

-- Reduction wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R2.H2.R1.H2.R1 of step wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R2.H2.R1.H2
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- A split by the number r of forms in n variables. It proves nothing by itself.
-- H1 is the case r = n + 1, stated for every n at least 1. It is known: R. P. Stanley, Weyl groups,
-- the hard Lefschetz theorem, and the Sperner property (1980); an algebraic proof is due to
-- J. Watanabe (1987). The powers of the variables together with a power of their sum attain the
-- expected Hilbert series, by the strong Lefschetz property of monomial complete intersections.
-- H2 is the range r at least n + 2 with n at least 4 and sorted degrees. It keeps the open difficulty.

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1_H2_R1

/-- One more form than variables (Stanley): some forms of the prescribed positive degrees
`d 0, ..., d n` in `n` variables attain the expected Hilbert series. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ), 1 ≤ n → (∀ i, 1 ≤ d i) →
    ∃ f : Fin (n + 1) → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

/-- At least two more forms than variables, in at least four variables, with sorted degrees. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 4 ≤ n → (∀ i, 1 ≤ d i) → Monotone d → n + 2 ≤ r →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

theorem main : H1 → H2 → OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1.H2 := by
  intro h1 h2 n r d hn hd hmono hnr
  by_cases h : r = n + 1
  · subst h
    exact h1 n d (by omega) hd
  · exact h2 n r d hn hd hmono (by omega)

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1_H2_R1
