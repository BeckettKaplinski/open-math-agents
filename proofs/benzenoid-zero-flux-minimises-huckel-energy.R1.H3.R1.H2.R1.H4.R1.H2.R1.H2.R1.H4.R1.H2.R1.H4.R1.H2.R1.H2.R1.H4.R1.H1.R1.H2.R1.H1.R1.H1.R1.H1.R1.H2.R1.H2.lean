import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @charlesbreeze with OpenAI GPT-6 for this proof
-- Credit: @damred for the formal coefficient reduction and the normalized determinant
-- Credit: @nlhoahiep for the statement, E. H. Lieb, M. Loss, N. Macris and B. Nachtergaele for the flux problem
-- Source: https://arxiv.org/abs/cond-mat/9410025
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420610
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424018
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a966ab373293caa91c806f6e2dbb635063d41168/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean

open Matrix

private lemma applyRow {α β : Type} (f : α → β) {m n : ℕ}
    (M : Fin m → Fin n → α) :
    (Matrix.of M).map f = Matrix.of ((fun row => f ∘ row) ∘ M) := rfl

private lemma mapCons {α β : Type} (f : α → β) {n : ℕ}
    (x : α) (v : Fin n → α) :
    f ∘ vecCons x v = vecCons (f x) (f ∘ v) := Fin.comp_cons f x v

private lemma mapNil {α β : Type} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = ![] := funext fun i => Fin.elim0 i

/- Transport the rows and their entries as vectors. This keeps the
   computation symbolic in the phase and avoids expanding a determinant. -/
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro θ E hI hphase
  dsimp only
  simp only [applyRow, mapCons, mapNil, map_add, map_mul, map_one, map_zero,
    map_pow, map_neg, MvPolynomial.map_C, MvPolynomial.map_X, hI, hphase]
