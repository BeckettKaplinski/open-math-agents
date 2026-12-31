import FormalConjectures.WrittenOnTheWallII.Test

/-! Shorter proof: one unused simp lemma dropped, the unfold folded into the rewrite. -/

open Polynomial SimpleGraph Matrix Fin Multiset

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  rw [cvetkovic,
    show ((completeGraph (Fin 4)).adjMatrix ℝ).charpoly =
        (({3, -1, -1, -1} : Multiset ℝ).map (X - C ·)).prod by
      simp [charpoly, det_succ_row_zero, sum_univ_succ, succAbove, map_ofNat]
      ring,
    roots_multiset_prod_X_sub_C]
  norm_num [countP_eq_card_filter, filter_singleton]
