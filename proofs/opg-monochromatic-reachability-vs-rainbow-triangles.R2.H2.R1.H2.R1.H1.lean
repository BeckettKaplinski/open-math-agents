import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1

-- Credit: @PythonProgrammer77

open Relation

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V inst G col
  dsimp only
  intro card T rainbow f arc reach
  have ne (a : V) : a ≠ f a := fun e => T.1 a (by have h := arc a; rw [← e] at h; exact h)
  have two (a : V) : a ≠ f (f a) := by
    intro e
    have h := arc (f a)
    rw [← e] at h
    exact (T.2 a (f a) (ne a)).mp (arc a) h
  have miss (a : V) (k : Fin 3) :
      ¬ TransGen (fun x y => G.Adj x y ∧ col x y = k) (f a) a :=
    fun p => ((reach a a (ne a)).mp ⟨k, p⟩) rfl
  -- In a cyclic triangle on two successive arcs, any repeated colour
  -- involving the closing arc would reach a missed predecessor.
  have turn (a : V) (h : G.Adj (f (f a)) a) :
      col a (f a) = col (f a) (f (f a)) := by
    rcases rainbow _ _ _ (arc a) (arc (f a)) h with e | e | e
    · exact e
    · exact (miss a _ (.tail (.single ⟨arc (f a), rfl⟩) ⟨h, e.symm⟩)).elim
    · exact (miss (f a) _ (.tail (.single ⟨h, rfl⟩) ⟨arc a, e⟩)).elim
  have three (a : V) : a ≠ f (f (f a)) := by
    intro e
    have h := arc (f (f a))
    rw [← e] at h
    have bad := miss (f (f a)) (col a (f a))
    rw [← e] at bad
    exact bad (.tail (.single ⟨arc a, rfl⟩) ⟨arc (f a), (turn a h).symm⟩)
  have four (a : V) : f (f (f (f a))) = a := by
    have h : ({a, f a, f (f a), f (f (f a))} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [card, ne, two, three]
    have m := h.symm ▸ (Finset.mem_univ (f (f (f (f a)))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with e | e | e | e
    · exact e
    · exact (three (f a) e.symm).elim
    · exact (two (f (f a)) e.symm).elim
    · exact (ne (f (f (f a))) e.symm).elim
  let c := fun a => col a (f a)
  -- Each diagonal forces one of the two opposite colour equalities.
  have diag (a : V) : c a = c (f a) ∨ c (f (f a)) = c (f (f (f a))) := by
    by_cases h : G.Adj (f (f a)) a
    · exact Or.inl (turn a h)
    · right
      apply turn (f (f a))
      rw [four]
      exact (T.2 _ _ (two a)).mpr h
  have noRun (a : V) (h : c a = c (f a)) (j : c (f a) = c (f (f a))) : False := by
    have bad := miss (f (f (f a))) (c a)
    rw [four] at bad
    exact bad (.tail (.tail (.single ⟨arc a, rfl⟩)
      ⟨arc (f a), h.symm⟩) ⟨arc (f (f a)), (h.trans j).symm⟩)
  have diff (a : V) (h : c a = c (f a)) : False := by
    rcases diag (f a) with j | j
    · exact noRun a h j
    · apply noRun (f (f (f a))) j
      rw [four]
      exact h
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact (diag a).elim (diff a) (diff (f (f a)))
