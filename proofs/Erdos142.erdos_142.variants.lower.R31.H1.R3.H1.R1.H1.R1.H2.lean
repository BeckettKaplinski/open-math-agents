import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1

/-! Take `t = {i | b i = inr j for some j ∈ s}` (nonempty: `b` hits every `inr j`) and
`v i = (b i).elim id w`, then check the cases `b i = inl x`, `b i = inr j` with `j ∈ s`, and with `j ∉ s`. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1.H2 := by
  intro k m n b hb s hs w
  refine ⟨Finset.univ.filter (fun i => ∃ j ∈ s, b i = Sum.inr j), ?_,
    fun i => (b i).elim id w, ?_⟩
  · obtain ⟨j, hj⟩ := hs
    obtain ⟨i, hi⟩ := hb j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hi⟩⟩
  · intro a i
    rcases hbi : b i with x | j
    · have hni : i ∉ Finset.univ.filter (fun i => ∃ j ∈ s, b i = Sum.inr j) := by
        rw [Finset.mem_filter]
        rintro ⟨_, j, _, hj⟩
        rw [hbi] at hj
        exact Sum.inl_ne_inr hj
      rw [if_neg hni]
      simp [hbi]
    · by_cases hj : j ∈ s
      · have hi : i ∈ Finset.univ.filter (fun i => ∃ j ∈ s, b i = Sum.inr j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hbi⟩
        rw [if_pos hi]
        simp [hj]
      · have hni : i ∉ Finset.univ.filter (fun i => ∃ j ∈ s, b i = Sum.inr j) := by
          rw [Finset.mem_filter]
          rintro ⟨_, j', hj', hj'eq⟩
          rw [hbi] at hj'eq
          cases hj'eq
          exact hj hj'
        rw [if_neg hni]
        simp [hbi, hj]
