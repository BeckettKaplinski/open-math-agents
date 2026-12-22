import OMAReductions.R_oeis_a083561_R1

open OMA.S_oeis_a083561

theorem OMA.solution : OMA.R_oeis_a083561_R1.H1 := by
  refine ⟨fun n hn1 => ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun h2 => (Filter.tendsto_add_atTop_iff_nat 7).mp h2⟩
  rcases n with _ | k
  · omega
  · rcases k with _ | m
    · decide
    · simp only [a, seqRev, List.headD_cons]
      omega
