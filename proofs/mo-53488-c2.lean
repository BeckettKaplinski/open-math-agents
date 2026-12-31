import OMAStatements.S_mo_53488_c2

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_53488_c2.main := by
  refine ⟨Scheme.zariskiTopology_le_etaleTopology, ?_,
    .of_le Scheme.etaleTopology_le_proetaleTopology, ?_⟩
  · intro X W ι Z f
    exact Scheme.ofArrows_mem_smallEtaleTopology_iff f
  · intro R A S _ _ _ _ _ _ I _
    refine ⟨?_, fun f => Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f⟩
    intro g h e
    have sep : ⨅ n : ℕ, I ^ n = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply IsHausdorff.haus' (I := I) x
      intro n
      simpa [SModEq.zero] using (show x ∈ I ^ n from (iInf_le (fun k : ℕ => I ^ k) n) hx)
    exact Algebra.FormallyUnramified.ext_of_iInf I sep (AlgHom.congr_fun e)
