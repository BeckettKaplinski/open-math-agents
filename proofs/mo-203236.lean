import OMAStatements.S_mo_203236

open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  refine ⟨⟨contMDiff_subtype_val, contMDiff_const, contMDiff_const⟩, ?_, ?_⟩
  · intro E _ _ _ Y _ _ _ _ f hf hconst
    have hcont : Continuous f := hf.continuous
    have hdense : Dense ({(0 : ℝ)}ᶜ) := by
      rw [dense_iff_closure_eq]
      refine Set.eq_univ_of_forall fun x => ?_
      by_cases hx : x = 0
      · subst hx
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
        refine ⟨ε / 2, hball ?_, ?_⟩
        · change |ε / 2 - 0| < ε
          rw [sub_zero, abs_of_pos (half_pos hε)]
          linarith
        · change ε / 2 ≠ 0
          linarith
      · exact subset_closure hx
    have hfeq : ∀ x : ℝ, f x = f 1 := by
      have hsub : Set.EqOn f (fun _ => f 1) ({(0 : ℝ)}ᶜ) := fun x hx =>
        hconst ⟨x, hx⟩
      intro x
      exact congrFun (hcont.ext_on hdense continuous_const hsub) x
    refine ⟨fun _ => f 1, ⟨contMDiff_const, hfeq⟩, ?_⟩
    rintro g ⟨_, hg⟩
    funext p
    have hp : p = 0 := Subsingleton.elim p 0
    subst hp
    exact (hg 1).symm
  · refine ⟨fun x => if x = 0 then true else false, ?_, ?_, ?_⟩
    · intro n p _
      exact Set.mem_univ _
    · intro u
      have hu : (u : ℝ) ≠ 0 := u.2
      simp [hu]
    · rintro ⟨g, hg⟩
      have h0 : true = g 0 := by simpa using hg 0
      have h1 : false = g 0 := by simpa using hg 1
      have : true = false := h0.trans h1.symm
      cases this
