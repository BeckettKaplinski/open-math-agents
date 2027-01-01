import OMAStatements.S_mo_237449_c2

theorem OMA.solution : type_of% @OMA.S_mo_237449_c2.main := by
  classical
  intro R σ _
  constructor
  · rintro ⟨K, hK, ⟨e⟩⟩
    letI := hK
    refine ⟨?_, ?_, ?_, K, hK, e.toRingHom.comp MvPolynomial.C,
      fun i => e (MvPolynomial.X i), ?_, ?_⟩
    · intro a b
      apply e.symm.injective
      simp only [map_mul, mul_comm]
    · exact e.symm.injective.isDomain e.symm
    · intro h
      letI := h
      exact Infinite.of_injective e e.injective
    · apply top_unique
      intro r hr
      clear hr
      obtain ⟨p, rfl⟩ := e.surjective r
      induction p using MvPolynomial.induction_on with
      | C c =>
        exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
      | add p q hp hq =>
        rw [map_add]
        exact Subring.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact Subring.mul_mem _ hp (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
    · intro y
      refine ⟨e.toRingHom.comp ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => e.symm (y i))).comp e.symm.toRingHom), ?_, ?_⟩
      · intro c
        simp
      · intro i
        simp
  · rintro ⟨hc, hd, hi, K, hK, ι, x, hg, hu⟩
    letI := hK
    letI := hd
    letI : CommRing R := { ‹Ring R› with mul_comm := hc }
    let g : MvPolynomial σ K →+* R := MvPolynomial.eval₂Hom ι x
    have hgC (c : K) : g (MvPolynomial.C c) = ι c := by simp [g]
    have hgX (i : σ) : g (MvPolynomial.X i) = x i := by simp [g]
    have hs : Function.Surjective g := by
      intro r
      have hle : Subring.closure (Set.range ι ∪ Set.range x) ≤ g.range := by
        apply Subring.closure_le.mpr
        rintro a (⟨c, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨MvPolynomial.C c, hgC c⟩
        · exact ⟨MvPolynomial.X i, hgX i⟩
      exact hle (hg.symm ▸ Subring.mem_top r)
    have he (y : σ → R) : ∃ f : R →+* R,
        f.comp g = MvPolynomial.eval₂Hom ι y := by
      obtain ⟨f, hC, hX⟩ := hu y
      refine ⟨f, ?_⟩
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa [hgC] using hC c
      · intro i
        simpa [hgX] using hX i
    have hinj : Function.Injective g := by
      intro p q hpq
      have hv (y : σ → R) :
          MvPolynomial.eval₂ ι y p = MvPolynomial.eval₂ ι y q := by
        obtain ⟨f, hf⟩ := he y
        change MvPolynomial.eval₂Hom ι y p = MvPolynomial.eval₂Hom ι y q
        rw [← hf]
        exact congrArg f hpq
      by_cases hσ : Nonempty σ
      · letI := hi hσ
        apply MvPolynomial.map_injective ι ι.injective
        apply MvPolynomial.funext
        intro y
        simpa [MvPolynomial.eval_map] using hv y
      · letI : IsEmpty σ := not_nonempty_iff.mp hσ
        obtain ⟨a, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K σ).symm.surjective p
        obtain ⟨b, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K σ).symm.surjective q
        rw [MvPolynomial.isEmptyRingEquiv_symm_apply,
          MvPolynomial.isEmptyRingEquiv_symm_apply, hgC, hgC] at hpq
        rw [ι.injective hpq]
    exact ⟨K, hK, ⟨RingEquiv.ofBijective g ⟨hinj, hs⟩⟩⟩
