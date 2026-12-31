import OMAStatements.S_mo_290901_c2

open OMA.S_mo_290901_c2

theorem OMA.solution : type_of% @OMA.S_mo_290901_c2.main := by
  intro V W S T
  let P : Complex (V × W) :=
    { faces := {r | Prod.fst '' r ∈ S.faces ∧ Prod.snd '' r ∈ T.faces ∧
        Set.InjOn Prod.fst r ∧ Set.InjOn Prod.snd r}
      finite_face := by
        intro r hr
        change Prod.fst '' r ∈ S.faces ∧ Prod.snd '' r ∈ T.faces ∧
          Set.InjOn Prod.fst r ∧ Set.InjOn Prod.snd r at hr
        exact (S.finite_face _ hr.1).of_finite_image hr.2.2.1
      empty_face := by
        change Prod.fst '' (∅ : Set (V × W)) ∈ S.faces ∧
          Prod.snd '' (∅ : Set (V × W)) ∈ T.faces ∧
          Set.InjOn Prod.fst (∅ : Set (V × W)) ∧
          Set.InjOn Prod.snd (∅ : Set (V × W))
        simp [S.empty_face, T.empty_face]
      vertex := by
        intro v
        change Prod.fst '' ({v} : Set (V × W)) ∈ S.faces ∧
          Prod.snd '' ({v} : Set (V × W)) ∈ T.faces ∧
          Set.InjOn Prod.fst ({v} : Set (V × W)) ∧
          Set.InjOn Prod.snd ({v} : Set (V × W))
        simp [S.vertex, T.vertex]
      downward := by
        intro s t hs hts
        change Prod.fst '' s ∈ S.faces ∧ Prod.snd '' s ∈ T.faces ∧
          Set.InjOn Prod.fst s ∧ Set.InjOn Prod.snd s at hs
        exact ⟨S.downward hs.1 (Set.image_mono hts),
          T.downward hs.2.1 (Set.image_mono hts),
          hs.2.2.1.mono hts, hs.2.2.2.mono hts⟩ }
  refine ⟨P, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨hr.1, hr.2.2.1⟩
  · intro r hr
    exact ⟨hr.2.1, hr.2.2.2⟩
  · intro U A f g hf hg
    let h : U → V × W := fun u => (f u, g u)
    have hh : Nondeg A P h := by
      intro s hs
      have hproj {X : Type} (p : V × W → X)
          (hp : Set.InjOn (p ∘ h) s) : Set.InjOn p (h '' s) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
        exact congrArg h (hp hx hy he)
      have hfst : Prod.fst '' (h '' s) = f '' s := Set.image_image _ _ _
      have hsnd : Prod.snd '' (h '' s) = g '' s := Set.image_image _ _ _
      refine ⟨?_, ?_⟩
      · change Prod.fst '' (h '' s) ∈ S.faces ∧ Prod.snd '' (h '' s) ∈ T.faces ∧
          Set.InjOn Prod.fst (h '' s) ∧ Set.InjOn Prod.snd (h '' s)
        rw [hfst, hsnd]
        exact ⟨(hf s hs).1, (hg s hs).1, hproj Prod.fst (hf s hs).2,
          hproj Prod.snd (hg s hs).2⟩
      · intro x hx y hy he
        exact (hf s hs).2 hx hy (congrArg Prod.fst he)
    constructor
    · refine ⟨h, ⟨hh, rfl, rfl⟩, ?_⟩
      intro k hk
      funext u
      exact Prod.ext (congrFun hk.2.1 u) (congrFun hk.2.2 u)
    · intro hfi _
      exact ⟨h, fun _ _ he => hfi (congrArg Prod.fst he), hh, rfl, rfl⟩
