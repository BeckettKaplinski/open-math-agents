import OMAStatements.S_mo_447468_c2
-- Credit: @TataSatyaPratheek

open CategoryTheory CategoryTheory.Limits OMA.S_mo_447468_c2

theorem OMA.solution : type_of% @OMA.S_mo_447468_c2.main := by
  intro C D _ _ _ _ _ _ L R _ _ adj ι G
  have h1 : (∀ i, IsCompactObj (G i)) → IsGeneratingFamily G → (∀ i, IsCompactObj (L.obj (G i))) →
      ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R := fun hG hGen hLG J => by
    classical
    refine ⟨fun {K} => ?_⟩
    have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) R := by
      let X : J → D := K.obj ∘ Discrete.mk
      let u : (∐ fun j => R.obj (X j)) ⟶ R.obj (∐ X) := Sigma.desc fun j => R.map (Sigma.ι X j)
      have hu : IsIso u := hGen u fun i => by
        let φ := DFinsupp.mapRange (fun j f => adj.homEquiv (G i) (X j) f) fun _ => by simp [Adjunction.homEquiv_unit]
        have hφ : Function.Bijective φ := Function.bijective_iff_has_inverse.2
          ⟨DFinsupp.mapRange (fun j g => (adj.homEquiv (G i) (X j)).symm g) fun _ => by simp [Adjunction.homEquiv_counit],
            fun _ => by ext; simp [φ], fun _ => by ext; simp [φ]⟩
        have hcomm : ∀ x, compactMap (G i) (fun j => R.obj (X j)) (φ x) ≫ u =
            adj.homEquiv (G i) (∐ X) (compactMap (L.obj (G i)) X x) := fun x => by
          induction x using DFinsupp.induction with
          | h0 => simp [φ, Adjunction.homEquiv_unit]
          | ha j f x _ _ ih =>
            have hadd : φ (DFinsupp.single j f + x) = DFinsupp.single j (adj.homEquiv (G i) (X j) f) + φ x := by
              ext k; by_cases hk : k = j
              · subst hk; simp [φ, Adjunction.homEquiv_unit]
              · simp [φ, Ne.symm hk, Adjunction.homEquiv_unit]
            rw [hadd, map_add, Preadditive.add_comp, ih, map_add,
              show ∀ a b : L.obj (G i) ⟶ ∐ X, adj.homEquiv (G i) (∐ X) (a + b) =
                adj.homEquiv (G i) (∐ X) a + adj.homEquiv (G i) (∐ X) b from fun _ _ => by simp [Adjunction.homEquiv_unit]]
            congr 1; simp [compactMap, u, ← adj.homEquiv_naturality_right]
        exact (Function.Bijective.of_comp_iff (fun f => f ≫ u) ((hG i J _).comp hφ)).1
          (by rw [show ((fun f => f ≫ u) ∘ ⇑(compactMap (G i) fun j => R.obj (X j)) ∘ φ) =
            (adj.homEquiv (G i) (∐ X)) ∘ compactMap (L.obj (G i)) X from funext hcomm]
              exact (adj.homEquiv (G i) (∐ X)).bijective.comp (hLG i J X))
      let e : Discrete.functor X ⋙ R ≅ Discrete.functor (fun j => R.obj (X j)) := Discrete.natIso fun _ => Iso.refl _
      exact preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
        ((IsColimit.precomposeInvEquiv e _).1 (IsColimit.ofIsoColimit (coproductIsCoproduct _)
          (Cocones.ext (asIso u) fun ⟨j⟩ => by simp [e, u])))
    exact preservesColimit_of_iso_diagram R Discrete.natIsoFunctor.symm
  have h2 : (∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R) → PreservesFiniteColimits R →
      PreservesColimitsOfSize.{0, 0} R := fun _ _ => preservesColimits_of_preservesCoequalizers_and_coproducts R
  refine ⟨h1, h2, fun hG hGen hLG hstab => ?_⟩
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits R := ⟨fun _ _ _ => inferInstance⟩
  exact h2 (h1 hG hGen hLG) (hstab inferInstance)
