import OMAStatements.S_mo_290917

open OMA.S_mo_290917 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hkan k
    exact (h.homEquivOfIsLeftKanExtension η k).bijective
  · intro hbij
    refine ⟨⟨Limits.IsInitial.ofUniqueHom
      (fun y => StructuredArrow.homMk ((hbij y.right).surjective y.hom).choose
        ((hbij y.right).surjective y.hom).choose_spec) ?_⟩⟩
    intro y m
    ext x
    have hmeq : m.right = ((hbij y.right).surjective y.hom).choose := by
      apply (hbij y.right).injective
      have hm : η ≫ Functor.whiskerLeft g m.right = y.hom := by
        have hw := m.w
        dsimp at hw
        exact hw
      exact hm.trans ((hbij y.right).surjective y.hom).choose_spec.symm
    exact congr_arg (fun t : h ⟶ y.right => t.app x) hmeq
