import OMAStatements.S_mo_352462
import Mathlib
-- Credit: @pankajarm
-- Under antisymmetry conjugacy is subconjugacy both ways, so every stratum step is transitivity of subconjugacy.
open OMA.S_mo_352462 Set MulAction

lemma T {G} [Group G] {A B C : Subgroup G} : SubConjSubgroup A B → SubConjSubgroup B C → SubConjSubgroup A C :=
  fun ⟨g, h⟩ ⟨k, l⟩ ↦ ⟨k * g, fun a b ↦ by simpa [mul_assoc] using l _ (h a b)⟩

lemma C {G} [Group G] {A B : Subgroup G} : IsConjSubgroup A B → SubConjSubgroup A B ∧ SubConjSubgroup B A :=
  fun ⟨g, h⟩ ↦ ⟨⟨g, fun a ↦ (h a).1⟩, g⁻¹, fun a b ↦ (h _).2 (by simpa [mul_assoc])⟩

theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  intro G X _ _ _ _ _ _ _ _ _ K k
  refine ⟨fun x ↦ isClosed_eq (by fun_prop : Continuous fun g : G ↦ g • x) continuous_const, ?_, ?_⟩
  · convert isClosed_biInter fun h (_ : h ∈ K) ↦ (k.preimage (by fun_prop : Continuous fun g : G ↦ g * h * g⁻¹)).inter (k.preimage (by fun_prop : Continuous fun g : G ↦ g⁻¹ * h * g))
    ext g
    simp only [mem_iInter]
    exact ⟨fun i h j ↦ ⟨(Subgroup.mem_normalizer_iff.1 i h).1 j, (Subgroup.mem_normalizer_iff''.1 i h).1 j⟩, fun i ↦ Subgroup.mem_normalizer_iff.2 fun h ↦ ⟨fun j ↦ (i h j).1, fun j ↦ by simpa [mul_assoc] using (i _ j).2⟩⟩
  intro S a b H π _ _
  have c : IsClosed (fixedSet (X := X) K) := by
    simp only [fixedSet, ofPred_forall]
    exact isClosed_biInter fun h _ ↦ isClosed_eq (by fun_prop) continuous_id
  have := isCompact_iff_compactSpace.1 c.isCompact
  have w {x y} (h : π x = π y) : SubConjSubgroup (stabilizer G x.1) (stabilizer G y.1) := by
    obtain ⟨n, rfl⟩ := Quotient.exact h.symm
    refine ⟨n, fun g i ↦ ?_⟩
    change (_ * _) • (n : G) • x.1 = (n : G) • x.1
    simp_all [mul_smul]
  have e H : IsClosed (geStratum (X := X) K H) := by
    convert isClosedMap_snd_of_compactSpace (X := G) _ (isClosed_biInter fun h (_ : h ∈ H) ↦ isClosed_eq (by fun_prop : Continuous fun p : G × fixedSet (X := X) K ↦ (p.1 * h * p.1⁻¹) • p.2.1) (continuous_subtype_val.comp continuous_snd))
    ext
    simp [geStratum, SubConjSubgroup]
  have q {A} (h : IsClosed A) (i : ∀ x y, π x = π y → y ∈ A → x ∈ A) : IsClosed (π '' A) := by
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    convert h
    exact Subset.antisymm (fun a ⟨b, c, h⟩ ↦ i _ _ h.symm c) (subset_preimage_image _ _)
  have u := q (e H) fun x y h i ↦ T i (w h.symm)
  have v : IsClosed (π '' gtStratum K H) := by
    refine q ?_ fun x y h i ↦ ⟨T i.1 (w h.symm), fun j ↦ i.2 (b _ _ i.1 (T (w h.symm) (C j).2))⟩
    convert (S.finite_toSet.subset (sep_subset _ fun A ↦ SubConjSubgroup H A ∧ ¬ SubConjSubgroup A H)).isClosed_biUnion fun A _ ↦ e A
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨h, i⟩ ↦ ?_, fun ⟨A, ⟨_, h, i⟩, j⟩ ↦ ⟨T h j, fun l ↦ i (T j (C l).2)⟩⟩
    obtain ⟨A, s, t⟩ := a x
    exact ⟨A, ⟨s, T h (C t).2, fun l ↦ i (b _ _ h (T (C t).2 l))⟩, (C t).1⟩
  refine ⟨u, u.isCompact, v, v.isCompact, image_mono sdiff_subset, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, h, rfl⟩, i⟩
    exact ⟨x, by_contra fun j ↦ i ⟨x, ⟨h, j⟩, rfl⟩, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨⟨x, (C h).1, rfl⟩, fun ⟨y, i, j⟩ ↦ i.2 (b _ _ i.1 (T (w j) (C h).2))⟩
