import OMAReductions.R_Erdos20_erdos_20_R3

-- Step Erdos20.erdos_20.R3.H1: hypothesis H1 of reduction Erdos20.erdos_20.R3
-- Credit: @granaria

open scoped Classical

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R3.H1 := by
  intro k hk α β n m F G hn hm hF hG hFfree hGfree
  have hmi : ∀ (γ : Type) (d : DecidableEq γ) (A B : Finset γ) (z : γ),
      z ∈ @Inter.inter (Finset γ) (@Finset.instInter γ d) A B ↔ z ∈ A ∧ z ∈ B :=
    fun γ d A B z => @Finset.mem_inter γ d z A B
  let pair : Finset α × Finset β → Finset (α ⊕ β) :=
    fun p => p.1.image Sum.inl ∪ p.2.image Sum.inr
  have hmemL : ∀ (p : Finset α × Finset β) (x : α), Sum.inl x ∈ pair p ↔ x ∈ p.1 := by
    intro p x
    simp [pair]
  have hmemR : ∀ (p : Finset α × Finset β) (y : β), Sum.inr y ∈ pair p ↔ y ∈ p.2 := by
    intro p y
    simp [pair]
  have hinj : Function.Injective pair := by
    intro p q h
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun y => ?_)
    · rw [← hmemL p x, ← hmemL q x, h]
    · rw [← hmemR p y, ← hmemR q y, h]
  refine ⟨α ⊕ β, (F ×ˢ G).image pair, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
  · intro C hC
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hdisj : Disjoint (p.1.image Sum.inl) (p.2.image (Sum.inr : β → α ⊕ β)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz2
      exact Sum.inr_ne_inl hb
    show (p.1.image Sum.inl ∪ p.2.image Sum.inr).card = n + m
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, hF _ hp1, hG _ hp2]
  · rintro ⟨S, hS, hSk, K, hK⟩
    have hPimg : ((F ×ˢ G).filter (fun p => pair p ∈ S)).image pair = S := by
      ext C
      constructor
      · intro hC
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
        exact (Finset.mem_filter.mp hp).2
      · intro hC
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS hC)
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hC⟩, rfl⟩
    generalize hPdef : (F ×ˢ G).filter (fun p => pair p ∈ S) = P at hPimg
    have hPsub : ∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ G ∧ pair p ∈ S := by
      intro p hp
      rw [← hPdef] at hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_product.mp h1).1, (Finset.mem_product.mp h1).2, h2⟩
    have hPk : P.card = k := by
      rw [← hSk, ← hPimg, Finset.card_image_of_injective _ hinj]
    have hint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ z, z ∈ K ↔ z ∈ pair p ∧ z ∈ pair q := by
      intro p hp q hq hpq z
      rw [← hK _ (hPsub p hp).2.2 _ (hPsub q hq).2.2 (fun h => hpq (hinj h))]
      exact hmi _ _ _ _ _
    have hK1 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x, Sum.inl x ∈ K ↔ x ∈ p.1 ∧ x ∈ q.1 := by
      intro p hp q hq hpq x
      rw [hint p hp q hq hpq, hmemL, hmemL]
    have hK2 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ y, Sum.inr y ∈ K ↔ y ∈ p.2 ∧ y ∈ q.2 := by
      intro p hp q hq hpq y
      rw [hint p hp q hq hpq, hmemR, hmemR]
    by_cases hcase : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p.1 = q.1
    · obtain ⟨p, hp, q, hq, hpq, hfst⟩ := hcase
      have hall : ∀ r ∈ P, r.1 = p.1 := by
        intro r hr
        have hex : ∃ s ∈ P, r ≠ s := by
          by_cases hrp : r = p
          · exact ⟨q, hq, hrp ▸ hpq⟩
          · exact ⟨p, hp, hrp⟩
        obtain ⟨s, hs, hrs⟩ := hex
        have hsub : p.1 ⊆ r.1 := by
          intro x hx
          exact ((hK1 r hr s hs hrs x).mp ((hK1 p hp q hq hpq x).mpr ⟨hx, hfst ▸ hx⟩)).1
        have hcard : r.1.card ≤ p.1.card := by
          rw [hF _ (hPsub r hr).1, hF _ (hPsub p hp).1]
        exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
      have hsndinj : Set.InjOn Prod.snd (P : Set (Finset α × Finset β)) := by
        intro r hr s hs hrs
        exact Prod.ext ((hall r hr).trans (hall s hs).symm) hrs
      apply hGfree
      refine ⟨P.image Prod.snd, ?_, ?_, K.preimage Sum.inr Sum.inr_injective.injOn, ?_⟩
      · intro B hB
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
        exact (hPsub r hr).2.1
      · rw [Finset.card_image_of_injOn hsndinj, hPk]
      · intro A hA B hB hAB
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hB
        ext y
        rw [Finset.mem_preimage, hK2 r hr s hs (fun h => hAB (h ▸ rfl)) y]
        exact hmi _ _ _ _ _
    · have hfstinj : Set.InjOn Prod.fst (P : Set (Finset α × Finset β)) := by
        intro r hr s hs hrs
        by_contra hne
        exact hcase ⟨r, hr, s, hs, hne, hrs⟩
      apply hFfree
      refine ⟨P.image Prod.fst, ?_, ?_, K.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
      · intro A hA
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
        exact (hPsub r hr).1
      · rw [Finset.card_image_of_injOn hfstinj, hPk]
      · intro A hA B hB hAB
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hB
        ext x
        rw [Finset.mem_preimage, hK1 r hr s hs (fun h => hAB (h ▸ rfl)) x]
        exact hmi _ _ _ _ _
