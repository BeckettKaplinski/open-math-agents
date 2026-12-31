import OMAStatements.S_mo_217754_c2

/-!
# Proof of separated Sauer-Shelah lemma (Haussler's packing lemma, MO 217754)

Proves all six conjuncts of `OMA.S_mo_217754_c2.main`:
1. Haussler's unit-distance edge bound `|E_ord(B)| <= 2 * vcDim(B) * |B|` by
   induction on the ground set `X`, splitting by membership of `a`.
2. Layer-cake weighted edge bound `sum_{x in A} W1 P (A.erase x) x <= vcDim(P) * |P|`.
3. Separation lower bound `m * (|P| - |P|_Y|) <= 2 * sum_{x in X \ Y} W1 P Y x`
   via `a * b <= (a + b) * min a b`.
4. Double-counting over `(Y, x)` with `|Y| = s - 1`, `x in X \ Y` and
   `s = ceil(4 * d * n / m)` plus Mathlib's Sauer-Shelah lemma.
5. Elementary `(e * r / d)^d` binomial-sum bound via `add_pow` and
   `Real.add_one_le_exp`, yielding both `2 * (4 * e * n / m)^d` and
   `2 * (8 * e * n / (m + d))^d`, plus the general ground-set trace statement.
6. Parent Sauer-Shelah conjunct directly from Mathlib.

Source: https://mathoverflow.net/questions/217754
Credit: @yhay81
-/

namespace OMA.P_mo_217754_c2

private def ordEdges {α : Type*} [DecidableEq α] (B : Finset (Finset α)) :
    Finset (Finset α × Finset α) :=
  (B ×ˢ B).filter fun p => (symmDiff p.1 p.2).card = 1

private lemma vcDim_mono {α : Type*} [DecidableEq α] {A B : Finset (Finset α)} (h : A ⊆ B) :
    A.vcDim ≤ B.vcDim :=
  Finset.sup_le fun _ hs => ((Finset.mem_shatterer.mp hs).mono_left h).card_le_vcDim

private lemma shatters_restrict {α : Type*} [DecidableEq α] {P : Finset (Finset α)}
    {Y s : Finset α} (hs : (P.image (· ∩ Y)).Shatters s) : P.Shatters s ∧ s ⊆ Y := by
  have hsY : s ⊆ Y := by
    obtain ⟨t, ht, hst⟩ := hs.exists_superset
    rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
    exact hst.trans Finset.inter_subset_right
  refine ⟨fun t ht => ?_, hsY⟩
  obtain ⟨v, hv, hvt⟩ := hs ht
  rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
  refine ⟨u, hu, ?_⟩
  have heq : s ∩ (u ∩ Y) = s ∩ u := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx, hu', _⟩; exact ⟨hx, hu'⟩
    · rintro ⟨hx, hu'⟩; exact ⟨hx, hu', hsY hx⟩
  rw [← heq, hvt]

private lemma vcDim_restrict_le {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (Y : Finset α) : (P.image (· ∩ Y)).vcDim ≤ P.vcDim :=
  Finset.sup_le fun _ hs => (shatters_restrict (Finset.mem_shatterer.mp hs)).1.card_le_vcDim

private lemma card_restrict_le_sum_choose {α : Type*} [DecidableEq α]
    (P : Finset (Finset α)) (Y : Finset α) :
    (P.image (· ∩ Y)).card ≤ ∑ i ∈ Finset.range (P.vcDim + 1), Y.card.choose i := by
  let e : Y ≃ Fin Y.card := Fintype.equivFinOfCardEq (Fintype.card_coe Y)
  let toFin : Finset α → Finset (Fin Y.card) := fun u =>
    Finset.univ.filter fun k => (e.symm k).val ∈ u
  let F : Finset (Finset (Fin Y.card)) := (P.image (· ∩ Y)).image toFin
  have htoFin_inj : Set.InjOn toFin (P.image (· ∩ Y)) := by
    intro u₁ hu₁ u₂ hu₂ h
    rcases Finset.mem_image.mp hu₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨s₂, _, rfl⟩
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx1, hxY⟩
      have hk := Finset.ext_iff.mp h (e ⟨x, hxY⟩)
      simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        Finset.mem_inter] at hk
      exact ⟨(hk.mp ⟨hx1, hxY⟩).1, hxY⟩
    · rintro ⟨hx2, hxY⟩
      have hk := Finset.ext_iff.mp h (e ⟨x, hxY⟩)
      simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        Finset.mem_inter] at hk
      exact ⟨(hk.mpr ⟨hx2, hxY⟩).1, hxY⟩
  have hcard : F.card = (P.image (· ∩ Y)).card := Finset.card_image_of_injOn htoFin_inj
  have hvc : F.vcDim ≤ P.vcDim := by
    refine Finset.sup_le fun T hT => ?_
    have hTs : F.Shatters T := Finset.mem_shatterer.mp hT
    let S : Finset α := T.image fun k => (e.symm k).val
    have hS_card : S.card = T.card := by
      refine Finset.card_image_of_injective T fun k₁ k₂ h => ?_
      exact e.symm.injective (Subtype.ext h)
    have hS_shat : P.Shatters S := by
      intro U hU
      let U' : Finset (Fin Y.card) := T.filter fun k => (e.symm k).val ∈ U
      have hU'T : U' ⊆ T := Finset.filter_subset _ _
      obtain ⟨v, hvF, hvU'⟩ := hTs hU'T
      rcases Finset.mem_image.mp hvF with ⟨w, hwR, rfl⟩
      rcases Finset.mem_image.mp hwR with ⟨s, hsP, rfl⟩
      refine ⟨s, hsP, ?_⟩
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxS, hxs⟩
        rcases Finset.mem_image.mp hxS with ⟨k, hkT, rfl⟩
        have hmem : k ∈ T ∩ toFin (s ∩ Y) := by
          rw [Finset.mem_inter]
          exact ⟨hkT, by
            simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
            exact ⟨hxs, (e.symm k).property⟩⟩
        rw [hvU'] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · intro hxU
        have hxS : x ∈ S := hU hxU
        refine ⟨hxS, ?_⟩
        rcases Finset.mem_image.mp hxS with ⟨k, hkT, rfl⟩
        have hmem : k ∈ U' := Finset.mem_filter.mpr ⟨hkT, hxU⟩
        rw [← hvU', Finset.mem_inter] at hmem
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hmem
        exact hmem.2.1
    rw [← hS_card]
    exact hS_shat.card_le_vcDim
  rw [← hcard]
  calc F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim, Y.card.choose k := by
        simpa [Fintype.card_fin] using Finset.card_shatterer_le_sum_vcDim (𝒜 := F)
    _ ≤ ∑ k ∈ Finset.Iic P.vcDim, Y.card.choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ = ∑ i ∈ Finset.range (P.vcDim + 1), Y.card.choose i := by
        congr 1; ext k; simp

/-! ### Part 1: Haussler's unit-distance edge bound `|E_ord(B)| <= 2 * vcDim(B) * |B|` -/

private lemma symmDiff_erase_of_mem {α : Type*} [DecidableEq α] {u v : Finset α} {a : α}
    (hu : a ∈ u) (hv : a ∈ v) : symmDiff (u.erase a) (v.erase a) = symmDiff u v := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa; simp [hu, hv]
  · simp [hxa]

private lemma eq_insert_of_symmDiff_card_one {α : Type*} [DecidableEq α] {u v : Finset α} {a : α}
    (hu : a ∉ u) (hv : a ∈ v) (hc : (symmDiff u v).card = 1) : v = insert a u := by
  have ha : a ∈ symmDiff u v := Finset.mem_symmDiff.mpr (Or.inr ⟨hv, hu⟩)
  have hsd : symmDiff u v = {a} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    rw [hb] at ha
    rw [hb, Finset.mem_singleton.mp ha]
  ext x
  have hx := Finset.ext_iff.mp hsd x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
  by_cases hxa : x = a
  · subst hxa; simp [hv]
  · simp only [hxa, false_or, iff_false, not_or, not_and, not_not] at hx ⊢
    exact ⟨hx.2, hx.1⟩

private lemma haussler_edges_aux {α : Type*} [DecidableEq α] :
    ∀ (X : Finset α) (B : Finset (Finset α)), (∀ u ∈ B, u ⊆ X) →
      (ordEdges B).card ≤ 2 * B.vcDim * B.card := by
  intro X
  induction X using Finset.induction_on with
  | empty =>
    intro B hB
    have hempty : ordEdges B = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
      simp only [ordEdges, Finset.mem_filter, Finset.mem_product] at hp
      have h1 : p.1 = ∅ := Finset.subset_empty.mp (hB p.1 hp.1.1)
      have h2 : p.2 = ∅ := Finset.subset_empty.mp (hB p.2 hp.1.2)
      simp [h1, h2] at hp
    simp [hempty]
  | @insert a X haX ih =>
    intro B hB
    let B0 : Finset (Finset α) := B.filter fun u => a ∉ u
    let B1raw : Finset (Finset α) := B.filter fun u => a ∈ u
    let B1 : Finset (Finset α) := B1raw.image fun u => u.erase a
    let Bint : Finset (Finset α) := B0 ∩ B1
    let Buni : Finset (Finset α) := B0 ∪ B1
    have hB0_sub : ∀ u ∈ B0, u ⊆ X := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huB, hau⟩
      intro x hx
      have := hB u huB hx
      rcases Finset.mem_insert.mp this with rfl | hxX
      · exact (hau hx).elim
      · exact hxX
    have hB1_sub : ∀ u ∈ B1, u ⊆ X := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      have hvB : v ∈ B := (Finset.mem_filter.mp hv).1
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxa, hxv⟩
      rcases Finset.mem_insert.mp (hB v hvB hxv) with rfl | hxX
      · exact (hxa rfl).elim
      · exact hxX
    have hB1_card : B1.card = B1raw.card := by
      refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ h => ?_
      have h1 : a ∈ u₁ := (Finset.mem_filter.mp hu₁).2
      have h2 : a ∈ u₂ := (Finset.mem_filter.mp hu₂).2
      rw [← Finset.insert_erase h1, h, Finset.insert_erase h2]
    have hsum_card : Buni.card + Bint.card = B.card := by
      have h1 : Buni.card + Bint.card = B0.card + B1.card :=
        Finset.card_union_add_card_inter B0 B1
      have h2 : B1raw.card + B0.card = B.card :=
        Finset.card_filter_add_card_filter_not (s := B) (p := fun u => a ∈ u)
      omega
    have hvc_uni : Buni.vcDim ≤ B.vcDim := by
      refine Finset.sup_le fun s hs => ?_
      have hsh : Buni.Shatters s := Finset.mem_shatterer.mp hs
      have has : a ∉ s := by
        obtain ⟨t, ht, hst⟩ := hsh.exists_superset
        have htX : t ⊆ X := by
          rcases Finset.mem_union.mp ht with ht0 | ht1
          · exact hB0_sub t ht0
          · exact hB1_sub t ht1
        exact fun ha => haX (htX (hst ha))
      have hBsh : B.Shatters s := by
        intro t ht
        obtain ⟨u, hu, hut⟩ := hsh ht
        rcases Finset.mem_union.mp hu with hu0 | hu1
        · exact ⟨u, (Finset.mem_filter.mp hu0).1, hut⟩
        · rcases Finset.mem_image.mp hu1 with ⟨v, hv, rfl⟩
          refine ⟨v, (Finset.mem_filter.mp hv).1, ?_⟩
          have heq : s ∩ v.erase a = s ∩ v := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨hx, _, hxv⟩; exact ⟨hx, hxv⟩
            · rintro ⟨hx, hxv⟩; exact ⟨hx, fun h => has (h ▸ hx), hxv⟩
          rw [← heq, hut]
      exact hBsh.card_le_vcDim
    have hvc_int : Bint.Nonempty → Bint.vcDim + 1 ≤ B.vcDim := by
      intro hne
      have hsh_ne : Bint.shatterer.Nonempty :=
        ⟨∅, Finset.mem_shatterer.mpr fun t ht => by
          have ht0 : t = ∅ := Finset.subset_empty.mp ht
          subst ht0; obtain ⟨u, hu⟩ := hne; exact ⟨u, hu, by simp⟩⟩
      have hbound : ∀ s ∈ Bint.shatterer, s.card + 1 ≤ B.vcDim := by
        intro s hs
        have hsh : Bint.Shatters s := Finset.mem_shatterer.mp hs
        have has : a ∉ s := by
          obtain ⟨t, ht, hst⟩ := hsh.exists_superset
          exact fun ha => haX (hB0_sub t (Finset.mem_inter.mp ht).1 (hst ha))
        have hBsh : B.Shatters (insert a s) := by
          intro t ht
          by_cases hat : a ∈ t
          · have hsub : t.erase a ⊆ s := by
              intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hxa, hxt⟩
              rcases Finset.mem_insert.mp (ht hxt) with rfl | hxs
              · exact (hxa rfl).elim
              · exact hxs
            obtain ⟨u, hu, hut⟩ := hsh hsub
            have hu1 : u ∈ B1 := (Finset.mem_inter.mp hu).2
            rcases Finset.mem_image.mp hu1 with ⟨v, hv, rfl⟩
            have hav : a ∈ v := (Finset.mem_filter.mp hv).2
            refine ⟨v, (Finset.mem_filter.mp hv).1, ?_⟩
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            by_cases hxa : x = a
            · subst hxa; simp [hav, hat]
            · have hx := Finset.ext_iff.mp hut x
              simp only [Finset.mem_inter, Finset.mem_erase, hxa, ne_eq, not_false_eq_true,
                true_and, false_or] at hx ⊢
              exact hx
          · have hsub : t ⊆ s := by
              intro x hx
              rcases Finset.mem_insert.mp (ht hx) with rfl | hxs
              · exact (hat hx).elim
              · exact hxs
            obtain ⟨u, hu, hut⟩ := hsh hsub
            have hu0 : u ∈ B0 := (Finset.mem_inter.mp hu).1
            have hau : a ∉ u := (Finset.mem_filter.mp hu0).2
            refine ⟨u, (Finset.mem_filter.mp hu0).1, ?_⟩
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            by_cases hxa : x = a
            · subst hxa; simp [hau, hat]
            · have hx := Finset.ext_iff.mp hut x
              simp only [Finset.mem_inter, hxa, false_or] at hx ⊢
              exact hx
        have hc := hBsh.card_le_vcDim
        rwa [Finset.card_insert_of_notMem has] at hc
      have hsup : Bint.vcDim ≤ B.vcDim - 1 := Finset.sup_le fun s hs => by
        have := hbound s hs; omega
      obtain ⟨s0, hs0⟩ := hsh_ne
      have hpos : 1 ≤ B.vcDim := by have := hbound s0 hs0; omega
      omega
    -- Split ordEdges B into 4 disjoint parts
    let E00 := (ordEdges B).filter fun p => a ∉ p.1 ∧ a ∉ p.2
    let E11 := (ordEdges B).filter fun p => a ∈ p.1 ∧ a ∈ p.2
    let E01 := (ordEdges B).filter fun p => a ∉ p.1 ∧ a ∈ p.2
    let E10 := (ordEdges B).filter fun p => a ∈ p.1 ∧ a ∉ p.2
    have hE00 : E00.card = (ordEdges B0).card := by
      congr 1; ext p
      simp only [E00, ordEdges, B0, Finset.mem_filter, Finset.mem_product]
      tauto
    have hE11 : E11.card = (ordEdges B1).card := by
      refine Finset.card_bij (fun p _ => (p.1.erase a, p.2.erase a)) ?_ ?_ ?_
      · intro p hp
        simp only [E11, ordEdges, Finset.mem_filter, Finset.mem_product] at hp
        simp only [ordEdges, B1, B1raw, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨⟨⟨p.1, ⟨hp.1.1.1, hp.2.1⟩, rfl⟩, ⟨p.2, ⟨hp.1.1.2, hp.2.2⟩, rfl⟩⟩,
          by rw [symmDiff_erase_of_mem hp.2.1 hp.2.2]; exact hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [E11, Finset.mem_filter] at hp₁ hp₂
        have h1 : p₁.1.erase a = p₂.1.erase a := congrArg Prod.fst h
        have h2 : p₁.2.erase a = p₂.2.erase a := congrArg Prod.snd h
        exact Prod.ext (by rw [← Finset.insert_erase hp₁.2.1, h1, Finset.insert_erase hp₂.2.1])
          (by rw [← Finset.insert_erase hp₁.2.2, h2, Finset.insert_erase hp₂.2.2])
      · intro q hq
        simp only [ordEdges, B1, B1raw, Finset.mem_filter, Finset.mem_product,
          Finset.mem_image] at hq
        rcases hq.1.1 with ⟨u, ⟨huB, hau⟩, hu_eq⟩
        rcases hq.1.2 with ⟨v, ⟨hvB, hav⟩, hv_eq⟩
        refine ⟨(u, v), ?_, Prod.ext hu_eq hv_eq⟩
        simp only [E11, ordEdges, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨huB, hvB⟩, by rw [← symmDiff_erase_of_mem hau hav, hu_eq, hv_eq]; exact hq.2⟩, hau, hav⟩
    have hE01 : E01.card = Bint.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [E01, ordEdges, Finset.mem_filter, Finset.mem_product] at hp
        have hv : p.2 = insert a p.1 := eq_insert_of_symmDiff_card_one hp.2.1 hp.2.2 hp.1.2
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1.1.1, hp.2.1⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.1.2, hp.2.2⟩, ?_⟩
        rw [hv, Finset.erase_insert hp.2.1]
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [E01, ordEdges, Finset.mem_filter] at hp₁ hp₂
        have hv1 := eq_insert_of_symmDiff_card_one hp₁.2.1 hp₁.2.2 hp₁.1.2
        have hv2 := eq_insert_of_symmDiff_card_one hp₂.2.1 hp₂.2.2 hp₂.1.2
        exact Prod.ext h (by rw [hv1, hv2, h])
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu0, hu1⟩
        rcases Finset.mem_filter.mp hu0 with ⟨huB, hau⟩
        rcases Finset.mem_image.mp hu1 with ⟨v, hv, hvu⟩
        rcases Finset.mem_filter.mp hv with ⟨hvB, hav⟩
        have hv_eq : v = insert a u := by rw [← hvu, Finset.insert_erase hav]
        refine ⟨(u, v), ?_, rfl⟩
        simp only [E01, ordEdges, Finset.mem_filter, Finset.mem_product]
        have hsd : symmDiff u v = {a} := by
          rw [hv_eq]; ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
          by_cases hxa : x = a
          · subst hxa; simp [hau]
          · simp [hxa]
        exact ⟨⟨⟨huB, hvB⟩, by rw [hsd, Finset.card_singleton]⟩, hau, hav⟩
    have hE10 : E10.card = E01.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [E10, E01, ordEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [symmDiff_comm]; exact hp.1.2⟩, hp.2.2, hp.2.1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [E10, E01, ordEdges, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by rw [symmDiff_comm]; exact hq.1.2⟩,
          hq.2.2, hq.2.1⟩, rfl⟩
    have hpart : (ordEdges B).card = E00.card + E11.card + E01.card + E10.card := by
      have hunion : ordEdges B = ((E00 ∪ E11) ∪ E01) ∪ E10 := by
        ext p
        by_cases h1 : a ∈ p.1 <;> by_cases h2 : a ∈ p.2 <;>
          simp [E00, E11, E01, E10, h1, h2]
      have d01 : Disjoint E00 E11 := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have d02 : Disjoint (E00 ∪ E11) E01 := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h2).2.2
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h).2.1
      have d03 : Disjoint ((E00 ∪ E11) ∪ E01) E10 := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_union.mp h1 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h | h
          · exact (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h2).2.1
          · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h).2.2
        · exact (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h2).2.1
      rw [hunion, Finset.card_union_of_disjoint d03, Finset.card_union_of_disjoint d02,
        Finset.card_union_of_disjoint d01]
    have hsub_E : (ordEdges B0).card + (ordEdges B1).card ≤
        (ordEdges Buni).card + (ordEdges Bint).card := by
      have hu : ordEdges B0 ∪ ordEdges B1 ⊆ ordEdges Buni := by
        intro p hp
        rcases Finset.mem_union.mp hp with h | h <;>
          simp only [ordEdges, Buni, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at h ⊢
        · exact ⟨⟨Or.inl h.1.1, Or.inl h.1.2⟩, h.2⟩
        · exact ⟨⟨Or.inr h.1.1, Or.inr h.1.2⟩, h.2⟩
      have hi : ordEdges B0 ∩ ordEdges B1 = ordEdges Bint := by
        ext p
        simp only [ordEdges, Bint, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, _⟩⟩ => ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, h3⟩,
          fun ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, h3⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h3⟩⟩⟩
      have h1 := Finset.card_union_add_card_inter (ordEdges B0) (ordEdges B1)
      have h2 := Finset.card_le_card hu
      rw [hi] at h1
      omega
    have huni_sub : ∀ u ∈ Buni, u ⊆ X := fun u hu => by
      rcases Finset.mem_union.mp hu with h | h
      · exact hB0_sub u h
      · exact hB1_sub u h
    have hint_sub : ∀ u ∈ Bint, u ⊆ X := fun u hu => hB0_sub u (Finset.mem_inter.mp hu).1
    have ih_uni := ih Buni huni_sub
    have ih_int := ih Bint hint_sub
    have hE_tot : (ordEdges B).card ≤ (ordEdges Buni).card + (ordEdges Bint).card + 2 * Bint.card := by
      omega
    rcases Bint.eq_empty_or_nonempty with hemp | hne
    · simp only [hemp, ordEdges, Finset.empty_product, Finset.filter_empty, Finset.card_empty,
        mul_zero, add_zero] at hE_tot hsum_card
      calc (ordEdges B).card ≤ (ordEdges Buni).card := hE_tot
        _ ≤ 2 * Buni.vcDim * Buni.card := ih_uni
        _ ≤ 2 * B.vcDim * B.card := by
            rw [← hsum_card]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hvc_uni)
    · have hvci := hvc_int hne
      calc (ordEdges B).card
          ≤ (ordEdges Buni).card + (ordEdges Bint).card + 2 * Bint.card := hE_tot
        _ ≤ 2 * Buni.vcDim * Buni.card + 2 * Bint.vcDim * Bint.card + 2 * Bint.card := by omega
        _ = 2 * Buni.vcDim * Buni.card + 2 * (Bint.vcDim + 1) * Bint.card := by ring
        _ ≤ 2 * B.vcDim * Buni.card + 2 * B.vcDim * Bint.card :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hvc_uni))
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hvci))
        _ = 2 * B.vcDim * (Buni.card + Bint.card) := by ring
        _ = 2 * B.vcDim * B.card := by rw [hsum_card]

private lemma haussler_edges_fin {n d : ℕ} (B : Finset (Finset (Fin n))) (hd : B.vcDim ≤ d) :
    (ordEdges B).card ≤ 2 * d * B.card :=
  (haussler_edges_aux Finset.univ B fun _ _ => Finset.subset_univ _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd))

/-! ### Part 2: Weighted edge upper bound and separation lower bound -/

private def fiberW {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (A u : Finset α) : ℕ :=
  (P.filter fun S => S ∩ A = u).card

private def W1 {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (Y : Finset α) (x : α) : ℕ :=
  ∑ v ∈ P.image (· ∩ Y), min (fiberW P (insert x Y) v) (fiberW P (insert x Y) (insert x v))

private lemma sum_fiberW {α : Type*} [DecidableEq α] (P : Finset (Finset α)) (A : Finset α) :
    ∑ u ∈ P.image (· ∩ A), fiberW P A u = P.card := by
  have hpart : P = (P.image (· ∩ A)).biUnion fun u => P.filter fun S => S ∩ A = u := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hS; exact ⟨S ∩ A, ⟨S, hS, rfl⟩, hS, rfl⟩
    · rintro ⟨_, _, hS, _⟩; exact hS
  have hdisj : Set.PairwiseDisjoint (↑(P.image (· ∩ A)) : Set (Finset α)) fun u =>
      P.filter fun S => S ∩ A = u := by
    intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun S h1 h2 => hne ?_
    rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  rfl

private lemma fiberW_le_card {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (A u : Finset α) : fiberW P A u ≤ P.card :=
  Finset.card_filter_le _ _

private lemma min_eq_sum_Icc {a b M : ℕ} (ha : a ≤ M) (_hb : b ≤ M) :
    min a b = ∑ t ∈ Finset.Icc 1 M, if t ≤ a ∧ t ≤ b then 1 else 0 := by
  have hfilt : (Finset.Icc 1 M).filter (fun t => t ≤ a ∧ t ≤ b) = Finset.Icc 1 (min a b) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
  rw [← Finset.card_filter, hfilt, Nat.card_Icc]
  omega

private lemma sum_W1_le {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (A : Finset α) :
    ∑ x ∈ A, W1 P (A.erase x) x ≤ P.vcDim * P.card := by
  let B := P.image (· ∩ A)
  have hdouble : 2 * ∑ x ∈ A, W1 P (A.erase x) x =
      ∑ p ∈ ordEdges B, min (fiberW P A p.1) (fiberW P A p.2) := by
    let dir01 : α → Finset (Finset α × Finset α) := fun x =>
      (ordEdges B).filter fun p => x ∉ p.1 ∧ x ∈ p.2
    let dir10 : α → Finset (Finset α × Finset α) := fun x =>
      (ordEdges B).filter fun p => x ∈ p.1 ∧ x ∉ p.2
    have hsum_dir : ∀ x ∈ A,
        W1 P (A.erase x) x = ∑ p ∈ dir01 x, min (fiberW P A p.1) (fiberW P A p.2) := by
      intro x hxA
      have hins : insert x (A.erase x) = A := Finset.insert_erase hxA
      rw [W1]
      have hdrop : ∑ v ∈ P.image (· ∩ A.erase x),
            min (fiberW P (insert x (A.erase x)) v) (fiberW P (insert x (A.erase x)) (insert x v)) =
          ∑ v ∈ (P.image (· ∩ A.erase x)).filter
              (fun v => v ∈ B ∧ insert x v ∈ B),
            min (fiberW P A v) (fiberW P A (insert x v)) := by
        rw [hins]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
        simp only [Finset.mem_filter, hv, true_and, not_and_or] at hnot
        rcases hnot with h1 | h2
        · have : fiberW P A v = 0 := by
            rw [fiberW, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro S hS heq; exact h1 (Finset.mem_image.mpr ⟨S, hS, heq⟩)
          simp [this]
        · have : fiberW P A (insert x v) = 0 := by
            rw [fiberW, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro S hS heq; exact h2 (Finset.mem_image.mpr ⟨S, hS, heq⟩)
          simp [this]
      rw [hdrop]
      refine Finset.sum_bij (fun v _ => (v, insert x v)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter] at hv
        have hxv : x ∉ v := by
          rcases Finset.mem_image.mp hv.1 with ⟨S, _, rfl⟩
          simp
        have hsd : symmDiff v (insert x v) = {x} := by
          ext y; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
          by_cases hxy : y = x
          · subst hxy; simp [hxv]
          · simp [hxy]
        simp only [dir01, ordEdges, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hv.2.1, hv.2.2⟩, by rw [hsd, Finset.card_singleton]⟩, hxv, Finset.mem_insert_self x v⟩
      · intro v₁ _ v₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [dir01, ordEdges, Finset.mem_filter, Finset.mem_product] at hp
        have hp2 : p.2 = insert x p.1 := eq_insert_of_symmDiff_card_one hp.2.1 hp.2.2 hp.1.2
        have hp1_res : p.1 ∈ P.image (· ∩ A.erase x) := by
          rcases Finset.mem_image.mp hp.1.1.1 with ⟨S, hS, hSp⟩
          refine Finset.mem_image.mpr ⟨S, hS, ?_⟩
          rw [← hSp]
          ext y; simp only [Finset.mem_inter, Finset.mem_erase]
          have hxn : x ∉ S ∩ A := by rw [hSp]; exact hp.2.1
          constructor
          · rintro ⟨hyS, _, hyA⟩; exact ⟨hyS, hyA⟩
          · rintro ⟨hyS, hyA⟩
            exact ⟨hyS, fun h => hxn (by rw [← h]; exact Finset.mem_inter.mpr ⟨hyS, hyA⟩), hyA⟩
        refine ⟨p.1, Finset.mem_filter.mpr ⟨hp1_res, hp.1.1.1, hp2 ▸ hp.1.1.2⟩, Prod.ext rfl hp2.symm⟩
      · intro v _; rfl
    have hswap : ∀ x ∈ A,
        ∑ p ∈ dir01 x, min (fiberW P A p.1) (fiberW P A p.2) =
        ∑ p ∈ dir10 x, min (fiberW P A p.1) (fiberW P A p.2) := by
      intro x _
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [dir01, dir10, ordEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [symmDiff_comm]; exact hp.1.2⟩, hp.2.2, hp.2.1⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [dir01, dir10, ordEdges, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by rw [symmDiff_comm]; exact hq.1.2⟩,
          hq.2.2, hq.2.1⟩, rfl⟩
      · intro p _; exact min_comm _ _
    have hdisj01 : Set.PairwiseDisjoint (↑A : Set α) dir01 := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => hne ?_
      simp only [dir01, ordEdges, Finset.mem_filter] at h1 h2
      have hm1 : x₁ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inr ⟨h1.2.2, h1.2.1⟩)
      have hm2 : x₂ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inr ⟨h2.2.2, h2.2.1⟩)
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1.1.2
      rw [hb] at hm1 hm2
      rw [Finset.mem_singleton.mp hm1, Finset.mem_singleton.mp hm2]
    have hdisj10 : Set.PairwiseDisjoint (↑A : Set α) dir10 := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => hne ?_
      simp only [dir10, ordEdges, Finset.mem_filter] at h1 h2
      have hm1 : x₁ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inl ⟨h1.2.1, h1.2.2⟩)
      have hm2 : x₂ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inl ⟨h2.2.1, h2.2.2⟩)
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1.1.2
      rw [hb] at hm1 hm2
      rw [Finset.mem_singleton.mp hm1, Finset.mem_singleton.mp hm2]
    have hd_01_10 : Disjoint (A.biUnion dir01) (A.biUnion dir10) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨x₁, _, hx₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨x₂, _, hx₂⟩
      simp only [dir01, dir10, ordEdges, Finset.mem_filter] at hx₁ hx₂
      have hm1 : x₁ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inr ⟨hx₁.2.2, hx₁.2.1⟩)
      have hm2 : x₂ ∈ symmDiff p.1 p.2 := Finset.mem_symmDiff.mpr (Or.inl ⟨hx₂.2.1, hx₂.2.2⟩)
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hx₁.1.2
      rw [hb] at hm1 hm2
      have heq : x₁ = x₂ := by rw [Finset.mem_singleton.mp hm1, Finset.mem_singleton.mp hm2]
      subst heq
      exact hx₁.2.1 hx₂.2.1
    have hunion : A.biUnion dir01 ∪ A.biUnion dir10 = ordEdges B := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_union.mp hp with h | h <;>
          rcases Finset.mem_biUnion.mp h with ⟨_, _, hx⟩ <;>
          exact (Finset.mem_filter.mp hx).1
      · intro hp
        simp only [ordEdges, B, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hp.2
        have hxm : x ∈ symmDiff p.1 p.2 := by rw [hx]; exact Finset.mem_singleton_self x
        have hxA : x ∈ A := by
          rcases Finset.mem_symmDiff.mp hxm with ⟨h1, _⟩ | ⟨h2, _⟩
          · rcases Finset.mem_image.mp hp.1.1 with ⟨S, _, hSp⟩
            rw [← hSp] at h1; exact (Finset.mem_inter.mp h1).2
          · rcases Finset.mem_image.mp hp.1.2 with ⟨S, _, hSp⟩
            rw [← hSp] at h2; exact (Finset.mem_inter.mp h2).2
        rcases Finset.mem_symmDiff.mp hxm with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxA,
            Finset.mem_filter.mpr ⟨by simp [ordEdges, B, hp], h1, h2⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxA,
            Finset.mem_filter.mpr ⟨by simp [ordEdges, B, hp], h1, h2⟩⟩)
    rw [← hunion, Finset.sum_union hd_01_10, Finset.sum_biUnion hdisj01, Finset.sum_biUnion hdisj10]
    have h1 : ∑ x ∈ A, W1 P (A.erase x) x =
        ∑ x ∈ A, ∑ p ∈ dir01 x, min (fiberW P A p.1) (fiberW P A p.2) :=
      Finset.sum_congr rfl hsum_dir
    have h2 : ∑ x ∈ A, ∑ p ∈ dir01 x, min (fiberW P A p.1) (fiberW P A p.2) =
        ∑ x ∈ A, ∑ p ∈ dir10 x, min (fiberW P A p.1) (fiberW P A p.2) :=
      Finset.sum_congr rfl hswap
    omega
  have hlayer : ∑ p ∈ ordEdges B, min (fiberW P A p.1) (fiberW P A p.2) ≤
      2 * P.vcDim * P.card := by
    have hrw : ∑ p ∈ ordEdges B, min (fiberW P A p.1) (fiberW P A p.2) =
        ∑ t ∈ Finset.Icc 1 P.card, (ordEdges (B.filter fun u => t ≤ fiberW P A u)).card := by
      calc ∑ p ∈ ordEdges B, min (fiberW P A p.1) (fiberW P A p.2)
          = ∑ p ∈ ordEdges B, ∑ t ∈ Finset.Icc 1 P.card,
              (if t ≤ fiberW P A p.1 ∧ t ≤ fiberW P A p.2 then 1 else 0) :=
            Finset.sum_congr rfl fun p _ =>
              min_eq_sum_Icc (fiberW_le_card P A p.1) (fiberW_le_card P A p.2)
        _ = ∑ t ∈ Finset.Icc 1 P.card, ∑ p ∈ ordEdges B,
              (if t ≤ fiberW P A p.1 ∧ t ≤ fiberW P A p.2 then 1 else 0) := Finset.sum_comm
        _ = ∑ t ∈ Finset.Icc 1 P.card, (ordEdges (B.filter fun u => t ≤ fiberW P A u)).card := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext p
            simp only [ordEdges, Finset.mem_filter, Finset.mem_product]
            tauto
    rw [hrw]
    have hBt_sum : ∑ t ∈ Finset.Icc 1 P.card, (B.filter fun u => t ≤ fiberW P A u).card = P.card := by
      calc ∑ t ∈ Finset.Icc 1 P.card, (B.filter fun u => t ≤ fiberW P A u).card
          = ∑ t ∈ Finset.Icc 1 P.card, ∑ u ∈ B, (if t ≤ fiberW P A u then 1 else 0) :=
            Finset.sum_congr rfl fun t _ => Finset.card_filter _ _
        _ = ∑ u ∈ B, ∑ t ∈ Finset.Icc 1 P.card, (if t ≤ fiberW P A u then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ B, fiberW P A u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.card_filter]
            have hf : (Finset.Icc 1 P.card).filter (fun t => t ≤ fiberW P A u) =
                Finset.Icc 1 (fiberW P A u) := by
              have hle := fiberW_le_card P A u
              ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hf, Nat.card_Icc]; omega
        _ = P.card := sum_fiberW P A
    calc ∑ t ∈ Finset.Icc 1 P.card, (ordEdges (B.filter fun u => t ≤ fiberW P A u)).card
        ≤ ∑ t ∈ Finset.Icc 1 P.card,
            2 * P.vcDim * (B.filter fun u => t ≤ fiberW P A u).card := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hsub : ∀ u ∈ B.filter (fun u => t ≤ fiberW P A u), u ⊆ A := by
            intro u hu
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨S, _, rfl⟩
            exact Finset.inter_subset_right
          have hvc : (B.filter fun u => t ≤ fiberW P A u).vcDim ≤ P.vcDim :=
            (vcDim_mono (Finset.filter_subset _ _)).trans (vcDim_restrict_le P A)
          exact (haussler_edges_aux A _ hsub).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hvc))
      _ = 2 * P.vcDim * ∑ t ∈ Finset.Icc 1 P.card, (B.filter fun u => t ≤ fiberW P A u).card := by
          rw [← Finset.mul_sum]
      _ = 2 * P.vcDim * P.card := by rw [hBt_sum]
  rw [mul_assoc] at hlayer
  omega

private lemma sum_W1_ge {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (X Y : Finset α) (m : ℕ) (hPX : ∀ S ∈ P, S ⊆ X)
    (hsep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → m ≤ (symmDiff S T).card) :
    m * (P.card - (P.image (· ∩ Y)).card) ≤ 2 * ∑ x ∈ X \ Y, W1 P Y x := by
  have hRHS : ∑ x ∈ X \ Y, W1 P Y x =
      ∑ v ∈ P.image (· ∩ Y), ∑ x ∈ X \ Y,
        min (fiberW P (insert x Y) v) (fiberW P (insert x Y) (insert x v)) :=
    Finset.sum_comm
  rw [hRHS]
  have hLHS : P.card - (P.image (· ∩ Y)).card =
      ∑ v ∈ P.image (· ∩ Y), (fiberW P Y v - 1) := by
    have hpos : ∀ v ∈ P.image (· ∩ Y), 1 ≤ fiberW P Y v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨S, hS, rfl⟩
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
    have hsum : ∑ v ∈ P.image (· ∩ Y), (fiberW P Y v - 1) + (P.image (· ∩ Y)).card =
        ∑ v ∈ P.image (· ∩ Y), fiberW P Y v := by
      calc ∑ v ∈ P.image (· ∩ Y), (fiberW P Y v - 1) + (P.image (· ∩ Y)).card
          = ∑ v ∈ P.image (· ∩ Y), (fiberW P Y v - 1) + ∑ _v ∈ P.image (· ∩ Y), 1 := by simp
        _ = ∑ v ∈ P.image (· ∩ Y), (fiberW P Y v - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ P.image (· ∩ Y), fiberW P Y v :=
            Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hpos v hv)
    rw [sum_fiberW] at hsum
    omega
  rw [hLHS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  let C := P.filter fun S => S ∩ Y = v
  have hc_pos : 0 < C.card := by
    rcases Finset.mem_image.mp hv with ⟨S, hS, rfl⟩
    exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
  have hxv : ∀ x ∈ X \ Y, x ∉ v := by
    intro x hx
    rcases Finset.mem_image.mp hv with ⟨S, _, rfl⟩
    simp [(Finset.mem_sdiff.mp hx).2]
  have ha_eq : ∀ x ∈ X \ Y, fiberW P (insert x Y) v = (C.filter fun S => x ∉ S).card := by
    intro x hx; rw [fiberW]; congr 1; ext S
    simp only [C, Finset.mem_filter]
    constructor
    · rintro ⟨hS, heq⟩
      have hxn : x ∉ S := fun h => hxv x hx (by rw [← heq]; exact Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self x Y⟩)
      refine ⟨⟨hS, ?_⟩, hxn⟩
      rw [← heq]; ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hyS, hyY⟩; exact ⟨hyS, Or.inr hyY⟩
      · rintro ⟨hyS, rfl | hyY⟩
        · exact (hxn hyS).elim
        · exact ⟨hyS, hyY⟩
    · rintro ⟨⟨hS, heq⟩, hxn⟩
      refine ⟨hS, ?_⟩
      rw [← heq]; ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hyS, rfl | hyY⟩
        · exact (hxn hyS).elim
        · exact ⟨hyS, hyY⟩
      · rintro ⟨hyS, hyY⟩; exact ⟨hyS, Or.inr hyY⟩
  have hb_eq : ∀ x ∈ X \ Y, fiberW P (insert x Y) (insert x v) = (C.filter fun S => x ∈ S).card := by
    intro x hx; rw [fiberW]; congr 1; ext S
    simp only [C, Finset.mem_filter]
    constructor
    · rintro ⟨hS, heq⟩
      have hxm : x ∈ S := by
        have : x ∈ S ∩ insert x Y := by rw [heq]; exact Finset.mem_insert_self x v
        exact (Finset.mem_inter.mp this).1
      refine ⟨⟨hS, ?_⟩, hxm⟩
      ext y
      have hy := Finset.ext_iff.mp heq y
      simp only [Finset.mem_inter, Finset.mem_insert] at hy ⊢
      by_cases hyx : y = x
      · subst hyx; simp [(Finset.mem_sdiff.mp hx).2, hxv y hx]
      · simp only [hyx, false_or] at hy; exact hy
    · rintro ⟨⟨hS, heq⟩, hxm⟩
      refine ⟨hS, ?_⟩
      ext y
      have hy := Finset.ext_iff.mp heq y
      simp only [Finset.mem_inter, Finset.mem_insert] at hy ⊢
      by_cases hyx : y = x
      · subst hyx; simp [hxm]
      · simp only [hyx, false_or]; exact hy
  let a : α → ℕ := fun x => (C.filter fun S => x ∉ S).card
  let b : α → ℕ := fun x => (C.filter fun S => x ∈ S).card
  have hprod_le : ∀ x ∈ X \ Y, a x * b x ≤ C.card * min (a x) (b x) := by
    intro x _
    have hsum : a x + b x = C.card := by
      have := Finset.card_filter_add_card_filter_not (s := C) (p := fun S => x ∈ S)
      dsimp only [a, b]; omega
    rcases le_total (a x) (b x) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hdouble : 2 * ∑ x ∈ X \ Y, a x * b x =
      ∑ p ∈ C ×ˢ C, ((symmDiff p.1 p.2) \ Y).card := by
    have hinner : ∀ x ∈ X \ Y,
        ((C ×ˢ C).filter fun p => x ∈ symmDiff p.1 p.2).card = 2 * (a x * b x) := by
      intro x _
      let P01 := (C ×ˢ C).filter fun p => x ∉ p.1 ∧ x ∈ p.2
      let P10 := (C ×ˢ C).filter fun p => x ∈ p.1 ∧ x ∉ p.2
      have hun : (C ×ˢ C).filter (fun p => x ∈ symmDiff p.1 p.2) = P01 ∪ P10 := by
        ext p; simp only [P01, P10, Finset.mem_union, Finset.mem_filter, Finset.mem_symmDiff]
        tauto
      have hdj : Disjoint P01 P10 := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have h01 : P01 = (C.filter fun S => x ∉ S) ×ˢ (C.filter fun S => x ∈ S) := by
        ext p; simp only [P01, Finset.mem_filter, Finset.mem_product]; tauto
      have h10 : P10 = (C.filter fun S => x ∈ S) ×ˢ (C.filter fun S => x ∉ S) := by
        ext p; simp only [P10, Finset.mem_filter, Finset.mem_product]; tauto
      rw [hun, Finset.card_union_of_disjoint hdj, h01, h10, Finset.card_product,
        Finset.card_product]
      dsimp only [a, b]; ring
    calc 2 * ∑ x ∈ X \ Y, a x * b x
        = ∑ x ∈ X \ Y, 2 * (a x * b x) := Finset.mul_sum _ _ _
      _ = ∑ x ∈ X \ Y, ((C ×ˢ C).filter fun p => x ∈ symmDiff p.1 p.2).card :=
          Finset.sum_congr rfl fun x hx => (hinner x hx).symm
      _ = ∑ x ∈ X \ Y, ∑ p ∈ C ×ˢ C, (if x ∈ symmDiff p.1 p.2 then 1 else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
      _ = ∑ p ∈ C ×ˢ C, ∑ x ∈ X \ Y, (if x ∈ symmDiff p.1 p.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ C ×ˢ C, ((X \ Y).filter fun x => x ∈ symmDiff p.1 p.2).card :=
          Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
      _ = ∑ p ∈ C ×ˢ C, ((symmDiff p.1 p.2) \ Y).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨_, hxY⟩, hsd⟩; exact ⟨hsd, hxY⟩
          · rintro ⟨hsd, hxY⟩
            refine ⟨⟨?_, hxY⟩, hsd⟩
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rcases Finset.mem_symmDiff.mp hsd with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hPX p.1 (Finset.mem_filter.mp hp1).1 h1
            · exact hPX p.2 (Finset.mem_filter.mp hp2).1 h2
  have hsep_sum : C.card * (m * (C.card - 1)) ≤ ∑ p ∈ C ×ˢ C, ((symmDiff p.1 p.2) \ Y).card := by
    have hoff : ((C ×ˢ C).filter fun p => p.1 ≠ p.2).card = C.card * (C.card - 1) := by
      have hpart : (C ×ˢ C).card = ((C ×ˢ C).filter fun p => p.1 = p.2).card +
          ((C ×ˢ C).filter fun p => p.1 ≠ p.2).card := by
        simpa using (Finset.card_filter_add_card_filter_not (s := C ×ˢ C) (p := fun p => p.1 = p.2)).symm
      have hdiag : ((C ×ˢ C).filter fun p => p.1 = p.2).card = C.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2))
        · intro S hS; exact ⟨(S, S), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, hS⟩, rfl⟩, rfl⟩
      rw [Finset.card_product, hdiag] at hpart
      have : C.card * C.card = C.card + C.card * (C.card - 1) := by
        calc C.card * C.card = C.card * ((C.card - 1) + 1) := by rw [Nat.sub_add_cancel hc_pos]
          _ = C.card + C.card * (C.card - 1) := by ring
      omega
    calc C.card * (m * (C.card - 1))
        = m * (C.card * (C.card - 1)) := by ring
      _ = ∑ _p ∈ (C ×ˢ C).filter (fun p => p.1 ≠ p.2), m := by rw [Finset.sum_const, hoff, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ (C ×ˢ C).filter (fun p => p.1 ≠ p.2), ((symmDiff p.1 p.2) \ Y).card := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
          rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
          have hsd_eq : (symmDiff p.1 p.2) \ Y = symmDiff p.1 p.2 := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
            constructor
            · exact And.left
            · intro hsd
              refine ⟨hsd, fun hxY => ?_⟩
              have hv1 : p.1 ∩ Y = v := (Finset.mem_filter.mp hp1).2
              have hv2 : p.2 ∩ Y = v := (Finset.mem_filter.mp hp2).2
              have hx12 : x ∈ p.1 ↔ x ∈ p.2 := by
                have e1 := Finset.ext_iff.mp (hv1.trans hv2.symm) x
                simpa [hxY] using e1
              rcases hsd with ⟨h1, h2⟩ | ⟨h2, h1⟩
              · exact h2 (hx12.mp h1)
              · exact h1 (hx12.mpr h2)
          rw [hsd_eq]
          exact hsep p.1 (Finset.mem_filter.mp hp1).1 p.2 (Finset.mem_filter.mp hp2).1 hne
      _ ≤ ∑ p ∈ C ×ˢ C, ((symmDiff p.1 p.2) \ Y).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hmul : C.card * (m * (fiberW P Y v - 1)) ≤
      C.card * (2 * ∑ x ∈ X \ Y, min (fiberW P (insert x Y) v) (fiberW P (insert x Y) (insert x v))) := by
    have hcongr : ∑ x ∈ X \ Y, min (fiberW P (insert x Y) v) (fiberW P (insert x Y) (insert x v)) =
        ∑ x ∈ X \ Y, min (a x) (b x) :=
      Finset.sum_congr rfl fun x hx => by rw [ha_eq x hx, hb_eq x hx]
    rw [hcongr]
    calc C.card * (m * (fiberW P Y v - 1))
        = C.card * (m * (C.card - 1)) := rfl
      _ ≤ ∑ p ∈ C ×ˢ C, ((symmDiff p.1 p.2) \ Y).card := hsep_sum
      _ = 2 * ∑ x ∈ X \ Y, a x * b x := hdouble.symm
      _ ≤ 2 * ∑ x ∈ X \ Y, C.card * min (a x) (b x) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum hprod_le)
      _ = C.card * (2 * ∑ x ∈ X \ Y, min (a x) (b x)) := by
          rw [← Finset.mul_sum]; ring
  exact Nat.le_of_mul_le_mul_left hmul hc_pos

/-! ### Part 3: Double-counting and binomial sum bounds -/

private lemma haussler_finite_aux {α : Type*} [DecidableEq α]
    (X : Finset α) (P : Finset (Finset α)) (d m : ℕ)
    (hm : 1 ≤ m) (hPX : ∀ S ∈ P, S ⊆ X) (hvc : P.vcDim ≤ d)
    (hsep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → m ≤ (symmDiff S T).card) :
    P.card ≤ 2 * ∑ i ∈ Finset.range (d + 1),
      (min X.card ((4 * d * X.card + m - 1) / m - 1)).choose i := by
  let n := X.card
  by_cases hmn : n < m
  · have hle1 : P.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun S hS T hT => by_contra fun hne => ?_
      have hge := hsep S hS T hT hne
      have hsub : symmDiff S T ⊆ X := by
        intro x hx; rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
        · exact hPX S hS h
        · exact hPX T hT h
      have hle := Finset.card_le_card hsub
      omega
    have hsum_pos : 1 ≤ ∑ i ∈ Finset.range (d + 1), (min n ((4 * d * n + m - 1) / m - 1)).choose i := by
      calc 1 = (min n ((4 * d * n + m - 1) / m - 1)).choose 0 := by simp
        _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos d))
    change P.card ≤ 2 * ∑ i ∈ Finset.range (d + 1), (min n ((4 * d * n + m - 1) / m - 1)).choose i
    omega
  push Not at hmn
  by_cases hd0 : d = 0
  · subst hd0
    have hle1 : P.card ≤ 1 := by
      have := card_restrict_le_sum_choose P X
      have hPX_img : P.image (· ∩ X) = P := by
        ext S; simp only [Finset.mem_image]
        constructor
        · rintro ⟨T, hT, rfl⟩; rwa [Finset.inter_eq_left.mpr (hPX T hT)]
        · intro hS; exact ⟨S, hS, Finset.inter_eq_left.mpr (hPX S hS)⟩
      rw [hPX_img] at this
      have hvc0 : P.vcDim = 0 := Nat.eq_zero_of_le_zero hvc
      rw [hvc0] at this; simpa using this
    simp; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  by_cases h4d : m < 4 * d
  · have hn1 : 1 ≤ n := by omega
    have hge_n : n ≤ (4 * d * n + m - 1) / m - 1 := by
      have hmul : m * (n + 1) ≤ 4 * d * n + m - 1 := by
        have : m * (n + 1) + 1 ≤ 4 * d * n + m := by nlinarith
        omega
      have hdiv : n + 1 ≤ (4 * d * n + m - 1) / m :=
        (Nat.le_div_iff_mul_le hm).mpr (by linarith)
      omega
    rw [min_eq_left hge_n]
    have hPX_img : P.image (· ∩ X) = P := by
      ext S; simp only [Finset.mem_image]
      constructor
      · rintro ⟨T, hT, rfl⟩; rwa [Finset.inter_eq_left.mpr (hPX T hT)]
      · intro hS; exact ⟨S, hS, Finset.inter_eq_left.mpr (hPX S hS)⟩
    have hsauer : P.card ≤ ∑ i ∈ Finset.range (d + 1), n.choose i := by
      calc P.card = (P.image (· ∩ X)).card := by rw [hPX_img]
        _ ≤ ∑ i ∈ Finset.range (P.vcDim + 1), n.choose i := card_restrict_le_sum_choose P X
        _ ≤ ∑ i ∈ Finset.range (d + 1), n.choose i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hvc))
    omega
  push Not at h4d
  let s := (4 * d * n + m - 1) / m
  have hs_mul_ge : 4 * d * n ≤ s * m := by
    have := Nat.div_add_mod (4 * d * n + m - 1) m
    have hmod : (4 * d * n + m - 1) % m < m := Nat.mod_lt _ hm
    have heq : s * m + (4 * d * n + m - 1) % m = 4 * d * n + m - 1 := by
      dsimp only [s]; rw [mul_comm]; exact this
    omega
  have hs_ge4 : 4 ≤ s := by nlinarith
  have hs_le_n : s ≤ n := by
    apply (Nat.div_le_iff_le_mul_add_pred hm).mpr
    have : 4 * d * n ≤ m * n := Nat.mul_le_mul_right n h4d
    omega
  have hmin_eq : min n (s - 1) = s - 1 := min_eq_right (by omega)
  rw [hmin_eq]
  -- Double count W1 over (Y, x) with |Y| = s - 1, x in X \ Y
  let Ssum : ℕ := ∑ Y ∈ X.powersetCard (s - 1), ∑ x ∈ X \ Y, W1 P Y x
  have hupper : Ssum ≤ n.choose s * (d * P.card) := by
    have hbij : Ssum = ∑ A ∈ X.powersetCard s, ∑ x ∈ A, W1 P (A.erase x) x := by
      dsimp only [Ssum]
      have h1 : ∀ (f : Finset α × α → ℕ),
          ∑ p ∈ (X.powersetCard (s - 1)).sigma (fun Y => X \ Y), f (p.1, p.2) =
          ∑ p ∈ (X.powersetCard s).sigma (fun A => A), f (p.1.erase p.2, p.2) := by
        intro f
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨hY, hx⟩
          rcases Finset.mem_powersetCard.mp hY with ⟨hYX, hYc⟩
          rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxY⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hxX hYX, ?_⟩,
            Finset.mem_insert_self p.2 p.1⟩
          rw [Finset.card_insert_of_notMem hxY, hYc]; omega
        · intro p₁ hp₁ p₂ hp₂ h
          have hx1 : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₁).2).2
          have hx2 : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₂).2).2
          have hsnd : p₁.2 = p₂.2 := congrArg Sigma.snd h
          have hfst : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst h
          have heqY : p₁.1 = p₂.1 := by
            rw [← Finset.erase_insert hx1, hfst, hsnd, Finset.erase_insert hx2]
          exact Sigma.ext heqY (heq_of_eq hsnd)
        · intro q hq
          rcases Finset.mem_sigma.mp hq with ⟨hA, hxA⟩
          rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAc⟩
          refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, Sigma.ext (Finset.insert_erase hxA) (heq_of_eq rfl)⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hAX, ?_⟩,
            Finset.mem_sdiff.mpr ⟨hAX hxA, Finset.notMem_erase _ _⟩⟩
          rw [Finset.card_erase_of_mem hxA, hAc]
        · intro p hp
          have hxY : p.2 ∉ p.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2
          simp [Finset.erase_insert hxY]
      rw [← Finset.sum_sigma (X.powersetCard (s - 1)) (fun Y => X \ Y) (fun p => W1 P p.1 p.2),
        ← Finset.sum_sigma (X.powersetCard s) (fun A => A) (fun p => W1 P (p.1.erase p.2) p.2)]
      exact h1 (fun p => W1 P p.1 p.2)
    rw [hbij]
    calc ∑ A ∈ X.powersetCard s, ∑ x ∈ A, W1 P (A.erase x) x
        ≤ ∑ _A ∈ X.powersetCard s, (d * P.card) :=
          Finset.sum_le_sum fun A _ => (sum_W1_le P A).trans (Nat.mul_le_mul_right _ hvc)
      _ = n.choose s * (d * P.card) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  let Q : ℕ := ∑ i ∈ Finset.range (d + 1), (s - 1).choose i
  have hlower : (n.choose (s - 1) : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)) ≤ 2 * (Ssum : ℝ) := by
    have hpt : ∀ Y ∈ X.powersetCard (s - 1),
        (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)) ≤ 2 * ∑ x ∈ X \ Y, (W1 P Y x : ℝ) := by
      intro Y hY
      rcases Finset.mem_powersetCard.mp hY with ⟨_, hYc⟩
      have hres : (P.image (· ∩ Y)).card ≤ Q := by
        calc (P.image (· ∩ Y)).card
            ≤ ∑ i ∈ Finset.range (P.vcDim + 1), Y.card.choose i := card_restrict_le_sum_choose P Y
          _ ≤ ∑ i ∈ Finset.range (d + 1), (s - 1).choose i := by
              rw [hYc]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hvc))
      have hge := sum_W1_ge P X Y m hPX hsep
      have hge_r : (m : ℝ) * ((P.card - (P.image (· ∩ Y)).card : ℕ) : ℝ) ≤
          2 * ∑ x ∈ X \ Y, (W1 P Y x : ℝ) := by exact_mod_cast hge
      have hsub_le : (P.card : ℝ) - (Q : ℝ) ≤ ((P.card - (P.image (· ∩ Y)).card : ℕ) : ℝ) := by
        have h1 : (P.card : ℝ) - ((P.image (· ∩ Y)).card : ℝ) ≤
            ((P.card - (P.image (· ∩ Y)).card : ℕ) : ℝ) := by
          by_cases h : (P.image (· ∩ Y)).card ≤ P.card
          · rw [Nat.cast_sub h]
          · have : P.card - (P.image (· ∩ Y)).card = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [this, Nat.cast_zero]
            have : (P.card : ℝ) ≤ ((P.image (· ∩ Y)).card : ℝ) := by exact_mod_cast (by omega : P.card ≤ _)
            linarith
        have hres_r : ((P.image (· ∩ Y)).card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hres
        linarith
      exact (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg m)).trans hge_r
    calc (n.choose (s - 1) : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ))
        = ∑ _Y ∈ X.powersetCard (s - 1), (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      _ ≤ ∑ Y ∈ X.powersetCard (s - 1), (2 * ∑ x ∈ X \ Y, (W1 P Y x : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 2 * (Ssum : ℝ) := by
          rw [← Finset.mul_sum]; dsimp only [Ssum]; push_cast; rfl
  have hcomb : (n.choose (s - 1) : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)) ≤
      2 * (n.choose s : ℝ) * (d : ℝ) * (P.card : ℝ) := by
    have hup_r : (Ssum : ℝ) ≤ (n.choose s : ℝ) * ((d : ℝ) * (P.card : ℝ)) := by exact_mod_cast hupper
    linarith
  have hch_eq : (s : ℝ) * (n.choose s : ℝ) = ((n - (s - 1) : ℕ) : ℝ) * (n.choose (s - 1) : ℝ) := by
    have h1 := Nat.choose_succ_right_eq n (s - 1)
    have hs_eq : (s - 1) + 1 = s := by omega
    rw [hs_eq] at h1
    have h2 : ((n.choose s * s : ℕ) : ℝ) = ((n.choose (s - 1) * (n - (s - 1)) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hch_pos : (0 : ℝ) < (n.choose (s - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ n)
  have hsm_pos : (0 : ℝ) < (s : ℝ) * (m : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hm
  have hmul_s : (n.choose (s - 1) : ℝ) * ((s : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ))) ≤
      (n.choose (s - 1) : ℝ) * (2 * ((n - (s - 1) : ℕ) : ℝ) * (d : ℝ) * (P.card : ℝ)) := by
    calc (n.choose (s - 1) : ℝ) * ((s : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)))
        = (s : ℝ) * ((n.choose (s - 1) : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ))) := by ring
      _ ≤ (s : ℝ) * (2 * (n.choose s : ℝ) * (d : ℝ) * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg s)
      _ = 2 * ((s : ℝ) * (n.choose s : ℝ)) * (d : ℝ) * (P.card : ℝ) := by ring
      _ = 2 * (((n - (s - 1) : ℕ) : ℝ) * (n.choose (s - 1) : ℝ)) * (d : ℝ) * (P.card : ℝ) := by rw [hch_eq]
      _ = (n.choose (s - 1) : ℝ) * (2 * ((n - (s - 1) : ℕ) : ℝ) * (d : ℝ) * (P.card : ℝ)) := by ring
  have hred := le_of_mul_le_mul_left hmul_s hch_pos
  have h2dn_le : 2 * ((n - (s - 1) : ℕ) : ℝ) * (d : ℝ) ≤ (s : ℝ) * (m : ℝ) / 2 := by
    have h1 : (4 * d * n : ℝ) ≤ (s : ℝ) * (m : ℝ) := by exact_mod_cast hs_mul_ge
    have h2 : ((n - (s - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (s - 1)
    nlinarith
  have hfinal_r : (P.card : ℝ) ≤ 2 * (Q : ℝ) := by
    have hstep : (s : ℝ) * (m : ℝ) * ((P.card : ℝ) - (Q : ℝ)) ≤
        (s : ℝ) * (m : ℝ) / 2 * (P.card : ℝ) :=
      hred.trans (mul_le_mul_of_nonneg_right h2dn_le (Nat.cast_nonneg _))
    nlinarith
  exact_mod_cast hfinal_r

private lemma sum_choose_le_exp_pow {r d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) :
    (∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ)) ≤ (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  let x : ℝ := (d : ℝ) / (r : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hr_pos
  have hx_le1 : x ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hdr)
  have hmul : x ^ d * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ) ≤ (Real.exp 1) ^ d := by
    calc x ^ d * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ)
        = ∑ i ∈ Finset.range (d + 1), x ^ d * (r.choose i : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1), x ^ i * (r.choose i : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx_pos.le hx_le1 hid)
            (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (r + 1), x ^ i * (1 : ℝ) ^ (r - i) * (r.choose i : ℝ) := by
          simp only [one_pow, mul_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => by positivity
      _ = (x + 1) ^ r := (add_pow x 1 r).symm
      _ ≤ (Real.exp x) ^ r :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) r
      _ = Real.exp ((r : ℝ) * x) := (Real.exp_nat_mul x r).symm
      _ = Real.exp (d : ℝ) := by congr 1; dsimp only [x]; field_simp [hr_pos.ne']
      _ = Real.exp ((d : ℝ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ d := Real.exp_nat_mul 1 d
  have hxd_pos : 0 < x ^ d := pow_pos hx_pos d
  calc ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ)
      = (∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ)) * (x ^ d / x ^ d) := by
        rw [div_self hxd_pos.ne', mul_one]
    _ = (x ^ d * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ)) / x ^ d := by ring
    _ ≤ (Real.exp 1) ^ d / x ^ d := div_le_div_of_nonneg_right hmul hxd_pos.le
    _ = (Real.exp 1 / x) ^ d := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d := by
        congr 1; dsimp only [x]; field_simp [hd_pos.ne', hr_pos.ne']

private lemma haussler_real_aux {α : Type*} [DecidableEq α]
    (X : Finset α) (P : Finset (Finset α)) (d m : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ X.card) (hPX : ∀ S ∈ P, S ⊆ X) (hvc : P.vcDim ≤ d)
    (hsep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → m ≤ (symmDiff S T).card) :
    (P.card : ℝ) ≤ 2 * (4 * Real.exp 1 * (X.card : ℝ) / (m : ℝ)) ^ d := by
  let n := X.card
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd1
  · have h := haussler_finite_aux X P 0 m hm hPX hvc hsep
    simp at h; simpa using (show (P.card : ℝ) ≤ 2 by exact_mod_cast h)
  have hfin := haussler_finite_aux X P d m hm hPX hvc hsep
  let r := min n ((4 * d * n + m - 1) / m - 1)
  have hfin_r : (P.card : ℝ) ≤ 2 * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ) := by
    exact_mod_cast hfin
  have hr_le : (r : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) / (m : ℝ) := by
    have hrm : (r : ℝ) * (m : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) := by
      have h1 : r ≤ (4 * d * n + m - 1) / m - 1 := min_le_right _ _
      have h2 : ((4 * d * n + m - 1) / m) * m ≤ 4 * d * n + m - 1 := Nat.div_mul_le_self _ _
      have hpos : 1 ≤ (4 * d * n + m - 1) / m := by
        apply (Nat.le_div_iff_mul_le hm).mpr
        have : m ≤ 4 * d * n := by nlinarith
        omega
      have hnat : r * m ≤ 4 * d * n := by
        have h3 : r * m + m ≤ ((4 * d * n + m - 1) / m) * m := by
          have : r + 1 ≤ (4 * d * n + m - 1) / m := by omega
          calc r * m + m = (r + 1) * m := by ring
            _ ≤ ((4 * d * n + m - 1) / m) * m := Nat.mul_le_mul_right m this
        omega
      exact_mod_cast hnat
    exact (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr hrm
  have hbase_ge : (2 : ℝ) ≤ 4 * Real.exp 1 * (n : ℝ) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    rw [le_div_iff₀ hm_pos]; nlinarith
  by_cases hdr : d ≤ r
  · have hsum_le := sum_choose_le_exp_pow hd1 hdr
    have hbase_le : Real.exp 1 * (r : ℝ) / (d : ℝ) ≤ 4 * Real.exp 1 * (n : ℝ) / (m : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ hd_pos hm_pos]
      have hrm : (r : ℝ) * (m : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) :=
        (le_div_iff₀ hm_pos).mp hr_le
      have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      calc Real.exp 1 * (r : ℝ) * (m : ℝ) = Real.exp 1 * ((r : ℝ) * (m : ℝ)) := by ring
        _ ≤ Real.exp 1 * (4 * (d : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hrm he_nn
        _ = 4 * Real.exp 1 * (n : ℝ) * (d : ℝ) := by ring
    calc (P.card : ℝ)
        ≤ 2 * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ) := hfin_r
      _ ≤ 2 * (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ 2 * (4 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le d) (by norm_num)
  · push Not at hdr
    have hsum_2 : ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ) ≤ (2 : ℝ) ^ r := by
      have hnat : ∑ i ∈ Finset.range (d + 1), r.choose i ≤ 2 ^ r := by
        have hsub : ∑ i ∈ Finset.range (r + 1), r.choose i = 2 ^ r := Nat.sum_range_choose r
        rw [← hsub]
        calc ∑ i ∈ Finset.range (d + 1), r.choose i
            = ∑ i ∈ Finset.range (r + 1), r.choose i := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
              simp only [Finset.mem_range] at hi hnot
              exact Nat.choose_eq_zero_of_lt (by omega)
          _ ≤ ∑ i ∈ Finset.range (r + 1), r.choose i := le_rfl
      exact_mod_cast hnat
    have hpow_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hdr.le
    calc (P.card : ℝ)
        ≤ 2 * ∑ i ∈ Finset.range (d + 1), (r.choose i : ℝ) := hfin_r
      _ ≤ 2 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hsum_2 (by norm_num)
      _ ≤ 2 * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ 2 * (4 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase_ge d) (by norm_num)

private lemma haussler_sharp_aux {α : Type*} [DecidableEq α]
    (X : Finset α) (P : Finset (Finset α)) (d m : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ X.card) (hdn : d ≤ X.card) (hPX : ∀ S ∈ P, S ⊆ X)
    (hvc : P.vcDim ≤ d) (hsep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → m ≤ (symmDiff S T).card) :
    (P.card : ℝ) ≤ 2 * (8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ))) ^ d := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd1
  · have h := haussler_finite_aux X P 0 m hm hPX hvc hsep
    simp at h; simpa using (show (P.card : ℝ) ≤ 2 by exact_mod_cast h)
  by_cases hmd : d ≤ m
  · have h1 := haussler_real_aux X P d m hm hmn hPX hvc hsep
    have hbase : 4 * Real.exp 1 * (X.card : ℝ) / (m : ℝ) ≤
        8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hmd_pos : (0 : ℝ) < (m : ℝ) + (d : ℝ) := by positivity
      rw [div_le_div_iff₀ hm_pos hmd_pos]
      have hmd_r : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmd
      have he_nn : 0 ≤ Real.exp 1 * (X.card : ℝ) := by positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num))
  · push Not at hmd
    have hPX_img : P.image (· ∩ X) = P := by
      ext S; simp only [Finset.mem_image]
      constructor
      · rintro ⟨T, hT, rfl⟩; rwa [Finset.inter_eq_left.mpr (hPX T hT)]
      · intro hS; exact ⟨S, hS, Finset.inter_eq_left.mpr (hPX S hS)⟩
    have hsauer : (P.card : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (X.card.choose i : ℝ) := by
      have hn : P.card ≤ ∑ i ∈ Finset.range (d + 1), X.card.choose i := by
        calc P.card = (P.image (· ∩ X)).card := by rw [hPX_img]
          _ ≤ ∑ i ∈ Finset.range (P.vcDim + 1), X.card.choose i := card_restrict_le_sum_choose P X
          _ ≤ ∑ i ∈ Finset.range (d + 1), X.card.choose i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hvc))
      exact_mod_cast hn
    have hsum := sum_choose_le_exp_pow hd1 hdn
    have hbase : Real.exp 1 * (X.card : ℝ) / (d : ℝ) ≤
        8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hmd_pos : (0 : ℝ) < (m : ℝ) + (d : ℝ) := by positivity
      rw [div_le_div_iff₀ hd_pos hmd_pos]
      have hmd_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd.le
      have he_nn : 0 ≤ Real.exp 1 * (X.card : ℝ) := by positivity
      nlinarith
    calc (P.card : ℝ)
        ≤ (Real.exp 1 * (X.card : ℝ) / (d : ℝ)) ^ d := hsauer.trans hsum
      _ ≤ (8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase d
      _ ≤ 2 * (8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ))) ^ d := by
          have : 0 ≤ (8 * Real.exp 1 * (X.card : ℝ) / ((m : ℝ) + (d : ℝ))) ^ d := by positivity
          linarith

private lemma haussler_trace_aux (U : Type) [DecidableEq U] (Φ : Finset (Finset U))
    (X : Finset U) (A : Finset (Finset U)) (d m : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ X.card) (hvc : Φ.vcDim ≤ d)
    (htr : ∀ a ∈ A, ∃ S ∈ Φ, S ∩ X = a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ (symmDiff a b).card) :
    (A.card : ℝ) ≤ 2 * (4 * Real.exp 1 * (X.card : ℝ) / (m : ℝ)) ^ d := by
  have hAX : ∀ a ∈ A, a ⊆ X := fun a ha => by
    obtain ⟨S, _, rfl⟩ := htr a ha; exact Finset.inter_subset_right
  have hsub : A ⊆ Φ.image (· ∩ X) := fun a ha => by
    obtain ⟨S, hS, rfl⟩ := htr a ha; exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
  have hAvc : A.vcDim ≤ d :=
    (vcDim_mono hsub).trans ((vcDim_restrict_le Φ X).trans hvc)
  exact haussler_real_aux X A d m hm hmn hAX hAvc hsep

private lemma parent_sauer (n : ℕ) (F : Finset (Finset (Fin n))) :
    F.card ≤ ∑ k ∈ Finset.Iic F.vcDim, n.choose k :=
  (Finset.card_le_card_shatterer F).trans <| by
    simpa [Fintype.card_fin] using Finset.card_shatterer_le_sum_vcDim (𝒜 := F)

end OMA.P_mo_217754_c2

theorem OMA.solution : type_of% @OMA.S_mo_217754_c2.main :=
  ⟨fun _ _ B hd => OMA.P_mo_217754_c2.haussler_edges_fin B hd,
   fun n d m A hm hvc hsep => by
     have := OMA.P_mo_217754_c2.haussler_finite_aux Finset.univ A d m hm
       (fun _ _ => Finset.subset_univ _) hvc hsep
     simpa [Fintype.card_fin] using this,
   fun n d m A hm hmn hvc hsep => by
     have := OMA.P_mo_217754_c2.haussler_real_aux Finset.univ A d m hm
       (by simpa [Fintype.card_fin] using hmn) (fun _ _ => Finset.subset_univ _) hvc hsep
     simpa [Fintype.card_fin] using this,
   fun n d m A hm hmn hdn hvc hsep => by
     have := OMA.P_mo_217754_c2.haussler_sharp_aux Finset.univ A d m hm
       (by simpa [Fintype.card_fin] using hmn) (by simpa [Fintype.card_fin] using hdn)
       (fun _ _ => Finset.subset_univ _) hvc hsep
     simpa [Fintype.card_fin] using this,
   OMA.P_mo_217754_c2.haussler_trace_aux,
   OMA.P_mo_217754_c2.parent_sauer⟩
