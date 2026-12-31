import OMAStatements.S_mo_91331_c2

open Finset OMA.S_mo_91331_c2

theorem OMA.solution : type_of% @OMA.S_mo_91331_c2.main := by
  classical
  intro X instM instF k α hk _hdiam exactDiameter cover
  let good := admissible (X := X) k α exactDiameter
  let packing := fun P : Finset (Finset X) =>
    (∀ a ∈ P, good a) ∧ (P : Set (Finset X)).PairwiseDisjoint id
  let families := (univ : Finset (Finset (Finset X))).filter packing
  have mem : ∀ P, P ∈ families ↔ packing P := by
    intro P
    simp [families]
  have hne : families.Nonempty := by
    refine ⟨∅, (mem ∅).mpr ?_⟩
    simp [packing, Set.PairwiseDisjoint, Set.Pairwise]
  obtain ⟨P, hp, hmax⟩ := exists_max_image families card hne
  obtain ⟨ha, hd⟩ := (mem P).mp hp
  refine ⟨P.card, ⟨⟨P, rfl, ha, hd⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨Q, rfl, hQ, dQ⟩
    exact hmax Q ((mem Q).mpr ⟨hQ, dQ⟩)
  · intro S b hb
    -- Every covering block must meet the maximum packing.
    have hit : ∀ c, good c → ∃ a ∈ P, ∃ y ∈ c, y ∈ a := by
      intro c hc
      by_contra! miss
      have out : c ∉ P := by
        intro h
        obtain ⟨y, hy⟩ := card_pos.mp (hc.1.symm ▸ hk : 0 < c.card)
        exact miss c h y hy hy
      have bigger : packing (insert c P) := by
        constructor
        · intro a h
          rcases mem_insert.mp h with rfl | h
          · exact hc
          · exact ha a h
        · rw [coe_insert]
          exact hd.insert fun a h _ => disjoint_left.mpr fun y hy => miss a h y hy
      have h := hmax _ ((mem _).mpr bigger)
      rw [card_insert_of_notMem out] at h
      omega
    let near := fun a : Finset X => S.filter fun x => ∃ y ∈ a, dist x y ≤ α
    have sub : S ⊆ P.biUnion near := by
      intro x hx
      obtain ⟨c, hxc, hc⟩ := cover x
      obtain ⟨a, hpa, y, hyc, hya⟩ := hit c hc
      exact mem_biUnion.mpr ⟨a, hpa, mem_filter.mpr ⟨hx, y, hya, hc.2.1 x hxc y hyc⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro a hpa
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < a.card by rw [(ha a hpa).1]; exact hk)
    let ball := S.filter fun x => dist x z ≤ 2 * α
    have eq : (ball : Set X) = (S : Set X) ∩ Metric.closedBall z (2 * α) := by
      ext x
      simp [ball, Metric.mem_closedBall]
    have bound := hb z
    rw [← eq, Set.ncard_coe_finset] at bound
    apply le_trans _ bound
    apply card_le_card
    intro x hx
    obtain ⟨hxs, y, hy, hxy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxs, ?_⟩
    rw [two_mul]
    exact (dist_triangle x y z).trans (add_le_add hxy ((ha a hpa).2.1 y hy z hz))
  · intro T sep
    let U := P.biUnion id
    have size : U.card = P.card * k := by
      dsimp [U]
      rw [card_biUnion hd]
      calc
        _ = ∑ _a ∈ P, k := sum_congr rfl fun a h => (ha a h).1
        _ = _ := by simp
    have small : (U ∩ T).card ≤ P.card := by
      have sub : U ∩ T ⊆ P.biUnion (fun a => a ∩ T) := by
        intro x hx
        obtain ⟨hu, ht⟩ := mem_inter.mp hx
        obtain ⟨a, h, hx⟩ := mem_biUnion.mp hu
        exact mem_biUnion.mpr ⟨a, h, mem_inter.mpr ⟨hx, ht⟩⟩
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _a ∈ P, (1 : ℕ) := by
          apply sum_le_sum
          intro a h
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨xa, xt⟩ := mem_inter.mp hx
          obtain ⟨ya, yt⟩ := mem_inter.mp hy
          exact by_contra fun ne => (sep x xt y yt ne).not_ge ((ha a h).2.1 x xa y ya)
        _ = _ := by simp
    rw [← size, ← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_univ _) small
