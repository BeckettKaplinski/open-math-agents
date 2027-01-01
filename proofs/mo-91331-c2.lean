import OMAStatements.S_mo_91331_c2
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_91331_c2.main := by
  classical
  intro X _ _ k α hk _ e hcov
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Finset X))).filter (fun P : Finset (Finset X) =>
      (∀ a ∈ P, OMA.S_mo_91331_c2.admissible k α e a) ∧
        (P : Set (Finset X)).PairwiseDisjoint id)) Finset.card
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hmax
  obtain ⟨hadm, hdisj⟩ := hP
  refine ⟨P.card, ⟨⟨P, rfl, hadm, hdisj⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨Q, rfl, h1, h2⟩
    exact hmax Q ⟨h1, h2⟩
  · intro S b hb
    have hne : ∀ a ∈ P, ∃ c, c ∈ a := by
      intro a ha
      have h := (hadm a ha).1
      exact Finset.card_pos.mp (by omega)
    have hmeet : ∀ x : X, ∃ p ∈ P, ∃ z ∈ p, dist x z ≤ α := by
      intro x
      obtain ⟨a, hxa, ha⟩ := hcov x
      by_contra hcon
      push_neg at hcon
      have hd : ∀ p ∈ P, Disjoint a p := by
        intro p hp
        rw [Finset.disjoint_left]
        intro z hza hzp
        exact absurd (ha.2.1 x hxa z hza) (not_le.mpr (hcon p hp z hzp))
      have haP : a ∉ P := by
        intro h
        exact (Finset.disjoint_left.mp (hd a h)) hxa hxa
      have h := hmax (insert a P) ⟨by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact ha
        · exact hadm c hc, by
        rw [Finset.coe_insert]
        exact hdisj.insert (fun p hp _ => hd p hp)⟩
      rw [Finset.card_insert_of_notMem haP] at h
      omega
    let f : Finset X → Finset X := fun p =>
      if h : ∃ c, c ∈ p then S.filter (fun x => dist x h.choose ≤ 2 * α) else ∅
    have hsub : S ⊆ P.biUnion f := by
      intro x hx
      obtain ⟨p, hp, z, hz, hxz⟩ := hmeet x
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      have h := hne p hp
      simp only [f, dif_pos h, Finset.mem_filter]
      refine ⟨hx, ?_⟩
      have h1 := (hadm p hp).2.1 z hz _ h.choose_spec
      have h2 := dist_triangle x z h.choose
      linarith
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
    intro p hp
    have h := hne p hp
    refine le_trans (le_of_eq ?_) (hb h.choose)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [f, dif_pos h, Metric.mem_closedBall]
  · intro T hT
    have h1 : (P.biUnion id).card = P.card * k := by
      rw [Finset.card_biUnion (fun a ha c hc hac => hdisj ha hc hac)]
      exact Finset.sum_const_nat (fun a ha => (hadm a ha).1)
    have h2 : (P.biUnion id ∩ T).card ≤ P.card * 1 := by
      rw [Finset.biUnion_inter]
      refine Finset.card_biUnion_le_card_mul _ _ _ ?_
      intro p hp
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [id, Finset.mem_inter] at hx hy
      by_contra hxy
      exact absurd ((hadm p hp).2.1 x hx.1 y hy.1) (not_le.mpr (hT x hx.2 y hy.2 hxy))
    have h3 := Finset.card_union_add_card_inter (P.biUnion id) T
    have h4 := Finset.card_le_univ (P.biUnion id ∪ T)
    omega
