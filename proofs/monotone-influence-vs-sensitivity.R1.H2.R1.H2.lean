import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

/- Select a smallest winning subset of the true coordinates. Each of its
vertices is pivotal at the corresponding input, bounding its size.
Disjoint winning sets would give a winning input and a winning complement. -/
theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1.H2 := by
  intro n g mono dual
  let v := fun (e : Finset (Fin n)) (i : Fin n) => decide (i ∈ e)
  let A := univ.filter (fun e : Finset (Fin n) => e.card ≤ maxSens g ∧ g (v e) = true)
  have win (e) (he : e ∈ A) : g (v e) = true := (mem_filter.mp he).2.2
  have up (x y : Cube n) (xy : x ≤ y) (hx : g x = true) : g y = true := by
    have le := mono xy
    rw [hx] at le
    exact le_antisymm (by cases g y <;> decide) le
  have rep (x : Cube n) : g x = true ↔ ∃ e ∈ A, ∀ i ∈ e, x i = true := by
    constructor
    · intro gx
      let F := univ.filter (fun e : Finset (Fin n) => g (v e) = true ∧ ∀ i ∈ e, x i = true)
      have ne : F.Nonempty := by
        let d := univ.filter (fun i => x i = true)
        have eq : v d = x := by funext i; simp [v,d]
        exact ⟨d,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ gx,fun _ h => (mem_filter.mp h).2⟩⟩
      obtain ⟨e,he,best⟩ := exists_min_image F card ne
      obtain ⟨ge,sub⟩ := (mem_filter.mp he).2
      have count : e.card ≤ sens g (v e) := by
        apply card_le_card
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro flip
        have eq : v (e.erase i) = (fun j => if j = i then !(v e j) else v e j) := by
          funext j
          by_cases h : j = i <;> simp [h,v,hi]
        have hmem : e.erase i ∈ F := mem_filter.mpr ⟨mem_univ _,by rw [eq,flip,ge],
          fun j hj => sub j (mem_of_mem_erase hj)⟩
        exact (card_erase_lt_of_mem hi).not_ge (best _ hmem)
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,count.trans (le_sup (mem_univ _)),ge⟩,sub⟩
    rintro ⟨e,he,sub⟩
    apply up (v e) x _ (win e he)
    intro i
    by_cases h : i ∈ e
    · simp [v,h,sub i h]
    simp [v,h]
  refine ⟨A,fun _ h => (mem_filter.mp h).2.1,?_,?_,rep⟩
  · intro e he d hd
    by_contra! sep
    have le : v e ≤ fun i => !(v d i) := by
      intro i
      by_cases h : i ∈ e
      · simp [v,h,sep i h]
      simp [v,h]
    have bad := up _ _ le (win e he)
    simp [dual,win d hd] at bad
  intro x
  by_cases h : g x = true
  · obtain ⟨e,he,s⟩ := (rep x).mp h
    exact ⟨e,he,true,s⟩
  obtain ⟨e,he,s⟩ := (rep (fun i => !(x i))).mp (by simp [dual,h])
  exact ⟨e,he,false,fun i hi => by simpa using s i hi⟩
