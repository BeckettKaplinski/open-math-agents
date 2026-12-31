import OMAReductions.R_vizing_independence_critical_graphs_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_vizing_independence_critical_graphs_R1_H2_R1_H2_R1.H1 := by
  intro n A F h
  let t : A → Finset (Fin n) := fun x => F x.val
  have hall (B : Finset A) : B.card ≤ (B.biUnion t).card := by
    have sub : B.image Subtype.val ⊆ A := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact y.property
    have le := h _ sub
    rw [card_image_of_injective _ Subtype.val_injective] at le
    refine le.trans (card_le_card ?_)
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨y,hy,hz⟩
  obtain ⟨g,inj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f (x : Fin n) := if h : x ∈ A then g ⟨x,h⟩ else x
  have onA (x : Fin n) (hx : x ∈ A) : f x = g ⟨x,hx⟩ := dif_pos hx
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    rw [onA x hx, onA y hy] at he
    exact congrArg Subtype.val (inj he)
  · intro x hx
    rw [onA x hx]
    exact hg ⟨x,hx⟩
