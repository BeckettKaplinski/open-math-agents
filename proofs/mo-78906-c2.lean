import OMAStatements.S_mo_78906_c2

open Finset OMA.S_mo_78906_c2

namespace EqualBlocks

variable {n b k : ℕ} {S B : Finset (Fin n)} {P : Finset (Finset (Fin n))}
  {x : Fin n}

private theorem inside (hp : P ∈ partitions b k S) (hm : B ∈ P) : B ⊆ S := by
  intro y hy
  have hc := (mem_filter.mp hp).2.2.2 y
  have hpos := card_pos.mpr (show (P.filter (fun C => y ∈ C)).Nonempty from
    ⟨B, mem_filter.mpr ⟨hm, hy⟩⟩)
  by_contra h
  rw [hc, if_neg h] at hpos
  exact (lt_irrefl 0) hpos

private theorem fresh (hx : x ∈ B) (hp : P ∈ partitions b k (S \ B)) :
    B ∉ P := by
  intro hm
  exact (mem_sdiff.mp (inside hp hm hx)).2 hx

private theorem splitBlock (hc : B ∈ choices b S x) (hf : B ∉ P) :
    insert B P ∈ partitions b (k + 1) S ↔ P ∈ partitions b k (S \ B) := by
  obtain ⟨hs, hsize⟩ := mem_powersetCard.mp (mem_filter.mp hc).1
  have hsum := (mem_filter.mp hc).2.2
  simp only [partitions, mem_filter, mem_univ, true_and, card_insert_of_notMem hf,
    Nat.add_right_cancel_iff, forall_mem_insert, hsize, hsum]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  have hf' : B ∉ P.filter (fun C => y ∈ C) := fun h => hf (mem_filter.mp h).1
  by_cases hy : y ∈ B
  · simp [filter_insert, hy, hs hy, card_insert_of_notMem hf']
  · simp [filter_insert, hy]

private theorem step (hx : x ∈ S) :
    (partitions b (k + 1) S).card =
      ∑ B ∈ choices b S x, (partitions b k (S \ B)).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => insert p.1 p.2)
  · rintro ⟨B,P⟩ h
    obtain ⟨hc,hp⟩ := mem_sigma.mp h
    exact (splitBlock hc (fresh (mem_filter.mp hc).2.1 hp)).2 hp
  · rintro ⟨B,P⟩ h ⟨C,Q⟩ h' he
    change insert B P = insert C Q at he
    obtain ⟨hc,hp⟩ := mem_sigma.mp h
    obtain ⟨hd,hq⟩ := mem_sigma.mp h'
    have hb : x ∈ B := (mem_filter.mp hc).2.1
    have hc' : x ∈ C := (mem_filter.mp hd).2.1
    have hbp : P ∈ partitions b k (S \ B) := hp
    have hcq : Q ∈ partitions b k (S \ C) := hq
    have hbc : B = C := by
      have hm : B ∈ insert C Q := he ▸ mem_insert_self B P
      exact (mem_insert.mp hm).resolve_right fun hmem =>
        (mem_sdiff.mp (inside hcq hmem hb)).2 hc'
    subst C
    have he' := congrArg (fun R : Finset (Finset (Fin n)) => R.erase B) he
    simp only [erase_insert (fresh hb hbp), erase_insert (fresh hb hcq)] at he'
    rw [he']
  · intro P hp
    obtain ⟨hk, hg, ht⟩ := (mem_filter.mp hp).2
    have h := ht x
    rw [if_pos hx] at h
    obtain ⟨B,hm⟩ := card_pos.mp (by omega : 0 < (P.filter (fun C => x ∈ C)).card)
    obtain ⟨hbp,hxb⟩ := mem_filter.mp hm
    have hc : B ∈ choices b S x := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨inside hp hbp, (hg B hbp).1⟩, hxb, (hg B hbp).2⟩
    refine ⟨⟨B, P.erase B⟩, mem_sigma.mpr ⟨hc, ?_⟩, insert_erase hbp⟩
    apply (splitBlock hc (notMem_erase B P)).1
    rwa [insert_erase hbp]

private theorem solve (hb : 0 < b) (j : ℕ) (T : Finset (Fin n)) :
    (partitions b j T).card = count b j T := by
  induction j generalizing T with
  | zero =>
    rw [count]
    split
    · subst T
      apply card_eq_one.mpr
      refine ⟨∅, ?_⟩
      ext R
      simp only [partitions, mem_filter, mem_univ, true_and, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.1, by rintro rfl; simp⟩
    · rename_i ht
      obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr ht
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro P hp
      obtain ⟨hk,_,hc⟩ := (mem_filter.mp hp).2
      have := hc y
      simp [card_eq_zero.mp hk, hy] at this
  | succ j ih =>
    rw [count]
    split
    · rename_i ht
      rw [step (min'_mem T ht)]
      exact sum_congr rfl fun B _ => ih (T \ B)
    · rename_i ht
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro P hp
      obtain ⟨hk,hg,_⟩ := (mem_filter.mp hp).2
      obtain ⟨B,hm⟩ := card_pos.mp (by omega : 0 < P.card)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by rw [(hg B hm).1]; exact hb)
      exact ht ⟨y, inside hp hm hy⟩

end EqualBlocks

theorem OMA.solution : type_of% @OMA.S_mo_78906_c2.main := by
  intro a b _ hb
  exact EqualBlocks.solve hb a _
