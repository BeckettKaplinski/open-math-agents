import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-
Two-block classification for hypothesis H4 of Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1 (word 0x35a5807,
pinned at star pair (2, 7)). Classifies the forced 6-block at disjoint star pair (5, 6)
overlapping the pinned (2, 7) block in at most one chord into 4 cases H1..H4.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x35a5807 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e : Q => (Sum.inl (Sum.inl e) : P))
private def A : Fin 8 → P → Bool := fun a => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false)
private def star (a : Fin 8) : Finset P := S.filter (fun p => A a p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star (fun b => b.1)

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def rep1 : Finset (Finset P) :=
  {{pt 0 4, pt 1 5}, {pt 0 5, pt 1 4}, {pt 0 6, pt 3 4}, {pt 1 3, pt 4 6}}

private def c2 (k : Fin 4) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 4, pt 1 3}, {pt 0 7, pt 2 3}, {pt 1 2, pt 3 4}, {pt 1 4, pt 3 7}}
  else if k = 1 then
    {{pt 0 4, pt 1 3}, {pt 0 7, pt 3 4}, {pt 1 2, pt 3 7}, {pt 1 4, pt 2 3}}
  else if k = 2 then
    {{pt 0 4, pt 2 3}, {pt 0 7, pt 1 3}, {pt 1 2, pt 3 4}, {pt 1 4, pt 3 7}}
  else
    {{pt 0 4, pt 3 7}, {pt 0 7, pt 1 3}, {pt 1 2, pt 3 4}, {pt 1 4, pt 2 3}}

private lemma row_subset (r : Row) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : Row) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    (t : Set Row).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h.2.1 t ht s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h.2.1 t ht s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h ht)
  rw [row_union h ht, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma all_sizes {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card = 6 ∨ t.card = 7 ∨ t.card = 8 := by
  let g := F.filter fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8
  have hg : g = ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7))) ∪
      (F.filter (fun t => t.card = 8)) := by ext; simp [g]; tauto
  have d1 : Disjoint (F.filter (fun t => t.card = 6)) (F.filter (fun t => t.card = 7)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    simp only [mem_filter] at hu hv
    omega
  have d2 : Disjoint ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7)))
      (F.filter (fun t => t.card = 8)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rw [mem_union] at hu
    simp only [mem_filter] at hu hv
    rcases hu with hu | hu <;> omega
  have hcard : g.card = F.card := by
    rw [hg, card_union_of_disjoint d2, card_union_of_disjoint d1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, h.1]
  have heq := eq_of_subset_of_card_le (filter_subset _ F) (le_of_eq hcard.symm)
  have htg : t ∈ F.filter (fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8) := by
    rwa [heq]
  exact (mem_filter.mp htg).2

private lemma forced_six {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t) :
    t.card = 6 := by
  have hs : ({Sum.inl a, Sum.inl d} : Block) ⊆ t.filter (fun r => r.isLeft) := by
    intro r hr
    rw [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [ha, hd]
  have hle : 2 ≤ (t.filter (fun r => r.isLeft)).card := by
    calc 2 = ({Sum.inl a, Sum.inl d} : Block).card := (card_pair (by intro e; cases e; exact hne rfl)).symm
      _ ≤ _ := card_le_card hs
  have hw := block_weight h ht
  have hz := all_sizes h ht
  omega

private lemma chord_mem {t : Block} {c : Finset P} :
    c ∈ Chords t ↔ ∃ r : ↥C, Sum.inr r ∈ t ∧ r.val = c := by
  unfold Chords
  rw [mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrt := (mem_filter.mp hr).1
    cases r with
    | inl i => simp at hr
    | inr r => exact ⟨r, hrt, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Sum.inr r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private def candidates2 : Finset (Finset (Finset P)) :=
  let used := star 5 ∪ star 6
  ((C.filter fun c => Disjoint c used).powersetCard 4).filter
    (fun cs => cs.biUnion id = S \ used ∧ (cs ∩ rep1).card ≤ 1)

private lemma table_pair2 : candidates2 = {c2 0, c2 1, c2 2, c2 3} := by
  decide +kernel

private lemma classify_pair2 {F : Finset Block} (h : Cover F) (h1 : At F 2 7 rep1) :
    ∃ cs ∈ candidates2, At F 5 6 cs := by
  obtain ⟨t1, ht1, ht1_2, ht1_7, hc1⟩ := h1
  obtain ⟨u, ⟨hu, hu_a, hu_d⟩, _⟩ := h.2.2.2.1 (Sum.inl (5 : Fin 8)) (Sum.inl (6 : Fin 8))
    (by decide) (by decide +kernel)
  have hu6 := forced_six h hu (by decide : (5 : Fin 8) ≠ 6) hu_a hu_d
  have hleft : u.filter (fun r => r.isLeft) = {Sum.inl 5, Sum.inl 6} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl 5, Sum.inl 6} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, hu_a, hu_d]
    · rw [card_pair (by decide : (Sum.inl (5 : Fin 8) : Row) ≠ Sum.inl 6)]
      have hw := block_weight h hu
      omega
  have hright : (u.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := u) (fun r : Row => r.isLeft = true)
    have heq : u.filter (fun r => ¬r.isLeft = true) = u.filter (fun r => r.isRight) := by
      ext r; cases r <;> simp
    rw [hleft, heq, card_pair (by decide : (Sum.inl (5 : Fin 8) : Row) ≠ Sum.inl 6), hu6] at hsplit
    omega
  have hcc : (Chords u).card = 4 := by
    rw [Chords, card_image_of_injOn, hright]
    intro r hr s hs heq
    cases r with
    | inl i => simp at hr
    | inr r =>
      cases s with
      | inl i => simp at hs
      | inr s => exact congrArg Sum.inr (Subtype.ext heq)
  have hsep {c : Finset P} (hc : c ∈ Chords u) : Disjoint c (star 5 ∪ star 6) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu_a (by simp)) hxr hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu_d (by simp)) hxr hx
  have hne : u ≠ t1 := by
    intro eq
    subst eq
    have hmem : (Sum.inl 5 : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hu_a, rfl⟩
    have ht1_6 := forced_six h ht1 (by decide : (2 : Fin 8) ≠ 7) ht1_2 ht1_7
    have hleft1 : u.filter (fun r => r.isLeft) = {Sum.inl 2, Sum.inl 7} := by
      apply (eq_of_subset_of_card_le (s := ({Sum.inl 2, Sum.inl 7} : Block)) ?_ ?_).symm
      · simp [insert_subset_iff, ht1_2, ht1_7]
      · rw [card_pair (by decide : (Sum.inl (2 : Fin 8) : Row) ≠ Sum.inl 7)]
        have hw := block_weight h ht1
        omega
    rw [hleft1] at hmem
    exact (by decide : (Sum.inl 5 : Row) ∉ ({Sum.inl 2, Sum.inl 7} : Block)) hmem
  have hov : (Chords u ∩ rep1).card ≤ 1 := by
    rw [← hc1]
    have hsub : Chords u ∩ Chords t1 ⊆ (u ∩ t1).image row := by
      intro c hc
      rw [mem_inter] at hc
      obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc.1
      obtain ⟨s, hs, hse⟩ := chord_mem.mp hc.2
      have hrs : r = s := Subtype.ext hse.symm
      subst hrs
      exact mem_image.mpr ⟨Sum.inr r, mem_inter.mpr ⟨hr, hs⟩, rfl⟩
    exact (card_le_card hsub).trans ((card_image_le).trans (h.2.2.1 u hu t1 ht1 hne))
  refine ⟨Chords u, ?_, u, hu, hu_a, hu_d, rfl⟩
  apply mem_filter.mpr
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨?_, hcc⟩
    intro c hc
    obtain ⟨r, _, rfl⟩ := chord_mem.mp hc
    exact mem_filter.mpr ⟨r.property, hsep hc⟩
  · refine ⟨?_, hov⟩
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      obtain ⟨r, _, rfl⟩ := chord_mem.mp hc
      exact mem_sdiff.mpr ⟨row_subset (Sum.inr r) hxc, disjoint_left.mp (hsep hc) hxc⟩
    · intro hx
      obtain ⟨hs, hnot⟩ := mem_sdiff.mp hx
      obtain ⟨r, ⟨hr, hxr⟩, _⟩ := h.2.1 u hu x hs
      cases r with
      | inl i =>
        have hl : (Sum.inl i : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hr, rfl⟩
        rw [hleft, mem_insert, mem_singleton] at hl
        rcases hl with heq | heq
        · cases heq; exact (hnot (mem_union_left _ hxr)).elim
        · cases heq; exact (hnot (mem_union_right _ hxr)).elim
      | inr c =>
        exact mem_biUnion.mpr ⟨c.val, chord_mem.mpr ⟨c, hr, rfl⟩, hxr⟩

private def ExcludePair2 (k : Fin 4) : Prop :=
  ¬ ∃ F : Finset Block, Cover F ∧ At F 2 7 rep1 ∧ At F 5 6 (c2 k)

/-- Candidate (5, 6) partition 0 compatible with pinned (2, 7) representative 3. -/
def H1 : Prop := ExcludePair2 0

/-- Candidate (5, 6) partition 1 compatible with pinned (2, 7) representative 3. -/
def H2 : Prop := ExcludePair2 1

/-- Candidate (5, 6) partition 2 compatible with pinned (2, 7) representative 3. -/
def H3 : Prop := ExcludePair2 2

/-- Candidate (5, 6) partition 3 compatible with pinned (2, 7) representative 3. -/
def H4 : Prop := ExcludePair2 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro h0 h1 h2 h3
  rintro ⟨F, ⟨h95, hu, hi, he, hc6, hc7, hc8⟩, hat1⟩
  have hcov : Cover F := ⟨h95, hu, hi, he, hc6, hc7, hc8⟩
  have hat1' : At F 2 7 rep1 := by
    exact hat1
  obtain ⟨cs, hcs, hat2⟩ := classify_pair2 hcov hat1'
  rw [table_pair2] at hcs
  simp only [mem_insert, mem_singleton] at hcs
  rcases hcs with rfl | rfl | rfl | rfl
  · exact h0 ⟨F, hcov, hat1', hat2⟩
  · exact h1 ⟨F, hcov, hat1', hat2⟩
  · exact h2 ⟨F, hcov, hat1', hat2⟩
  · exact h3 ⟨F, hcov, hat1', hat2⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
