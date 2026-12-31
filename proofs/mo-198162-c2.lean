import OMAStatements.S_mo_198162_c2

namespace OMA.S_mo_198162_c2
open Finset
variable {s U : Pool} {u v x : Word} {k : ℕ}

private theorem mem_tails : v ∈ tailsAt s u ↔ u ++ v ∈ s := by
  unfold tailsAt
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨hs, z, rfl⟩ := mem_filter.mp hw
    simpa using hs
  · intro h
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨h, List.prefix_append u v⟩, by simp⟩

private def Present (s : Pool) (u : Word) : Prop :=
  u = [] ∨ ∃ (p : Word) (b : Bool), p ∈ s ∧ u = p ++ [b]

private theorem present_of_mem (hp : PrefixClosed s) (h : u ∈ s) : Present s u := by
  rcases List.eq_nil_or_concat u with he | ⟨p,b,he⟩
  · exact Or.inl he
  rw [List.concat_eq_append] at he
  subst u
  exact Or.inr ⟨p,b,hp p [b] h,rfl⟩

private theorem child (p : Word) (b : Bool) : Present s (p ++ [b]) ↔ p ∈ s := by
  constructor
  · rintro (h | ⟨a,c,ha,he⟩)
    · simp at h
    · have e := congrArg List.dropLast he
      simp at e
      exact e.symm ▸ ha
  · exact fun h => Or.inr ⟨p,b,h,rfl⟩

private theorem internal (hp : PrefixClosed s) : 1 < leavesAt s u ↔ u ∈ s := by
  classical
  unfold leavesAt
  constructor
  · split
    · intro h
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (tailsAt s u).card by omega)
      exact hp u w (mem_tails.mp hw)
    · simp
  · intro h
    have he := present_of_mem hp h
    unfold Present at he
    rw [if_pos he]
    have := card_pos.mpr (show (tailsAt s u).Nonempty from
      ⟨[], mem_tails.mpr (by simpa using h)⟩)
    omega

private def ClosedUnder (s : Pool) : Prop :=
  ∀ ⦃a b : Word⦄, a.Sublist b → b ∈ s → a ∈ s

private theorem closed_iff : MonotoneTree s ↔ ClosedUnder s := by
  constructor
  · rintro ⟨hp, hm⟩ a b hab
    suffices ∀ p : Word, p ++ b ∈ s → p ++ a ∈ s by simpa using this []
    induction hab with
    | slnil => exact fun _ h => h
    | @cons a b c _ ih =>
      intro p h
      exact ih p ((internal hp).mp (lt_of_lt_of_le ((internal hp).mpr h) (hm p c b)))
    | @cons_cons a b c _ ih =>
      intro p
      simpa using ih (p ++ [c])
  · intro h
    have hp : PrefixClosed s := fun a b => h (List.sublist_append_left a b)
    refine ⟨hp, ?_⟩
    intro p b w
    have del (z : Word) : p ++ b :: z ∈ s → p ++ z ∈ s :=
      h (((List.Sublist.refl z).cons b).append_left p)
    have sub : tailsAt s (p ++ b :: w) ⊆ tailsAt s (p ++ w) := by
      intro z hz
      apply mem_tails.mpr
      rw [List.append_assoc]
      apply del
      simpa using mem_tails.mp hz
    have pres : Present s (p ++ b :: w) → Present s (p ++ w) := by
      induction w using List.reverseRecOn with
      | nil =>
        rw [child, List.append_nil]
        intro hmem
        exact present_of_mem hp hmem
      | append_singleton z c _ =>
        rw [← List.cons_append, ← List.append_assoc, ← List.append_assoc]
        rw [child, child]
        exact del z
    unfold leavesAt
    split
    · rename_i he
      have hh := pres he
      unfold Present at hh
      rw [if_pos hh]
      exact Nat.add_le_add_right (card_le_card sub) _
    · exact Nat.zero_le _

private theorem mem_subs : u ∈ subs v ↔ u.Sublist v := by
  induction v generalizing u with
  | nil => simp [subs]
  | cons b v ih =>
    rw [subs, mem_union, mem_image]
    constructor
    · rintro (h | ⟨a,h,rfl⟩)
      · exact (ih.mp h).cons b
      · exact (ih.mp h).cons_cons b
    · intro h
      cases h with
      | cons _ h => exact Or.inl (ih.mpr h)
      | cons_cons _ h => exact Or.inr ⟨_,ih.mpr h,rfl⟩

private theorem subs_le (h : u.Sublist v) : (subs u).card ≤ (subs v).card :=
  card_le_card fun _ ha => mem_subs.mpr ((mem_subs.mp ha).trans h)

private theorem mem_candidates {d : ℕ} :
    u ∈ candidates k d ↔ u.length < d ∧ (subs u).card ≤ k := by
  induction d generalizing u with
  | zero => simp [candidates]
  | succ d ih =>
    cases u with
    | nil => simp [candidates]
    | cons b u =>
      have hl := subs_le ((List.Sublist.refl u).cons b)
      cases b <;> simp [candidates, ih] <;> omega

private theorem mem_words :
    u ∈ words k ↔ u.length < k ∧ (subs u).card ≤ k := mem_candidates

private theorem bound (h : ClosedUnder s) (hu : u ∈ s) : u.length < s.card := by
  have sub : (range (u.length + 1)).image (fun i => u.take i) ⊆ s := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h (List.take_sublist _ _) hu
  have hc := card_le_card sub
  rw [card_image_of_injOn, card_range] at hc
  · exact hc
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hl := congrArg List.length he
    simp only [List.length_take] at hl
    omega

private def IdealIn (U s : Pool) : Prop :=
  ∀ ⦃a b : Word⦄, a ∈ U → a.Sublist b → b ∈ s → a ∈ s

open Classical in
private noncomputable def family (U : Pool) (k : ℕ) :=
  (U.powersetCard k).filter (IdealIn U)

private theorem mem_family : s ∈ family U k ↔ s ⊆ U ∧ s.card = k ∧ IdealIn U s := by
  simp [family, and_assoc]

private theorem noBranch (hx : x ∈ U) :
    (family U k).filter (fun s => x ∉ s) = family (U \ upper U x) k := by
  ext s
  rw [mem_filter, mem_family, mem_family]
  constructor
  · rintro ⟨⟨hs, hc, hi⟩, hn⟩
    exact ⟨fun b hb => mem_sdiff.mpr ⟨hs hb, fun h =>
      hn (hi hx (mem_filter.mp h).2 hb)⟩, hc, fun _ _ ha => hi (mem_sdiff.mp ha).1⟩
  · rintro ⟨hs,hc,hi⟩
    refine ⟨⟨fun a ha => (mem_sdiff.mp (hs ha)).1, hc, ?_⟩, ?_⟩
    · intro a b ha hab hb
      exact hi (mem_sdiff.mpr ⟨ha, fun h => (mem_sdiff.mp (hs hb)).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (hs hb)).1, (mem_filter.mp h).2.trans hab⟩)⟩) hab hb
    · exact fun h => (mem_sdiff.mp (hs h)).2 (mem_filter.mpr ⟨hx, List.Sublist.refl x⟩)


private theorem yesBranch (hx : x ∈ U) :
    ((family U k).filter (fun s => x ∈ s)).card =
      if (lower U x).card ≤ k then (family (U \ lower U x) (k - (lower U x).card)).card
      else 0 := by
  let D := lower U x
  have hd : D ⊆ U := filter_subset _ _
  have forced (s : Pool) (hs : s ∈ (family U k).filter (fun s => x ∈ s)) : D ⊆ s := by
    obtain ⟨hf,hx'⟩ := mem_filter.mp hs
    intro a ha
    obtain ⟨hu,hl⟩ := mem_filter.mp ha
    exact (mem_family.mp hf).2.2 hu hl hx'
  split
  · rename_i hk
    change D.card ≤ k at hk
    apply card_bij' (fun s _ => s \ D) (fun t _ => t ∪ D)
    · intro s hs
      obtain ⟨hu,hc,hi⟩ := mem_family.mp (mem_filter.mp hs).1
      apply mem_family.mpr
      refine ⟨fun a ha => mem_sdiff.mpr ⟨hu (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩,
        ?_, ?_⟩
      · have := card_sdiff_add_card_eq_card (forced s hs)
        change (s \ D).card = k - D.card
        omega
      · intro a b ha hab hb
        exact mem_sdiff.mpr ⟨hi (mem_sdiff.mp ha).1 hab (mem_sdiff.mp hb).1,
          (mem_sdiff.mp ha).2⟩
    · intro t ht
      obtain ⟨hu,hc,hi⟩ := mem_family.mp ht
      change t ⊆ U \ D at hu
      change t.card = k - D.card at hc
      refine mem_filter.mpr ⟨mem_family.mpr ⟨union_subset (hu.trans sdiff_subset) hd,
        ?_, ?_⟩, mem_union_right _ (mem_filter.mpr ⟨hx, List.Sublist.refl x⟩)⟩
      · have dis : Disjoint t D := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hu h)).2
        rw [card_union_of_disjoint dis]
        omega
      · intro a b ha hab hb
        rcases mem_union.mp hb with ht' | hd'
        · by_cases had : a ∈ D
          · exact mem_union_right _ had
          · exact mem_union_left _ (hi (mem_sdiff.mpr ⟨ha,had⟩) hab ht')
        · exact mem_union_right _ (mem_filter.mpr ⟨ha,hab.trans (mem_filter.mp hd').2⟩)
    · exact fun s hs => sdiff_union_of_subset (forced s hs)
    · intro t ht
      have hu : t ⊆ U \ D := (mem_family.mp ht).1
      ext a
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,(mem_sdiff.mp (hu h)).2⟩⟩
  · rename_i hn
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact hn ((mem_family.mp (mem_filter.mp hs).1).2.1 ▸ card_le_card (forced s hs) :
      (lower U x).card ≤ k)

private theorem antichain (h : ¬ (pivots U).Nonempty) :
    (family U k).card = U.card.choose k := by
  classical
  rw [← card_powersetCard]
  congr 1
  apply filter_eq_self.mpr
  intro s hs a b ha hab hb
  by_cases e : a = b
  · exact e.symm ▸ hb
  · exact (h ⟨b, mem_filter.mpr ⟨(mem_powersetCard.mp hs).1 hb,a,ha,e,hab⟩⟩).elim

private theorem solve (fuel : ℕ) (h : U.card ≤ fuel) :
    (family U k).card = count fuel U k := by
  induction fuel generalizing U k with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst U
    rw [count]
    exact antichain (by simp [pivots])
  | succ fuel ih =>
    rw [count]
    split
    · subst k
      have he : family U 0 = {∅} := by
        ext s
        rw [mem_family, mem_singleton]
        constructor
        · exact fun hs => card_eq_zero.mp hs.2.1
        · rintro rfl
          exact ⟨empty_subset _,rfl,fun _ _ _ _ h => False.elim (notMem_empty _ h)⟩
      rw [he, card_singleton]
    split
    · rename_i hk
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs',hc,_⟩ := mem_family.mp hs
      have := card_le_card hs'
      omega
    split
    · rename_i hp
      let x := (pivots U).min' hp
      have hx : x ∈ U := (mem_filter.mp (min'_mem _ hp)).1
      have dl : (U \ lower U x).card ≤ fuel := by
        have lt := card_lt_card (sdiff_ssubset (show lower U x ⊆ U from filter_subset _ _)
          ⟨x, mem_filter.mpr ⟨hx,List.Sublist.refl x⟩⟩)
        omega
      have du : (U \ upper U x).card ≤ fuel := by
        have lt := card_lt_card (sdiff_ssubset (show upper U x ⊆ U from filter_subset _ _)
          ⟨x, mem_filter.mpr ⟨hx,List.Sublist.refl x⟩⟩)
        omega
      rw [← card_filter_add_card_filter_not (s := family U k) (fun s => x ∈ s),
        yesBranch hx, noBranch hx, ih dl, ih du]
    · exact antichain ‹_›

private theorem tree_family : s ∈ family (words k) k ↔ s.card = k ∧ MonotoneTree s := by
  rw [mem_family, closed_iff]
  constructor
  · rintro ⟨hs,hk,hi⟩
    refine ⟨hk, ?_⟩
    intro a b hab hb
    obtain ⟨hl, hd⟩ := mem_words.mp (hs hb)
    exact hi (mem_words.mpr ⟨lt_of_le_of_lt hab.length_le hl, (subs_le hab).trans hd⟩) hab hb
  · rintro ⟨hk,hc⟩
    refine ⟨?_,hk,fun _ _ _ hab => hc hab⟩
    intro a ha
    apply mem_words.mpr
    rw [← hk]
    exact ⟨bound hc ha, card_le_card fun _ ht => hc (mem_subs.mp ht) ha⟩

end OMA.S_mo_198162_c2

open OMA.S_mo_198162_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_198162_c2.main := by
  intro n hn
  rw [← solve _ (le_refl _)]
  let F := family (words (n - 1)) (n - 1)
  have e : ∀ s : Pool, (s.card + 1 = n ∧ MonotoneTree s) ↔ s ∈ F := by
    intro s
    rw [tree_family]
    exact and_congr_left fun _ => by omega
  exact (Nat.card_congr (Equiv.subtypeEquivRight e)).trans
    (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe F)
