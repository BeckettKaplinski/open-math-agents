import OMAStatements.S_mo_266241_c2

open OMA.S_mo_266241_c2

namespace CoverProof

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma mem_selections (G : List (List (Finset V))) (xs : List (Finset V)) :
    xs ∈ selections G ↔ legal G xs := by
  induction G generalizing xs with
  | nil => simp [selections, legal]
  | cons A G ih =>
    cases xs <;> simp [selections, ih, legal, List.forall₂_cons]

lemma empty_iff {α : Type} (l : List α) (P : α → Prop) (h : ∀ x, x ∈ l ↔ P x) :
    l = [] ↔ ¬ ∃ x, P x := by
  simp only [← h]
  cases l <;> simp

lemma min_none (U : Finset V) (G : List (List (Finset V))) :
    minimumCover U G = none ↔ ¬ ∃ xs, full U G xs := by
  rw [minimumCover, List.argmin_eq_none]
  apply empty_iff
  intro x
  simp [mem_selections, full]

lemma min_spec (U : Finset V) (G : List (List (Finset V))) (xs : List (Finset V))
    (h : minimumCover U G = some xs) :
    full U G xs ∧ ∀ ys, full U G ys → cost xs ≤ cost ys := by
  have hm : xs ∈ minimumCover U G := h
  unfold minimumCover at hm
  constructor
  · simpa [mem_selections, full] using List.argmin_mem hm
  · intro ys hy
    apply le_of_not_gt
    apply List.not_lt_of_mem_argmin _ hm
    simpa [mem_selections, full] using hy

lemma max_spec (G : List (List (Finset V))) (xs : List (Finset V))
    (h : maximumCover G = some xs) :
    legal G xs ∧ ∀ ys, legal G ys → (covered ys).card ≤ (covered xs).card := by
  have hm : xs ∈ maximumCover G := h
  unfold maximumCover at hm
  exact ⟨(mem_selections G xs).mp (List.argmax_mem hm),
    fun ys hy => List.le_of_mem_argmax (f := fun zs : List (Finset V) => (covered zs).card) ((mem_selections G ys).mpr hy) hm⟩

lemma charge (S B D T : Finset V) :
    (S ∪ (B ∪ T)).card + S.card ≤ (S ∪ B).card + ((S ∪ D) ∪ T).card := by
  rw [← Finset.card_union_add_card_inter (S ∪ B) ((S ∪ D) ∪ T)]
  apply Nat.add_le_add <;> apply Finset.card_le_card
  · intro x hx
    simp only [Finset.mem_union] at *
    tauto
  · intro x hx
    simp [hx]

lemma approx (G : List (List (Finset V))) (ys : List (Finset V)) (h : legal G ys)
    (S : Finset V) :
    ∃ xs, greedy G S = some xs ∧ legal G xs ∧
      (S ∪ covered ys).card + S.card ≤ 2 * (S ∪ covered xs).card := by
  unfold legal at h
  induction h generalizing S with
  | nil => exact ⟨[], rfl, .nil, by simp [covered, two_mul]⟩
  | @cons A B G bs hb _ ih =>
    cases he : A.argmax (fun D => (S ∪ D).card) with
    | none =>
      have ha := List.argmax_eq_none.mp he
      simp [ha] at hb
    | some D =>
      have hd : D ∈ A.argmax (fun D => (S ∪ D).card) := he
      have gain : (S ∪ B).card ≤ (S ∪ D).card := List.le_of_mem_argmax (f := fun X : Finset V => (S ∪ X).card) hb hd
      obtain ⟨ds, hg, hl, bound⟩ := ih (S ∪ D)
      refine ⟨D :: ds, by simp [greedy, he, hg], .cons (List.argmax_mem hd) hl, ?_⟩
      simp only [covered, ← Finset.union_assoc] at *
      have step := charge S B D (covered bs)
      rw [← Finset.union_assoc] at step
      omega

end CoverProof

namespace CoverProof

lemma sound (F : Finset Clause) (vars : List ℕ) (hn : vars.Nodup)
    (xs : List (Finset Clause)) (hl : legal (optionalGroups (encode F vars)) xs) :
    ∃ σ : ℕ → Bool, ∀ C ∈ covered xs, ∃ i ∈ vars, (i, σ i) ∈ C := by
  induction vars generalizing xs with
  | nil =>
    simp [optionalGroups, encode, legal] at hl
    subst xs
    exact ⟨fun _ => false, by simp [covered]⟩
  | cons i is ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    change List.Forall₂ (fun A B => B ∈ A) ((∅ :: [hits F i true, hits F i false]) ::
      optionalGroups (encode F is)) xs at hl
    obtain ⟨B, bs, hb, hbs, rfl⟩ := List.forall₂_cons_left_iff.mp hl
    obtain ⟨σ, hs⟩ := ih hn' bs hbs
    have choice : ∃ b, B ⊆ hits F i b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨true, Finset.empty_subset _⟩
      · exact ⟨true, Finset.Subset.refl _⟩
      · exact ⟨false, Finset.Subset.refl _⟩
    obtain ⟨b, hb'⟩ := choice
    refine ⟨Function.update σ i b, ?_⟩
    intro C hc
    rw [covered, Finset.mem_union] at hc
    rcases hc with hc | hc
    · refine ⟨i, by simp, ?_⟩
      rw [Function.update_self]
      exact (Finset.mem_filter.mp (hb' hc)).2
    · obtain ⟨j, hj, hjc⟩ := hs C hc
      have hne : j ≠ i := by rintro rfl; exact hi hj
      exact ⟨j, List.mem_cons_of_mem _ hj, by rwa [Function.update_of_ne hne]⟩


lemma complete (F : Finset Clause) (σ : ℕ → Bool) (vars : List ℕ) :
    ∃ xs, legal (optionalGroups (encode F vars)) xs ∧
      ∀ C, C ∈ covered xs ↔ C ∈ F ∧ ∃ i ∈ vars, (i, σ i) ∈ C := by
  induction vars with
  | nil => exact ⟨[], .nil, by simp [covered]⟩
  | cons i is ih =>
    obtain ⟨xs, hl, hs⟩ := ih
    have hm : hits F i (σ i) ∈ (∅ :: [hits F i true, hits F i false]) := by
      cases σ i <;> simp
    refine ⟨hits F i (σ i) :: xs, .cons hm hl, ?_⟩
    intro C
    rw [covered, Finset.mem_union, hs]
    simp [hits, and_or_left]

lemma reduction (F : Finset Clause) (vars : List ℕ) (hn : vars.Nodup)
    (hv : ∀ C ∈ F, ∀ p ∈ C, p.1 ∈ vars) :
    minimumCover F (encode F vars) ≠ none ↔
      ∃ σ : ℕ → Bool, ∀ C ∈ F, ∃ i, (i, σ i) ∈ C := by
  rw [ne_eq, min_none, not_not]
  constructor
  · rintro ⟨xs, hl, he⟩
    obtain ⟨σ, hs⟩ := sound F vars hn xs hl
    rw [he] at hs
    refine ⟨σ, fun C hc => ?_⟩
    obtain ⟨i, _, hi⟩ := hs C hc
    exact ⟨i, hi⟩
  · rintro ⟨σ, hs⟩
    obtain ⟨xs, hl, he⟩ := complete F σ vars
    refine ⟨xs, hl, ?_⟩
    ext C
    rw [he]
    refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
    obtain ⟨i, hi⟩ := hs C hc
    exact ⟨i, hv C hc (i, σ i) hi, hi⟩

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_266241_c2.main := by
  refine ⟨?_, reduction⟩
  intro V inst U G _
  refine ⟨min_none U G, min_spec U G, ?_, max_spec G, ?_⟩
  · rw [maximumCover, List.argmax_eq_none]
    exact empty_iff _ _ (mem_selections G)
  · intro ys hy
    obtain ⟨xs, hg, hl, bound⟩ := approx G ys hy ∅
    exact ⟨xs, hg, hl, by simpa using bound⟩
