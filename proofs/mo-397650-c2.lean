import OMAStatements.S_mo_397650_c2

namespace OMA.S_mo_397650_c2

variable {n k m : ℕ}

private def summary (a : Plan n k) : Entry k :=
  ⟨fun d => (day a d).card, fun p => ∑ j, hit p (a j), edges a⟩

private theorem empty_summary (a : Plan 0 k) : summary a = start k := by
  simp [summary, start, day, edges]

private theorem extend_summary (p : Row k) (a : Plan n k) :
    summary (n := n + 1) (Fin.cons p a) = addRow (summary a) p := by
  simp [summary, addRow, day, Finset.card_filter, edges, Fin.sum_univ_succ, -Finset.sum_boole]

private theorem all_rows (p : Row k) : p ∈ rows k := by
  refine List.mem_map.mpr ⟨(List.finRange k).filter (fun d => decide (d ∈ p)),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext d
  simp

private theorem represented (a : Plan n k) : summary a ∈ table k n := by
  induction n with
  | zero => simp [table, empty_summary]
  | succ r ih =>
    rw [table, List.mem_dedup, List.mem_map]
    refine ⟨(summary (Fin.tail a), a 0),
      List.mem_product.mpr ⟨ih (Fin.tail a), all_rows _⟩, ?_⟩
    exact ((extend_summary (a 0) (Fin.tail a)).symm.trans
      (congrArg (summary (n := r + 1) (k := k)) (Fin.cons_self_tail a)))

private theorem pick {α : Type} (l : List α) (z : α) (h : ∃ x, x ∈ l) :
    l.headD z ∈ l := by
  cases l <;> simp_all

private theorem step_back (e : Entry k) (h : e ∈ table k (n + 1)) :
    (previous n e).1 ∈ table k n ∧ addRow (previous n e).1 (previous n e).2 = e := by
  rw [table, List.mem_dedup, List.mem_map] at h
  obtain ⟨t, ht, he⟩ := h
  have hp : previous n e ∈ ((moves (table k n)).filter fun u => addRow u.1 u.2 == e) :=
    pick _ _ ⟨t, List.mem_filter.mpr ⟨ht, by simpa using he⟩⟩
  obtain ⟨hm, ha⟩ := List.mem_filter.mp hp
  exact ⟨(List.mem_product.mp hm).1, by simpa using ha⟩

private theorem recover_correct (e : Entry k) (h : e ∈ table k n) :
    summary (recover n e) = e := by
  induction n generalizing e with
  | zero =>
    rw [empty_summary]
    simp [table] at h
    exact h.symm
  | succ r ih =>
    obtain ⟨hp, he⟩ := step_back e h
    rw [recover]
    rw [extend_summary, ih _ hp, he]

private theorem feasible (a : Plan n k) (h : ∀ d, (day a d).card = m) :
    summary a ∈ finals n k m :=
  List.mem_filter.mpr ⟨represented a, decide_eq_true h⟩

private theorem winner_correct (hm : m < n) :
    winner n k m ∈ finals n k m ∧ (winner n k m).score = maximum n k m := by
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hm.le : Fin m → Fin n)
  have hs : s.card = m := by
    unfold s
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm.le)]
    simp
  let a : Plan n k := fun i => if i ∈ s then Finset.univ else ∅
  have ha : ∀ d, (day a d).card = m := by
    intro d
    have hd : day a d = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [day, a, hi]
    rw [hd, hs]
  have hn : (finals n k m).toFinset.Nonempty :=
    ⟨summary a, List.mem_toFinset.mpr (feasible a ha)⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup _ hn Entry.score
  have hp : winner n k m ∈ ((finals n k m).filter fun u => u.score == maximum n k m) :=
    pick _ _ ⟨e, List.mem_filter.mpr ⟨List.mem_toFinset.mp he, by
      simpa [maximum] using hmax.symm⟩⟩
  simpa using List.mem_filter.mp hp

end OMA.S_mo_397650_c2

open OMA.S_mo_397650_c2

theorem OMA.solution : type_of% @OMA.S_mo_397650_c2.main := by
  intro n k m _ _ hm _
  obtain ⟨hw, hscore⟩ := winner_correct (k := k) hm
  obtain ⟨ht, hd⟩ := List.mem_filter.mp hw
  have hr : summary (optimal n k m) = winner n k m := recover_correct _ ht
  refine ⟨?_, ?_, ?_⟩
  · change ∀ d, (summary (optimal n k m)).staff d = m
    rw [hr]
    exact of_decide_eq_true hd
  · change (summary (optimal n k m)).score = _
    rw [hr, hscore]
  · intro a ha
    exact Finset.le_sup (f := Entry.score) (List.mem_toFinset.mpr (feasible a ha))
