import OMAStatements.S_mo_425894

open Ordinal OMA.S_mo_425894

theorem OMA.solution : type_of% @OMA.S_mo_425894.main := by
  classical
  intro κ _ k β l f C r u
  by_contra! N
  obtain ⟨b, B⟩ := typein_surj (α := Points κ) (· < ·) (o := β) (by simpa using l)
  have L {x y : Points κ} : rank x < rank y ↔ x < y := typein_lt_typein _
  let D := {x ∈ C | b < x}
  have w (x : Points κ) : ∃ I ⊆ D, typeLT I ≤ β ∧ I ⊆ Set.Iio x ∧
      (x ∈ trace f D → ∀ y < x, ∃ z ∈ I, y < z) := by
    by_cases h : x ∈ trace f D
    · obtain ⟨I, i, c, h⟩ := h
      refine ⟨I, i, le_of_not_ge fun k => ?_, c.2.1, fun _ => c.2.2⟩
      obtain ⟨e⟩ := type_le_iff'.1 ((type_toType β).trans_le k)
      have m : StrictMono fun x => (e x).1 := fun _ _ => e.map_rel_iff.2
      have r : Set.range (fun x => (e x).1) ⊆ I := Set.range_subset_iff.2 fun x => (e x).2
      exact N _ (fun _ h => (i (r h)).1) (fun s t a b => h s t (a.trans r) (b.trans r))
        ((m.orderIso _).ordinalType_congr.symm.trans (type_toType β))
    · exact ⟨∅, by simp [h]⟩
  choose W i t v w using w
  let P (s : Finset (Points κ)) d := (∃ x ∈ s, d ∈ W x) ∧ (∃ x ∈ s, d ∉ W x) ∧ ∀ x ∈ s, d < x
  have G s : ∃ o, (∃ d, P s d ∧ rank d = o) ∨ (∀ d, ¬P s d) ∧ o = s.fold min β fun x => typeLT (W x) := by
    by_cases h : ∃ d, P s d
    · obtain ⟨d, h⟩ := h
      exact ⟨_, .inl ⟨d, h, rfl⟩⟩
    · exact ⟨_, .inr ⟨not_exists.1 h, rfl⟩⟩
  choose g G using G
  have R : Regressive κ g := by
    refine ⟨fun s => ?_, fun s p x m => ?_⟩ <;> obtain ⟨d, q, e⟩ | ⟨_, e⟩ := G s
    · exact e ▸ typein_lt_self d
    · exact e ▸ ((Finset.fold_min_le β).2 (.inl le_rfl)).trans_lt l
    · exact e ▸ L.2 (q.2.2 x m)
    · refine e ▸ ((Finset.fold_min_le _).2 (.inr ⟨x, m, le_rfl⟩)).trans_lt ?_
      obtain n | ⟨d, n⟩ := (W x).eq_empty_or_nonempty
      · rw [n]
        simpa using p x m
      · exact (t x).trans_lt (B ▸ L.2 ((i x n).2.trans (v x n)))
  obtain ⟨a, J, j, c, h⟩ := k f g D r R ⟨fun x => let ⟨y, h, k⟩ := u.1 (max x b)
    ⟨y, ⟨h, (le_max_right _ _).trans_lt k⟩, (le_max_left _ _).trans_lt k⟩,
    fun a I i c => ⟨u.2 a I (fun _ h => (i h).1) c, c.1.elim fun x h => (i h).2.trans (c.2.1 h)⟩⟩
  obtain ⟨x, X⟩ := c.1
  obtain ⟨y, Y, q⟩ := c.2.2 x (c.2.1 X)
  obtain ⟨z, Z, o⟩ := c.2.2 y (c.2.1 Y)
  have S x : g {x} = typeLT (W x) := by
    obtain ⟨d, p, _⟩ | ⟨_, e⟩ := G {x}
    · simp [P] at p
      tauto
    · simp [e, t]
  have V : ∀ d, ¬P {x, y} d := by
    obtain ⟨d, p, e⟩ | n := G {x, y}
    · have U m n (M : m ∈ J) (N : n ∈ J) (o : m < n) : P {m, n} d := by
        have E := h {x, y} {m, n} (by simp [Set.insert_subset_iff, *]) (by simp [Set.insert_subset_iff, *]) (by simp [q.ne, o.ne])
        obtain ⟨c, p, f⟩ | ⟨_, f⟩ := G {m, n}
        · rwa [← typein_injective _ (f.trans (E.symm.trans e.symm))]
        · obtain ⟨x, -, p⟩ := p.1
          exact ((L.2 (i x p).2).trans_le (e.trans_le (E.trans_le (f.trans_le ((Finset.fold_min_le _).2 (.inl B.ge)))))).false.elim
      have := U y z Y Z o
      have := U x z X Z (q.trans o)
      simp [P] at *
      tauto
    · exact n.1
  obtain ⟨p, Q, l⟩ := w y (j Y) x q
  refine ((S x).symm.trans ((h {x} {y} (by simpa) (by simpa) rfl).trans (S y))).not_lt
    (lt_of_le_of_lt ?_ (typein_lt_type (· < ·) (⟨p, Q⟩ : W y)))
  rw [← type_subrel]
  refine type_le_iff'.2 ⟨⟨⟨fun d => ⟨⟨d, by_contra fun n => V d ⟨⟨x, by simp, d.2⟩, ⟨y, by simp, n⟩, ?_⟩⟩, show d.1 < p from (v x d.2).trans l⟩,
    fun _ _ h => Subtype.ext (congrArg (·.1.1) h)⟩, .rfl⟩⟩
  simpa using ⟨v x d.2, (v x d.2).trans q⟩
