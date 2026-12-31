import OMAStatements.S_mo_236613_c2
open OMA.S_mo_236613_c2

namespace DepthCover

variable {D : List ℕ} {E : Edges} {T : Tree} {x y : ℕ}

private theorem flipAdj (a : Adj E x y) : Adj E y x :=
  ⟨Ne.symm a.1, a.2.symm⟩

private theorem parentRoot (v : Valid D E 1 T) (hx : x ∈ T.nodes)
    (hne : x ≠ T.root) : T.parent x = T.root := by
  obtain ⟨_, bound, child⟩ := v.2.2 x hx
  obtain ⟨hp, _, eq⟩ := child hne
  by_contra h
  have eq' := ((v.2.2 _ hp).2.2 h).2.2
  omega

private def star (E : Edges) (r : ℕ) : Tree where
  nodes := {x | x = r ∨ Adj E x r}
  root := r
  parent := fun _ => r
  level := fun x => if x = r then 0 else 1

private theorem starValid (hr : Vertex D E x) : Valid D E 1 (star E x) := by
  refine ⟨Or.inl rfl, by simp [star], ?_⟩
  intro z hz
  change z = x ∨ Adj E z x at hz
  rcases hz with rfl | a
  · simpa [star] using hr
  · refine ⟨Or.inr ⟨x, a⟩, ?_, fun _ => ⟨Or.inl rfl, a, ?_⟩⟩ <;>
      simp [star, a.1]

private theorem characterize (D : List ℕ) (E : Edges) (k : ℕ) :
    TreeCover D E 1 k ↔
      ∃ C : List ℕ, C.length ≤ k ∧ (∀ x ∈ C, Vertex D E x) ∧ Hits E C ∧
        (∀ x, Vertex D E x → (¬ ∃ y, Adj E x y) → x ∈ C) := by
  constructor
  · rintro ⟨L, size, valid, nodes, edges⟩
    refine ⟨L.map Tree.root, by simpa using size, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have v := valid t ht
      exact (v.2.2 _ v.1).1
    · intro a b hab
      obtain ⟨t, ht, h⟩ := edges a b hab
      rcases h with ⟨ha, ne, eq⟩ | ⟨hb, ne, eq⟩
      · exact Or.inr (List.mem_map.mpr ⟨t, ht, (parentRoot (valid t ht) ha ne).symm.trans eq⟩)
      · exact Or.inl (List.mem_map.mpr ⟨t, ht, (parentRoot (valid t ht) hb ne).symm.trans eq⟩)
    · intro a ha iso
      obtain ⟨t, ht, mem⟩ := nodes a ha
      refine List.mem_map.mpr ⟨t, ht, ?_⟩
      by_contra h
      exact iso ⟨_, (((valid t ht).2.2 a mem).2.2 (Ne.symm h)).2.1⟩
  · rintro ⟨C, size, legal, hits, isolated⟩
    refine ⟨C.map (star E), by simpa using size, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact starValid (legal r hr)
    · intro a ha
      by_cases h : a ∈ C
      · exact ⟨star E a, List.mem_map_of_mem h, Or.inl rfl⟩
      have hn : ∃ b, Adj E a b := by
        by_contra none
        exact h (isolated a ha none)
      obtain ⟨b, ab⟩ := hn
      exact ⟨star E b, List.mem_map_of_mem ((hits a b ab).resolve_left h), Or.inr ab⟩
    · intro a b ab
      rcases hits a b ab with ha | hb
      · exact ⟨star E a, List.mem_map_of_mem ha, Or.inr ⟨Or.inr (flipAdj ab), Ne.symm ab.1, rfl⟩⟩
      · exact ⟨star E b, List.mem_map_of_mem hb, Or.inl ⟨Or.inr ab, ab.1, rfl⟩⟩

private theorem budget (E : Edges) (k : ℕ) :
    VertexCover E k ↔ TreeCover [] E 1 k := by
  rw [characterize]
  constructor
  · rintro ⟨C, s, v, h⟩
    refine ⟨C, s, v, h, ?_⟩
    rintro a (bad | ha) iso
    · simp at bad
    · exact (iso ha).elim
  · rintro ⟨C, s, v, h, _⟩
    exact ⟨C, s, v, h⟩

private def machine (q : Fin 4) : Op (Fin 4) :=
  if q = 0 then .put true 1 else
  if q = 1 then .put false 2 else
  if q = 2 then .put false 3 else .copy 3

private theorem copying (w : List Bool) (t : ℕ) (ht : w.length < t) :
    run machine t 3 w = some w := by
  induction w generalizing t with
  | nil =>
    cases t with
    | zero => omega
    | succ t => rw [run]; rfl
  | cons b bs ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run]
      change (run machine t 3 bs).map (b :: ·) = _
      rw [ih t (by simp at ht; omega)]
      rfl

private theorem encoded (w : List Bool) : VC w ↔ TC (true :: false :: false :: w) := by
  constructor
  · rintro ⟨E, k, rfl, vc⟩
    exact ⟨1, [], E, k, rfl, (budget E k).mp vc⟩
  · rintro ⟨h, D, E, k, eq, tc⟩
    match h, D with
    | 0, _ => simp [field] at eq
    | 1, [] =>
      change true :: false :: false :: w = true :: false :: false :: instanceBits E k at eq
      exact ⟨E, k, by simpa using eq, (budget E k).mpr tc⟩
    | 1, _ :: _ => simp [field, declarations] at eq
    | n+2, _ => simp [field, List.replicate_succ] at eq

private theorem reduction : LinearReduction VC TC := by
  refine ⟨4, 0, machine, 4, fun w => ⟨true :: false :: false :: w, ?_, encoded w⟩⟩
  rw [run]
  change (run machine (4 * w.length + 3) 1 w).map (true :: ·) = _
  rw [run]
  change ((run machine (4 * w.length + 2) 2 w).map (false :: ·)).map (true :: ·) = _
  rw [run]
  change (((run machine (4 * w.length + 1) 3 w).map (false :: ·)).map
    (false :: ·)).map (true :: ·) = _
  rw [copying w _ (by omega)]
  rfl

end DepthCover

theorem OMA.solution : type_of% @OMA.S_mo_236613_c2.main :=
  ⟨DepthCover.characterize, DepthCover.budget, DepthCover.reduction⟩
