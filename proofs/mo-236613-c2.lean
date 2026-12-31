import OMAStatements.S_mo_236613_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_236613_c2

lemma adj_symm {E : Edges} {x y : ℕ} (h : Adj E x y) : Adj E y x :=
  ⟨h.1.symm, h.2.symm⟩

lemma parent_root {D : List ℕ} {E : Edges} {T : Tree} (hT : Valid D E 1 T) {x : ℕ}
    (hx : x ∈ T.nodes) (hr : x ≠ T.root) : T.parent x = T.root := by
  by_contra hne
  obtain ⟨_, h1, h2⟩ := hT.2.2 x hx
  obtain ⟨hp, _, hl⟩ := h2 hr
  obtain ⟨_, _, h3⟩ := hT.2.2 _ hp
  obtain ⟨_, _, hl'⟩ := h3 hne
  omega

def star (E : Edges) (c : ℕ) : Tree where
  nodes := {x | x = c ∨ Adj E x c}
  root := c
  parent := fun _ => c
  level := fun x => if x = c then 0 else 1

lemma star_valid {D : List ℕ} {E : Edges} {c : ℕ} (hc : Vertex D E c) :
    Valid D E 1 (star E c) := by
  refine ⟨Or.inl rfl, by simp [star], ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · rcases hx with rfl | hx
    · exact hc
    · exact Or.inr ⟨c, hx⟩
  · simp only [star]
    split <;> omega
  · intro hne
    have hne' : x ≠ c := hne
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · rcases hx with hx | hx
      · exact absurd hx hne'
      · exact hx
    · simp [star, hne']

theorem part1 (D : List ℕ) (E : Edges) (k : ℕ) : TreeCover D E 1 k ↔
      ∃ C : List ℕ, C.length ≤ k ∧ (∀ x ∈ C, Vertex D E x) ∧ Hits E C ∧
        (∀ x, Vertex D E x → (¬ ∃ y, Adj E x y) → x ∈ C) := by
  constructor
  · rintro ⟨L, hL, hV, hN, hE⟩
    refine ⟨L.map Tree.root, by simpa using hL, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
      exact ((hV T hT).2.2 _ (hV T hT).1).1
    · intro x y hxy
      obtain ⟨T, hT, hU⟩ := hE x y hxy
      rcases hU with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · right
        exact List.mem_map.2 ⟨T, hT, by rw [← h3, parent_root (hV T hT) h1 h2]⟩
      · left
        exact List.mem_map.2 ⟨T, hT, by rw [← h3, parent_root (hV T hT) h1 h2]⟩
    · intro x hx hiso
      obtain ⟨T, hT, hxT⟩ := hN x hx
      refine List.mem_map.2 ⟨T, hT, ?_⟩
      by_contra hne
      exact hiso ⟨_, (((hV T hT).2.2 x hxT).2.2 (Ne.symm hne)).2.1⟩
  · rintro ⟨C, hC, hV, hH, hI⟩
    refine ⟨C.map (star E), by simpa using hC, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
      exact star_valid (hV c hc)
    · intro x hx
      by_cases h : ∃ y, Adj E x y
      · obtain ⟨y, hy⟩ := h
        rcases hH x y hy with h | h
        · exact ⟨star E x, List.mem_map.2 ⟨x, h, rfl⟩, Or.inl rfl⟩
        · exact ⟨star E y, List.mem_map.2 ⟨y, h, rfl⟩, Or.inr hy⟩
      · exact ⟨star E x, List.mem_map.2 ⟨x, hI x hx h, rfl⟩, Or.inl rfl⟩
    · intro x y hxy
      rcases hH x y hxy with h | h
      · exact ⟨star E x, List.mem_map.2 ⟨x, h, rfl⟩,
          Or.inr ⟨Or.inr (adj_symm hxy), hxy.1.symm, rfl⟩⟩
      · exact ⟨star E y, List.mem_map.2 ⟨y, h, rfl⟩,
          Or.inl ⟨Or.inr hxy, hxy.1, rfl⟩⟩

theorem part2 (E : Edges) (k : ℕ) : VertexCover E k ↔ TreeCover [] E 1 k := by
  rw [part1]
  constructor
  · rintro ⟨C, h1, h2, h3⟩
    refine ⟨C, h1, h2, h3, ?_⟩
    intro x hx hiso
    rcases hx with hx | hx
    · simp at hx
    · exact absurd hx hiso
  · rintro ⟨C, h1, h2, h3, _⟩
    exact ⟨C, h1, h2, h3⟩

def prog : Fin 4 → Op (Fin 4) :=
  ![.put true 1, .put false 2, .put false 3, .copy 3]

lemma run_copy (w : List Bool) : ∀ t, w.length < t → run prog t 3 w = some w := by
  induction w with
  | nil =>
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by simp at ht; omega⟩
    rfl
  | cons b w ih =>
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by simp at ht; omega⟩
    have h := ih t (by simp at ht; omega)
    change (run prog t 3 w).map (b :: ·) = _
    rw [h]
    rfl

lemma run_prog (w : List Bool) :
    run prog (4 * w.length + 4) 0 w = some (true :: false :: false :: w) := by
  change (((run prog (4 * w.length + 1) 3 w).map (false :: ·)).map (false :: ·)).map
    (true :: ·) = _
  rw [run_copy w _ (by omega)]
  rfl

lemma vc_tc (w : List Bool) : VC w ↔ TC (true :: false :: false :: w) := by
  constructor
  · rintro ⟨E, k, rfl, h⟩
    exact ⟨1, [], E, k, rfl, (part2 E k).1 h⟩
  · rintro ⟨h, D, E, k, hw, hT⟩
    rcases h with _ | _ | h
    · simp [field] at hw
    · rcases D with _ | ⟨d, D⟩
      · refine ⟨E, k, ?_, (part2 E k).2 hT⟩
        simpa [field, declarations] using hw
      · simp [field, declarations] at hw
    · simp [field, List.replicate_succ] at hw

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_236613_c2.main := by
  refine ⟨OMA_Helpers.part1, OMA_Helpers.part2, 4, 0, OMA_Helpers.prog, 4, ?_⟩
  intro w
  exact ⟨_, OMA_Helpers.run_prog w, OMA_Helpers.vc_tc w⟩
