import OMAStatements.S_mo_291809_c2

open Set Cardinal Topology OMA.S_mo_291809_c2

namespace OMA291809
universe u
variable {X : Type u}

lemma exists_base (X : Type u) [TopologicalSpace X] [RegularSpace X] [FirstCountableTopology X] :
    ∃ U : X → ℕ → Set X, LocalBase U := by
  have h1 : ∀ x : X, ∃ W : ℕ → Set X, (∀ n, IsOpen (W n) ∧ x ∈ W n ∧ closure (W (n + 1)) ⊆ W n) ∧
      ∀ O, IsOpen O → x ∈ O → ∃ n, W n ⊆ O := by
    intro x
    obtain ⟨V, hV⟩ := (nhds x).exists_antitone_basis
    have step : ∀ (n : ℕ) (S : {S : Set X // IsOpen S ∧ x ∈ S}),
        ∃ S' : {S : Set X // IsOpen S ∧ x ∈ S}, closure S'.1 ⊆ S.1 ∩ V n := by
      rintro n ⟨S, hS, hx⟩
      obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset
        (Filter.inter_mem (hS.mem_nhds hx) (hV.1.mem_of_mem (i := n) trivial))
      exact ⟨⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht⟩,
        (closure_minimal interior_subset htc).trans hts⟩
    choose g hg using step
    let W : ℕ → {S : Set X // IsOpen S ∧ x ∈ S} :=
      fun n => Nat.rec ⟨univ, isOpen_univ, trivial⟩ (fun n S => g n S) n
    refine ⟨fun n => (W n).1, fun n => ⟨(W n).2.1, (W n).2.2, fun y hy => (hg n (W n) hy).1⟩, ?_⟩
    intro O hO hxO
    obtain ⟨n, -, hn⟩ := hV.1.mem_iff.1 (hO.mem_nhds hxO)
    exact ⟨n + 1, fun y hy => hn (hg n (W n) (subset_closure hy)).2⟩
  choose W hW using h1
  refine ⟨fun x n => W x (n - 1), fun x n => ?_, fun x O hO hx => ?_⟩
  · exact ⟨((hW x).1 n).1, ((hW x).1 n).2.1, ((hW x).1 n).2.2⟩
  · obtain ⟨n, hn⟩ := (hW x).2 O hO hx
    exact ⟨n, hn⟩

section
variable [T : TopologicalSpace X] {U : X → ℕ → Set X} (hU : LocalBase U)
include hU

lemma anti (x : X) {m n : ℕ} (h : m ≤ n) : U x (n + 1) ⊆ U x (m + 1) := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (subset_closure.trans (hU.1 x n).2.2).trans ih

lemma basic_anti (p : X × List ℕ) {i j : ℕ} (h : i ≤ j) : basic U j p ⊆ basic U i p := by
  rintro q (rfl | ⟨x, t, h1, h2, h3, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨x, t, h1, fun k hk => h.trans (h2 k hk),
      anti hU p.1 (show t.head! + i + 1 ≤ t.head! + j + 1 by omega) h3, rfl⟩

lemma basic_step {j : ℕ} {p q : X × List ℕ} (h : q ∈ basic U j p) :
    ∃ l, basic U l q ⊆ basic U j p := by
  rcases h with rfl | ⟨x, t, h1, h2, h3, rfl⟩
  · exact ⟨j, subset_rfl⟩
  · obtain ⟨n, hn⟩ := hU.2 x _ (hU.1 p.1 (t.head! + j + 1)).1 h3
    refine ⟨max j n, ?_⟩
    rintro q (rfl | ⟨y, s, g1, g2, g3, rfl⟩)
    · exact Or.inr ⟨x, t, h1, h2, h3, rfl⟩
    · refine Or.inr ⟨y, t ++ s, by simp [h1], ?_, ?_, by simp⟩
      · intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · exact h2 k hk
        · exact (le_max_left _ _).trans (g2 k hk)
      · have : (t ++ s).head! = t.head! := by
          cases t with
          | nil => exact absurd rfl h1
          | cons a t => rfl
        rw [this]
        exact hn (anti hU x (show n ≤ s.head! + max j n + 1 by omega) g3)

lemma open_iff (s : Set (X × List ℕ)) :
    IsOpen[reedTopology U] s ↔ ∀ p ∈ s, ∃ j, basic U j p ⊆ s := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      obtain ⟨j, p, rfl⟩ := hs
      exact fun q hq => basic_step hU hq
    | univ => exact fun p _ => ⟨0, subset_univ _⟩
    | inter s t _ _ h1 h2 =>
      intro p hp
      obtain ⟨i, hi⟩ := h1 p hp.1
      obtain ⟨j, hj⟩ := h2 p hp.2
      exact ⟨max i j, subset_inter ((basic_anti hU p (le_max_left _ _)).trans hi)
        ((basic_anti hU p (le_max_right _ _)).trans hj)⟩
    | sUnion S _ h1 =>
      rintro p ⟨s, hs, hp⟩
      obtain ⟨j, hj⟩ := h1 s hs p hp
      exact ⟨j, hj.trans (subset_sUnion_of_mem hs)⟩
  · intro h
    have : s = ⋃₀ {t | (∃ j p, t = basic U j p) ∧ t ⊆ s} := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, hj⟩ := h p hp
        exact ⟨_, ⟨⟨j, p, rfl⟩, hj⟩, Or.inl rfl⟩
      · rintro ⟨t, ht, hp⟩
        exact ht.2 hp
    rw [this]
    exact @isOpen_sUnion _ (reedTopology U) _ fun t ht => TopologicalSpace.isOpen_generateFrom_of_mem ht.1

end

lemma le_cell {Z : Type u} {T : TopologicalSpace Z} {F : Set (Set Z)} (h : IsCellular T F) :
    #F ≤ cellularity T :=
  le_ciSup (f := fun F : {F : Set (Set Z) // IsCellular T F} => #F.1)
    Cardinal.bddAbove_of_small ⟨F, h⟩

lemma cell_le {Z : Type u} {T : TopologicalSpace Z} {κ : Cardinal.{u}}
    (h : ∀ F, IsCellular T F → #F ≤ κ) : cellularity T ≤ κ := by
  have : Nonempty {F : Set (Set Z) // IsCellular T F} := ⟨⟨∅, by simp [IsCellular]⟩⟩
  exact ciSup_le fun F => h F.1 F.2

lemma lower [T : TopologicalSpace X] {U : X → ℕ → Set X} (hU : LocalBase U) :
    cellularity T ≤ cellularity (reedTopology U) := by
  refine cell_le fun F hF => ?_
  let φ : Set X → Set (X × List ℕ) := fun s => {p | p.1 ∈ s}
  have hφ : Function.Injective φ := by
    intro s t h
    ext x
    exact (Set.ext_iff.1 h (x, []))
  rw [← mk_image_eq hφ]
  refine le_cell ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h1, x, hx⟩ := hF.1 s hs
    refine ⟨(open_iff hU _).2 ?_, (x, []), hx⟩
    intro p hp
    obtain ⟨n, hn⟩ := hU.2 p.1 s h1 hp
    refine ⟨n, ?_⟩
    rintro q (rfl | ⟨y, t, -, -, g3, rfl⟩)
    · exact hp
    · exact hn (anti hU p.1 (show n ≤ t.head! + n + 1 by omega) g3)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    have := hF.2 hs ht (fun h => hne (by rw [h]))
    rw [disjoint_left] at this ⊢
    exact fun p h1 h2 => this h1 h2

lemma upper [T : TopologicalSpace X] {U : X → ℕ → Set X} (hU : LocalBase U) :
    cellularity (reedTopology U) ≤ ℵ₀ * cellularity T := by
  refine cell_le fun F hF => ?_
  have h1 : ∀ s : F, ∃ (t : List ℕ) (V : Set X), (IsOpen V ∧ V.Nonempty) ∧ ∀ y ∈ V, (y, t) ∈ s.1 := by
    rintro ⟨s, hs⟩
    obtain ⟨h2, p, hp⟩ := hF.1 s hs
    obtain ⟨j, hj⟩ := (open_iff hU s).1 h2 p hp
    refine ⟨p.2 ++ [j], U p.1 (j + j + 2), ⟨(hU.1 p.1 (j + j + 1)).1, p.1, (hU.1 p.1 (j + j + 1)).2.1⟩,
      fun y hy => hj (Or.inr ⟨y, [j], by simp, by simp, hy, rfl⟩)⟩
  choose t V hV hs using h1
  have key : ∀ s s' : F, t s = t s' → (V s ∩ V s').Nonempty → s = s' := by
    rintro s s' h2 ⟨y, h3, h4⟩
    by_contra hne
    have := hF.2 s.2 s'.2 (fun h => hne (Subtype.ext h))
    exact disjoint_left.1 this (hs s y h3) (h2 ▸ hs s' y h4)
  let G : List ℕ → Set (Set X) := fun l => {W | ∃ s : F, t s = l ∧ V s = W}
  have hG : ∀ l, #(G l) ≤ cellularity T := by
    intro l
    refine le_cell ⟨?_, ?_⟩
    · rintro _ ⟨s, -, rfl⟩
      exact hV s
    · rintro _ ⟨s, h2, rfl⟩ _ ⟨s', h3, rfl⟩ hne
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra h
      exact hne (by rw [key s s' (h2.trans h3.symm) (nonempty_iff_ne_empty.2 h)])
  let ψ : F → Σ l, G l := fun s => ⟨t s, V s, s, rfl, rfl⟩
  have hψ : Function.Injective ψ := by
    intro s s' h
    have h2 : t s = t s' := congrArg Sigma.fst h
    have h3 : V s = V s' := congrArg (fun z : Σ l, G l => z.2.1) h
    refine key s s' h2 ?_
    rw [← h3, inter_self]
    exact (hV s).2
  calc #F ≤ #(Σ l, G l) := mk_le_of_injective hψ
    _ = Cardinal.sum fun l => #(G l) := mk_sigma _
    _ ≤ Cardinal.sum fun _ : List ℕ => cellularity T := Cardinal.sum_le_sum _ _ hG
    _ = ℵ₀ * cellularity T := by simp [Cardinal.sum_const]

lemma infinite_cell [T : TopologicalSpace X] [Nonempty X] {U : X → ℕ → Set X} (hU : LocalBase U) :
    ℵ₀ ≤ cellularity (reedTopology U) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let φ : ℕ → Set (X × List ℕ) := fun k => {p | ∃ l, p.2 = k :: l}
  have hφ : Function.Injective φ := by
    intro i j h
    have : (x, [i]) ∈ φ j := h ▸ ⟨[], rfl⟩
    obtain ⟨l, hl⟩ := this
    exact (List.cons.inj hl).1
  have : #(range φ) = ℵ₀ := by
    have := mk_range_eq_of_injective (f := φ) hφ
    simpa using this
  rw [← this]
  refine le_cell ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨(open_iff hU _).2 ?_, (x, [k]), [], rfl⟩
    rintro p ⟨l, hl⟩
    refine ⟨0, ?_⟩
    rintro q (rfl | ⟨y, t, -, -, -, rfl⟩)
    · exact ⟨l, hl⟩
    · exact ⟨l ++ t, by simp [hl]⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [disjoint_left]
    rintro p ⟨l, h1⟩ ⟨l', h2⟩
    exact hne (by rw [(List.cons.inj (h1.symm.trans h2)).1])

lemma inf_base [T : TopologicalSpace X] [T2Space X] [Infinite X] : ℵ₀ ≤ cellularity T := by
  obtain ⟨W, h1, h2, h3⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  have hi : Function.Injective W := by
    intro i j h
    by_contra hne
    have := h3 hne
    simp only [Function.onFun, h, disjoint_self, bot_eq_empty] at this
    exact (h1 j).nonempty.ne_empty this
  have : #(range W) = ℵ₀ := by
    have := mk_range_eq_of_injective (f := W) hi
    simpa using this
  rw [← this]
  refine le_cell ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨h2 k, (h1 k).nonempty⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact h3 (fun h => hne (by rw [h]))

lemma mul_max (c : Cardinal.{u}) : ℵ₀ * c ≤ max c ℵ₀ :=
  (Cardinal.mul_le_max ℵ₀ c).trans (by simp [max_comm])

lemma bare [T : TopologicalSpace X] {U : X → ℕ → Set X} (hU : LocalBase U) :
    cellularity (reedTopology U) = cellularity T ↔ ℵ₀ ≤ cellularity T ∨ IsEmpty X := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (h ▸ infinite_cell hU)
  · rintro (h | h)
    · refine le_antisymm ?_ (lower hU)
      have := (upper hU).trans (mul_max _)
      rwa [max_eq_left h] at this
    · refine le_antisymm (cell_le fun F hF => ?_) (lower hU)
      have : F = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro s hs
        obtain ⟨-, p, -⟩ := hF.1 s hs
        exact h.elim p.1
      rw [this]; simp

end OMA291809

open OMA291809 in
theorem OMA.solution : type_of% @OMA.S_mo_291809_c2.main := by
  refine ⟨fun X _ _ _ => exists_base X, fun X T _ _ U hU => ?_, fun X T _ _ U hU => bare hU,
    fun X T _ _ U hU => (bare hU).trans (or_congr_left ⟨fun h => ?_, fun h => inf_base⟩)⟩
  · exact le_antisymm (max_le ((upper hU).trans (mul_max _)) (le_max_right _ _))
      (max_le_max (lower hU) le_rfl)
  · by_contra hc
    rw [not_infinite_iff_finite] at hc
    have h4 : cellularity T ≤ #(Set X) := cell_le fun F _ => mk_set_le F
    exact absurd (h.trans h4) (not_le.2 (lt_aleph0_of_finite _))
