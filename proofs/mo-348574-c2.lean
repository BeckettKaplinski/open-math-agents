import OMAStatements.S_mo_348574_c2

open OMA.S_mo_348574_c2 Set

private theorem necessary (X : Type) (τ σ : TopologicalSpace X)
    (h : IsBetaStructure τ σ) : @CompactSpace X τ ∧ @LocallyCompactSpace X τ := by
  obtain ⟨hc, _, le, shrink⟩ := h
  have transfer : ∀ S : Set X, @IsClosed X σ S → @IsCompact X τ S := by
    intro S hs
    let := σ
    let := hc
    simpa only [Set.image_id] using (@IsCompact.image X X σ τ S id hs.isCompact (continuous_id_of_le le))
  let := τ
  refine ⟨⟨transfer univ (@isClosed_univ X σ)⟩, ⟨?_⟩⟩
  intro x N hn
  obtain ⟨U, hUN, ho, hx⟩ := mem_nhds_iff.mp hn
  obtain ⟨V, hv, hVx, sub⟩ := shrink x U ho hx
  exact ⟨@closure X σ V, Filter.mem_of_superset (hv.mem_nhds hVx) (@subset_closure X σ V),
    sub.trans hUN, transfer _ (@isClosed_closure X σ V)⟩

private theorem regularity (X : Type) (τ σ : TopologicalSpace X) :
    Shrinking τ σ ↔ RegularWithRespectTo τ σ := by
  constructor
  · intro h x F hf hx
    obtain ⟨V, hv, hxv, hs⟩ := h x Fᶜ hf.isOpen_compl hx
    let := σ
    exact ⟨V, (closure V)ᶜ, hv, isClosed_closure.isOpen_compl, hxv,
      fun _ ha hb => hs hb ha, disjoint_left.mpr fun _ ha hb => hb (subset_closure ha)⟩
  · intro h x U hu hx
    obtain ⟨V, W, hv, hw, hxv, hs, hd⟩ := h x Uᶜ (@IsOpen.isClosed_compl X τ U hu) (not_not.mpr hx)
    let := σ
    refine ⟨V, hv, hxv, (closure_minimal ?_ hw.isClosed_compl).trans ?_⟩
    · exact fun _ ha hb => disjoint_left.mp hd ha hb
    · exact fun _ ha => Classical.byContradiction fun hb => ha (hs hb)

-- 原点只有全空间一个开邻域，(0,1) 的每个开邻域包含所有充分靠后的整行。
private abbrev rows : TopologicalSpace (ℕ × ℕ) where
  IsOpen U := ((0,0) ∈ U → ∀ p, p ∈ U) ∧
    ((0,1) ∈ U → ∃ n : ℕ, ∀ p : ℕ × ℕ, n ≤ p.1 → p ∈ U)
  isOpen_univ := ⟨fun _ _ => trivial, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  isOpen_inter U V hu hv := by
    refine ⟨fun h p => ⟨hu.1 h.1 p, hv.1 h.2 p⟩, fun h => ?_⟩
    obtain ⟨m, hm⟩ := hu.2 h.1
    obtain ⟨n, hn⟩ := hv.2 h.2
    exact ⟨max m n, fun p hp => ⟨hm p (le_of_max_le_left hp), hn p (le_of_max_le_right hp)⟩⟩
  isOpen_sUnion S h := by
    constructor
    · rintro ⟨U, hu, hx⟩ p
      exact ⟨U, hu, (h U hu).1 hx p⟩
    · rintro ⟨U, hu, hx⟩
      obtain ⟨n, hn⟩ := (h U hu).2 hx
      exact ⟨n, fun p hp => ⟨U, hu, hn p hp⟩⟩

private theorem exampleRows : @CompactSpace _ rows ∧ ¬ @LocallyCompactSpace _ rows := by
  let := rows
  constructor
  · constructor
    apply isCompact_iff_finite_subcover.mpr
    intro ι U ho hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ (0,0)))
    exact ⟨{i}, fun p _ => mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, (ho i).1 hi p⟩⟩
  · intro hl
    let U : Set (ℕ × ℕ) := {(0,0)}ᶜ
    have hu : IsOpen U := by
      refine ⟨fun h => (h rfl).elim, fun _ => ⟨1, ?_⟩⟩
      rintro p hp (rfl : p = (0,0))
      exact Nat.not_succ_le_zero 0 hp
    obtain ⟨K, hk, hku, hc⟩ := hl.local_compact_nhds (0,1) U (hu.mem_nhds (by decide))
    obtain ⟨V, hvk, hv, hx⟩ := mem_nhds_iff.mp hk
    obtain ⟨n, hn⟩ := hv.2 hx
    -- 在第 n 行只取有限前缀，其他行全部保留，始终排除原点。
    let A := fun m : ℕ => {p : ℕ × ℕ | p ∈ U ∧ (p.1 = n → p.2 < m)}
    have ha : ∀ m, IsOpen (A m) := by
      intro m
      refine ⟨fun h => (h.1 rfl).elim, fun _ => ⟨n+1, fun p hp => ⟨?_, ?_⟩⟩⟩
      · change p ≠ (0,0)
        rintro rfl
        exact Nat.not_succ_le_zero n hp
      · intro he
        omega
    have cover : K ⊆ ⋃ m, A m :=
      fun p hp => mem_iUnion.mpr ⟨p.2+1, hku hp, fun _ => Nat.lt_succ_self _⟩
    have directed : Directed (· ⊆ ·) A := by
      intro a b
      exact ⟨max a b, fun _ h => ⟨h.1, fun e => lt_of_lt_of_le (h.2 e) (le_max_left _ _)⟩,
        fun _ h => ⟨h.1, fun e => lt_of_lt_of_le (h.2 e) (le_max_right _ _)⟩⟩
    obtain ⟨m, hm⟩ := hc.elim_directed_cover A ha cover directed
    exact Nat.lt_irrefl m ((hm (hvk (hn (n,m) le_rfl))).2 rfl)

theorem OMA.solution : type_of% @OMA.S_mo_348574_c2.main := by
  exact ⟨necessary, ⟨_, rows, exampleRows.1, exampleRows.2, fun ⟨σ, h⟩ =>
    exampleRows.2 (necessary _ rows σ h).2⟩, regularity⟩
