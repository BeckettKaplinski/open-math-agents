import OMAStatements.S_mo_348574_c2
-- Upstream: lefttosolve statements/mo-348574-c2.lean (declaration OMA.S_mo_348574_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: σ-closures of shrinking nbhds are σ-compact hence τ-compact (σ finer); OnePoint ℚ is compact,
-- not locally compact (ℚ is an open subspace whose compacts have empty interior); (3) by complements.
namespace OMA.MO348574C2

theorem cpt_transfer {X : Type} (σ τ : TopologicalSpace X) (h : σ ≤ τ) (K : Set X)
    (hK : @IsCompact X σ K) : @IsCompact X τ K := by
  intro f hf hfK
  obtain ⟨x, hx, hcl⟩ := @hK f hf hfK
  exact ⟨x, hx, Filter.NeBot.mono hcl (inf_le_inf_right f (nhds_mono h))⟩

theorem lc_of {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ K) :
    LocallyCompactSpace X := by
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨U, hUn, hUo, hxU⟩ := mem_nhds_iff.1 hn
  obtain ⟨K, hK, hKU, V, hVo, hxV, hVK⟩ := h x U hUo hxU
  exact ⟨K, Filter.mem_of_superset (hVo.mem_nhds hxV) hVK, hKU.trans hUn, hK⟩

theorem cpt_univ {X : Type} [TopologicalSpace X] [CompactSpace X] : IsCompact (Set.univ : Set X) :=
  isCompact_univ

theorem cpt_closure {X : Type} [TopologicalSpace X] [CompactSpace X] (V : Set X) :
    IsCompact (closure V) :=
  isClosed_closure.isCompact

theorem clos_facts {X : Type} [TopologicalSpace X] (V : Set X) :
    IsOpen (closure V)ᶜ ∧ V ⊆ closure V :=
  ⟨isClosed_closure.isOpen_compl, subset_closure⟩

theorem clos_sub {X : Type} [TopologicalSpace X] {V W : Set X} (hW : IsClosed W) (h : V ⊆ W) :
    closure V ⊆ W :=
  closure_minimal h hW

theorem cl_compl {X : Type} [TopologicalSpace X] {U : Set X} (h : IsOpen U) : IsClosed Uᶜ :=
  h.isClosed_compl

theorem part1 (X : Type) (τ σ : TopologicalSpace X)
    (hb : OMA.S_mo_348574_c2.IsBetaStructure τ σ) :
    @CompactSpace X τ ∧ @LocallyCompactSpace X τ := by
  obtain ⟨hc, _, hle, hs⟩ := hb
  refine ⟨@CompactSpace.mk X τ (cpt_transfer σ τ hle _ (@cpt_univ X σ hc)), ?_⟩
  refine @lc_of X τ (fun x U hU hx => ?_)
  obtain ⟨V, hVo, hxV, hVU⟩ := hs x U hU hx
  exact ⟨@closure X σ V, cpt_transfer σ τ hle _ (@cpt_closure X σ hc V), hVU,
    V, hVo, hxV, (@clos_facts X σ V).2⟩

theorem not_lc : ¬ LocallyCompactSpace (OnePoint ℚ) := by
  intro h
  have : LocallyCompactSpace ℚ := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨s, hs, -, hsc⟩ := local_compact_nhds (x := (0 : ℚ)) (Filter.univ_mem)
  have h0 : (0 : ℚ) ∈ interior s := mem_interior_iff_mem_nhds.2 hs
  rw [Rat.interior_compact_eq_empty hsc] at h0
  exact h0

end OMA.MO348574C2

open OMA.S_mo_348574_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_348574_c2.main := by
  refine ⟨OMA.MO348574C2.part1, ?_, ?_⟩
  · refine ⟨OnePoint ℚ, inferInstance, inferInstance, OMA.MO348574C2.not_lc, ?_⟩
    rintro ⟨σ, hσ⟩
    exact OMA.MO348574C2.not_lc (OMA.MO348574C2.part1 _ _ σ hσ).2
  · intro X τ σ
    constructor
    · intro h x F hF hx
      obtain ⟨V, hV, hxV, hcl⟩ := h x Fᶜ hF.isOpen_compl hx
      refine ⟨V, (@closure X σ V)ᶜ, hV, (@OMA.MO348574C2.clos_facts X σ V).1, hxV,
        fun y hy hy' => hcl hy' hy, ?_⟩
      exact Set.disjoint_left.2 fun y hyV hyW => hyW ((@OMA.MO348574C2.clos_facts X σ V).2 hyV)
    · intro h x U hU hx
      obtain ⟨V, W, hV, hW, hxV, hFW, hd⟩ :=
        h x Uᶜ (@OMA.MO348574C2.cl_compl X τ U hU) (fun h' => h' hx)
      refine ⟨V, hV, hxV, ?_⟩
      have h1 : @closure X σ V ⊆ Wᶜ :=
        @OMA.MO348574C2.clos_sub X σ V Wᶜ (@OMA.MO348574C2.cl_compl X σ W hW)
          (fun y hy hyW => Set.disjoint_left.1 hd hy hyW)
      intro y hy
      by_contra hyU
      exact h1 hy (hFW hyU)
