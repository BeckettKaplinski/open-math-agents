import OMAStatements.S_mo_180654_c2

open TopologicalSpace
namespace OMA.S_mo_180654_c2
variable {X : Type} [TopologicalSpace X]

private theorem upperOpen (b : Bool) {U : Set X} (h : IsOpen U) :
    letI := hyperspace X b
    IsOpen (upper U) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨U, h, rfl⟩)

private theorem hitOpen (b : Bool) {U : Set X} (h : IsOpen U ∨ b = true) :
    letI := hyperspace X b
    IsOpen (hit U) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨U, h, rfl⟩)

private theorem unions (b : Bool) : unionConditions X b := by
  let tH := hyperspace X b
  constructor
  · have e : ({⊥} : Set (Closeds X)) = upper ∅ := by
      ext F
      change F = ⊥ ↔ (F : Set X) ⊆ ∅
      exact le_bot_iff.symm
    rw [e]
    exact upperOpen b isOpen_empty
  · apply continuous_generateFrom_iff.mpr
    rintro S (⟨U, h, rfl⟩ | ⟨U, h, rfl⟩)
    · convert (upperOpen b h).prod (upperOpen b h) using 1
      ext p
      exact Set.union_subset_iff
    · convert ((hitOpen b h).preimage continuous_fst).union
        ((hitOpen b h).preimage continuous_snd) using 1
      ext p
      change (∃ x ∈ ((p.1 : Set X) ∪ (p.2 : Set X)), x ∈ U) ↔
        (∃ x ∈ (p.1 : Set X), x ∈ U) ∨ (∃ x ∈ (p.2 : Set X), x ∈ U)
      simp only [Set.mem_union]
      grind

private theorem meets [NormalSpace X] (b : Bool)
    (points : ∀ x : X, IsOpen ({x} : Set X) ∨ b = true) :
    meetContinuous X b := by
  let tH := hyperspace X b
  apply continuous_generateFrom_iff.mpr
  rintro S (⟨U, h, rfl⟩ | ⟨U, _, rfl⟩)
  · apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨F, G⟩ (hp : (F : Set X) ∩ (G : Set X) ⊆ U)
    have d : Disjoint ((F : Set X) \ U) ((G : Set X) \ U) :=
      Set.disjoint_left.mpr fun _ hf hg => hf.2 (hp ⟨hf.1, hg.1⟩)
    obtain ⟨V, W, hv, hw, hf, hg, hd⟩ :=
      normal_separation (F.isClosed.sdiff h) (G.isClosed.sdiff h) d
    refine ⟨upper (V ∪ U) ×ˢ upper (W ∪ U), ?_,
      (upperOpen b (hv.union h)).prod (upperOpen b (hw.union h)), ?_⟩
    · rintro ⟨A, B⟩ ⟨ha, hb⟩ x ⟨hx, hy⟩
      by_contra hn
      exact Set.disjoint_left.mp hd ((ha hx).resolve_right hn) ((hb hy).resolve_right hn)
    · exact ⟨fun x hx => or_iff_not_imp_right.mpr fun hn => hf ⟨hx, hn⟩,
        fun x hx => or_iff_not_imp_right.mpr fun hn => hg ⟨hx, hn⟩⟩
  · apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨F, G⟩ ⟨x, ⟨hx, hy⟩, hu⟩
    refine ⟨hit {x} ×ˢ hit {x}, ?_, (hitOpen b (points x)).prod (hitOpen b (points x)),
      ⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
    rintro ⟨A, B⟩ ⟨⟨a, ha, rfl : a = x⟩, ⟨c, hc, he⟩⟩
    exact ⟨a, ⟨ha, (show c = a from he) ▸ hc⟩, hu⟩

private theorem necessary [T1Space X] (h : meetContinuous X false) :
    DiscreteTopology X := by
  let tH := hyperspace X false
  let f : X → Closeds X := fun x => ⟨{x}, isClosed_singleton⟩
  have cf : Continuous f := by
    apply continuous_generateFrom_iff.mpr
    rintro S (⟨U, hu, rfl⟩ | ⟨U, hu, rfl⟩)
    · convert hu using 1
      ext x
      exact Set.singleton_subset_iff
    · convert hu.resolve_right (by decide) using 1
      ext x
      change (∃ y ∈ ({x} : Set X), y ∈ U) ↔ x ∈ U
      simp
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have cm : Continuous (fun p : Closeds X × Closeds X => p.1 ⊓ p.2) := h
  have co := (hitOpen false (Or.inl (isOpen_univ : IsOpen (Set.univ : Set X)))).preimage
    (cm.comp (cf.prodMk (continuous_const (y := f x))))
  convert co using 1
  ext y
  change y = x ↔ ∃ z ∈ (({y} : Set X) ∩ {x}), z ∈ Set.univ
  simp

end OMA.S_mo_180654_c2

open OMA.S_mo_180654_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_180654_c2.main := by
  intro X t
  refine ⟨fun b => unions b, fun _ => meets true (fun _ => Or.inr rfl),
    fun _ => ⟨necessary, fun hd => ?_⟩⟩
  exact meets false (fun _ => Or.inl (isOpen_discrete _))
