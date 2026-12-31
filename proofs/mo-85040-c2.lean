import OMAStatements.S_mo_85040_c2

open Filter Topology OMA.S_mo_85040_c2

namespace PowerProof
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem transfer (f : Pointwise G) :
    f ∈ closure (powers G) ↔ f.val ∈ closure (↑(Subgroup.zpowers (id : G → G)) : Set (G → G)) := by
  have hi : IsInducing (Subtype.val : Pointwise G → (G → G)) := ⟨rfl⟩
  rw [hi.closure_eq_preimage_closure_image, powers, ← Set.range_comp, Subgroup.coe_zpowers]
  rfl

private theorem test (f : Pointwise G) :
    f ∈ closure (powers G) ↔
      ∀ (ι : Type) [Finite ι] (H : Subgroup (ι → G)), IsClosed (H : Set (ι → G)) →
        ∀ x ∈ H, (fun i => f.val (x i)) ∈ H := by
  rw [transfer]
  constructor
  · intro hf ι _ H hH x hx
    have hc : Continuous (fun g : G → G => fun i => g (x i)) :=
      continuous_pi fun i => continuous_apply (x i)
    apply hH.closure_subset
    refine map_mem_closure hc hf ?_
    rintro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact H.zpow_mem hx n
  · intro hf
    apply mem_closure_iff_nhds.mpr
    intro W hW
    rw [nhds_pi, Filter.mem_pi] at hW
    obtain ⟨s, hs, t, ht, hsub⟩ := hW
    let _ : Finite s := hs.to_subtype
    let x : s → G := Subtype.val
    have hx : x ∈ (Subgroup.zpowers x).topologicalClosure :=
      subset_closure (Subgroup.mem_zpowers x)
    have hy : (fun i => f.val (x i)) ∈ closure (↑(Subgroup.zpowers x) : Set (s → G)) :=
      hf s _ (Subgroup.zpowers x).isClosed_topologicalClosure x hx
    have hn : Set.univ.pi (fun i : s => t (x i)) ∈ 𝓝 (fun i : s => f.val (x i)) := by
      rw [nhds_pi, Filter.mem_pi]
      exact ⟨_, Set.finite_univ, _, fun i => ht (x i), Set.Subset.rfl⟩
    obtain ⟨y, hyt, hyz⟩ := mem_closure_iff_nhds.mp hy _ hn
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyz
    refine ⟨(id : G → G) ^ n, hsub ?_, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩
    exact fun i hi => hyt ⟨i, hi⟩ (Set.mem_univ _)

omit [Group G] [IsTopologicalGroup G] in
private theorem finiteOpen (s : Finset G) {V : Set G} (ho : IsOpen V)
    (p : G → (G → G) → G) (hp : ∀ x, Continuous (p x)) :
    IsOpen {g | ∀ x ∈ s, p x g ∈ V} := by
  have he : {g | ∀ x ∈ s, p x g ∈ V} = ⋂ x ∈ s, p x ⁻¹' V := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact isOpen_biInter_finset fun x _ => ho.preimage (hp x)

private theorem basis (f : operations G) (W : Set (operations G)) :
    W ∈ 𝓝 f ↔ ∃ (s : Finset G) (U : Set G), U ∈ 𝓝 (1 : G) ∧
      ∀ g : operations G, g.val ∈ tube s U f.val → g ∈ W := by
  rw [nhds_subtype, Filter.mem_comap]
  constructor
  · rintro ⟨B, hB, hsub⟩
    rw [nhds_pi, Filter.mem_pi'] at hB
    obtain ⟨s, t, ht, hs⟩ := hB
    let U := ⋂ x ∈ s, (fun a : G => f.val x * a) ⁻¹' t x
    refine ⟨s, U, ?_, ?_⟩
    · apply (biInter_mem s.finite_toSet).mpr
      intro x _
      exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using ht x)
    · intro g hg
      apply hsub
      apply hs
      intro x hx
      have h : f.val x * ((f.val x)⁻¹ * g.val x) ∈ t x :=
        Set.mem_iInter₂.mp (hg x hx) x hx
      simpa using h
  · rintro ⟨s, U, hU, hs⟩
    obtain ⟨V, hVU, ho, h1⟩ := mem_nhds_iff.mp hU
    have hv : IsOpen (tube s V f.val) :=
      finiteOpen s ho (fun x g => (f.val x)⁻¹ * g x)
        (fun x => continuous_const.mul (continuous_apply x))
    exact ⟨_, hv.mem_nhds (fun x _ => by simpa using h1),
      fun g hg => hs g (fun x hx => hVU (hg x hx))⟩

private theorem upper :
    operations G ⊆ closure (↑(Subgroup.zpowers (id : G → G)) : Set (G → G)) := by
  rintro _ ⟨f, hf, rfl⟩
  exact (transfer f).mp hf

private theorem lower :
    (↑(Subgroup.zpowers (id : G → G)) : Set (G → G)) ⊆ operations G := by
  intro g hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact ⟨⟨fun x => x ^ n, continuous_zpow n⟩, subset_closure ⟨n, rfl⟩, rfl⟩

variable [CompactSpace G] [T2Space G]

omit [T2Space G] in
private theorem cover (s : Finset G) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ t : Finset ℤ, ∀ f ∈ operations G, ∃ n ∈ t, f ∈ tube s U (fun x => x ^ n) := by
  obtain ⟨V, hVU, ho, h1⟩ := mem_nhds_iff.mp hU
  let B := fun n : ℤ => tube s V (fun x => x ^ n)
  have hB : ∀ n, IsOpen (B n) := fun n =>
    finiteOpen s ho (fun x g => (x ^ n)⁻¹ * g x)
      (fun x => continuous_const.mul (continuous_apply x))
  let Z := (↑(Subgroup.zpowers (id : G → G)) : Set (G → G))
  have hc : closure Z ⊆ ⋃ n, B n := by
    intro f hf
    have hopen : IsOpen {g : G → G | ∀ x ∈ s, (g x)⁻¹ * f x ∈ V} :=
      finiteOpen s ho (fun x g => (g x)⁻¹ * f x)
        (fun x => (continuous_apply x).inv.mul continuous_const)
    obtain ⟨g, hg, hz⟩ := mem_closure_iff_nhds.mp hf _
      (hopen.mem_nhds (fun x _ => by simpa using h1))
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact Set.mem_iUnion.mpr ⟨n, hg⟩
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover B hB hc
  refine ⟨t, fun f hf => ?_⟩
  obtain ⟨n, hn, h⟩ := Set.mem_iUnion₂.mp (ht (upper hf))
  exact ⟨n, hn, fun x hx => hVU (h x hx)⟩

private theorem discrete :
    IsDiscrete (operations G) ↔ ∃ m : ℕ, 0 < m ∧ ∀ x : G, x ^ m = 1 := by
  let H := Subgroup.zpowers (id : G → G)
  constructor
  · intro hd
    have h : IsDiscrete (H : Set (G → G)) := hd.mono lower
    let _ : DiscreteTopology H := isDiscrete_iff_discreteTopology.mp h
    have hc : IsClosed (H : Set (G → G)) := Subgroup.isClosed_of_discrete
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (finite_zpowers.mp (hc.isCompact.finite h))
    exact ⟨m, hm, fun x => congrFun he x⟩
  · rintro ⟨m, hm, he⟩
    have h : (H : Set (G → G)).Finite :=
      finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, funext he⟩)
    exact h.isDiscrete.mono (upper.trans h.isClosed.closure_subset)

end PowerProof

open PowerProof in
theorem OMA.solution : type_of% @OMA.S_mo_85040_c2.main := by
  intro G _ _ _
  refine ⟨test, basis, ?_⟩
  intro _ _
  exact ⟨cover, discrete⟩
