import OMAReductions.R_vizing_independence_critical_graphs_R1_H2_R1

-- Reduction vizing-independence-critical-graphs.R1.H2.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R1_H2_R1
open Classical SimpleGraph Finset OMA.S_vizing_independence_critical_graphs

/-- Finite representatives, with injectivity required only on the given domain. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)) (F : Fin n → Finset (Fin n)),
    (∀ B ⊆ A, B.card ≤ (B.biUnion F).card) →
      ∃ f : Fin n → Fin n, Set.InjOn f (A : Set (Fin n)) ∧ ∀ x ∈ A, f x ∈ F x

/-- Exclude a tight independent set that can be matched onto its entire
neighbourhood after omission of any one vertex. It may be much smaller
than half the graph. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n → (∀ v, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (T.biUnion (fun v => G.neighborFinset v)).card + 1 = T.card →
      (∀ x ∈ T, ∃ f : Fin n → Fin n,
        Set.InjOn f (↑(T.erase x) : Set (Fin n)) ∧
        (∀ u ∈ T.erase x, G.Adj u (f u)) ∧
        (T.erase x).image f = T.biUnion (fun v => G.neighborFinset v)) → False

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1_H2_R1.H2 := by
  intro hall exclude n G crit hd hn deg bound S ind big
  let N := fun A : Finset (Fin n) => A.biUnion (fun v => G.neighborFinset v)
  have sub : N S ⊆ Sᶜ := by
    intro v hv
    obtain ⟨u,hu,uv⟩ := mem_biUnion.mp hv
    exact mem_compl.mpr fun h => ind u hu v h ((G.mem_neighborFinset _ _).mp uv)
  have small : (N S).card < S.card := by
    have h := card_le_card sub
    rw [card_compl, Fintype.card_fin] at h
    omega
  let bad := S.powerset.filter (fun A => (N A).card < A.card)
  have witness : S ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, small⟩
  obtain ⟨T,ht,minimal⟩ := exists_min_image bad Finset.card ⟨S,witness⟩
  obtain ⟨subT,short⟩ := mem_filter.mp ht
  have ts : T ⊆ S := mem_powerset.mp subT
  have repair (x) (hx : x ∈ T) : ∃ f : Fin n → Fin n,
      Set.InjOn f (↑(T.erase x) : Set (Fin n)) ∧
      (∀ u ∈ T.erase x, G.Adj u (f u)) ∧ (T.erase x).image f = N T ∧
      (N T).card + 1 = T.card := by
    have good : ∀ B ⊆ T.erase x, B.card ≤ (N B).card := by
      intro B hb
      by_contra! h
      have bs : B ⊆ S := hb.trans ((erase_subset _ _).trans ts)
      have lo := minimal B (mem_filter.mpr ⟨mem_powerset.mpr bs,h⟩)
      have hi := card_le_card hb
      rw [card_erase_of_mem hx] at hi
      omega
    obtain ⟨f,inj,sel⟩ := hall n (T.erase x) (fun v => G.neighborFinset v) good
    have inside : (T.erase x).image f ⊆ N T := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨u, (mem_erase.mp hu).2, sel u hu⟩
    have count := card_le_card inside
    have sz : ((T.erase x).image f).card = T.card - 1 :=
      (card_image_of_injOn inj).trans (card_erase_of_mem hx)
    exact ⟨f,inj,fun u hu => (G.mem_neighborFinset _ _).mp (sel u hu),
      eq_of_subset_of_card_le inside (by omega),by omega⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,_,_,_,eq⟩ := repair x hx
  exfalso
  apply exclude n G crit hd hn deg bound T (fun u hu v hv => ind u (ts hu) v (ts hv)) eq
  intro u hu
  obtain ⟨f,inj,adj,onto,_⟩ := repair u hu
  exact ⟨f,inj,adj,onto⟩

end OMA.R_vizing_independence_critical_graphs_R1_H2_R1_H2_R1
