import OMAStatements.S_mo_224714_c2

open scoped Classical
open SimpleGraph

namespace OMA.S_mo_224714_c2

variable {V : Type} [Fintype V]

/-- 对每条边计数。度数和对跨界边计一次，对两端都在 F 中的边计两次。 -/
private lemma count_edges (G : SimpleGraph V) (F : Finset V) :
    (∑ v ∈ F, G.degree v) + (G.induce ↑(Fᶜ)).edgeFinset.card =
      G.edgeFinset.card + (G.induce ↑F).edgeFinset.card := by
  have deg (v : V) :
      G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, Finset.card_filter]
  have edges : G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 := by simp
  rw [← card_filter_edgeFinset_toFinset_subset, ← card_filter_edgeFinset_toFinset_subset]
  simp_rw [deg, Finset.card_filter]
  rw [Finset.sum_comm, edges, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨⟨u, v⟩⟩ he
  have huv : u ≠ v := (show G.Adj u v from mem_edgeFinset.mp he).ne
  have split (x : V) : (if x ∈ s(u, v) then 1 else 0 : ℕ) =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    by_cases hx : x = u
    · subst x
      simp [huv]
    · simp [Sym2.mem_iff, hx]
  simp_rw [split, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hu : u ∈ F <;> by_cases hv : v ∈ F <;>
    simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hu, hv]

omit [Fintype V] in
private lemma no_internal_edges (G : SimpleGraph V) (F : Finset V) :
    (G.induce ↑F).edgeFinset.card = 0 ↔ G.IsIndepSet ↑F := by
  rw [Finset.card_eq_zero, edgeFinset_eq_empty, eq_bot_iff_forall_not_adj]
  constructor
  · intro h u hu v hv _
    exact h ⟨u, hu⟩ ⟨v, hv⟩
  · intro h u v he
    have huv : G.Adj u.val v.val := he
    exact h u.property v.property huv.ne huv

/-- 将森林扩充为同一顶点集上的树。边数相等时没有添边。 -/
private lemma forest_bound (H : SimpleGraph V) [Nonempty V] [Fintype H.edgeSet]
    (h : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V ∧
    (H.edgeFinset.card + 1 = Fintype.card V ↔ H.IsTree) := by
  obtain ⟨T, hHT, _, ht⟩ :=
    (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
  have hsub : H.edgeFinset ⊆ T.edgeFinset := edgeFinset_mono hHT
  have hcard := ht.card_edgeFinset
  refine ⟨by rw [← hcard]; exact Nat.add_le_add_right (Finset.card_le_card hsub) 1,
    ⟨fun heq => ?_, fun htree => htree.card_edgeFinset⟩⟩
  have he : H.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact (edgeFinset_inj.mp he).symm ▸ ht

/-- 删除 F 后若留下非空森林，则权重达到下界当且仅当两项计数都取等。 -/
private lemma weight_bound (G : SimpleGraph V) (F : Finset V) (hne : Fᶜ.Nonempty)
    (ha : (G.induce ↑(Fᶜ)).IsAcyclic) :
    ((G.edgeFinset.card : ℤ) - Fintype.card V + 1 ≤ ∑ v ∈ F, ((G.degree v : ℤ) - 1)) ∧
    (((G.edgeFinset.card : ℤ) - Fintype.card V + 1 = ∑ v ∈ F, ((G.degree v : ℤ) - 1)) ↔
      (G.induce ↑(Fᶜ)).IsTree ∧ G.IsIndepSet ↑F) := by
  have : Nonempty ↥(Fᶜ) := hne.to_subtype
  obtain ⟨hbound, heq⟩ := forest_bound _ ha
  rw [← Set.toFinset_card, Finset.toFinset_coe] at hbound heq
  have hc := F.card_compl_add_card
  have hd := count_edges G F
  rw [← heq, ← no_internal_edges, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum]
  omega

end OMA.S_mo_224714_c2

open OMA.S_mo_224714_c2

theorem OMA.solution : type_of% @OMA.S_mo_224714_c2.main := by
  intro V _ G _ _
  constructor
  · rintro ⟨S, ht, hi⟩
    have hne : Sᶜ.Nonempty := by
      obtain ⟨v⟩ := ht.connected.nonempty
      exact ⟨v.val, v.property⟩
    refine ⟨⟨S, hne, ht.isAcyclic, (weight_bound G S hne ht.isAcyclic).2.mpr ⟨ht, hi⟩⟩, ?_⟩
    rintro w ⟨F, hn, ha, rfl⟩
    exact (weight_bound G F hn ha).1
  · rintro ⟨⟨F, hn, ha, hw⟩, _⟩
    exact ⟨F, (weight_bound G F hn ha).2.mp hw⟩
