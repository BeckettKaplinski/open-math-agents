import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3

/-
Katona-Nemetz-Simonovits density monotonicity for K_4^3-free 3-graphs:
(n - 2) * ex(n + 1) ≤ (n + 1) * ex(n), by deleting each vertex of an extremal
3-graph on n + 1 vertices and double counting (edge, missed vertex) pairs.
-/

open scoped Classical in
private lemma kns_card_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hfree⟩
  intro e he
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ e, hunif e he⟩

open scoped Classical in
private lemma kns_delete {n : ℕ} (H : Finset (Finset (Fin (n + 1))))
    (hunif : ∀ e ∈ H, e.card = 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) (v : Fin (n + 1)) :
    (H.filter (fun e => v ∉ e)).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  set Hv : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter
      (fun e => e.map (Fin.succAboveEmb v) ∈ H) with hHv
  have hle : Hv.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
    apply kns_card_le
    · intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · rintro ⟨S, hS, hsub⟩
      apply hfree
      refine ⟨S.map (Fin.succAboveEmb v), by rw [Finset.card_map, hS], ?_⟩
      intro t ht
      rw [Finset.powersetCard_map, Finset.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      exact (Finset.mem_filter.mp (hsub ht0)).2
  have hsub : H.filter (fun e => v ∉ e) ⊆ Hv.image (fun e => e.map (Fin.succAboveEmb v)) := by
    intro e he
    obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
    have hmap : ((Finset.univ : Finset (Fin n)).filter (fun x => v.succAbove x ∈ e)).map
        (Fin.succAboveEmb v) = e := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        have hxv : x ≠ v := fun h => hve (h ▸ hx)
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
        exact ⟨a, hx, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(Finset.univ : Finset (Fin n)).filter (fun x => v.succAbove x ∈ e), ?_, hmap⟩
    rw [hHv, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hmap]; exact heH⟩
    rw [← Finset.card_map (Fin.succAboveEmb v), hmap]
    exact hunif e heH
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hle)

open scoped Classical in
private lemma kns_main {n : ℕ} (H : Finset (Finset (Fin (n + 1))))
    (hunif : ∀ e ∈ H, e.card = 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    (n - 2) * H.card ≤ (n + 1) * Hypergraph.cliqueExtremalNumber n 3 4 := by
  have h2 : ∑ v : Fin (n + 1), (H.filter (fun e => v ∉ e)).card = H.card * (n - 2) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hin : ∀ e ∈ H, ∑ v : Fin (n + 1), (if v ∉ e then 1 else 0) = n - 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hc : (Finset.univ : Finset (Fin (n + 1))).filter (fun v => v ∉ e) = eᶜ := by
        ext x
        simp
      rw [hc, Finset.card_compl, hunif e he, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl hin]
    simp
  calc (n - 2) * H.card = ∑ v : Fin (n + 1), (H.filter (fun e => v ∉ e)).card := by
        rw [h2, mul_comm]
    _ ≤ ∑ _v : Fin (n + 1), Hypergraph.cliqueExtremalNumber n 3 4 :=
        Finset.sum_le_sum (fun v _ => kns_delete H hunif hfree v)
    _ = (n + 1) * Hypergraph.cliqueExtremalNumber n 3 4 := by
        simp

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3.H1 := by
  intro n _
  have hex : ∃ H : Finset (Finset (Fin (n + 1))), (∀ e ∈ H, e.card = 3) ∧
      ¬ H.ContainsCompleteHypergraph 3 4 ∧
      Hypergraph.cliqueExtremalNumber (n + 1) 3 4 ≤ H.card := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    rcases ((((Finset.univ : Finset (Fin (n + 1))).powersetCard 3).powerset.filter
        (fun H => ¬ H.ContainsCompleteHypergraph 3 4))).eq_empty_or_nonempty with h0 | hne
    · exfalso
      have hmem : (∅ : Finset (Finset (Fin (n + 1)))) ∈
          (((Finset.univ : Finset (Fin (n + 1))).powersetCard 3).powerset.filter
            (fun H => ¬ H.ContainsCompleteHypergraph 3 4)) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.empty_subset _, ?_⟩
        rintro ⟨S, hS, hsub⟩
        have hne : (S.powersetCard 3).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by omega)
        obtain ⟨t, ht⟩ := hne
        exact Finset.notMem_empty t (hsub ht)
      rw [h0] at hmem
      exact Finset.notMem_empty _ hmem
    · obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
      rw [Finset.mem_filter, Finset.mem_powerset] at hH
      refine ⟨H, fun e he => (Finset.mem_powersetCard.mp (hH.1 he)).2, hH.2, ?_⟩
      refine le_of_eq ?_
      convert heq
  obtain ⟨H, hunif, hfree, hcard⟩ := hex
  exact (Nat.mul_le_mul_left _ hcard).trans (kns_main H hunif hfree)
