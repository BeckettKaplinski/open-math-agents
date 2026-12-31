import OMAReductions.R_e_erdos_girth_R2
import Mathlib

/-
Step e-erdos-girth.R2.H1: hypothesis H1 of reduction e-erdos-girth.R2.
Credit: @granaria

Proof. (1) Erdős 1965: averaging over all 2-colourings f of the vertices, some cut
subgraph B of G keeps at least half of the edges. (2) B is 2-coloured by f, so every
closed walk of B is even. (3) Erdős 1959: choose one edge from the edge set of every
even cycle of length at most 2k in B and delete the chosen edges. The result H has no
cycle of length below 2k + 2, and at most |S_even(B, 2k)| ≤ |S_even(G, 2k)| edges are lost.
-/

open Finset in
private lemma oma_cut {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ f : Fin n → Bool, G.edgeSet.ncard ≤
      2 * (G.deleteEdges {e | ¬ ∃ u v, e = s(u, v) ∧ f u ≠ f v}).edgeSet.ncard := by
  classical
  set E := (Set.toFinite G.edgeSet).toFinset with hEdef
  have hE : G.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card _ _
  let P : (Fin n → Bool) → Sym2 (Fin n) → Prop := fun f e => ∃ u v, e = s(u, v) ∧ f u ≠ f v
  have hB : ∀ f, (G.deleteEdges {e | ¬ P f e}).edgeSet.ncard = (E.filter (P f)).card := by
    intro f
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [E, SimpleGraph.edgeSet_deleteEdges]
  have hcount : ∀ e ∈ E,
      2 * (univ.filter (fun f => P f e)).card = Fintype.card (Fin n → Bool) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (by simpa [E] using he)
    have hP : ∀ f, P f s(a, b) ↔ f a ≠ f b := by
      intro f
      constructor
      · rintro ⟨u, v, h, huv⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
      · exact fun h => ⟨a, b, rfl, h⟩
    simp only [hP]
    have hbij : (univ.filter (fun f : Fin n → Bool => f a ≠ f b)).card =
        (univ.filter (fun f : Fin n → Bool => ¬ f a ≠ f b)).card := by
      apply Finset.card_nbij' (fun f => Function.update f a (!f a))
        (fun f => Function.update f a (!f a))
      · intro f hf
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
        rw [Function.update_self, Function.update_of_ne hab.symm]
        revert hf
        cases f a <;> cases f b <;> simp
      · intro f hf
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
        rw [Function.update_self, Function.update_of_ne hab.symm]
        revert hf
        cases f a <;> cases f b <;> simp
      · intro f _
        simp
      · intro f _
        simp
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
      (fun f : Fin n → Bool => f a ≠ f b)
    rw [Finset.card_univ] at h2
    omega
  have hsum : ∑ f : Fin n → Bool, 2 * (E.filter (P f)).card =
      E.card * Fintype.card (Fin n → Bool) := by
    have h1 : ∑ f : Fin n → Bool, (E.filter (P f)).card =
        ∑ e ∈ E, (univ.filter (fun f => P f e)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [← Finset.mul_sum, h1, Finset.mul_sum, Finset.sum_congr rfl hcount]
    simp
  by_contra hcon
  have hcon' : ∀ f, 2 * (G.deleteEdges {e | ¬ P f e}).edgeSet.ncard < G.edgeSet.ncard :=
    fun f => not_le.mp (fun h => hcon ⟨f, h⟩)
  have hlt : ∑ f : Fin n → Bool, 2 * (E.filter (P f)).card < ∑ _f : Fin n → Bool, E.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun f _ => by rw [← hB, ← hE]; exact hcon' f)
  rw [hsum] at hlt
  simp [mul_comm] at hlt

private lemma oma_par {n : ℕ} (B : SimpleGraph (Fin n)) (f : Fin n → Bool)
    (hf : ∀ u v, B.Adj u v → f u ≠ f v) :
    ∀ {u v : Fin n} (w : B.Walk u v), Even w.length ↔ f u = f v := by
  intro u v w
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    have h1 := hf _ _ h
    revert h1
    cases f a <;> cases f b <;> cases f c <;> simp

private lemma oma_del {n : ℕ} (k : ℕ) (B : SimpleGraph (Fin n))
    (hev : ∀ (a : Fin n) (w : B.Walk a a), Even w.length) :
    ∃ H : SimpleGraph (Fin n), H ≤ B ∧ (((2 * k + 2 : ℕ)) : ℕ∞) ≤ H.egirth ∧
      B.edgeSet.ncard ≤ H.edgeSet.ncard +
        {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : B.Walk a a),
          w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard := by
  classical
  set S : Set (Finset (Sym2 (Fin n))) := {F : Finset (Sym2 (Fin n)) |
    ∃ (a : Fin n) (w : B.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F} with hS
  have hne : ∀ F : S, ∃ e, e ∈ (F : Finset (Sym2 (Fin n))) := by
    rintro ⟨F, a, w, hc, -, -, rfl⟩
    have h3 := hc.three_le_length
    have hpos : 0 < w.edges.length := by
      rw [SimpleGraph.Walk.length_edges]
      omega
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
    exact ⟨e, List.mem_toFinset.mpr he⟩
  choose g hg using hne
  have hle : B.deleteEdges (Set.range g) ≤ B := B.deleteEdges_le _
  refine ⟨B.deleteEdges (Set.range g), hle, ?_, ?_⟩
  · rw [SimpleGraph.le_egirth]
    intro a w hc
    by_contra hlt
    have hlt' : w.length < 2 * k + 2 := by exact_mod_cast not_le.mp hlt
    have hev' : Even w.length := by simpa using hev a (w.mapLe hle)
    have hk : w.length ≤ 2 * k := by
      obtain ⟨r, hr⟩ := hev'
      omega
    have hmem : w.edges.toFinset ∈ S :=
      ⟨a, w.mapLe hle, hc.mapLe hle, by simpa using hev', by simpa using hk, by simp⟩
    have h1 := hg ⟨_, hmem⟩
    have h2 := w.edges_subset_edgeSet (List.mem_toFinset.mp h1)
    rw [SimpleGraph.edgeSet_deleteEdges] at h2
    exact h2.2 ⟨_, rfl⟩
  · have hr : (Set.range g).ncard ≤ S.ncard := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
      rw [Set.ncard_univ, Nat.card_coe_set_eq]
    have h1 := Set.ncard_le_ncard_sdiff_add_ncard B.edgeSet (Set.range g) (Set.toFinite _)
    rw [SimpleGraph.edgeSet_deleteEdges]
    omega

theorem OMA.solution : OMA.R_e_erdos_girth_R2.H1 := by
  intro n k G
  obtain ⟨f, hf⟩ := oma_cut G
  set B := G.deleteEdges {e | ¬ ∃ u v, e = s(u, v) ∧ f u ≠ f v} with hBdef
  have hBG : B ≤ G := G.deleteEdges_le _
  have hadj : ∀ u v, B.Adj u v → f u ≠ f v := by
    intro u v h
    rw [hBdef, SimpleGraph.deleteEdges_adj] at h
    have h2 := h.2
    simp only [Set.mem_ofPred_eq, not_not] at h2
    obtain ⟨x, y, hxy, hne⟩ := h2
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hev : ∀ (a : Fin n) (w : B.Walk a a), Even w.length :=
    fun a w => (oma_par B f hadj w).mpr rfl
  obtain ⟨H, hHB, hg, hc⟩ := oma_del k B hev
  refine ⟨H, hHB.trans hBG, hg, ?_⟩
  have hsub : {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : B.Walk a a),
        w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F} ⊆
      {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : G.Walk a a),
        w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F} := by
    rintro F ⟨a, w, hcy, he, hl, rfl⟩
    exact ⟨a, w.mapLe hBG, hcy.mapLe hBG, by simpa using he, by simpa using hl, by simp⟩
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega
