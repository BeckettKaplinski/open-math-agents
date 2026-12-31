import OMAReductions.R_e_erdos_girth_R2

-- Reduction e-erdos-girth.R2.H2.R1 of step e-erdos-girth.R2.H2
-- Credit: @qixingyiguan

namespace OMA.R_e_erdos_girth_R2_H2_R1

open SimpleGraph
open scoped Classical

theorem largeFiber {α : Type} (S : Finset α) {r : ℕ} (hr : 0 < r) (c : α → Fin r) :
    ∃ j, S.card ≤ r * (S.filter fun x => c x = j).card := by
  let f := fun j => (S.filter fun x => c x = j).card
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) f
    ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  refine ⟨j,?_⟩
  calc
    S.card = ∑ a : Fin r, f a := Finset.card_eq_sum_card_fiberwise
      (f := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _a : Fin r, f j := Finset.sum_le_sum hj
    _ = r * f j := by simp

/-- Hit every monochromatic forbidden set by deleting a chosen point.
One of the surviving color classes is large and contains no forbidden set. -/
theorem thin {α : Type} (S : Finset α) (T : Finset (Finset α))
    (ht : ∀ F ∈ T, 2 ≤ F.card) (C : ℕ) (hC : T.card ≤ C * S.card)
    (c : α → Fin (2*C+1))
    (hc : (2*C+1) * {F ∈ (T : Set (Finset α)) | ∃ j, ∀ e ∈ F, c e = j}.ncard ≤ T.card) :
    ∃ U ⊆ S, S.card ≤ (2 * (2*C+1)) * U.card ∧ ∀ F ∈ T, ¬F ⊆ U := by
  let B := T.filter fun F => ∃ j, ∀ e ∈ F, c e = j
  have hB : 2 * B.card ≤ S.card := by
    have heq : (B : Set (Finset α)) = {F ∈ (T : Set (Finset α)) | ∃ j, ∀ e ∈ F, c e = j} := by
      ext F
      simp [B]
    rw [← heq, Set.ncard_coe_finset] at hc
    by_contra! he
    nlinarith [Nat.mul_le_mul_left C he.le]
  have hn (F : ↥B) : F.val.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (ht F.val (Finset.mem_filter.mp F.property).1))
  let pick := fun F : ↥B => (hn F).choose
  let D := B.attach.image pick
  have hd : D.card ≤ B.card := Finset.card_image_le.trans (by simp)
  have hleft : S.card ≤ (S \ D).card + D.card := Finset.card_le_card_sdiff_add_card
  obtain ⟨j,hj⟩ := largeFiber (S \ D) (by omega) c
  refine ⟨(S \ D).filter (fun e => c e = j),
    fun e he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, ?_, ?_⟩
  · rw [mul_assoc]
    omega
  intro F hF hs
  have hf : F ∈ B := Finset.mem_filter.mpr
    ⟨hF,j,fun e he => (Finset.mem_filter.mp (hs he)).2⟩
  let b : ↥B := ⟨F,hf⟩
  have hm : pick b ∈ F := (hn b).choose_spec
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hs hm)).1).2
    (Finset.mem_image_of_mem pick (Finset.mem_attach B b))

/-- Only a linear bound, with arbitrary constant depending on k, on the number
of distinct short even cycle edge sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c > (0 : ℝ), ∃ C N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : G.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard ≤
      C * G.edgeSet.ncard ∧
    c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ)

/-- Finite coloring estimate. For a uniform random coloring, monochromaticity
requires agreement on any fixed pair of distinct points of the set. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (T : Finset (Finset α)), (∀ F ∈ T, 2 ≤ F.card) →
    ∀ r : ℕ, 0 < r → ∃ c : α → Fin r,
      r * {F ∈ (T : Set (Finset α)) | ∃ j, ∀ e ∈ F, c e = j}.ncard ≤ T.card

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_e_erdos_girth_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨c,hc,C,N,hN⟩ := h1 k hk
  let L := 2 * (2*C+1)
  have hp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by unfold L; omega)
  refine ⟨c / L, div_pos hc hp,N,?_⟩
  intro n hn
  obtain ⟨G,hG,he⟩ := hN n hn
  let cycles := fun H : SimpleGraph (Fin n) =>
    {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : H.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}
  let S := G.edgeSet.toFinset
  let T := (cycles G).toFinset
  have hS : G.edgeSet.ncard = S.card := Set.ncard_eq_toFinset_card' _
  have hT : (cycles G).ncard = T.card := Set.ncard_eq_toFinset_card' _
  have ht : ∀ F ∈ T, 2 ≤ F.card := by
    intro F hf
    obtain ⟨a,w,hw,_,_,rfl⟩ := Set.mem_toFinset.mp hf
    rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, w.length_edges]
    exact le_trans (by decide : 2 ≤ 3) hw.three_le_length
  change (cycles G).ncard ≤ C * G.edgeSet.ncard at hG
  rw [hS,hT] at hG
  obtain ⟨color,hcolor⟩ := h2 _ T ht (2*C+1) (by omega)
  obtain ⟨U,hus,hu,havoid⟩ := thin S T ht C hG color hcolor
  let H : SimpleGraph (Fin n) := fromEdgeSet (U : Set (Sym2 (Fin n)))
  have sub : (U : Set (Sym2 (Fin n))) ⊆ G.edgeSet := fun _ h => Set.mem_toFinset.mp (hus h)
  have hE : H.edgeSet = ↑U := by
    rw [show H = fromEdgeSet ↑U from rfl, edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset (fun _ h =>
      ⟨h,G.not_isDiag_of_mem_edgeSet (sub h)⟩)
  have hle : H ≤ G := by rw [← edgeSet_subset_edgeSet, hE]; exact sub
  have hz : cycles H = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro F ⟨a,w,hw,hev,hlen,rfl⟩
    apply havoid w.edges.toFinset
    · apply Set.mem_toFinset.mpr
      refine ⟨a,w.mapLe hle,(Walk.isCycle_mapLe hle).mpr hw,?_,?_,?_⟩
      · rwa [Walk.length_mapLe]
      · rwa [Walk.length_mapLe]
      · rw [Walk.edges_mapLe_eq_edges]
    · intro e h
      have hmem := w.edges_subset_edgeSet (List.mem_toFinset.mp h)
      rw [hE] at hmem
      exact hmem
  refine ⟨H,?_,?_⟩
  · change 4 * (cycles H).ncard ≤ _
    simp [hz]
  rw [hE, Set.ncard_coe_finset, div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm (U.card : ℝ)]
  rw [hS] at he
  exact he.trans (by exact_mod_cast (show S.card ≤ L * U.card from hu))

end OMA.R_e_erdos_girth_R2_H2_R1
