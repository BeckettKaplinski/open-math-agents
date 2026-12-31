import OMAStatements.S_mo_64058_c2

/-!
# Proof of Edmonds's partition-linear matroid intersection and MO 64058

Proves all five conjuncts of `OMA.S_mo_64058_c2.main`:
1. Weak duality by splitting `I` into `I ∩ U` and `I \ U`, and strong duality
   directly from the termination theorem of `edmondsRun`.
2. Exact row-selection characterization via `exists_linearIndependent` (forward)
   and `Finset.exists_subsuperset_card_eq` (backward).
3. Matrix-rank reformulation via `Matrix.rank_transpose` and
   `Matrix.range_mulVecLin`.
4. Soundness, optimality, and `min m n + 1`-round termination of the computable
   reverse-BFS augmenting-path algorithm `edmondsRun`, proved using:
   - the BFS distance invariant (no chords `p_{2a} -> p_{2b+1}` for `b > a`,
     no internal vertex in `X₁` or `X₂`, pairwise distinct vertices),
   - partition-independence preservation along the alternating path,
   - linear-independence preservation by inductive Steinitz substitution along
     the chord-free matching pairs `(p_{2a}, p_{2a+1})`, and
   - exact dual certificate equality `|I| = partRank R + linRank (univ \ R)`
     when `X₁ ∩ R = ∅`.
5. The parent `mo-64058` quota-extension statement via
   `Finset.exists_subsuperset_card_eq`.

Source: https://mathoverflow.net/questions/64058
Credit: @yhay81
-/

namespace OMA.P_mo_64058_c2

open OMA.S_mo_64058_c2

/-! ### Basic linear-algebra representation helpers -/

private lemma linIndep_card_le {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (hI : IsLinIndep v I) :
    I.card ≤ n := by
  have h := hI.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fin_fun] using h

private lemma linIndep_subset {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) {I J : Finset (Fin m)} (hsub : J ⊆ I) (hI : IsLinIndep v I) :
    IsLinIndep v J := by
  let f : J → I := fun x => ⟨x.1, hsub x.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  exact hI.comp f hf

private lemma linRank_eq_card_of_indep {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (hI : IsLinIndep v I) :
    linRank v I = I.card := by
  unfold linRank
  have hrange : v '' (I : Set (Fin m)) = Set.range (fun j : I => v j.1) := by
    ext x; simp
  rw [hrange, finrank_span_eq_card hI, Fintype.card_coe]

private lemma linRank_mono {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    linRank v A ≤ linRank v B := by
  unfold linRank
  apply Submodule.finrank_mono
  exact Submodule.span_mono (Set.image_mono hAB)

private lemma exists_rep_of_mem_span {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (w : Fin n → K)
    (hw : w ∈ Submodule.span K (v '' (I : Set (Fin m)))) :
    ∃ c : Fin m → K, w = ∑ z ∈ I, c z • v z := by
  have hrange : v '' (I : Set (Fin m)) = Set.range (fun z : I => v z.1) := by ext x; simp
  rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨f, hf⟩ := hw
  refine ⟨fun z => if h : z ∈ I then f ⟨z, h⟩ else 0, ?_⟩
  rw [← hf]
  symm
  change ∑ z ∈ I, (if h : z ∈ I then f ⟨z, h⟩ else 0) • v z = ∑ i : I, f i • v i.1
  rw [← Finset.sum_coe_sort I (fun z => (if h : z ∈ I then f ⟨z, h⟩ else 0) • v z)]
  refine Finset.sum_congr rfl fun z _ => by simp [z.2]

private lemma rep_unique {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (hI : IsLinIndep v I)
    {c d : Fin m → K} (h : ∑ z ∈ I, c z • v z = ∑ z ∈ I, d z • v z) :
    ∀ z ∈ I, c z = d z := by
  have hzero : ∑ z : I, (c z.1 - d z.1) • v z.1 = 0 := by
    have h1 : ∑ z : I, c z.1 • v z.1 = ∑ z : I, d z.1 • v z.1 := by
      rw [Finset.sum_coe_sort I (fun z => c z • v z), Finset.sum_coe_sort I (fun z => d z • v z)]
      exact h
    calc ∑ z : I, (c z.1 - d z.1) • v z.1
        = ∑ z : I, (c z.1 • v z.1 - d z.1 • v z.1) :=
          Finset.sum_congr rfl fun z _ => sub_smul _ _ _
      _ = (∑ z : I, c z.1 • v z.1) - ∑ z : I, d z.1 • v z.1 := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr h1
  have hall := Fintype.linearIndependent_iff.mp hI (fun z : I => c z.1 - d z.1) hzero
  intro z hz
  exact sub_eq_zero.mp (hall ⟨z, hz⟩)

private lemma mem_span_iff_not_insert_indep {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (hI : IsLinIndep v I)
    (y : Fin m) (hy : y ∉ I) :
    v y ∈ Submodule.span K (v '' (I : Set (Fin m))) ↔ ¬ IsLinIndep v (insert y I) := by
  constructor
  · intro hmem hnew
    obtain ⟨c, hc⟩ := exists_rep_of_mem_span v I (v y) hmem
    let d : ↑(insert y I : Finset (Fin m)) → K :=
      fun z => if z.1 = y then 1 else -c z.1
    have hsum : ∑ z : ↑(insert y I : Finset (Fin m)), d z • v z.1 = 0 := by
      have h1 : ∑ z : ↑(insert y I : Finset (Fin m)), d z • v z.1 =
          ∑ z ∈ insert y I, (if z = y then (1 : K) else -c z) • v z :=
        Finset.sum_coe_sort (insert y I) (fun z => (if z = y then (1 : K) else -c z) • v z)
      rw [h1, Finset.sum_insert hy]
      simp only [↓reduceIte, one_smul]
      have htail : ∑ z ∈ I, (if z = y then (1 : K) else -c z) • v z =
          -(∑ z ∈ I, c z • v z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : z ≠ y := fun h => hy (h ▸ hz)
        simp [hne, neg_smul]
      rw [htail, ← hc, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hnew d hsum ⟨y, Finset.mem_insert_self y I⟩
    change (if y = y then (1 : K) else -c y) = 0 at h0
    simp at h0
  · intro hnot
    by_contra hnm
    apply hnot
    unfold IsLinIndep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨y, Finset.mem_insert_self y I⟩ • v y +
        ∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • v z.1 = 0 := by
      let g' : Fin m → K := fun z => if h : z ∈ insert y I then g ⟨z, h⟩ else 0
      have h1 : ∑ z ∈ insert y I, g' z • v z = 0 := by
        rw [← hg, ← Finset.sum_coe_sort (insert y I) (fun z => g' z • v z)]
        exact Finset.sum_congr rfl fun z _ => by dsimp only [g']; rw [dif_pos z.2]
      rw [Finset.sum_insert hy] at h1
      have hy1 : g' y = g ⟨y, Finset.mem_insert_self y I⟩ := by dsimp only [g']; rw [dif_pos (Finset.mem_insert_self y I)]
      rw [hy1] at h1
      have htail : ∑ z ∈ I, g' z • v z =
          ∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • v z.1 := by
        rw [← Finset.sum_coe_sort I (fun z => g' z • v z)]
        exact Finset.sum_congr rfl fun z _ => by dsimp only [g']; rw [dif_pos (Finset.mem_insert_of_mem z.2)]
      rwa [htail] at h1
    have hgy : g ⟨y, Finset.mem_insert_self y I⟩ = 0 := by
      by_contra hne
      apply hnm
      have hvy : v y = (g ⟨y, Finset.mem_insert_self y I⟩)⁻¹ •
          (-(∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • v z.1)) := by
        have h1 : g ⟨y, Finset.mem_insert_self y I⟩ • v y =
            -(∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • v z.1) := eq_neg_of_add_eq_zero_left hsum
        rw [← h1, inv_smul_smul₀ hne]
      rw [hvy]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ ?_)
      refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨z.1, z.2, rfl⟩
    rw [hgy, zero_smul, zero_add] at hsum
    have hrest := Fintype.linearIndependent_iff.mp hI
      (fun z : I => g ⟨z.1, Finset.mem_insert_of_mem z.2⟩) hsum
    intro z
    rcases Finset.mem_insert.mp z.2 with hz_eq | hz
    · have : z = ⟨y, Finset.mem_insert_self y I⟩ := Subtype.ext hz_eq
      rw [this]; exact hgy
    · exact hrest ⟨z.1, hz⟩

private lemma exchange_indep_iff_coeff_ne_zero {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m)) (hI : IsLinIndep v I)
    (y x : Fin m) (hy : y ∉ I) (hx : x ∈ I)
    (c : Fin m → K) (hc : v y = ∑ z ∈ I, c z • v z) :
    IsLinIndep v (insert y (I.erase x)) ↔ c x ≠ 0 := by
  have hy_er : y ∉ I.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  have hI_er : IsLinIndep v (I.erase x) := linIndep_subset v (Finset.erase_subset x I) hI
  rw [← not_iff_not, ← mem_span_iff_not_insert_indep v (I.erase x) hI_er y hy_er, not_not]
  constructor
  · intro hmem
    obtain ⟨d, hd⟩ := exists_rep_of_mem_span v (I.erase x) (v y) hmem
    let d' : Fin m → K := fun z => if z = x then 0 else d z
    have hd' : v y = ∑ z ∈ I, d' z • v z := by
      rw [← Finset.add_sum_erase I (fun z => d' z • v z) hx]
      simp only [d', ↓reduceIte, zero_smul, zero_add]
      rw [hd]
      exact Finset.sum_congr rfl fun z hz => by simp [Finset.ne_of_mem_erase hz]
    have heq := rep_unique v I hI (hc.symm.trans hd') x hx
    simpa [d'] using heq
  · intro hcx
    rw [hc, ← Finset.add_sum_erase I (fun z => c z • v z) hx, hcx, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨z, hz, rfl⟩

private lemma exchange_span_eq {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (I : Finset (Fin m))
    (y x : Fin m) (hx : x ∈ I)
    (c : Fin m → K) (hc : v y = ∑ z ∈ I, c z • v z) (hcx : c x ≠ 0) :
    Submodule.span K (v '' (insert y (I.erase x) : Set (Fin m))) =
      Submodule.span K (v '' (I : Set (Fin m))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hze
    · rw [hc]
      refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · exact Submodule.subset_span ⟨z, Finset.mem_of_mem_erase (Finset.mem_coe.mp hze), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      have hvy : c z • v z = v y - ∑ w ∈ I.erase z, c w • v w := by
        rw [hc, ← Finset.add_sum_erase I (fun w => c w • v w) hz]; abel
      have hvx : v z = (c z)⁻¹ • (v y - ∑ w ∈ I.erase z, c w • v w) := by
        rw [← hvy, inv_smul_smul₀ hcx]
      rw [hvx]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨y, Set.mem_insert y _, rfl⟩
      · refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨w, Set.mem_insert_of_mem y (Finset.mem_coe.mpr hw), rfl⟩
    · exact Submodule.subset_span ⟨z, Set.mem_insert_of_mem y (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hz⟩)), rfl⟩

/-- Chord-free alternating-pair substitution preserves linear independence and span. -/
private lemma chord_free_exchange {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) :
    ∀ (L : List (Fin m × Fin m)) (I : Finset (Fin m)),
      IsLinIndep v I →
      (L.map Prod.fst).Nodup →
      (L.map Prod.snd).Nodup →
      (∀ p ∈ L, p.1 ∉ I ∧ p.2 ∈ I ∧ v p.1 ∈ Submodule.span K (v '' (I : Set (Fin m)))) →
      (∀ (i j : Fin L.length), i.1 ≤ j.1 →
        ∀ c : Fin m → K, v (L.get i).1 = ∑ z ∈ I, c z • v z →
          if i.1 = j.1 then c (L.get j).2 ≠ 0 else c (L.get j).2 = 0) →
      let I' := L.foldl (fun S p => insert p.1 (S.erase p.2)) I
      IsLinIndep v I' ∧
      Submodule.span K (v '' (I' : Set (Fin m))) =
        Submodule.span K (v '' (I : Set (Fin m)))
  | [], I, hI, _, _, _, _ => ⟨hI, rfl⟩
  | p :: L, I, hI, hnd1, hnd2, hmem, hcf => by
    simp only [List.map_cons, List.nodup_cons] at hnd1 hnd2
    have hp := hmem p (List.mem_cons_self ..)
    obtain ⟨c0, hc0⟩ := exists_rep_of_mem_span v I (v p.1) hp.2.2
    have hc0_p : c0 p.2 ≠ 0 := by
      have h := hcf ⟨0, by simp⟩ ⟨0, by simp⟩ le_rfl c0 hc0
      simpa using h
    let I1 : Finset (Fin m) := insert p.1 (I.erase p.2)
    have hI1_ind : IsLinIndep v I1 :=
      (exchange_indep_iff_coeff_ne_zero v I hI p.1 p.2 hp.1 hp.2.1 c0 hc0).mpr hc0_p
    have hI1_span : Submodule.span K (v '' (I1 : Set (Fin m))) =
        Submodule.span K (v '' (I : Set (Fin m))) := by
      simpa only [I1, Finset.coe_insert] using exchange_span_eq v I p.1 p.2 hp.2.1 c0 hc0 hc0_p
    have hc0_zero : ∀ q ∈ L, c0 q.2 = 0 := by
      intro q hq
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hq
      have h := hcf ⟨0, by simp⟩ ⟨j.1 + 1, by simp [j.2]⟩ (Nat.zero_le _) c0 hc0
      have hget : (p :: L).get ⟨j.1 + 1, by simp [j.2]⟩ = q := by
        change L.get j = q; exact hj
      rw [hget] at h
      simpa using h
    have hmem' : ∀ q ∈ L, q.1 ∉ I1 ∧ q.2 ∈ I1 ∧
        v q.1 ∈ Submodule.span K (v '' (I1 : Set (Fin m))) := by
      intro q hq
      have hq0 := hmem q (List.mem_cons_of_mem p hq)
      have hne1 : q.1 ≠ p.1 := fun h => hnd1.1 (by rw [← h]; exact List.mem_map_of_mem hq)
      have hne2 : q.2 ≠ p.2 := fun h => hnd2.1 (by rw [← h]; exact List.mem_map_of_mem hq)
      refine ⟨fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hne1 h1
        · exact hq0.1 (Finset.mem_of_mem_erase h2),
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne2, hq0.2.1⟩),
        by rw [hI1_span]; exact hq0.2.2⟩
    have hcf' : ∀ (i j : Fin L.length), i.1 ≤ j.1 →
        ∀ c' : Fin m → K, v (L.get i).1 = ∑ z ∈ I1, c' z • v z →
          if i.1 = j.1 then c' (L.get j).2 ≠ 0 else c' (L.get j).2 = 0 := by
      intro i j hij c' hc'
      have hpi : L.get i ∈ L := List.get_mem L i
      have hqj : L.get j ∈ L := List.get_mem L j
      obtain ⟨c, hc⟩ := exists_rep_of_mem_span v I (v (L.get i).1)
        (hmem (L.get i) (List.mem_cons_of_mem p hpi)).2.2
      have hsub_rep : v (L.get i).1 = ∑ z ∈ I1,
          (if z = p.1 then c p.2 * (c0 p.2)⁻¹ else c z - c p.2 * (c0 p.2)⁻¹ * c0 z) • v z := by
        have hvx : v p.2 = (c0 p.2)⁻¹ • (v p.1 - ∑ z ∈ I.erase p.2, c0 z • v z) := by
          have h1 : c0 p.2 • v p.2 = v p.1 - ∑ z ∈ I.erase p.2, c0 z • v z := by
            rw [hc0, ← Finset.add_sum_erase I (fun z => c0 z • v z) hp.2.1]; abel
          rw [← h1, inv_smul_smul₀ hc0_p]
        have hp1_not : p.1 ∉ I.erase p.2 := fun h => hp.1 (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hp1_not]
        simp only [↓reduceIte]
        rw [hc, ← Finset.add_sum_erase I (fun z => c z • v z) hp.2.1, hvx]
        have htail : ∑ z ∈ I.erase p.2,
            (if z = p.1 then c p.2 * (c0 p.2)⁻¹ else c z - c p.2 * (c0 p.2)⁻¹ * c0 z) • v z =
            (∑ z ∈ I.erase p.2, c z • v z) -
              (c p.2 * (c0 p.2)⁻¹) • ∑ z ∈ I.erase p.2, c0 z • v z := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hne : z ≠ p.1 := fun h => hp1_not (h ▸ hz)
          simp only [hne, ↓reduceIte, sub_smul, mul_smul]
        rw [htail, smul_sub, mul_smul]
        module
      have hqj_in : (L.get j).2 ∈ I1 := (hmem' (L.get j) hqj).2.1
      have hqj_ne : (L.get j).2 ≠ p.1 := fun h => hp.1 (h ▸ (hmem (L.get j) (List.mem_cons_of_mem p hqj)).2.1)
      have heq_c' : c' (L.get j).2 = c (L.get j).2 := by
        have hu := rep_unique v I1 hI1_ind (hc'.symm.trans hsub_rep) (L.get j).2 hqj_in
        rw [hu]
        simp only [hqj_ne, ↓reduceIte, hc0_zero (L.get j) hqj, mul_zero, sub_zero]
      rw [heq_c']
      have h := hcf ⟨i.1 + 1, by simp [i.2]⟩ ⟨j.1 + 1, by simp [j.2]⟩ (Nat.add_le_add_right hij 1) c hc
      simpa using h
    have hrec := chord_free_exchange v L I1 hI1_ind hnd1.2 hnd2.2 hmem' hcf'
    exact ⟨hrec.1, hrec.2.trans hI1_span⟩

/-! ### Weak duality -/

private lemma weak_duality {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (I U : Finset (Fin m)) (hI : IsCommonIndep blk k v I) :
    I.card ≤ partRank blk k U + linRank v (Finset.univ \ U) := by
  have hsplit : I.card = (I ∩ U).card + (I \ U).card := by
    have h := Finset.card_inter_add_card_sdiff I U
    simpa [Finset.sdiff_eq_inter_compl] using h.symm
  have h1 : (I ∩ U).card ≤ partRank blk k U := by
    unfold partRank
    have hpart : (I ∩ U).card = ∑ i : Fin l, ((I ∩ U).filter fun j => blk j = i).card := by
      have := Finset.card_eq_sum_card_fiberwise (s := I ∩ U) (t := Finset.univ) (f := blk)
        (fun _ _ => Finset.mem_univ _)
      exact this
    rw [hpart]
    refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (hI.1 i)
    · exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
  have h2 : (I \ U).card ≤ linRank v (Finset.univ \ U) := by
    have hsub : I \ U ⊆ Finset.univ \ U := Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl
    have hind : IsLinIndep v (I \ U) := linIndep_subset v Finset.sdiff_subset hI.2
    rw [← linRank_eq_card_of_indep v (I \ U) hind]
    exact linRank_mono v hsub
  omega

/-! ### Reverse-BFS invariants and shortest-path extraction -/

private lemma exEdge_spec_I {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) (u w : Fin m) :
    exEdge blk k indep I u w = true ↔
      (u ∈ I ∧ w ∉ I ∧ blk u = blk w ∧ k (blk w) ≤ (I.filter fun j => blk j = blk w).card) ∨
      (u ∉ I ∧ w ∈ I ∧ indep (insert u I) = false ∧ indep (insert u (I.erase w)) = true) := by
  unfold exEdge
  split_ifs with h1 h2
  · simp [h1.1, h1.2]
  · simp [h2.1, h2.2]
  · simp only [false_iff, not_or, not_and]
    exact ⟨fun hu hw => (h1 ⟨hu, hw⟩).elim, fun hu hw => (h2 ⟨hu, hw⟩).elim⟩

private lemma revBfsLayers_spec {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) :
    ∀ d : ℕ,
      let (R, next) := revBfsLayers blk k indep I d
      (targetSet indep I ⊆ R) ∧
      (∀ u ∈ R, ∃ t ≤ d,
        (t = 0 → u ∈ targetSet indep I ∧ next u = none) ∧
        (0 < t → u ∉ targetSet indep I ∧
          ∃ w, next u = some w ∧ exEdge blk k indep I u w = true ∧
            w ∈ (revBfsLayers blk k indep I (t - 1)).1 ∧
            (∀ z ∈ (revBfsLayers blk k indep I (t - 2)).1,
              t ≥ 2 → exEdge blk k indep I u z = false))) ∧
      (∀ u, u ∈ (revBfsLayers blk k indep I d).1 ↔
        u ∈ R) ∧
      (∀ d' ≤ d, (revBfsLayers blk k indep I d').1 ⊆ R) ∧
      (∀ d' < d, ∀ u ∈ (revBfsLayers blk k indep I d').1,
        (revBfsLayers blk k indep I d).2 u = (revBfsLayers blk k indep I d').2 u)
  | 0 => by
    refine ⟨subset_rfl, fun u hu => ⟨0, le_rfl, fun _ => ⟨hu, rfl⟩, fun h => by omega⟩,
      fun _ => Iff.rfl, fun d' hd' => by
        obtain rfl : d' = 0 := Nat.eq_zero_of_le_zero hd'
        exact subset_rfl,
      fun _ h => by omega⟩
  | d + 1 => by
    have ih := revBfsLayers_spec blk k indep I d
    set Rd := (revBfsLayers blk k indep I d).1
    set nextd := (revBfsLayers blk k indep I d).2
    let newVs := Finset.univ.filter fun u => u ∉ Rd ∧ ∃ w ∈ Rd, exEdge blk k indep I u w = true
    let next' : Fin m → Option (Fin m) := fun u =>
      if u ∈ newVs then
        (List.finRange m).find? fun w => decide (w ∈ Rd ∧ exEdge blk k indep I u w = true)
      else nextd u
    have hstep_eq : revBfsLayers blk k indep I (d + 1) = (Rd ∪ newVs, next') := by
      simp [revBfsLayers, Rd, nextd, newVs, next']
    rw [hstep_eq]
    have hsub_R : Rd ⊆ Rd ∪ newVs := Finset.subset_union_left
    refine ⟨ih.1.trans hsub_R, ?_, fun _ => Iff.rfl, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with huR | huN
      · have hnotN : u ∉ newVs := fun h => (Finset.mem_filter.mp h).2.1 huR
        obtain ⟨t, ht, h0, hpos⟩ := ih.2.1 u huR
        refine ⟨t, Nat.le_succ_of_le ht, fun ht0 => ?_, fun htp => ?_⟩
        · have ⟨hT, hn⟩ := h0 ht0
          refine ⟨hT, ?_⟩; dsimp only [next']; rw [if_neg hnotN]; exact hn
        · obtain ⟨hNT, w, hnw, he, hwR, hno⟩ := hpos htp
          refine ⟨hNT, w, ?_, he, hwR, hno⟩
          dsimp only [next']; rw [if_neg hnotN]; exact hnw
      · have huF := Finset.mem_filter.mp huN
        have hnotT : u ∉ targetSet indep I := fun h => huF.2.1 (ih.1 h)
        obtain ⟨w0, hw0R, hw0e⟩ := huF.2.2
        have hfind_isSome : ((List.finRange m).find?
            fun w => decide (w ∈ Rd ∧ exEdge blk k indep I u w = true)).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨w0, List.mem_finRange w0, by simp [hw0R, hw0e]⟩
        obtain ⟨w, hw_eq⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hpred := List.find?_some hw_eq
        have ⟨hwR, hwe⟩ : w ∈ Rd ∧ exEdge blk k indep I u w = true := by simpa using hpred
        refine ⟨d + 1, le_rfl, fun h => by omega, fun _ => ⟨hnotT, w, ?_, hwe, hwR, ?_⟩⟩
        · dsimp only [next']; rw [if_pos huN]; exact hw_eq
        · intro z hz hd2
          by_contra hne
          have hzt : exEdge blk k indep I u z = true := Bool.eq_true_of_not_eq_false hne
          have hd_eq : d + 1 - 2 + 1 = d := by omega
          have hu_in_d : u ∈ (revBfsLayers blk k indep I (d + 1 - 2 + 1)).1 := by
            simp only [revBfsLayers]
            by_cases hprev : u ∈ (revBfsLayers blk k indep I (d + 1 - 2)).1
            · exact Finset.mem_union_left _ hprev
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, z, hz, hzt⟩)
          rw [hd_eq] at hu_in_d
          exact huF.2.1 hu_in_d
    · intro d' hd'
      rcases Nat.lt_or_eq_of_le hd' with hlt | rfl
      · exact (ih.2.2.2.1 d' (Nat.lt_succ_iff.mp hlt)).trans hsub_R
      · rw [hstep_eq]
    · intro d' hd' u hu
      have hd'_le : d' ≤ d := Nat.lt_succ_iff.mp hd'
      have huR : u ∈ Rd := ih.2.2.2.1 d' hd'_le hu
      have hnotN : u ∉ newVs := fun h => (Finset.mem_filter.mp h).2.1 huR
      have hstep_n : (Rd ∪ newVs, next').2 u = nextd u := by
        dsimp only [next']; rw [if_neg hnotN]
      rw [hstep_n]
      rcases Nat.lt_or_eq_of_le hd'_le with hlt | rfl
      · exact ih.2.2.2.2 d' hlt u hu
      · rfl

private lemma revBfsLayers_mono_card {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) (d : ℕ) :
    (revBfsLayers blk k indep I d).1 ⊆ (revBfsLayers blk k indep I (d + 1)).1 := by
  simp only [revBfsLayers]; exact Finset.subset_union_left

private lemma revBfsLayers_closed {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) :
    let R := (revBfsLayers blk k indep I m).1
    ∀ u w : Fin m, w ∈ R → exEdge blk k indep I u w = true → u ∈ R := by
  have hfix : ∃ d ≤ m, (revBfsLayers blk k indep I d).1 = (revBfsLayers blk k indep I (d + 1)).1 := by
    by_contra hnone
    push Not at hnone
    have hcard : ∀ d ≤ m + 1, d ≤ (revBfsLayers blk k indep I d).1.card := by
      intro d hd
      induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        have hss : (revBfsLayers blk k indep I d).1 ⊂ (revBfsLayers blk k indep I (d + 1)).1 :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨revBfsLayers_mono_card blk k indep I d, hnone d (by omega)⟩
        have hlt := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have hm1 := hcard (m + 1) le_rfl
    have hle : (revBfsLayers blk k indep I (m + 1)).1.card ≤ m := by
      simpa using Finset.card_le_univ (revBfsLayers blk k indep I (m + 1)).1
    omega
  obtain ⟨d0, hd0, heq⟩ := hfix
  have hstab : ∀ t : ℕ, (revBfsLayers blk k indep I (d0 + t)).1 = (revBfsLayers blk k indep I d0).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep : ∀ R : Finset (Fin m),
          R ∪ (Finset.univ.filter fun u => u ∉ R ∧ ∃ w ∈ R, exEdge blk k indep I u w = true) =
          R ∪ (Finset.univ.filter fun u => u ∉ R ∧ ∃ w ∈ R, exEdge blk k indep I u w = true) :=
        fun _ => rfl
      have h1 : (revBfsLayers blk k indep I (d0 + (t + 1))).1 =
          (revBfsLayers blk k indep I (d0 + t)).1 ∪
            Finset.univ.filter fun u => u ∉ (revBfsLayers blk k indep I (d0 + t)).1 ∧
              ∃ w ∈ (revBfsLayers blk k indep I (d0 + t)).1, exEdge blk k indep I u w = true := rfl
      rw [h1, ih]
      exact heq.symm
  have hRm : (revBfsLayers blk k indep I m).1 = (revBfsLayers blk k indep I d0).1 :=
    (congrArg (fun d => (revBfsLayers blk k indep I d).1) (Nat.add_sub_of_le hd0).symm).trans
      (hstab (m - d0))
  dsimp only
  intro u w hw hwe
  rw [hRm] at hw ⊢
  have hin : u ∈ (revBfsLayers blk k indep I (d0 + 1)).1 := by
    simp only [revBfsLayers]
    by_cases hu : u ∈ (revBfsLayers blk k indep I d0).1
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, w, hw, hwe⟩)
  exact heq ▸ hin

/-! ### Extract shortest path as a list of vertices and prove augmentation -/

private lemma extract_path {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ (revBfsLayers blk k indep I m).1) :
    let next := (revBfsLayers blk k indep I m).2
    ∃ (dist : Fin m → ℕ) (P : List (Fin m)),
      P ≠ [] ∧
      P.head? = some s ∧
      P.length ≤ m ∧
      (∀ i : Fin P.length,
        dist (P.get i) = P.length - 1 - i.1 ∧
        (∀ hlt : i.1 + 1 < P.length,
          next (P.get i) = some (P.get ⟨i.1 + 1, hlt⟩) ∧
          exEdge blk k indep I (P.get i) (P.get ⟨i.1 + 1, hlt⟩) = true ∧
          P.get i ∉ targetSet indep I) ∧
        (i.1 + 1 = P.length →
          next (P.get i) = none ∧ P.get i ∈ targetSet indep I) ∧
        (∀ j : Fin P.length, i.1 + 2 ≤ j.1 →
          exEdge blk k indep I (P.get i) (P.get j) = false)) := by
  have hspec := revBfsLayers_spec blk k indep I m
  let next := (revBfsLayers blk k indep I m).2
  -- Define canonical BFS distance on R
  have hdist_ex : ∀ u ∈ (revBfsLayers blk k indep I m).1,
      ∃ t ≤ m, u ∈ (revBfsLayers blk k indep I t).1 ∧
        ∀ t' < t, u ∉ (revBfsLayers blk k indep I t').1 := by
    intro u hu
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun t => u ∈ (revBfsLayers blk k indep I t).1
    have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩⟩
    let t0 := S.min' hSne
    have ht0m := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    refine ⟨t0, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht0m.1), ht0m.2, fun t' ht' hmem => ?_⟩
    have hle := Finset.min'_le S t' (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_of_lt ht').trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht0m.1)))), hmem⟩)
    exact (not_le_of_gt ht' hle).elim
  classical
  let dist : Fin m → ℕ := fun u =>
    if h : u ∈ (revBfsLayers blk k indep I m).1 then Classical.choose (hdist_ex u h) else m + 1
  have hdist_spec : ∀ u (hu : u ∈ (revBfsLayers blk k indep I m).1),
      dist u ≤ m ∧ u ∈ (revBfsLayers blk k indep I (dist u)).1 ∧
        ∀ t' < dist u, u ∉ (revBfsLayers blk k indep I t').1 := by
    intro u hu
    simpa [dist, hu] using Classical.choose_spec (hdist_ex u hu)
  have hstep : ∀ u (hu : u ∈ (revBfsLayers blk k indep I m).1),
      (dist u = 0 → next u = none ∧ u ∈ targetSet indep I) ∧
      (0 < dist u → u ∉ targetSet indep I ∧
        ∃ w ∈ (revBfsLayers blk k indep I m).1,
          next u = some w ∧ exEdge blk k indep I u w = true ∧
          dist w = dist u - 1 ∧
          ∀ z ∈ (revBfsLayers blk k indep I m).1,
            dist z + 2 ≤ dist u → exEdge blk k indep I u z = false) := by
    intro u hu
    have ⟨hdle, hdin, hdmin⟩ := hdist_spec u hu
    have hsd := revBfsLayers_spec blk k indep I (dist u)
    have hnext_eq : next u = (revBfsLayers blk k indep I (dist u)).2 u := by
      rcases Nat.lt_or_eq_of_le hdle with hlt | heq
      · exact hspec.2.2.2.2 (dist u) hlt u hdin
      · simp [next, heq]
    constructor
    · intro hd0
      have hdin0 : u ∈ targetSet indep I := by simpa [hd0, revBfsLayers] using hdin
      have hn0 : (revBfsLayers blk k indep I 0).2 u = none := rfl
      rw [hnext_eq, hd0, hn0]; exact ⟨rfl, hdin0⟩
    · intro hdp
      obtain ⟨t, ht, h0, hpos⟩ := hsd.2.1 u hdin
      have hteq : t = dist u := by
        by_contra hne
        have hlt : t < dist u := lt_of_le_of_ne ht hne
        rcases Nat.eq_zero_or_pos t with ht0 | htp
        · have hT := (h0 ht0).1
          exact hdmin 0 hdp (by simpa [revBfsLayers] using hT)
        · obtain ⟨_, w, _, hwe, hwR, _⟩ := hpos htp
          have hu_in_t : u ∈ (revBfsLayers blk k indep I t).1 := by
            have ht_eq : t = (t - 1) + 1 := by omega
            rw [ht_eq]; simp only [revBfsLayers]
            by_cases hprev : u ∈ (revBfsLayers blk k indep I (t - 1)).1
            · exact Finset.mem_union_left _ hprev
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, w, hwR, hwe⟩)
          exact hdmin t hlt hu_in_t
      subst hteq
      obtain ⟨hNT, w, hnw, hwe, hwR, hno⟩ := hpos hdp
      have hwm : w ∈ (revBfsLayers blk k indep I m).1 :=
        hspec.2.2.2.1 (dist u - 1) (by omega) hwR
      have hdw : dist w = dist u - 1 := by
        have hwle : dist w ≤ dist u - 1 := by
          by_contra hgt
          exact (hdist_spec w hwm).2.2 (dist u - 1) (by omega) hwR
        have hwge : dist u - 1 ≤ dist w := by
          by_contra hlt
          have hu_in : u ∈ (revBfsLayers blk k indep I (dist w + 1)).1 := by
            simp only [revBfsLayers]
            by_cases hp : u ∈ (revBfsLayers blk k indep I (dist w)).1
            · exact Finset.mem_union_left _ hp
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, w, (hdist_spec w hwm).2.1, hwe⟩)
          exact hdmin (dist w + 1) (by omega) hu_in
        omega
      refine ⟨hNT, w, hwm, by rwa [hnext_eq], hwe, hdw, fun z hzm hz2 => ?_⟩
      have hzin : z ∈ (revBfsLayers blk k indep I (dist u - 2)).1 :=
        (revBfsLayers_spec blk k indep I (dist u - 2)).2.2.2.1 (dist z) (by omega)
          (hdist_spec z hzm).2.1
      exact hno z hzin (by omega)
  -- Build path by induction on d = dist u
  have hbuild : ∀ d : ℕ, ∀ u : Fin m, u ∈ (revBfsLayers blk k indep I m).1 → dist u = d →
      ∃ P : List (Fin m), P ≠ [] ∧ P.head? = some u ∧ P.length = d + 1 ∧
        (∀ i : Fin P.length, P.get i ∈ (revBfsLayers blk k indep I m).1 ∧
          dist (P.get i) = d - i.1 ∧
          (∀ hlt : i.1 + 1 < P.length,
            next (P.get i) = some (P.get ⟨i.1 + 1, hlt⟩) ∧
            exEdge blk k indep I (P.get i) (P.get ⟨i.1 + 1, hlt⟩) = true ∧
            P.get i ∉ targetSet indep I) ∧
          (i.1 + 1 = P.length →
            next (P.get i) = none ∧ P.get i ∈ targetSet indep I)) := by
    intro d
    induction d with
    | zero =>
      intro u hu hd0
      have ⟨hn0, hT0⟩ := (hstep u hu).1 hd0
      refine ⟨[u], by simp, rfl, rfl, fun i => ?_⟩
      have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2)
      have hget : [u].get i = u := by cases i with | mk v hv => simp at hv; subst hv; rfl
      rw [hget, hi0]
      exact ⟨hu, hd0, fun h => by simp at h, fun _ => ⟨hn0, hT0⟩⟩
    | succ d ih =>
      intro u hu hd
      obtain ⟨hNT, w, hwm, hnw, hwe, hdw, _⟩ := (hstep u hu).2 (by omega)
      have hdw' : dist w = d := by omega
      obtain ⟨Q, hQne, hQh, hQlen, hQspec⟩ := ih w hwm hdw'
      have hQ0 : Q.get ⟨0, List.length_pos_of_ne_nil hQne⟩ = w := by
        cases Q with
        | nil => exact (hQne rfl).elim
        | cons a tl => simp at hQh; simp [hQh]
      refine ⟨u :: Q, by simp, rfl, by simp [hQlen], fun i => ?_⟩
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero =>
          simp only [List.get_eq_getElem, List.getElem_cons_zero, Nat.sub_zero, List.length_cons]
          refine ⟨hu, hd, fun _ => ?_, fun h => by omega⟩
          simp only [Nat.zero_add, List.getElem_cons_succ]
          have h0eq : Q[0]'(by omega) = w := hQ0
          rw [h0eq]; exact ⟨hnw, hwe, hNT⟩
        | succ iv =>
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.length_cons] at hiv ⊢
          have hs := hQspec ⟨iv, by omega⟩
          simp only [List.get_eq_getElem] at hs
          refine ⟨hs.1, by have := hs.2.1; omega, fun h => ?_, fun h => hs.2.2.2 (by omega)⟩
          exact hs.2.2.1 (by omega)
  obtain ⟨P, hPne, hPh, hPlen, hPspec⟩ := hbuild (dist s) s hs rfl
  have hPlen_le : P.length ≤ m := by
    have h1 := (hdist_spec s hs).1
    have h2 : P.length = dist s + 1 := by
      have := (hPspec ⟨0, List.length_pos_of_ne_nil hPne⟩).2.1
      have h0 : P.get ⟨0, List.length_pos_of_ne_nil hPne⟩ = s := by
        cases P with
        | nil => exact (hPne rfl).elim
        | cons a tl => simp at hPh; simp [hPh]
      rw [h0] at this; omega
    -- Wait: P has distinct elements in Fin m, so P.length ≤ m!
    have hnd : P.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij; apply Fin.ext
      have hdi := (hPspec i).2.1
      have hdj := (hPspec j).2.1
      rw [hij] at hdi; omega
    calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  refine ⟨dist, P, hPne, hPh, hPlen_le, fun i => ?_⟩
  have hsi := hPspec i
  refine ⟨by have := hsi.2.1; omega, hsi.2.2.1, hsi.2.2.2, fun j hij => ?_⟩
  have hdi : dist (P.get i) = P.length - 1 - i.1 := by have := hsi.2.1; omega
  have hdj : dist (P.get j) = P.length - 1 - j.1 := by have := (hPspec j).2.1; omega
  exact ((hstep (P.get i) hsi.1).2 (by omega)).2 |> fun ⟨_, _, _, _, _, hno⟩ =>
    hno (P.get j) (hPspec j).1 (by omega)

private lemma togglePath_eq_foldl {m : ℕ} (next : Fin m → Option (Fin m)) :
    ∀ (P : List (Fin m)) (fuel : ℕ) (I : Finset (Fin m)) (hne : P ≠ []),
      P.length ≤ fuel →
      (∀ i : Fin P.length,
        (∀ hlt : i.1 + 1 < P.length, next (P.get i) = some (P.get ⟨i.1 + 1, hlt⟩)) ∧
        (i.1 + 1 = P.length → next (P.get i) = none)) →
      togglePath next fuel (P.get ⟨0, List.length_pos_of_ne_nil hne⟩) I =
        P.foldl (fun S u => if u ∈ S then S.erase u else insert u S) I
  | [], _, _, hne, _, _ => (hne rfl).elim
  | [u], fuel + 1, I, _, _, hnext => by
    have h0 : next u = none := (hnext ⟨0, by simp⟩).2 rfl
    simp only [togglePath, List.get_eq_getElem, List.getElem_cons_zero, h0, List.foldl_cons,
      List.foldl_nil]
  | u :: w :: rest, fuel + 1, I, _, hlen, hnext => by
    have h0 : next u = some w := (hnext ⟨0, by simp⟩).1 (by simp)
    have hlen' : (w :: rest).length ≤ fuel := by simp at hlen ⊢; omega
    have hrec := togglePath_eq_foldl next (w :: rest) fuel
      (if u ∈ I then I.erase u else insert u I) (by simp) hlen'
      (fun i => by
        have h := hnext ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.length_cons] at h ⊢
        exact ⟨fun hlt => h.1 (Nat.succ_lt_succ hlt), fun heq => h.2 (by omega)⟩)
    simp only [togglePath, List.get_eq_getElem, List.getElem_cons_zero, h0, List.foldl_cons]
    have hrec' : togglePath next fuel w (if u ∈ I then I.erase u else insert u I) =
        (w :: rest).foldl (fun S u => if u ∈ S then S.erase u else insert u S)
          (if u ∈ I then I.erase u else insert u I) := hrec
    rw [hrec']
    simp only [List.foldl_cons]
  | _ :: _, 0, _, _, hlen, _ => by simp at hlen

private lemma foldl_toggle_mem_I_card {m : ℕ} :
    ∀ (P : List (Fin m)) (I : Finset (Fin m)), P.Nodup →
      (P.foldl (fun S x => if x ∈ S then S.erase x else insert x S) I).card +
        (P.filter fun x => decide (x ∈ I)).length =
      I.card + (P.filter fun x => decide (x ∉ I)).length
  | [], I, _ => by simp
  | a :: P, I, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    have hrec := foldl_toggle_mem_I_card P (if a ∈ I then I.erase a else insert a I) hnd.2
    have hfilt_eq : ∀ (J : Finset (Fin m)), (∀ x ∈ P, x ∈ J ↔ x ∈ I) →
        (P.filter fun x => decide (x ∈ J)).length = (P.filter fun x => decide (x ∈ I)).length ∧
        (P.filter fun x => decide (x ∉ J)).length = (P.filter fun x => decide (x ∉ I)).length := by
      intro J hJ
      constructor
      · congr 1; exact List.filter_congr fun x hx => by simp [hJ x hx]
      · congr 1; exact List.filter_congr fun x hx => by simp [hJ x hx]
    by_cases haI : a ∈ I
    · have ⟨hf1, hf2⟩ := hfilt_eq (I.erase a) fun x hx => by
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      have hcard_e : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one haI
      have h1 : ((a :: P).filter fun x => decide (x ∈ I)).length =
          (P.filter fun x => decide (x ∈ I)).length + 1 := by simp [haI]
      have h2 : ((a :: P).filter fun x => decide (x ∉ I)).length =
          (P.filter fun x => decide (x ∉ I)).length := by simp [haI]
      rw [if_pos haI, hf1, hf2] at hrec
      rw [if_pos haI, h1, h2]
      omega
    · have ⟨hf1, hf2⟩ := hfilt_eq (insert a I) fun x hx => by
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      have hcard_i : (insert a I).card = I.card + 1 := Finset.card_insert_of_notMem haI
      simp only [haI, ↓reduceIte, List.filter_cons, decide_true, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.length_cons] at hrec ⊢
      omega

/-- Helper: pair consecutive elements `[(P[0], P[1]), (P[2], P[3]), ...]` from an odd-length list. -/
private def pairPrefix {α : Type*} : List α → List (α × α)
  | y :: x :: rest => (y, x) :: pairPrefix rest
  | _ => []

private lemma foldl_pairs_add_last {m : ℕ} :
    ∀ (r : ℕ) (P : List (Fin m)) (I : Finset (Fin m)) (hlen : P.length = 2 * r + 1),
      P.Nodup →
      (∀ i : Fin P.length, (i.1 % 2 = 0 → P.get i ∉ I) ∧ (i.1 % 2 = 1 → P.get i ∈ I)) →
      P.foldl (fun S x => if x ∈ S then S.erase x else insert x S) I =
        insert (P.get ⟨2 * r, by omega⟩)
          ((pairPrefix P).foldl (fun S p => insert p.1 (S.erase p.2)) I)
  | 0, [y], I, _, _, hpar => by
    have hy : y ∉ I := (hpar ⟨0, by simp⟩).1 rfl
    simp [pairPrefix, hy]
  | r + 1, y :: x :: rest, I, hlen, hnd, hpar => by
    have hrest_len : rest.length = 2 * r + 1 := by simp at hlen; omega
    simp only [List.nodup_cons] at hnd
    have hy : y ∉ I := (hpar ⟨0, by simp⟩).1 rfl
    have hx : x ∈ I := (hpar ⟨1, by simp⟩).2 rfl
    have hxy : y ≠ x := fun h => hnd.1 (by simp [h])
    have h1 : (if x ∈ insert y I then (insert y I).erase x else insert x (insert y I)) =
        insert y (I.erase x) := by
      have hx_in : x ∈ insert y I := Finset.mem_insert_of_mem hx
      rw [if_pos hx_in, Finset.erase_insert_of_ne hxy]
    simp only [List.foldl_cons, pairPrefix, hy, ↓reduceIte, h1]
    have hpar_rest : ∀ i : Fin rest.length,
        (i.1 % 2 = 0 → rest.get i ∉ insert y (I.erase x)) ∧
        (i.1 % 2 = 1 → rest.get i ∈ insert y (I.erase x)) := by
      intro i
      have hne_y : rest.get i ≠ y := fun h => hnd.1 (List.mem_cons_of_mem x (h ▸ List.get_mem rest i))
      have hne_x : rest.get i ≠ x := fun h => hnd.2.1 (h ▸ List.get_mem rest i)
      have h := hpar ⟨i.1 + 2, by simp⟩
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at h
      constructor
      · intro h0 hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hne_y h1
        · exact h.1 (by omega) (Finset.mem_of_mem_erase h2)
      · intro h1
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_x, h.2 (by omega)⟩)
    have hrec := foldl_pairs_add_last r rest (insert y (I.erase x)) hrest_len hnd.2.2 hpar_rest
    have hidx : (y :: x :: rest).get ⟨2 * (r + 1), by omega⟩ = rest.get ⟨2 * r, by omega⟩ := by
      change rest[2 * r]'(by omega) = rest[2 * r]'(by omega); rfl
    rw [hidx]; exact hrec
  | _ + 1, [], _, hlen, _, _ => by simp at hlen
  | _ + 1, [_], _, hlen, _, _ => by simp at hlen

private lemma pairPrefix_length {α : Type*} :
    ∀ (r : ℕ) (P : List α), P.length = 2 * r + 1 → (pairPrefix P).length = r
  | 0, [_], _ => rfl
  | r + 1, _ :: _ :: rest, hlen => by
    simp only [pairPrefix, List.length_cons]
    have := pairPrefix_length r rest (by simp at hlen; omega)
    omega
  | _ + 1, [], hlen => by simp at hlen
  | _ + 1, [_], hlen => by simp at hlen

private lemma pairPrefix_get {α : Type*} :
    ∀ (r : ℕ) (P : List α) (hlen : P.length = 2 * r + 1) (i : Fin (pairPrefix P).length),
      (pairPrefix P).get i =
        (P.get ⟨2 * i.1, by have := pairPrefix_length r P hlen; omega⟩,
         P.get ⟨2 * i.1 + 1, by have := pairPrefix_length r P hlen; omega⟩)
  | 0, [_], _, i => by
    have := i.2; simp [pairPrefix] at this
  | r + 1, y :: x :: rest, hlen, i => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => simp [pairPrefix]
      | succ iv =>
        simp only [pairPrefix, List.get_eq_getElem, List.getElem_cons_succ, List.length_cons] at hiv ⊢
        have h := pairPrefix_get r rest (by simp at hlen; omega) ⟨iv, Nat.lt_of_succ_lt_succ hiv⟩
        simpa [Nat.mul_succ, Nat.add_assoc] using h
  | _ + 1, [], hlen, _ => by simp at hlen
  | _ + 1, [_], hlen, _ => by simp at hlen

/-! ### Core augmentation & dual-certificate theorem for `edmondsStep` -/

private lemma edmondsStep_spec {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (indep : Finset (Fin m) → Bool)
    (hindep : ∀ I : Finset (Fin m), indep I = true ↔ IsLinIndep v I)
    (I : Finset (Fin m)) (hI : IsCommonIndep blk k v I) :
    match edmondsStep blk k indep I with
    | Sum.inl I' => IsCommonIndep blk k v I' ∧ I'.card = I.card + 1
    | Sum.inr U => I.card = partRank blk k U + linRank v (Finset.univ \ U) := by
  unfold edmondsStep
  rcases hbf : revBfsLayers blk k indep I m with ⟨R, next⟩
  dsimp only
  cases hfind : (List.finRange m).find? fun y => decide (y ∈ sourceSet blk k I ∧ y ∈ R) with
  | none =>
    -- Dual certificate: no source in R, so I.card = partRank R + linRank (univ \ R)
    have hR_eq : (revBfsLayers blk k indep I m).1 = R := by rw [hbf]
    have hno_src : ∀ y ∈ R, y ∉ sourceSet blk k I := by
      intro y hyR hyS
      have := List.find?_eq_none.mp hfind y (List.mem_finRange y)
      simp [hyS, hyR] at this
    have hclosed : ∀ u w : Fin m, w ∈ R → exEdge blk k indep I u w = true → u ∈ R := by
      simpa [hR_eq] using revBfsLayers_closed blk k indep I
    have hpart_eq : partRank blk k R = (I ∩ R).card := by
      unfold partRank
      have hfib : (I ∩ R).card = ∑ i : Fin l, ((I ∩ R).filter fun j => blk j = i).card :=
        Finset.card_eq_sum_card_fiberwise (s := I ∩ R) (t := Finset.univ) (f := blk)
          (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hex : ∃ y ∈ R, y ∉ I ∧ blk y = i
      · obtain ⟨y, hyR, hyI, hby⟩ := hex
        have hnotS := hno_src y hyR
        have hfull : k i ≤ (I.filter fun j => blk j = i).card := by
          by_contra hlt; push Not at hlt
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyI, hby.symm ▸ hlt⟩)
        have heq_k : (I.filter fun j => blk j = i).card = k i := le_antisymm (hI.1 i) hfull
        have hall_in_R : I.filter (fun j => blk j = i) ⊆ (I ∩ R).filter (fun j => blk j = i) := by
          intro x hx
          have ⟨hxI, hbx⟩ := Finset.mem_filter.mp hx
          have hxe : exEdge blk k indep I x y = true :=
            (exEdge_spec_I blk k indep I x y).mpr (Or.inl ⟨hxI, hyI, hbx.trans hby.symm, hby ▸ hfull⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxI, hclosed x y hyR hxe⟩, hbx⟩
        have hIR_eq : ((I ∩ R).filter fun j => blk j = i).card = k i :=
          le_antisymm ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (hI.1 i))
            (heq_k ▸ Finset.card_le_card hall_in_R)
        have hR_ge : k i ≤ (R.filter fun j => blk j = i).card :=
          hIR_eq ▸ Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
        rw [hIR_eq, min_eq_left hR_ge]
      · have hsub : R.filter (fun j => blk j = i) = (I ∩ R).filter (fun j => blk j = i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]
          refine ⟨fun ⟨hxR, hbx⟩ => ⟨⟨?_, hxR⟩, hbx⟩, fun ⟨⟨_, hxR⟩, hbx⟩ => ⟨hxR, hbx⟩⟩
          by_contra hxNI
          exact hex ⟨x, hxR, hxNI, hbx⟩
        rw [hsub]
        exact min_eq_right ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (hI.1 i))
    have hlin_eq : linRank v (Finset.univ \ R) = (I \ R).card := by
      have hspan_eq : Submodule.span K (v '' ((Finset.univ \ R : Finset (Fin m)) : Set (Fin m))) =
          Submodule.span K (v '' ((I \ R : Finset (Fin m)) : Set (Fin m))) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨y, hy, rfl⟩
          have hyNR : y ∉ R := (Finset.mem_sdiff.mp hy).2
          by_cases hyI : y ∈ I
          · exact Submodule.subset_span ⟨y, Finset.mem_sdiff.mpr ⟨hyI, hyNR⟩, rfl⟩
          · have hnotT : y ∉ targetSet indep I := fun h =>
              hyNR (hR_eq ▸ (revBfsLayers_spec blk k indep I m).1 h)
            have hni : indep (insert y I) = false := by
              cases h : indep (insert y I)
              · rfl
              · exact (hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyI, h⟩)).elim
            have hmem_span : v y ∈ Submodule.span K (v '' (I : Set (Fin m))) := by
              rw [mem_span_iff_not_insert_indep v I hI.2 y hyI, ← hindep]
              simp [hni]
            obtain ⟨c, hc⟩ := exists_rep_of_mem_span v I (v y) hmem_span
            rw [hc]
            refine Submodule.sum_mem _ fun x hx => ?_
            by_cases hcx : c x = 0
            · simp [hcx]
            · have hxi : indep (insert y (I.erase x)) = true :=
                (hindep _).mpr ((exchange_indep_iff_coeff_ne_zero v I hI.2 y x hyI hx c hc).mpr hcx)
              have hxe : exEdge blk k indep I y x = true :=
                (exEdge_spec_I blk k indep I y x).mpr (Or.inr ⟨hyI, hx, hni, hxi⟩)
              have hxNR : x ∉ R := fun hxR => hyNR (hclosed y x hxR hxe)
              exact Submodule.smul_mem _ _
                (Submodule.subset_span ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxNR⟩, rfl⟩)
        · exact Submodule.span_mono (Set.image_mono (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl))
      unfold linRank
      rw [hspan_eq]
      exact linRank_eq_card_of_indep v (I \ R) (linIndep_subset v Finset.sdiff_subset hI.2)
    have hsplit : (I ∩ R).card + (I \ R).card = I.card := Finset.card_inter_add_card_sdiff I R
    dsimp only
    rw [hpart_eq, hlin_eq, hsplit]
  | some s =>
    -- Augment along shortest path starting at s ∈ sourceSet ∩ R
    have hR_eq : (revBfsLayers blk k indep I m).1 = R := by rw [hbf]
    have hnext_eq : (revBfsLayers blk k indep I m).2 = next := by rw [hbf]
    have hpred := List.find?_some hfind
    have ⟨hsS, hsR⟩ : s ∈ sourceSet blk k I ∧ s ∈ R := by simpa using hpred
    have ⟨hsNI, hs_lt⟩ : s ∉ I ∧ (I.filter fun j => blk j = blk s).card < k (blk s) := by
      simpa [sourceSet] using hsS
    obtain ⟨dist, P, hPne, hPh, hPlen_le, hPspec⟩ :=
      extract_path blk k indep I s (hR_eq.symm ▸ hsR)
    have hP0 : P.get ⟨0, List.length_pos_of_ne_nil hPne⟩ = s := by
      cases P with
      | nil => exact (hPne rfl).elim
      | cons a tl => simp at hPh; simp [hPh]
    have hnodup : P.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      apply Fin.ext
      have hdi := (hPspec i).1
      have hdj := (hPspec j).1
      rw [hij] at hdi
      omega
    have hpar : ∀ i : Fin P.length,
        (i.1 % 2 = 0 → P.get i ∉ I) ∧ (i.1 % 2 = 1 → P.get i ∈ I) := by
      have haux : ∀ (iv : ℕ) (hiv : iv < P.length),
          (iv % 2 = 0 → P.get ⟨iv, hiv⟩ ∉ I) ∧ (iv % 2 = 1 → P.get ⟨iv, hiv⟩ ∈ I) := by
        intro iv
        induction iv with
        | zero =>
          intro hiv
          exact ⟨fun _ => hP0.symm ▸ hsNI, fun h => by omega⟩
        | succ iv ih =>
          intro hiv
          have ih' := ih (Nat.lt_of_succ_lt hiv)
          have hprev_e := ((hPspec ⟨iv, Nat.lt_of_succ_lt hiv⟩).2.1 hiv).2.1
          have hcases := (exEdge_spec_I blk k indep I _ _).mp hprev_e
          constructor
          · intro h0
            have hmem_prev : P.get ⟨iv, Nat.lt_of_succ_lt hiv⟩ ∈ I := ih'.2 (by omega)
            rcases hcases with ⟨_, hnr, _, _⟩ | ⟨hnl, _, _, _⟩
            · exact hnr
            · exact (hnl hmem_prev).elim
          · intro h1
            have hnmem_prev : P.get ⟨iv, Nat.lt_of_succ_lt hiv⟩ ∉ I := ih'.1 (by omega)
            rcases hcases with ⟨hl, _, _, _⟩ | ⟨_, hr, _, _⟩
            · exact (hnmem_prev hl).elim
            · exact hr
      intro i; exact haux i.1 i.2
    have hlast_idx : P.length - 1 < P.length := Nat.sub_lt (List.length_pos_of_ne_nil hPne) Nat.one_pos
    have hlast_T : P.get ⟨P.length - 1, hlast_idx⟩ ∈ targetSet indep I :=
      ((hPspec ⟨P.length - 1, hlast_idx⟩).2.2.1 (Nat.sub_add_cancel (List.length_pos_of_ne_nil hPne))).2
    have hlast_NI : P.get ⟨P.length - 1, hlast_idx⟩ ∉ I :=
      (Finset.mem_filter.mp hlast_T).2.1
    have hlen_odd : P.length % 2 = 1 := by
      by_contra heven
      have h1 : (P.length - 1) % 2 = 1 := by have := List.length_pos_of_ne_nil hPne; omega
      exact hlast_NI ((hpar ⟨P.length - 1, hlast_idx⟩).2 h1)
    let r := P.length / 2
    have hlen_eq : P.length = 2 * r + 1 := by omega
    let I' := P.foldl (fun S x => if x ∈ S then S.erase x else insert x S) I
    have htoggle_eq : togglePath next (m + 1) s I = I' := by
      rw [← hP0]
      exact togglePath_eq_foldl next P (m + 1) I hPne (by omega)
        (fun i => ⟨fun hlt => hnext_eq ▸ ((hPspec i).2.1 hlt).1,
                   fun heq => hnext_eq ▸ ((hPspec i).2.2.1 heq).1⟩)
    dsimp only
    rw [htoggle_eq]
    -- 1. Cardinality: I'.card = I.card + 1
    have hcard_eq : I'.card = I.card + 1 := by
      have hsum := foldl_toggle_mem_I_card P I hnodup
      have hcnt : (P.filter fun x => decide (x ∉ I)).length =
          (P.filter fun x => decide (x ∈ I)).length + 1 := by
        have haux : ∀ (t : ℕ) (Q : List (Fin m)), Q.length = 2 * t + 1 →
            (∀ i : Fin Q.length, (i.1 % 2 = 0 → Q.get i ∉ I) ∧ (i.1 % 2 = 1 → Q.get i ∈ I)) →
            (Q.filter fun x => decide (x ∉ I)).length =
              (Q.filter fun x => decide (x ∈ I)).length + 1 := by
          intro t
          induction t with
          | zero =>
            intro Q hQl hQp
            cases Q with
            | nil => simp at hQl
            | cons a tl =>
              have htl_len : tl.length = 0 := Nat.succ.inj hQl
              have htl : tl = [] := List.eq_nil_of_length_eq_zero htl_len
              subst htl
              have ha : a ∉ I := (hQp ⟨0, by simp⟩).1 rfl
              simp [ha]
          | succ t iht =>
            intro Q hQl hQp
            cases Q with
            | nil => simp at hQl
            | cons a rest =>
              cases rest with
              | nil => simp at hQl
              | cons b tl =>
                have ha : a ∉ I := (hQp ⟨0, by simp⟩).1 rfl
                have hb : b ∈ I := (hQp ⟨1, by simp⟩).2 rfl
                have htl_len : tl.length = 2 * t + 1 := by
                  simp only [List.length_cons] at hQl; omega
                have hrec := iht tl htl_len (fun i => by
                  have h := hQp ⟨i.1 + 2, by simp only [List.length_cons]; exact Nat.add_lt_add_right i.2 2⟩
                  simp only [List.get_eq_getElem, List.getElem_cons_succ] at h
                  exact ⟨fun h0 => h.1 (by omega), fun h1 => h.2 (by omega)⟩)
                have h1 : ((a :: b :: tl).filter fun x => decide (x ∉ I)).length =
                    (tl.filter fun x => decide (x ∉ I)).length + 1 := by simp [ha, hb]
                have h2 : ((a :: b :: tl).filter fun x => decide (x ∈ I)).length =
                    (tl.filter fun x => decide (x ∈ I)).length + 1 := by simp [ha, hb]
                rw [h1, h2, hrec]
        exact haux r P hlen_eq hpar
      change I'.card + _ = _ at hsum
      omega
    -- 2. Partition independence
    have hpart_I' : IsPartIndep blk k I' := by
      intro i
      have hcnt_part : ∀ (t : ℕ) (Q : List (Fin m)) (hQl : Q.length = 2 * t + 1),
          (∀ j : Fin Q.length, (j.1 % 2 = 0 → Q.get j ∉ I) ∧ (j.1 % 2 = 1 → Q.get j ∈ I)) →
          (∀ j : Fin Q.length, j.1 % 2 = 1 → ∀ hlt : j.1 + 1 < Q.length,
            blk (Q.get j) = blk (Q.get ⟨j.1 + 1, hlt⟩)) →
          (Q.filter fun x => decide (x ∉ I ∧ blk x = i)).length =
            (Q.filter fun x => decide (x ∈ I ∧ blk x = i)).length +
              if blk (Q.get ⟨0, by omega⟩) = i then 1 else 0 := by
        intro t
        induction t with
        | zero =>
          intro Q hQl hQp _
          cases Q with
          | nil => simp at hQl
          | cons a tl =>
            have htl_len : tl.length = 0 := Nat.succ.inj hQl
            have htl : tl = [] := List.eq_nil_of_length_eq_zero htl_len
            subst htl
            have ha : a ∉ I := (hQp ⟨0, by simp⟩).1 rfl
            by_cases hbi : blk a = i <;> simp [ha, hbi]
        | succ t iht =>
          intro Q hQl hQp hQb
          cases Q with
          | nil => simp at hQl
          | cons a rest =>
            cases rest with
            | nil => simp at hQl
            | cons b tl =>
              cases tl with
              | nil => simp at hQl
              | cons c tl' =>
                have ha : a ∉ I := (hQp ⟨0, by simp⟩).1 rfl
                have hb : b ∈ I := (hQp ⟨1, by simp⟩).2 rfl
                have hc : c ∉ I := (hQp ⟨2, by simp⟩).1 (by simp)
                have hbc : blk b = blk c := hQb ⟨1, by simp⟩ rfl (by simp)
                have hrest_len : (c :: tl').length = 2 * t + 1 := by
                  simp only [List.length_cons] at hQl ⊢; omega
                have hrec := iht (c :: tl') hrest_len
                  (fun j => by
                    have h := hQp ⟨j.1 + 2, by simp only [List.length_cons] at j ⊢; omega⟩
                    simp only [List.get_eq_getElem, List.getElem_cons_succ] at h
                    exact ⟨fun h0 => h.1 (by omega), fun h1 => h.2 (by omega)⟩)
                  (fun j h1 hlt => by
                    have h := hQb ⟨j.1 + 2, by simp only [List.length_cons]; exact Nat.add_lt_add_right j.2 2⟩
                      (by dsimp only; omega) (by simp only [List.length_cons] at hlt ⊢; exact Nat.add_lt_add_right hlt 2)
                    simpa only [List.get_eq_getElem, List.getElem_cons_succ] using h)
                simp only [List.get_eq_getElem, List.getElem_cons_zero] at hrec ⊢
                by_cases hba : blk a = i <;> by_cases hbb : blk b = i <;>
                  simp only [List.filter_cons, ha, hb, hc, hba, hbb, ← hbc,
                    not_false_eq_true, not_true_eq_false, true_and, false_and,
                    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                    List.length_cons] at hrec ⊢ <;> omega
      have hQb : ∀ j : Fin P.length, j.1 % 2 = 1 → ∀ hlt : j.1 + 1 < P.length,
          blk (P.get j) = blk (P.get ⟨j.1 + 1, hlt⟩) := by
        intro j h1 hlt
        have he := ((hPspec j).2.1 hlt).2.1
        have hmem_j : P.get j ∈ I := (hpar j).2 h1
        rcases (exEdge_spec_I blk k indep I _ _).mp he with ⟨_, _, hblk, _⟩ | ⟨hn, _, _, _⟩
        · exact hblk
        · exact (hn hmem_j).elim
      have hdiff := hcnt_part r P hlen_eq hpar hQb
      have hP0' : P.get ⟨0, by omega⟩ = s := hP0
      rw [hP0'] at hdiff
      -- Relate filtered cardinality of I' to I plus diff
      have hfilter_card : ∀ (Q : List (Fin m)) (J : Finset (Fin m)), Q.Nodup →
          ((Q.foldl (fun S x => if x ∈ S then S.erase x else insert x S) J).filter fun x => blk x = i).card +
            (Q.filter fun x => decide (x ∈ J ∧ blk x = i)).length =
          (J.filter fun x => blk x = i).card +
            (Q.filter fun x => decide (x ∉ J ∧ blk x = i)).length := by
        intro Q
        induction Q with
        | nil => intro J _; simp
        | cons a tl ih =>
          intro J hnd
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons]
          have hrec := ih (if a ∈ J then J.erase a else insert a J) hnd.2
          have hfc : ∀ (J' : Finset (Fin m)), (∀ x ∈ tl, x ∈ J' ↔ x ∈ J) →
              (tl.filter fun x => decide (x ∈ J' ∧ blk x = i)).length =
                (tl.filter fun x => decide (x ∈ J ∧ blk x = i)).length ∧
              (tl.filter fun x => decide (x ∉ J' ∧ blk x = i)).length =
                (tl.filter fun x => decide (x ∉ J ∧ blk x = i)).length := by
            intro J' hJ'
            exact ⟨congrArg List.length (List.filter_congr fun x hx => by simp [hJ' x hx]),
                   congrArg List.length (List.filter_congr fun x hx => by simp [hJ' x hx])⟩
          by_cases haJ : a ∈ J
          · have ⟨hf1, hf2⟩ := hfc (J.erase a) fun x hx => by simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
            by_cases hba : blk a = i
            · have hc : ((J.erase a).filter fun x => blk x = i).card + 1 =
                  (J.filter fun x => blk x = i).card := by
                rw [Finset.filter_erase]
                exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haJ, hba⟩)
              simp only [haJ, hba, ↓reduceIte, List.filter_cons, not_true_eq_false,
                true_and, false_and, decide_true, decide_false, Bool.false_eq_true,
                List.length_cons] at hrec ⊢
              omega
            · have hc : ((J.erase a).filter fun x => blk x = i) =
                  (J.filter fun x => blk x = i) := by
                rw [Finset.filter_erase]; exact Finset.erase_eq_of_notMem (by simp [hba])
              simp only [haJ, hba, ↓reduceIte, List.filter_cons, not_true_eq_false,
                and_false, decide_false, Bool.false_eq_true] at hrec ⊢
              rw [hc] at hrec; omega
          · have ⟨hf1, hf2⟩ := hfc (insert a J) fun x hx => by simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
            by_cases hba : blk a = i
            · have hc : ((insert a J).filter fun x => blk x = i).card =
                  (J.filter fun x => blk x = i).card + 1 := by
                rw [Finset.filter_insert, if_pos hba]
                exact Finset.card_insert_of_notMem (by simp [haJ])
              simp only [haJ, hba, ↓reduceIte, List.filter_cons, not_false_eq_true,
                true_and, false_and, decide_true, decide_false, Bool.false_eq_true,
                List.length_cons] at hrec ⊢
              omega
            · have hc : ((insert a J).filter fun x => blk x = i) =
                  (J.filter fun x => blk x = i) := by
                rw [Finset.filter_insert, if_neg hba]
              simp only [haJ, hba, ↓reduceIte, List.filter_cons, not_false_eq_true,
                and_false, decide_false, Bool.false_eq_true] at hrec ⊢
              rw [hc] at hrec; omega
      have hfc := hfilter_card P I hnodup
      have hIi := hI.1 i
      change (I'.filter fun x => blk x = i).card + _ = _ at hfc
      by_cases hbs : blk s = i
      · subst hbs; rw [if_pos rfl] at hdiff; omega
      · rw [if_neg hbs] at hdiff; omega
    -- 3. Linear independence via chord-free exchange
    have hlin_I' : IsLinIndep v I' := by
      let L := pairPrefix P
      have hLlen : L.length = r := pairPrefix_length r P hlen_eq
      have hLget : ∀ i : Fin L.length,
          L.get i = (P.get ⟨2 * i.1, by have := i.2; omega⟩, P.get ⟨2 * i.1 + 1, by have := i.2; omega⟩) :=
        pairPrefix_get r P hlen_eq
      have hI'_eq : I' = insert (P.get ⟨2 * r, by omega⟩)
          (L.foldl (fun S p => insert p.1 (S.erase p.2)) I) :=
        foldl_pairs_add_last r P I hlen_eq hnodup hpar
      have hnd_L1 : (L.map Prod.fst).Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have hi_lt : 2 * i.1 < P.length := by have := i.2; simp only [List.length_map] at this; omega
        have hj_lt : 2 * j.1 < P.length := by have := j.2; simp only [List.length_map] at this; omega
        have hiL : i.1 < L.length := by simpa using i.2
        have hjL : j.1 < L.length := by simpa using j.2
        have h1 : ((L.map Prod.fst).get i) = P.get ⟨2 * i.1, hi_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_map]
          have := hLget ⟨i.1, hiL⟩; exact congrArg Prod.fst this
        have h2 : ((L.map Prod.fst).get j) = P.get ⟨2 * j.1, hj_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_map]
          have := hLget ⟨j.1, hjL⟩; exact congrArg Prod.fst this
        have hfin : (⟨2 * i.1, hi_lt⟩ : Fin P.length) = ⟨2 * j.1, hj_lt⟩ :=
          (List.nodup_iff_injective_get.mp hnodup) (h1.symm.trans (hij.trans h2))
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
      have hnd_L2 : (L.map Prod.snd).Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have hi_lt : 2 * i.1 + 1 < P.length := by have := i.2; simp only [List.length_map] at this; omega
        have hj_lt : 2 * j.1 + 1 < P.length := by have := j.2; simp only [List.length_map] at this; omega
        have hiL : i.1 < L.length := by simpa using i.2
        have hjL : j.1 < L.length := by simpa using j.2
        have h1 : ((L.map Prod.snd).get i) = P.get ⟨2 * i.1 + 1, hi_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_map]
          have := hLget ⟨i.1, hiL⟩; exact congrArg Prod.snd this
        have h2 : ((L.map Prod.snd).get j) = P.get ⟨2 * j.1 + 1, hj_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_map]
          have := hLget ⟨j.1, hjL⟩; exact congrArg Prod.snd this
        have hfin : (⟨2 * i.1 + 1, hi_lt⟩ : Fin P.length) = ⟨2 * j.1 + 1, hj_lt⟩ :=
          (List.nodup_iff_injective_get.mp hnodup) (h1.symm.trans (hij.trans h2))
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
      have hmem_L : ∀ p ∈ L, p.1 ∉ I ∧ p.2 ∈ I ∧ v p.1 ∈ Submodule.span K (v '' (I : Set (Fin m))) := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        have hi : i.1 < r := hLlen ▸ i.2
        rw [hLget i]
        dsimp only
        have h2i_lt : 2 * i.1 < P.length := by omega
        have h2i1_lt : 2 * i.1 + 1 < P.length := by omega
        have h1 : P.get ⟨2 * i.1, h2i_lt⟩ ∉ I := (hpar ⟨2 * i.1, h2i_lt⟩).1 (by dsimp only; omega)
        have h2 : P.get ⟨2 * i.1 + 1, h2i1_lt⟩ ∈ I := (hpar ⟨2 * i.1 + 1, h2i1_lt⟩).2 (by dsimp only; omega)
        have hNT : P.get ⟨2 * i.1, h2i_lt⟩ ∉ targetSet indep I :=
          ((hPspec ⟨2 * i.1, h2i_lt⟩).2.1 (by dsimp only; omega)).2.2
        have hni : indep (insert (P.get ⟨2 * i.1, h2i_lt⟩) I) = false := by
          cases h : indep (insert (P.get ⟨2 * i.1, h2i_lt⟩) I)
          · rfl
          · exact (hNT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h⟩)).elim
        refine ⟨h1, h2, ?_⟩
        rw [mem_span_iff_not_insert_indep v I hI.2 _ h1, ← hindep, hni]; decide
      have hcf_L : ∀ (i j : Fin L.length), i.1 ≤ j.1 →
          ∀ c : Fin m → K, v (L.get i).1 = ∑ z ∈ I, c z • v z →
            if i.1 = j.1 then c (L.get j).2 ≠ 0 else c (L.get j).2 = 0 := by
        intro i j hij c hc
        have hi : i.1 < r := hLlen ▸ i.2
        have hj : j.1 < r := hLlen ▸ j.2
        rw [hLget i] at hc
        rw [hLget j]
        dsimp only at hc ⊢
        have h2i_lt : 2 * i.1 < P.length := by omega
        have h2i1_lt : 2 * i.1 + 1 < P.length := by omega
        have h2j1_lt : 2 * j.1 + 1 < P.length := by omega
        have hyNI : P.get ⟨2 * i.1, h2i_lt⟩ ∉ I := (hpar ⟨2 * i.1, h2i_lt⟩).1 (by dsimp only; omega)
        have hxI : P.get ⟨2 * j.1 + 1, h2j1_lt⟩ ∈ I := (hpar ⟨2 * j.1 + 1, h2j1_lt⟩).2 (by dsimp only; omega)
        by_cases heq : i.1 = j.1
        · rw [if_pos heq]
          have hfin_eq : (⟨2 * j.1 + 1, h2j1_lt⟩ : Fin P.length) = ⟨2 * i.1 + 1, h2i1_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin_eq]
          have he := ((hPspec ⟨2 * i.1, h2i_lt⟩).2.1 (by dsimp only; omega)).2.1
          rcases (exEdge_spec_I blk k indep I _ _).mp he with ⟨hl, _, _, _⟩ | ⟨_, _, _, hxi⟩
          · exact (hyNI hl).elim
          · exact (exchange_indep_iff_coeff_ne_zero v I hI.2 _ _ hyNI (by rwa [← hfin_eq]) c hc).mp
              ((hindep _).mp hxi)
        · rw [if_neg heq]
          have hno := (hPspec ⟨2 * i.1, h2i_lt⟩).2.2.2 ⟨2 * j.1 + 1, h2j1_lt⟩ (by dsimp only; omega)
          by_contra hcx
          have hNT : P.get ⟨2 * i.1, h2i_lt⟩ ∉ targetSet indep I :=
            ((hPspec ⟨2 * i.1, h2i_lt⟩).2.1 (by dsimp only; omega)).2.2
          have hni : indep (insert (P.get ⟨2 * i.1, h2i_lt⟩) I) = false := by
            cases h : indep (insert (P.get ⟨2 * i.1, h2i_lt⟩) I)
            · rfl
            · exact (hNT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyNI, h⟩)).elim
          have hxi : indep (insert (P.get ⟨2 * i.1, h2i_lt⟩) (I.erase (P.get ⟨2 * j.1 + 1, h2j1_lt⟩))) = true :=
            (hindep _).mpr ((exchange_indep_iff_coeff_ne_zero v I hI.2 _ _ hyNI hxI c hc).mpr hcx)
          have he : exEdge blk k indep I (P.get ⟨2 * i.1, h2i_lt⟩) (P.get ⟨2 * j.1 + 1, h2j1_lt⟩) = true :=
            (exEdge_spec_I blk k indep I _ _).mpr (Or.inr ⟨hyNI, hxI, hni, hxi⟩)
          simp only [List.get_eq_getElem] at he hno
          rw [he] at hno; cases hno
      have ⟨hIr_ind, hIr_span⟩ := chord_free_exchange v L I hI.2 hnd_L1 hnd_L2 hmem_L hcf_L
      set Ir := L.foldl (fun S p => insert p.1 (S.erase p.2)) I
      have hlast_eq : P.get ⟨2 * r, by omega⟩ = P.get ⟨P.length - 1, hlast_idx⟩ :=
        congrArg P.get (Fin.ext (by dsimp only; omega))
      have hlast_not_Ir : P.get ⟨2 * r, by omega⟩ ∉ Ir := by
        intro hmem
        have hmem_I' : P.get ⟨2 * r, by omega⟩ ∈ Ir := hmem
        have hnot_mem : ∀ (Q : List (Fin m × Fin m)) (S : Finset (Fin m)),
            (∀ p ∈ Q, p.1 ≠ P.get ⟨2 * r, by omega⟩) →
            P.get ⟨2 * r, by omega⟩ ∉ S →
            P.get ⟨2 * r, by omega⟩ ∉ Q.foldl (fun T p => insert p.1 (T.erase p.2)) S := by
          intro Q
          induction Q with
          | nil => intro S _ h; exact h
          | cons p tl ih =>
            intro S hne hS
            refine ih _ (fun q hq => hne q (List.mem_cons_of_mem p hq)) ?_
            intro h
            rcases Finset.mem_insert.mp h with heq | her
            · exact hne p (List.mem_cons_self ..) heq.symm
            · exact hS (Finset.mem_of_mem_erase her)
        apply hnot_mem L I _ (hlast_eq ▸ hlast_NI) hmem_I'
        intro p hp heq
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        have hi : i.1 < r := hLlen ▸ i.2
        rw [hLget i] at heq
        dsimp only at heq
        have hfin := (List.nodup_iff_injective_get.mp hnodup) heq
        have := congrArg Fin.val hfin; dsimp only at this; omega
      have hlast_nspan : v (P.get ⟨2 * r, by omega⟩) ∉
          Submodule.span K (v '' (Ir : Set (Fin m))) := by
        have hlast_mem : P.get ⟨2 * r, by omega⟩ ∉ I := hlast_eq ▸ hlast_NI
        rw [hIr_span, mem_span_iff_not_insert_indep v I hI.2 _ hlast_mem, ← hindep, hlast_eq]
        have hti : indep (insert (P.get ⟨P.length - 1, hlast_idx⟩) I) = true :=
          (Finset.mem_filter.mp hlast_T).2.2
        rw [hti]; decide
      rw [hI'_eq]
      by_contra hnot
      exact hlast_nspan ((mem_span_iff_not_insert_indep v Ir hIr_ind _ hlast_not_Ir).mpr hnot)
    exact ⟨⟨hpart_I', hlin_I'⟩, hcard_eq⟩

/-! ### Termination & optimality of `edmondsLoop` / `edmondsRun` -/

private lemma edmondsLoop_spec {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (indep : Finset (Fin m) → Bool)
    (hindep : ∀ I : Finset (Fin m), indep I = true ↔ IsLinIndep v I) :
    ∀ (fuel : ℕ) (I : Finset (Fin m)),
      IsCommonIndep blk k v I →
      I.card + fuel ≥ min m n + 1 →
      let res := edmondsLoop blk k indep fuel I
      IsCommonIndep blk k v res.1 ∧
      res.1.card = partRank blk k res.2 + linRank v (Finset.univ \ res.2)
  | 0, I, hI, hfuel => by
    have h1 : I.card ≤ m := by simpa using Finset.card_le_univ I
    have h2 : I.card ≤ n := linIndep_card_le v I hI.2
    omega
  | fuel + 1, I, hI, hfuel => by
    have hstep := edmondsStep_spec blk k v indep hindep I hI
    unfold edmondsLoop
    cases hs : edmondsStep blk k indep I with
    | inl I' =>
      rw [hs] at hstep
      exact edmondsLoop_spec blk k v indep hindep fuel I' hstep.1 (by omega)
    | inr U =>
      rw [hs] at hstep
      exact ⟨hI, hstep⟩

private lemma edmondsRun_spec {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (indep : Finset (Fin m) → Bool)
    (hindep : ∀ I : Finset (Fin m), indep I = true ↔ IsLinIndep v I) :
    let res := edmondsRun n blk k indep
    IsCommonIndep blk k v res.1 ∧
    res.1.card = partRank blk k res.2 + linRank v (Finset.univ \ res.2) ∧
    (∀ J : Finset (Fin m), IsCommonIndep blk k v J → J.card ≤ res.1.card) := by
  have hempty : IsCommonIndep blk k v ∅ :=
    ⟨fun i => by simp, linearIndependent_empty_type⟩
  have ⟨hc, heq⟩ := edmondsLoop_spec blk k v indep hindep (min m n + 1) ∅ hempty (by simp)
  refine ⟨hc, heq, fun J hJ => ?_⟩
  change J.card ≤ (edmondsLoop blk k indep (min m n + 1) ∅).1.card
  rw [heq]
  exact weak_duality blk k v J (edmondsLoop blk k indep (min m n + 1) ∅).2 hJ

/-! ### Row-selection and `Matrix.rank` characterizations -/

private lemma row_selection_iff {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (hk : ∀ i : Fin l, k i ≤ (Finset.univ.filter fun j => blk j = i).card) :
    (∃ S : Fin l → Finset (Fin m),
        (∀ i : Fin l, S i ⊆ Finset.univ.filter (fun j => blk j = i) ∧ (S i).card = k i) ∧
        Submodule.span K (v '' (⋃ i : Fin l, (S i : Set (Fin m)))) = ⊤) ↔
      ∀ U : Finset (Fin m), n ≤ partRank blk k U + linRank v (Finset.univ \ U) := by
  classical
  constructor
  · rintro ⟨S, hS, hspan⟩ U
    let W : Finset (Fin m) := Finset.univ.biUnion S
    have hW_set : (W : Set (Fin m)) = ⋃ i : Fin l, (S i : Set (Fin m)) := by
      ext x; simp [W]
    have hW_part : IsPartIndep blk k W := by
      intro i
      have hsub : W.filter (fun j => blk j = i) ⊆ S i := by
        intro j hj
        have ⟨hjW, hbj⟩ := Finset.mem_filter.mp hj
        obtain ⟨i', _, hji'⟩ := Finset.mem_biUnion.mp hjW
        have hbi' : blk j = i' := (Finset.mem_filter.mp ((hS i').1 hji')).2
        have : i' = i := hbi'.symm.trans hbj
        subst this; exact hji'
      exact (Finset.card_le_card hsub).trans (hS i).2.le
    obtain ⟨B, hBW, hspanB, hindB⟩ :=
      exists_linearIndependent K (v '' (W : Set (Fin m)))
    -- Pick one preimage in W for each b ∈ B
    let pick : B → Fin m := fun b => Classical.choose (hBW b.2)
    have hpick_mem : ∀ b : B, pick b ∈ W := fun b => (Classical.choose_spec (hBW b.2)).1
    have hpick_val : ∀ b : B, v (pick b) = b.1 := fun b => (Classical.choose_spec (hBW b.2)).2
    have hpick_inj : Function.Injective pick := fun a b hab =>
      Subtype.ext (by rw [← hpick_val a, ← hpick_val b, hab])
    have : Fintype B := by
      have : Finite B := Finite.of_injective pick hpick_inj
      exact Fintype.ofFinite B
    let I : Finset (Fin m) := Finset.univ.image pick
    have hIW : I ⊆ W := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact hpick_mem b
    have hI_ind : IsLinIndep v I := by
      unfold IsLinIndep
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsumB : ∑ b : B, g ⟨pick b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩ • b.1 = 0 := by
        rw [← hg]
        refine Finset.sum_bij (fun b _ => ⟨pick b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => hpick_inj (congrArg Subtype.val h))
          (fun x _ => by
            obtain ⟨b, _, hbx⟩ := Finset.mem_image.mp x.2
            exact ⟨b, Finset.mem_univ _, Subtype.ext hbx⟩)
          (fun b _ => by simp [hpick_val b])
      have hall := Fintype.linearIndependent_iff.mp hindB _ hsumB
      intro x
      obtain ⟨b, _, hbx⟩ := Finset.mem_image.mp x.2
      have hxeq : x = ⟨pick b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hbx.symm
      rw [hxeq]; exact hall b
    have hI_span : Submodule.span K (v '' (I : Set (Fin m))) = ⊤ := by
      have h1 : v '' (I : Set (Fin m)) = B := by
        ext w; constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
          rw [hpick_val b]; exact b.2
        · intro hw
          exact ⟨pick ⟨w, hw⟩, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩, hpick_val ⟨w, hw⟩⟩
      rw [h1, hspanB, hW_set, hspan]
    have hI_card : I.card = n := by
      have := linRank_eq_card_of_indep v I hI_ind
      unfold linRank at this
      rw [hI_span, finrank_top, Module.finrank_fin_fun] at this
      exact this.symm
    have hI_part : IsPartIndep blk k I := fun i =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hIW)).trans (hW_part i)
    exact le_trans (le_of_eq hI_card.symm) (weak_duality blk k v I U ⟨hI_part, hI_ind⟩)
  · intro hU
    let res := edmondsRun n blk k (fun I => decide (IsLinIndep v I))
    have ⟨hc, heq, _⟩ := edmondsRun_spec blk k v (fun I => decide (IsLinIndep v I))
      (fun I => by simp)
    have hge : n ≤ res.1.card := by rw [heq]; exact hU res.2
    have hle : res.1.card ≤ n := linIndep_card_le v res.1 hc.2
    have hcard : res.1.card = n := le_antisymm hle hge
    have hspan_I : Submodule.span K (v '' (res.1 : Set (Fin m))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact (linRank_eq_card_of_indep v res.1 hc.2).trans hcard
    have hext : ∀ i : Fin l, ∃ Si : Finset (Fin m),
        res.1.filter (fun j => blk j = i) ⊆ Si ∧
        Si ⊆ Finset.univ.filter (fun j => blk j = i) ∧
        Si.card = k i := fun i =>
      Finset.exists_subsuperset_card_eq
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (hc.1 i) (hk i)
    refine ⟨fun i => Classical.choose (hext i), fun i => ?_, ?_⟩
    · have h := Classical.choose_spec (hext i)
      exact ⟨h.2.1, h.2.2⟩
    · apply top_unique
      rw [← hspan_I]
      refine Submodule.span_mono (Set.image_mono ?_)
      intro j hj
      exact Set.mem_iUnion.mpr ⟨blk j, (Classical.choose_spec (hext (blk j))).1
        (Finset.mem_filter.mpr ⟨hj, rfl⟩)⟩

private lemma matrix_row_selection_iff {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (A : Matrix (Fin m) (Fin n) K)
    (hk : ∀ i : Fin l, k i ≤ (Finset.univ.filter fun j => blk j = i).card) :
    (∃ S : Finset (Fin m),
        (∀ i : Fin l, (S.filter fun j => blk j = i).card = k i) ∧
        (A.submatrix (fun r : S => r.1) id).rank = n) ↔
      ∀ U : Finset (Fin m), n ≤ partRank blk k U + linRank A (Finset.univ \ U) := by
  have hrank_eq : ∀ S : Finset (Fin m),
      (A.submatrix (fun r : S => r.1) id).rank = linRank A S := by
    intro S
    let M : Matrix S (Fin n) K := A.submatrix (fun r : S => r.1) id
    change M.rank = _
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.range_mulVecLin]
    unfold linRank
    have hset : Set.range M.transpose.col = A '' (S : Set (Fin m)) := by
      ext w
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r.1, r.2, by funext j; simp [M]⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by funext j; simp [M]⟩
    exact congrArg (fun T : Submodule K (Fin n → K) => Module.finrank K T)
      (congrArg (Submodule.span K) hset)
  rw [← row_selection_iff blk k A hk]
  constructor
  · rintro ⟨S, hS, hrank⟩
    refine ⟨fun i => S.filter fun j => blk j = i, fun i => ⟨?_, hS i⟩, ?_⟩
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · have hun : (⋃ i : Fin l, ((S.filter fun j => blk j = i) : Set (Fin m))) = (S : Set (Fin m)) := by
        ext j; simp
      rw [hun]
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact (hrank_eq S).symm.trans hrank
  · rintro ⟨S, hS, hspan⟩
    let W : Finset (Fin m) := Finset.univ.biUnion S
    refine ⟨W, fun i => ?_, ?_⟩
    · have heq : W.filter (fun j => blk j = i) = S i := by
        ext j; constructor
        · intro hj
          have ⟨hjW, hbj⟩ := Finset.mem_filter.mp hj
          obtain ⟨i', _, hji'⟩ := Finset.mem_biUnion.mp hjW
          have hbi' := (Finset.mem_filter.mp ((hS i').1 hji')).2
          have : i' = i := hbi'.symm.trans hbj
          subst this; exact hji'
        · intro hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩,
            (Finset.mem_filter.mp ((hS i).1 hj)).2⟩
      rw [heq]; exact (hS i).2
    · rw [hrank_eq W]
      unfold linRank
      have hun : (W : Set (Fin m)) = ⋃ i : Fin l, (S i : Set (Fin m)) := by ext j; simp [W]
      rw [hun, hspan, finrank_top, Module.finrank_fin_fun]

private lemma parent_extension (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (B S : I → Finset V) (k : I → ℕ)
    (h : ∀ i, S i ⊆ B i ∧ (S i).card ≤ k i ∧ k i ≤ (B i).card) :
    ∃ T : I → Finset V,
      (∀ i, S i ⊆ T i ∧ T i ⊆ B i ∧ (T i).card = k i) ∧
      Submodule.span K (⋃ i, (S i : Set V)) ≤ Submodule.span K (⋃ i, (T i : Set V)) := by
  have hext : ∀ i, ∃ Ti, S i ⊆ Ti ∧ Ti ⊆ B i ∧ Ti.card = k i := fun i =>
    Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  refine ⟨fun i => Classical.choose (hext i), fun i => Classical.choose_spec (hext i), ?_⟩
  refine Submodule.span_mono ?_
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, (Classical.choose_spec (hext i)).1 hi⟩

end OMA.P_mo_64058_c2

theorem OMA.solution : type_of% @OMA.S_mo_64058_c2.main :=
  ⟨fun K _ m n l blk k v =>
    ⟨fun I hI U => OMA.P_mo_64058_c2.weak_duality blk k v I U hI, by
      classical
      have ⟨hc, heq, _⟩ := OMA.P_mo_64058_c2.edmondsRun_spec blk k v
        (fun I => decide (OMA.S_mo_64058_c2.IsLinIndep v I)) (fun _ => by simp)
      exact ⟨_, _, hc, heq⟩⟩,
   fun _ _ _ _ _ blk k v hk => OMA.P_mo_64058_c2.row_selection_iff blk k v hk,
   fun _ _ _ _ _ blk k A hk => OMA.P_mo_64058_c2.matrix_row_selection_iff blk k A hk,
   fun _ _ _ _ _ blk k v indep hindep => OMA.P_mo_64058_c2.edmondsRun_spec blk k v indep hindep,
   fun K V I _ _ _ _ B S k h => OMA.P_mo_64058_c2.parent_extension K V I B S k h⟩
