import OMAStatements.S_mo_223548_c2

namespace OMA.P_mo_223548_c2

open OMA.S_mo_223548_c2

/-! ### Common sorting and initial-segment helpers -/

private lemma card_fin_filter_lt (r k : ℕ) :
    (Finset.univ.filter fun i : Fin r => i.val < k).card = min k r := by
  have hbij : (Finset.univ.filter fun i : Fin r => i.val < k).card = (Finset.range (min k r)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range, lt_min_iff]
      exact ⟨hi, i.isLt⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro a ha
      simp only [Finset.mem_range, lt_min_iff] at ha
      exact ⟨⟨a, ha.2⟩, by simp [ha.1], rfl⟩
  rw [hbij, Finset.card_range]

private lemma eq_filter_lt_of_downward {r : ℕ} (S : Finset (Fin r))
    (hdown : ∀ i j : Fin r, i ≤ j → j ∈ S → i ∈ S) :
    S = Finset.univ.filter fun i : Fin r => i.val < S.card := by
  have hsub : S ⊆ Finset.univ.filter fun i : Fin r => i.val < S.card := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : (Finset.univ.filter fun j : Fin r => j.val < i.val + 1).card ≤ S.card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown j i (by exact Nat.lt_succ_iff.mp hj) hi
    rw [card_fin_filter_lt] at hle
    have hmin : min (i.val + 1) r = i.val + 1 := Nat.min_eq_left i.isLt
    omega
  have hcard : (Finset.univ.filter fun i : Fin r => i.val < S.card).card ≤ S.card := by
    rw [card_fin_filter_lt]
    exact Nat.min_le_left _ _
  exact Finset.eq_of_subset_of_card_le hsub hcard

private lemma card_filter_range_of_downward {r : ℕ} (S : Finset (Fin r))
    (hdown : ∀ i j : Fin r, i ≤ j → j ∈ S → i ∈ S) (k : ℕ) :
    (S.filter fun i => i.val ∈ Finset.range k).card = min k S.card := by
  have hS := eq_filter_lt_of_downward S hdown
  have heq : S.filter (fun i => i.val ∈ Finset.range k) =
      Finset.univ.filter fun i : Fin r => i.val < min k S.card := by
    ext i
    conv_lhs => rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, lt_min_iff]
    tauto
  rw [heq, card_fin_filter_lt]
  have hle : S.card ≤ r := by
    simpa using Finset.card_le_univ S
  omega

private lemma sum_le_sum_range_antitone {m : ℕ} (g : Fin m → ℕ) (hg : Antitone g)
    (J : Finset (Fin m)) (k : ℕ) (hJk : J.card ≤ k) :
    ∑ j ∈ J, g j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ∈ Finset.range k), g j := by
  set R : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val ∈ Finset.range k
  by_cases hkm : k < m
  · have hRcard : R.card = k := by
      have : R = Finset.univ.filter fun j : Fin m => j.val < k := by
        ext j; simp [R]
      rw [this, card_fin_filter_lt, Nat.min_eq_left hkm.le]
    let p : Fin m := ⟨k, hkm⟩
    have hsplitJ : ∑ j ∈ J, g j = ∑ j ∈ J ∩ R, g j + ∑ j ∈ J \ R, g j := by
      have hd : Disjoint (J ∩ R) (J \ R) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      rw [← Finset.sum_union hd]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsplitR : ∑ j ∈ R, g j = ∑ j ∈ J ∩ R, g j + ∑ j ∈ R \ J, g j := by
      have hd : Disjoint (R ∩ J) (R \ J) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      rw [Finset.inter_comm, ← Finset.sum_union hd]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hJR : ∑ j ∈ J \ R, g j ≤ (J \ R).card * g p := by
      calc ∑ j ∈ J \ R, g j
          ≤ ∑ _j ∈ J \ R, g p := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [Finset.mem_sdiff, R, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range, not_lt] at hj
            exact hg hj.2
        _ = (J \ R).card * g p := by simp
    have hRJ : (R \ J).card * g p ≤ ∑ j ∈ R \ J, g j := by
      calc (R \ J).card * g p
          = ∑ _j ∈ R \ J, g p := by simp
        _ ≤ ∑ j ∈ R \ J, g j := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [Finset.mem_sdiff, R, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hj
            exact hg hj.1.le
    have hcard_le : (J \ R).card ≤ (R \ J).card := by
      have h1 : (J ∩ R).card + (J \ R).card = J.card := Finset.card_inter_add_card_sdiff J R
      have h2 : (J ∩ R).card + (R \ J).card = R.card := by
        rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff R J
      omega
    have hmul : (J \ R).card * g p ≤ (R \ J).card * g p := Nat.mul_le_mul_right _ hcard_le
    omega
  · have hsub : J ⊆ R := by
      intro j _
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact lt_of_lt_of_le j.isLt (not_lt.mp hkm)
    exact Finset.sum_le_sum_of_subset hsub

/-! ### Part 1: Complete multipartite graphs -/

lemma completeMultipartite_cds :
    ∀ (m : ℕ) (V : Fin m → Type) [∀ i, Fintype (V i)],
      IsCDSColorable (SimpleGraph.completeMultipartiteGraph V) := by
  intro m V _
  let w : Fin m → ℕ := fun i => Fintype.card (V i)
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => OrderDual.toDual (w i))
  have hanti : Antitone (w ∘ σ) := by
    intro a b hab
    exact Tuple.monotone_sort (fun i : Fin m => OrderDual.toDual (w i)) hab
  let κ : (Σ i : Fin m, V i) → ℕ := fun x => (σ.symm x.1).val
  refine ⟨κ, ?_, ?_⟩
  · intro u v huv heq
    have hne : u.1 ≠ v.1 := huv
    have hsymm : σ.symm u.1 = σ.symm v.1 := Fin.ext heq
    exact hne (σ.symm.injective hsymm)
  · intro κ' hκ' k T hTk
    refine ⟨Finset.range k, by simp, ?_⟩
    classical
    let I : Finset (Fin m) := Finset.univ.filter fun i => ∃ v : V i, κ' ⟨i, v⟩ ∈ T
    have hIT : I.card ≤ T.card := by
      have hex : ∀ i : Fin m, i ∈ I → ∃ v : V i, κ' ⟨i, v⟩ ∈ T := fun i hi =>
        (Finset.mem_filter.mp hi).2
      let f : (i : Fin m) → i ∈ I → ℕ := fun i hi => κ' ⟨i, (hex i hi).choose⟩
      have hcard : I.card = (I.attach.image fun x => f x.1 x.2).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach (s := I)).symm
        · intro x y hxy
          apply Subtype.ext
          by_contra hne
          exact hκ' ⟨x.1, (hex x.1 x.2).choose⟩ ⟨y.1, (hex y.1 y.2).choose⟩
            (show x.1 ≠ y.1 from hne) hxy
      rw [hcard]
      apply Finset.card_le_card
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      exact (hex x.1 x.2).choose_spec
    have hLHS : (Finset.univ.filter fun x : Σ i : Fin m, V i => κ' x ∈ T).card ≤ ∑ i ∈ I, w i := by
      have hsub : (Finset.univ.filter fun x : Σ i : Fin m, V i => κ' x ∈ T) ⊆
          I.sigma (fun _ => Finset.univ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩, Finset.mem_univ _⟩
      calc (Finset.univ.filter fun x : Σ i : Fin m, V i => κ' x ∈ T).card
          ≤ (I.sigma (fun _ => Finset.univ)).card := Finset.card_le_card hsub
        _ = ∑ i ∈ I, w i := by
            rw [Finset.card_sigma]
            simp [w]
    let J : Finset (Fin m) := I.image σ.symm
    have hJcard : J.card ≤ k := by
      rw [Finset.card_image_of_injective _ σ.symm.injective]
      exact hIT.trans hTk
    have hsumI : ∑ i ∈ I, w i = ∑ j ∈ J, w (σ j) := by
      rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hRHS : (Finset.univ.filter fun x : Σ i : Fin m, V i => κ x ∈ Finset.range k).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ∈ Finset.range k), w (σ j) := by
      let R : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val ∈ Finset.range k
      have heq : (Finset.univ.filter fun x : Σ i : Fin m, V i => κ x ∈ Finset.range k) =
          (R.image σ).sigma (fun _ => Finset.univ) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, and_true,
          Finset.mem_image, R, κ]
        constructor
        · intro hx
          exact ⟨σ.symm x.1, hx, by simp⟩
        · rintro ⟨j, hj, hjx⟩
          rw [← hjx]
          simpa using hj
      rw [heq, Finset.card_sigma, Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      refine Finset.sum_congr (by ext j; simp [R]) fun j _ => by simp [w]
    rw [hRHS]
    calc (Finset.univ.filter fun x : Σ i : Fin m, V i => κ' x ∈ T).card
        ≤ ∑ i ∈ I, w i := hLHS
      _ = ∑ j ∈ J, w (σ j) := hsumI
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ∈ Finset.range k), w (σ j) :=
          sum_le_sum_range_antitone (w ∘ σ) hanti J k hJcard

/-! ### Part 2: Unbalanced split graphs -/

private lemma split_cds_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (K₁ I₁ K₂ I₂ : Finset V)
    (hdisj₁ : Disjoint K₁ I₁) (hcov₁ : ∀ v : V, v ∈ K₁ ∨ v ∈ I₁)
    (hind₁ : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬ G.Adj u v)
    (hdisj₂ : Disjoint K₂ I₂) (hcov₂ : ∀ v : V, v ∈ K₂ ∨ v ∈ I₂)
    (hclq₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, u ≠ v → G.Adj u v)
    (hcardI : I₂.card + 1 ≤ I₁.card) :
    IsCDSColorable G := by
  let e : K₁ ≃ Fin K₁.card := K₁.equivFin
  let κ : V → ℕ := fun v => if hv : v ∈ K₁ then (e ⟨v, hv⟩).val + 1 else 0
  refine ⟨κ, ?_, ?_⟩
  · intro u v huv heq
    by_cases hu : u ∈ K₁ <;> by_cases hv : v ∈ K₁
    · simp only [κ, hu, hv, ↓reduceDIte] at heq
      have hfin : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Fin.ext (by omega)
      have hsub : (⟨u, hu⟩ : K₁) = ⟨v, hv⟩ := e.injective hfin
      have : u = v := congrArg Subtype.val hsub
      subst this
      exact G.loopless.irrefl u huv
    · simp only [κ, hu, hv, ↓reduceDIte] at heq
      omega
    · simp only [κ, hu, hv, ↓reduceDIte] at heq
      omega
    · have huI : u ∈ I₁ := (hcov₁ u).resolve_left hu
      have hvI : v ∈ I₁ := (hcov₁ v).resolve_left hv
      exact hind₁ u huI v hvI huv
  · intro κ' hκ' k T hTk
    by_cases hk0 : k = 0
    · subst hk0
      have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTk)
      exact ⟨∅, by simp, by simp [hT]⟩
    · refine ⟨Finset.range k, by simp, ?_⟩
      have htot₁ : K₁.card + I₁.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj₁]
        have : K₁ ∪ I₁ = Finset.univ := by
          ext v; simp [hcov₁ v]
        rw [this, Finset.card_univ]
      have htot₂ : K₂.card + I₂.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj₂]
        have : K₂ ∪ I₂ = Finset.univ := by
          ext v; simp [hcov₂ v]
        rw [this, Finset.card_univ]
      have hLHS : (Finset.univ.filter fun v : V => κ' v ∈ T).card ≤
          min k K₂.card + I₂.card := by
        have hsub : (Finset.univ.filter fun v : V => κ' v ∈ T) ⊆
            (K₂.filter fun v => κ' v ∈ T) ∪ I₂ := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hcov₂ v with hvK | hvI
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvK, hv⟩)
          · exact Finset.mem_union_right _ hvI
        have hK₂_le_T : (K₂.filter fun v => κ' v ∈ T).card ≤ T.card := by
          have : (K₂.filter fun v => κ' v ∈ T).card =
              ((K₂.filter fun v => κ' v ∈ T).image κ').card := by
            rw [Finset.card_image_of_injOn]
            intro u hu v hv heq
            by_contra hne
            exact hκ' u v (hclq₂ u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne) heq
          rw [this]
          apply Finset.card_le_card
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        have hK₂_le_K₂ : (K₂.filter fun v => κ' v ∈ T).card ≤ K₂.card := Finset.card_filter_le _ _
        calc (Finset.univ.filter fun v : V => κ' v ∈ T).card
            ≤ ((K₂.filter fun v => κ' v ∈ T) ∪ I₂).card := Finset.card_le_card hsub
          _ ≤ (K₂.filter fun v => κ' v ∈ T).card + I₂.card := Finset.card_union_le _ _
          _ ≤ min k K₂.card + I₂.card := by omega
      have hRHS : (Finset.univ.filter fun v : V => κ v ∈ Finset.range k).card =
          min (k - 1) K₁.card + I₁.card := by
        have hpart : (Finset.univ.filter fun v : V => κ v ∈ Finset.range k) =
            (K₁.filter fun v => κ v ∈ Finset.range k) ∪ I₁ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_range]
          rcases hcov₁ v with hvK | hvI
          · have hnotI : v ∉ I₁ := Finset.disjoint_left.mp hdisj₁ hvK
            simp [hvK, hnotI]
          · have hnotK : v ∉ K₁ := Finset.disjoint_right.mp hdisj₁ hvI
            simp [hvI, hnotK, κ]
            omega
        have hdisjF : Disjoint (K₁.filter fun v => κ v ∈ Finset.range k) I₁ :=
          hdisj₁.mono_left (Finset.filter_subset _ _)
        rw [hpart, Finset.card_union_of_disjoint hdisjF]
        congr 1
        have hbij : (K₁.filter fun v => κ v ∈ Finset.range k).card =
            (Finset.univ.filter fun i : Fin K₁.card => i.val < k - 1).card := by
          refine Finset.card_bij (fun v hv => e ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
          · intro v hv
            have hvK := (Finset.mem_filter.mp hv).1
            have hvr := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_range, κ, hvK, ↓reduceDIte] at hvr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro u hu v hv heq
            have hsub := e.injective heq
            exact congrArg Subtype.val hsub
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨(e.symm i).1, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_range, (e.symm i).2, true_and, κ, ↓reduceDIte]
            have : e ⟨(e.symm i).1, (e.symm i).2⟩ = i := e.apply_symm_apply i
            rw [this]
            omega
        rw [hbij, card_fin_filter_lt]
      omega

lemma unbalancedSplit_cds :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsUnbalancedSplit G → IsCDSColorable G := by
  intro V _ G hsplit
  classical
  rcases hsplit with ⟨K, I, hdisj, hcov, hclq, hind, hcase⟩
  rcases hcase with ⟨v, hvK, hvI⟩ | ⟨u, huI, huK⟩
  · refine split_cds_aux G (K.erase v) (insert v I) K I ?_ ?_ ?_ hdisj hcov hclq ?_
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hne : x ≠ v := (Finset.mem_erase.mp hx1).1
      have hxK : x ∈ K := (Finset.mem_erase.mp hx1).2
      rcases Finset.mem_insert.mp hx2 with rfl | hxI
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisj hxK hxI
    · intro x
      by_cases hxv : x = v
      · subst hxv; exact Or.inr (Finset.mem_insert_self _ _)
      · rcases hcov x with hxK | hxI
        · exact Or.inl (Finset.mem_erase.mpr ⟨hxv, hxK⟩)
        · exact Or.inr (Finset.mem_insert_of_mem hxI)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxI <;> rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact G.loopless.irrefl _ hxy
      · exact hvI y hyI hxy
      · exact hvI x hxI hxy.symm
      · exact hind x hxI y hyI hxy
    · have hvnotI : v ∉ I := Finset.disjoint_left.mp hdisj hvK
      rw [Finset.card_insert_of_notMem hvnotI]
  · refine split_cds_aux G K I (insert u K) (I.erase u) hdisj hcov hind ?_ ?_ ?_ ?_
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hne : x ≠ u := (Finset.mem_erase.mp hx2).1
      have hxI : x ∈ I := (Finset.mem_erase.mp hx2).2
      rcases Finset.mem_insert.mp hx1 with rfl | hxK
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisj hxK hxI
    · intro x
      by_cases hxu : x = u
      · subst hxu; exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hcov x with hxK | hxI
        · exact Or.inl (Finset.mem_insert_of_mem hxK)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hxu, hxI⟩)
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl | hxK <;> rcases Finset.mem_insert.mp hy with rfl | hyK
      · exact absurd rfl hne
      · exact huK y hyK
      · exact (huK x hxK).symm
      · exact hclq x hxK y hyK hne
    · have : (I.erase u).card + 1 = I.card := Finset.card_erase_add_one huI
      omega

/-! ### Part 3: Incomparability graphs of symmetric chain orders -/

lemma scd_incomp_cds :
    ∀ (V : Type) [PartialOrder V] [Fintype V],
      HasSCD V → IsCDSColorable (incompGraph V) := by
  intro V _ _ hscd
  classical
  rcases hscd with ⟨N, rk, r, C, d, hrk_lt, hrk_le, hpart, hsymm⟩
  let σ : Equiv.Perm (Fin r) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let idx : V → Fin r := fun x => (hpart x).choose
  have hmem : ∀ x : V, x ∈ C (idx x) := fun x => (hpart x).choose_spec.1
  have huniq : ∀ x : V, ∀ j : Fin r, x ∈ C j → j = idx x := fun x j hj =>
    (hpart x).choose_spec.2 j hj
  let κ : V → ℕ := fun x => (σ.symm (idx x)).val
  refine ⟨κ, ?_, ?_⟩
  · intro x y hxy heq
    have hidx : idx x = idx y := σ.symm.injective (Fin.ext heq)
    have hxC : x ∈ C (idx x) := hmem x
    have hyC : y ∈ C (idx x) := hidx ▸ hmem y
    have hcomp := (hsymm (idx x)).2.1 x hxC y hyC
    rcases hcomp with hle | hge
    · exact hxy.1 hle
    · exact hxy.2 hge
  · intro κ' hκ' k T hTk
    refine ⟨Finset.range k, by simp, ?_⟩
    have hrank_le : ∀ s ∈ Finset.range (N + 1),
        (Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T).card ≤
        (Finset.univ.filter fun x : V => rk x = s ∧ κ x ∈ Finset.range k).card := by
      intro s _
      let Rs : Finset V := Finset.univ.filter fun x : V => rk x = s
      let Ss : Finset (Fin r) := Finset.univ.filter fun i : Fin r =>
        d (σ i) ≤ s ∧ s ≤ N - d (σ i)
      have hdown : ∀ i j : Fin r, i ≤ j → j ∈ Ss → i ∈ Ss := by
        intro i j hij hj
        simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hle : d (σ i) ≤ d (σ j) := hmono hij
        omega
      have hcardEq : Rs.card = Ss.card := by
        refine Finset.card_bij (fun x _ => σ.symm (idx x)) ?_ ?_ ?_
        · intro x hx
          have hrx : rk x = s := (Finset.mem_filter.mp hx).2
          have hb := (hsymm (idx x)).2.2.1 x (hmem x)
          simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          omega
        · intro x hx y hy heq
          have hrx : rk x = s := (Finset.mem_filter.mp hx).2
          have hry : rk y = s := (Finset.mem_filter.mp hy).2
          have hidx : idx x = idx y := σ.symm.injective heq
          have hb := (hsymm (idx x)).2.2.1 x (hmem x)
          have h1 : ((C (idx x)).filter fun z => rk z = s).card = 1 :=
            (hsymm (idx x)).2.2.2 s (by omega) (by omega)
          have hxF : x ∈ (C (idx x)).filter fun z => rk z = s :=
            Finset.mem_filter.mpr ⟨hmem x, hrx⟩
          have hyF : y ∈ (C (idx x)).filter fun z => rk z = s :=
            Finset.mem_filter.mpr ⟨hidx ▸ hmem y, hry⟩
          exact Finset.card_le_one.mp h1.le x hxF y hyF
        · intro i hi
          simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have h1 : ((C (σ i)).filter fun z => rk z = s).card = 1 :=
            (hsymm (σ i)).2.2.2 s hi.1 hi.2
          obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < ((C (σ i)).filter fun z => rk z = s).card)
          have hxC : x ∈ C (σ i) := (Finset.mem_filter.mp hxF).1
          have hrx : rk x = s := (Finset.mem_filter.mp hxF).2
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrx⟩, ?_⟩
          have := huniq x (σ i) hxC
          rw [← this, σ.symm_apply_apply]
      have hLHS1 : (Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T).card ≤ T.card := by
        have hinj : Set.InjOn κ' (Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T) := by
          intro x hx y hy heq
          by_contra hne
          have hrx : rk x = s := (Finset.mem_filter.mp hx).2.1
          have hry : rk y = s := (Finset.mem_filter.mp hy).2.1
          have hnle : ¬ x ≤ y := fun hle =>
            ne_of_lt (hrk_lt x y (lt_of_le_of_ne hle hne)) (hrx.trans hry.symm)
          have hnge : ¬ y ≤ x := fun hge =>
            ne_of_lt (hrk_lt y x (lt_of_le_of_ne hge (Ne.symm hne))) (hry.trans hrx.symm)
          exact hκ' x y ⟨hnle, hnge⟩ heq
        rw [← Finset.card_image_of_injOn hinj]
        apply Finset.card_le_card
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2.2
      have hLHS2 : (Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T).card ≤ Rs.card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
      have hRHS : (Finset.univ.filter fun x : V => rk x = s ∧ κ x ∈ Finset.range k).card =
          (Ss.filter fun i => i.val ∈ Finset.range k).card := by
        refine Finset.card_bij (fun x _ => σ.symm (idx x)) ?_ ?_ ?_
        · intro x hx
          have hrx : rk x = s := (Finset.mem_filter.mp hx).2.1
          have hkx : κ x ∈ Finset.range k := (Finset.mem_filter.mp hx).2.2
          have hb := (hsymm (idx x)).2.2.1 x (hmem x)
          refine Finset.mem_filter.mpr ⟨?_, hkx⟩
          simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          omega
        · intro x hx y hy heq
          have hrx : rk x = s := (Finset.mem_filter.mp hx).2.1
          have hry : rk y = s := (Finset.mem_filter.mp hy).2.1
          have hidx : idx x = idx y := σ.symm.injective heq
          have hb := (hsymm (idx x)).2.2.1 x (hmem x)
          have h1 : ((C (idx x)).filter fun z => rk z = s).card = 1 :=
            (hsymm (idx x)).2.2.2 s (by omega) (by omega)
          have hxF : x ∈ (C (idx x)).filter fun z => rk z = s :=
            Finset.mem_filter.mpr ⟨hmem x, hrx⟩
          have hyF : y ∈ (C (idx x)).filter fun z => rk z = s :=
            Finset.mem_filter.mpr ⟨hidx ▸ hmem y, hry⟩
          exact Finset.card_le_one.mp h1.le x hxF y hyF
        · intro i hi
          have hiS : i ∈ Ss := (Finset.mem_filter.mp hi).1
          have hiR : i.val ∈ Finset.range k := (Finset.mem_filter.mp hi).2
          simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          have h1 : ((C (σ i)).filter fun z => rk z = s).card = 1 :=
            (hsymm (σ i)).2.2.2 s hiS.1 hiS.2
          obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < ((C (σ i)).filter fun z => rk z = s).card)
          have hxC : x ∈ C (σ i) := (Finset.mem_filter.mp hxF).1
          have hrx : rk x = s := (Finset.mem_filter.mp hxF).2
          have hix : σ.symm (idx x) = i := by rw [← huniq x (σ i) hxC, σ.symm_apply_apply]
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrx, ?_⟩, hix⟩
          simpa [κ, hix] using hiR
      rw [hRHS, card_filter_range_of_downward Ss hdown k, ← hcardEq]
      omega
    have hsumLHS : (Finset.univ.filter fun x : V => κ' x ∈ T).card =
        ∑ s ∈ Finset.range (N + 1), (Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T).card := by
      have : (Finset.univ.filter fun x : V => κ' x ∈ T) =
          (Finset.range (N + 1)).biUnion fun s =>
            Finset.univ.filter fun x : V => rk x = s ∧ κ' x ∈ T := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · intro hx; exact ⟨rk x, Nat.lt_succ_of_le (hrk_le x), rfl, hx⟩
        · rintro ⟨_, _, _, hx⟩; exact hx
      rw [this, Finset.card_biUnion]
      intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1)
    have hsumRHS : (Finset.univ.filter fun x : V => κ x ∈ Finset.range k).card =
        ∑ s ∈ Finset.range (N + 1),
          (Finset.univ.filter fun x : V => rk x = s ∧ κ x ∈ Finset.range k).card := by
      have : (Finset.univ.filter fun x : V => κ x ∈ Finset.range k) =
          (Finset.range (N + 1)).biUnion fun s =>
            Finset.univ.filter fun x : V => rk x = s ∧ κ x ∈ Finset.range k := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · intro hx; exact ⟨rk x, Nat.lt_succ_of_le (hrk_le x), rfl, hx⟩
        · rintro ⟨_, _, _, hx⟩; exact hx
      rw [this, Finset.card_biUnion]
      intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1)
    rw [hsumLHS, hsumRHS]
    exact Finset.sum_le_sum hrank_le

/-! ### Parts 4 & 5: Symmetric chain decompositions for products of chains and Boolean lattices -/

private lemma hasSCD_of_orderIso {A B : Type} [PartialOrder A] [Fintype A]
    [PartialOrder B] [Fintype B] (e : A ≃o B) (h : HasSCD A) : HasSCD B := by
  classical
  rcases h with ⟨N, rk, r, C, d, hrk_lt, hrk_le, hpart, hsymm⟩
  refine ⟨N, fun b => rk (e.symm b), r, fun j => (C j).image e, d, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hrk_lt _ _ (e.symm.lt_iff_lt.mpr hxy)
  · intro x; exact hrk_le _
  · intro b
    obtain ⟨j, hj, huniq⟩ := hpart (e.symm b)
    refine ⟨j, Finset.mem_image.mpr ⟨e.symm b, hj, e.apply_symm_apply b⟩, ?_⟩
    intro j' hj'
    rcases Finset.mem_image.mp hj' with ⟨a, ha, rfl⟩
    exact huniq j' (by simpa using ha)
  · intro j
    obtain ⟨hd, hch, hb, h1⟩ := hsymm j
    refine ⟨hd, ?_, ?_, ?_⟩
    · intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb', rfl⟩
      exact (hch a ha b hb').imp (fun h => e.monotone h) (fun h => e.monotone h)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      simpa using hb a ha
    · intro s hs1 hs2
      rw [← h1 s hs1 hs2]
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI, hrx⟩
        rcases Finset.mem_image.mp hxI with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨by simpa using ha, hrx⟩
      · intro x _ y _ hxy; exact e.symm.injective hxy
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haC, hra⟩
        refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haC, rfl⟩, by simpa using hra⟩,
          e.symm_apply_apply a⟩

private lemma hasSCD_unit : HasSCD Unit := by
  classical
  refine ⟨0, fun _ => 0, 1, fun _ => Finset.univ, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; exact absurd (Subsingleton.elim x y) (ne_of_lt hxy)
  · intro _; exact le_rfl
  · intro x; refine ⟨0, Finset.mem_univ x, fun j _ => Subsingleton.elim j 0⟩
  · intro j
    refine ⟨by dsimp only; omega, fun x _ y _ => Or.inl (by simp), fun _ _ => by dsimp only; omega, ?_⟩
    intro s hs1 hs2
    have hs0 : s = 0 := by dsimp only at hs2; omega
    subst hs0
    simp

private lemma hasSCD_fin (k : ℕ) (hk : 0 < k) : HasSCD (Fin k) := by
  classical
  refine ⟨k - 1, fun x => x.val, 1, fun _ => Finset.univ, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; exact hxy
  · intro x; dsimp only; omega
  · intro x; refine ⟨0, Finset.mem_univ x, fun j _ => Subsingleton.elim j 0⟩
  · intro j
    refine ⟨by dsimp only; omega, fun x _ y _ => le_total x y, fun x _ => by dsimp only; omega, ?_⟩
    intro s _ hs2
    dsimp only at hs2
    have hlt : s < k := by omega
    have heq : (Finset.univ.filter fun x : Fin k => x.val = s) = {⟨s, hlt⟩} := by
      ext x
      simp [Fin.ext_iff]
    rw [heq, Finset.card_singleton]

private lemma chain_le_of_rk_le {V : Type} [PartialOrder V] [Fintype V]
    {rk : V → ℕ} {N : ℕ} {C : Finset V} {d : ℕ}
    (hrk_lt : ∀ x y : V, x < y → rk x < rk y)
    (hs : IsSymmChain rk N C d) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (h : rk x ≤ rk y) :
    x ≤ y := by
  rcases hs.2.1 x hx y hy with hle | hge
  · exact hle
  · by_cases heq : x = y
    · exact heq.le
    · have hlt : y < x := lt_of_le_of_ne hge (Ne.symm heq)
      exact absurd (hrk_lt y x hlt) (not_lt.mpr h)

private lemma chain_eq_of_rk_eq {V : Type} [PartialOrder V] [Fintype V]
    {rk : V → ℕ} {N : ℕ} {C : Finset V} {d : ℕ}
    (hrk_lt : ∀ x y : V, x < y → rk x < rk y)
    (hs : IsSymmChain rk N C d) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (h : rk x = rk y) :
    x = y :=
  le_antisymm (chain_le_of_rk_le hrk_lt hs hx hy h.le) (chain_le_of_rk_le hrk_lt hs hy hx h.ge)

private lemma hasSCD_prod {A B : Type} [PartialOrder A] [Fintype A]
    [PartialOrder B] [Fintype B] (hA : HasSCD A) (hB : HasSCD B) : HasSCD (A × B) := by
  classical
  rcases hA with ⟨NA, rkA, rA, CA, dA, hrkA_lt, hrkA_le, hpartA, hsymmA⟩
  rcases hB with ⟨NB, rkB, rB, CB, dB, hrkB_lt, hrkB_le, hpartB, hsymmB⟩
  let Idx := Σ q : Fin rA × Fin rB, Fin (min (NA - 2 * dA q.1) (NB - 2 * dB q.2) + 1)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let rk : A × B → ℕ := fun x => rkA x.1 + rkB x.2
  let mkC : Idx → Finset (A × B) := fun q =>
    (CA q.1.1 ×ˢ CB q.1.2).filter fun x =>
      min (rkA x.1 - dA q.1.1) (NB - dB q.1.2 - rkB x.2) = q.2.val
  let mkD : Idx → ℕ := fun q => dA q.1.1 + dB q.1.2 + q.2.val
  refine ⟨NA + NB, rk, Fintype.card Idx, fun j => mkC (e.symm j), fun j => mkD (e.symm j),
    ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases Prod.lt_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hrkA_lt _ _ h1
      have : rkB x.2 ≤ rkB y.2 := h2.eq_or_lt.elim (fun he => he ▸ le_rfl) (fun hl => (hrkB_lt _ _ hl).le)
      simp only [rk]; omega
    · have : rkA x.1 ≤ rkA y.1 := h1.eq_or_lt.elim (fun he => he ▸ le_rfl) (fun hl => (hrkA_lt _ _ hl).le)
      have := hrkB_lt _ _ h2
      simp only [rk]; omega
  · intro x
    have := hrkA_le x.1; have := hrkB_le x.2
    simp only [rk]; omega
  · intro x
    obtain ⟨ja, hja, hjaU⟩ := hpartA x.1
    obtain ⟨jb, hjb, hjbU⟩ := hpartB x.2
    have hbA := (hsymmA ja).2.2.1 x.1 hja
    have hbB := (hsymmB jb).2.2.1 x.2 hjb
    let p : ℕ := min (rkA x.1 - dA ja) (NB - dB jb - rkB x.2)
    have hp : p < min (NA - 2 * dA ja) (NB - 2 * dB jb) + 1 := by
      have : p ≤ min (NA - 2 * dA ja) (NB - 2 * dB jb) := by
        simp only [p, le_min_iff, min_le_iff]; omega
      omega
    let q : Idx := ⟨(ja, jb), ⟨p, hp⟩⟩
    refine ⟨e q, ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply, mkC, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hja, hjb⟩, rfl⟩
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hprod := Finset.mem_product.mp hj'.1
      have hja' : (e.symm j).1.1 = ja := hjaU _ hprod.1
      have hjb' : (e.symm j).1.2 = jb := hjbU _ hprod.2
      have hp' : (e.symm j).2.val = p := by
        rw [← hj'.2, hja', hjb']
      have hqeq : e.symm j = q := by
        rcases hqj : e.symm j with ⟨⟨a', b'⟩, ⟨p', hp''⟩⟩
        rw [hqj] at hja' hjb' hp'
        simp only at hja' hjb' hp'
        subst hja' hjb' hp'
        rfl
      exact e.symm.injective (by simpa using hqeq)
  · intro j
    dsimp only
    rcases e.symm j with ⟨⟨ja, jb⟩, ⟨p, hp⟩⟩
    dsimp only [mkC, mkD]
    have hq_le : p ≤ min (NA - 2 * dA ja) (NB - 2 * dB jb) := Nat.lt_succ_iff.mp hp
    have hdA_le : 2 * dA ja ≤ NA := (hsymmA ja).1
    have hdB_le : 2 * dB jb ≤ NB := (hsymmB jb).1
    have hq1 : p ≤ NA - 2 * dA ja := le_trans hq_le (min_le_left _ _)
    have hq2 : p ≤ NB - 2 * dB jb := le_trans hq_le (min_le_right _ _)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hxP := Finset.mem_product.mp hx'.1
      have hyP := Finset.mem_product.mp hy'.1
      have hxA := (hsymmA ja).2.2.1 x.1 hxP.1
      have hxB := (hsymmB jb).2.2.1 x.2 hxP.2
      have hyA := (hsymmA ja).2.2.1 y.1 hyP.1
      have hyB := (hsymmB jb).2.2.1 y.2 hyP.2
      have hxm : min (rkA x.1 - dA ja) (NB - dB jb - rkB x.2) = p := hx'.2
      have hym : min (rkA y.1 - dA ja) (NB - dB jb - rkB y.2) = p := hy'.2
      have hx_disj : (rkA x.1 = dA ja + p ∧ rkB x.2 ≤ NB - dB jb - p) ∨
          (dA ja + p ≤ rkA x.1 ∧ rkB x.2 = NB - dB jb - p) := by omega
      have hy_disj : (rkA y.1 = dA ja + p ∧ rkB y.2 ≤ NB - dB jb - p) ∨
          (dA ja + p ≤ rkA y.1 ∧ rkB y.2 = NB - dB jb - p) := by omega
      rcases hx_disj with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy_disj with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · have hAeq : x.1 = y.1 := chain_eq_of_rk_eq hrkA_lt (hsymmA ja) hxP.1 hyP.1 (by omega)
        rcases (hsymmB jb).2.1 x.2 hxP.2 y.2 hyP.2 with hle | hge
        · exact Or.inl ⟨hAeq.le, hle⟩
        · exact Or.inr ⟨hAeq.ge, hge⟩
      · exact Or.inl ⟨chain_le_of_rk_le hrkA_lt (hsymmA ja) hxP.1 hyP.1 (by omega),
          chain_le_of_rk_le hrkB_lt (hsymmB jb) hxP.2 hyP.2 (by omega)⟩
      · exact Or.inr ⟨chain_le_of_rk_le hrkA_lt (hsymmA ja) hyP.1 hxP.1 (by omega),
          chain_le_of_rk_le hrkB_lt (hsymmB jb) hyP.2 hxP.2 (by omega)⟩
      · have hBeq : x.2 = y.2 := chain_eq_of_rk_eq hrkB_lt (hsymmB jb) hxP.2 hyP.2 (by omega)
        rcases (hsymmA ja).2.1 x.1 hxP.1 y.1 hyP.1 with hle | hge
        · exact Or.inl ⟨hle, hBeq.le⟩
        · exact Or.inr ⟨hge, hBeq.ge⟩
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxP := Finset.mem_product.mp hx'.1
      have hxA := (hsymmA ja).2.2.1 x.1 hxP.1
      have hxB := (hsymmB jb).2.2.1 x.2 hxP.2
      have hxm : min (rkA x.1 - dA ja) (NB - dB jb - rkB x.2) = p := hx'.2
      simp only [rk]
      omega
    · intro s hs1 hs2
      have hex_pair : ∃ sA sB : ℕ, dA ja ≤ sA ∧ sA ≤ NA - dA ja ∧
          dB jb ≤ sB ∧ sB ≤ NB - dB jb ∧
          sA + sB = s ∧ min (sA - dA ja) (NB - dB jb - sB) = p := by
        by_cases hcase : s ≤ dA ja + (NB - dB jb)
        · exact ⟨dA ja + p, s - (dA ja + p), by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨s - (NB - dB jb - p), NB - dB jb - p, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases hex_pair with ⟨sA, sB, hsA1, hsA2, hsB1, hsB2, hsum, hmin⟩
      obtain ⟨a, haF⟩ := Finset.card_pos.mp
        (by rw [(hsymmA ja).2.2.2 sA hsA1 hsA2]; omega : 0 < ((CA ja).filter fun a => rkA a = sA).card)
      obtain ⟨b, hbF⟩ := Finset.card_pos.mp
        (by rw [(hsymmB jb).2.2.2 sB hsB1 hsB2]; omega : 0 < ((CB jb).filter fun b => rkB b = sB).card)
      have haC := (Finset.mem_filter.mp haF).1
      have haR := (Finset.mem_filter.mp haF).2
      have hbC := (Finset.mem_filter.mp hbF).1
      have hbR := (Finset.mem_filter.mp hbF).2
      have heq : (((CA ja ×ˢ CB jb).filter fun x =>
          min (rkA x.1 - dA ja) (NB - dB jb - rkB x.2) = p).filter fun x => rk x = s) = {(a, b)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hxA, hxB⟩, hxm⟩, hxr⟩
          simp only [rk] at hxr
          have hxA' := (hsymmA ja).2.2.1 x.1 hxA
          have hxB' := (hsymmB jb).2.2.1 x.2 hxB
          have h1 : rkA x.1 = sA := by omega
          have h2 : rkB x.2 = sB := by omega
          exact Prod.ext
            (chain_eq_of_rk_eq hrkA_lt (hsymmA ja) hxA haC (by rw [h1, haR]))
            (chain_eq_of_rk_eq hrkB_lt (hsymmB jb) hxB hbC (by rw [h2, hbR]))
        · rintro rfl
          refine ⟨⟨⟨haC, hbC⟩, ?_⟩, ?_⟩
          · dsimp only; rw [haR, hbR]; exact hmin
          · dsimp only [rk]; rw [haR, hbR]; exact hsum
      rw [heq, Finset.card_singleton]

lemma hasSCD_pi_fin :
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → HasSCD (∀ i : Fin m, Fin (d i)) := by
  intro m
  induction m with
  | zero =>
    intro d _
    let e : Unit ≃o (∀ i : Fin 0, Fin (d i)) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => Fin.elim0 i
        map_rel_iff' := by intro _ _; simp }
    exact hasSCD_of_orderIso e hasSCD_unit
  | succ m ih =>
    intro d hd
    let d' : Fin m → ℕ := fun i => d i.succ
    have hprod : HasSCD (Fin (d 0) × (∀ i : Fin m, Fin (d' i))) :=
      hasSCD_prod (hasSCD_fin (d 0) (hd 0)) (ih d' (fun i => hd i.succ))
    let e : (Fin (d 0) × (∀ i : Fin m, Fin (d' i))) ≃o (∀ i : Fin (m + 1), Fin (d i)) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_rel_iff' := by
          intro p q
          simp only [Pi.le_def, Prod.le_def]
          constructor
          · intro h
            exact ⟨h 0, fun i => h i.succ⟩
          · intro ⟨h0, hs⟩ i
            exact Fin.cases h0 hs i }
    exact hasSCD_of_orderIso e hprod

lemma hasSCD_finset : ∀ n : ℕ, HasSCD (Finset (Fin n)) := by
  intro n
  let e : (∀ _i : Fin n, Fin 2) ≃o Finset (Fin n) :=
    { toFun := fun f => Finset.univ.filter fun i => f i = 1
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun f => funext fun i => by
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0]
      right_inv := fun s => by
        ext i; simp
      map_rel_iff' := by
        intro f g
        simp only [Equiv.coe_fn_mk, Pi.le_def, Finset.subset_iff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h i
          by_cases hf : f i = 1
          · have hg := h hf; rw [hf, hg]
          · have h0 : f i = 0 := by omega
            rw [h0]; exact Fin.zero_le _
        · intro h i hf
          have := h i
          omega }
  exact hasSCD_of_orderIso e (hasSCD_pi_fin n (fun _ => 2) (fun _ => by omega))

/-! ### Part 6: Unit interval (indifference) graphs -/

private def IsIndiff {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → H.Adj i k → H.Adj i j ∧ H.Adj j k

private def greedyStep {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 =>
    let S := greedyStep H U m
    if hm : m < n then
      if (⟨m, hm⟩ : Fin n) ∈ U ∧ ∀ v ∈ S, ¬ H.Adj v ⟨m, hm⟩ then
        insert ⟨m, hm⟩ S
      else S
    else S

private def greedyIS {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) :=
  greedyStep H U n

private lemma greedyStep_lt {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : ∀ m v, v ∈ greedyStep H U m → v.val < m := by
  intro m
  induction m with
  | zero => intro v hv; simp [greedyStep] at hv
  | succ m ih =>
    intro v hv
    simp only [greedyStep] at hv
    split_ifs at hv with hm hcond
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp
      · exact Nat.lt_succ_of_lt (ih v hv')
    · exact Nat.lt_succ_of_lt (ih v hv)
    · exact Nat.lt_succ_of_lt (ih v hv)

private lemma greedyStep_subset {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : ∀ m, greedyStep H U m ⊆ U := by
  intro m
  induction m with
  | zero => simp [greedyStep]
  | succ m ih =>
    intro v hv
    simp only [greedyStep] at hv
    split_ifs at hv with hm hcond
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hcond.1
      · exact ih hv'
    · exact ih hv
    · exact ih hv

private lemma greedyStep_mono {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    greedyStep H U m₁ ⊆ greedyStep H U m₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    intro v hv
    have hv' := ih hv
    simp only [greedyStep]
    split_ifs
    · exact Finset.mem_insert_of_mem hv'
    · exact hv'
    · exact hv'

private lemma greedyStep_mem_of_lt {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {v : Fin n}
    (hv : v ∈ greedyStep H U m₂) (hlt : v.val < m₁) :
    v ∈ greedyStep H U m₁ := by
  induction h with
  | refl => exact hv
  | @step m hm ih =>
    simp only [greedyStep] at hv
    split_ifs at hv with hmn hcond
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd hlt (by simp; omega)
      · exact ih hv'
    · exact ih hv
    · exact ih hv

private lemma greedyStep_indep {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) :
    ∀ m, ∀ u ∈ greedyStep H U m, ∀ v ∈ greedyStep H U m, ¬ H.Adj u v := by
  intro m
  induction m with
  | zero => intro u hu; simp [greedyStep] at hu
  | succ m ih =>
    intro u hu v hv hadj
    simp only [greedyStep] at hu hv
    split_ifs at hu hv with hm hcond
    · rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact H.loopless.irrefl _ hadj
      · exact hcond.2 v hv' hadj.symm
      · exact hcond.2 u hu' hadj
      · exact ih u hu' v hv' hadj
    · exact ih u hu v hv hadj
    · exact ih u hu v hv hadj

private lemma greedyIS_max {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) {w : Fin n} (hwU : w ∈ U) (hwnot : w ∉ greedyIS H U) :
    ∃ v ∈ greedyIS H U, v < w ∧ H.Adj v w := by
  have hnot_succ : w ∉ greedyStep H U (w.val + 1) := fun h =>
    hwnot (greedyStep_mono H U (Nat.succ_le_of_lt w.isLt) h)
  simp only [greedyStep, w.isLt, ↓reduceDIte] at hnot_succ
  split_ifs at hnot_succ with hcond
  · exact absurd (Finset.mem_insert_self _ _) hnot_succ
  · push Not at hcond
    obtain ⟨v, hv, hadj⟩ := hcond hwU
    exact ⟨v, greedyStep_mono H U w.isLt.le hv, greedyStep_lt H U w.val v hv, hadj⟩

private lemma greedyIS_nonempty_of_nonempty {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {U : Finset (Fin n)} (hU : U.Nonempty) :
    (greedyIS H U).Nonempty := by
  let w := U.min' hU
  have hwU : w ∈ U := Finset.min'_mem U hU
  by_cases hw : w ∈ greedyIS H U
  · exact ⟨w, hw⟩
  · obtain ⟨v, hv, hvw, _⟩ := greedyIS_max H U hwU hw
    exact absurd (Finset.min'_le U v (greedyStep_subset H U n hv)) (not_le_of_gt hvw)

private lemma exchange_induction {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hind : IsIndiff H)
    (U : Finset (Fin n)) {k : ℕ} (hk : 0 < k)
    (S₀ : Finset (Fin n)) (hS₀U : S₀ ⊆ U)
    (c₀ : Fin n → Fin k)
    (hc₀ : ∀ x ∈ S₀, ∀ y ∈ S₀, H.Adj x y → c₀ x ≠ c₀ y) :
    ∀ m, m ≤ n →
      ∃ (S : Finset (Fin n)) (c : Fin n → Fin k),
        S ⊆ U ∧ S₀.card ≤ S.card ∧
        (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y) ∧
        (∀ u ∈ greedyIS H U, u.val < m → u ∈ S ∧ c u = ⟨0, hk⟩) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨S₀, c₀, hS₀U, le_rfl, hc₀, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hmn
    obtain ⟨S, c, hSU, hcard, hc, hP⟩ := ih (Nat.le_of_succ_le hmn)
    let w : Fin n := ⟨m, hmn⟩
    by_cases hwG : w ∈ greedyIS H U
    · let z : Fin k := ⟨0, hk⟩
      have hA0_sub : ∀ v ∈ S, c v = z → v.val < m → v ∈ greedyIS H U := by
        intro v hvS hcv hvm
        by_contra hvnot
        obtain ⟨u, huG, huv, hadj⟩ := greedyIS_max H U (hSU hvS) hvnot
        have hu := hP u huG (lt_trans huv hvm)
        exact hc u hu.1 v hvS hadj (hu.2.trans hcv.symm)
      by_cases hwS : w ∈ S
      · by_cases hwz : c w = z
        · refine ⟨S, c, hSU, hcard, hc, ?_⟩
          intro u huG hum
          rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
          · exact hP u huG hlt
          · have : u = w := Fin.ext heq
            subst this
            exact ⟨hwS, hwz⟩
        · let r : Fin k := c w
          let c' : Fin n → Fin k := fun v =>
            if w ≤ v then (if c v = z then r else if c v = r then z else c v) else c v
          refine ⟨S, c', hSU, hcard, ?_, ?_⟩
          · have hprop : ∀ x ∈ S, ∀ y ∈ S, x < y → H.Adj x y → c' x ≠ c' y := by
              intro x hx y hy hxy hadj
              by_cases hwx : w ≤ x
              · have hwy : w ≤ y := le_trans hwx hxy.le
                simp only [c', hwx, hwy, ↓reduceIte]
                have hne : c x ≠ c y := hc x hx y hy hadj
                split_ifs with h1 h2 h3 h4 <;> simp_all [eq_comm]
              · have hxw : x < w := lt_of_not_ge hwx
                by_cases hwy : w ≤ y
                · simp only [c', hwx, hwy, ↓reduceIte]
                  split_ifs with hyz hyr
                  · intro hxr
                    rcases hwy.eq_or_lt with rfl | hlt
                    · exact hwz hyz
                    · exact hc x hx w hwS (hind x w y hxw hlt hadj).1 hxr
                  · intro hxz
                    have hxG : x ∈ greedyIS H U := hA0_sub x hx hxz hxw
                    rcases hwy.eq_or_lt with rfl | hlt
                    · exact greedyStep_indep H U n x hxG w hwG hadj
                    · exact greedyStep_indep H U n x hxG w hwG (hind x w y hxw hlt hadj).1
                  · exact hc x hx y hy hadj
                · simp only [c', hwx, hwy, ↓reduceIte]
                  exact hc x hx y hy hadj
            intro x hx y hy hadj
            rcases lt_trichotomy x y with hlt | rfl | hgt
            · exact hprop x hx y hy hlt hadj
            · exact absurd hadj (H.loopless.irrefl x)
            · exact (hprop y hy x hx hgt hadj.symm).symm
          · intro u huG hum
            rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
            · have hu := hP u huG hlt
              have hwu : ¬ w ≤ u := not_le_of_gt hlt
              exact ⟨hu.1, by simp [c', hwu, hu.2]⟩
            · have : u = w := Fin.ext heq
              subst this
              refine ⟨hwS, ?_⟩
              simp [c', hwz, r, z]
      · let B : Finset (Fin n) := S.filter fun y => c y = z ∧ w ≤ y ∧ H.Adj w y
        let c' : Fin n → Fin k := fun v => if v = w then z else c v
        by_cases hB : B.Nonempty
        · obtain ⟨x, hxB⟩ := hB
          have hxS : x ∈ S := (Finset.mem_filter.mp hxB).1
          have hxz : c x = z := (Finset.mem_filter.mp hxB).2.1
          have hwx : w ≤ x := (Finset.mem_filter.mp hxB).2.2.1
          have hwadjx : H.Adj w x := (Finset.mem_filter.mp hxB).2.2.2
          have hwx_lt : w < x := lt_of_le_of_ne hwx (fun h => hwS (h ▸ hxS))
          let S' : Finset (Fin n) := insert w (S.erase x)
          have hS'U : S' ⊆ U := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact greedyStep_subset H U n hwG
            · exact hSU (Finset.mem_of_mem_erase hv')
          have hcard' : S₀.card ≤ S'.card := by
            have hwnot : w ∉ S.erase x := fun h => hwS (Finset.mem_of_mem_erase h)
            have hS'card : S'.card = S.card := by
              rw [Finset.card_insert_of_notMem hwnot, Finset.card_erase_add_one hxS]
            omega
          have huniqB : ∀ y ∈ S, c y = z → w ≤ y → H.Adj w y → y = x := by
            intro y hyS hyz hwy hwadjy
            have hwy_lt : w < y := lt_of_le_of_ne hwy (fun h => hwS (h ▸ hyS))
            rcases lt_trichotomy y x with hlt | heq | hgt
            · exact absurd (hyz.trans hxz.symm) (hc y hyS x hxS (hind w y x hwy_lt hlt hwadjx).2)
            · exact heq
            · exact absurd (hxz.trans hyz.symm) (hc x hxS y hyS (hind w x y hwx_lt hgt hwadjy).2)
          refine ⟨S', c', hS'U, hcard', ?_, ?_⟩
          · intro a ha b hb hadj heq
            rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact H.loopless.irrefl _ hadj
            · have hbS : b ∈ S := Finset.mem_of_mem_erase hb'
              have hbw : b ≠ w := fun h => hwS (h ▸ hbS)
              have hbx : b ≠ x := (Finset.mem_erase.mp hb').1
              simp only [c', ↓reduceIte, hbw] at heq
              by_cases hbm : b.val < m
              · exact greedyStep_indep H U n w hwG b (hA0_sub b hbS heq.symm hbm) hadj
              · exact hbx (huniqB b hbS heq.symm (not_lt.mp hbm) hadj)
            · have haS : a ∈ S := Finset.mem_of_mem_erase ha'
              have haw : a ≠ w := fun h => hwS (h ▸ haS)
              have hax : a ≠ x := (Finset.mem_erase.mp ha').1
              simp only [c', ↓reduceIte, haw] at heq
              by_cases ham : a.val < m
              · exact greedyStep_indep H U n a (hA0_sub a haS heq ham) w hwG hadj
              · exact hax (huniqB a haS heq (not_lt.mp ham) hadj.symm)
            · have haS : a ∈ S := Finset.mem_of_mem_erase ha'
              have hbS : b ∈ S := Finset.mem_of_mem_erase hb'
              have haw : a ≠ w := fun h => hwS (h ▸ haS)
              have hbw : b ≠ w := fun h => hwS (h ▸ hbS)
              simp only [c', haw, hbw, ↓reduceIte] at heq
              exact hc a haS b hbS hadj heq
          · intro u huG hum
            rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
            · have hu := hP u huG hlt
              have hux : u ≠ x := ne_of_lt (lt_trans hlt hwx_lt)
              have huw : u ≠ w := ne_of_lt hlt
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux, hu.1⟩),
                by simp [c', huw, hu.2]⟩
            · have : u = w := Fin.ext heq
              subst this
              exact ⟨Finset.mem_insert_self _ _, by simp [c', z]⟩
        · let S' : Finset (Fin n) := insert w S
          have hBempty : ∀ y ∈ S, c y = z → w ≤ y → ¬ H.Adj w y := by
            intro y hyS hyz hwy hadj
            exact hB ⟨y, Finset.mem_filter.mpr ⟨hyS, hyz, hwy, hadj⟩⟩
          refine ⟨S', c', ?_, ?_, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact greedyStep_subset H U n hwG
            · exact hSU hv'
          · exact hcard.trans (Finset.card_le_card (Finset.subset_insert _ _))
          · intro a ha b hb hadj heq
            rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact H.loopless.irrefl _ hadj
            · have hbw : b ≠ w := fun h => hwS (h ▸ hb')
              simp only [c', ↓reduceIte, hbw] at heq
              by_cases hbm : b.val < m
              · exact greedyStep_indep H U n w hwG b (hA0_sub b hb' heq.symm hbm) hadj
              · exact hBempty b hb' heq.symm (not_lt.mp hbm) hadj
            · have haw : a ≠ w := fun h => hwS (h ▸ ha')
              simp only [c', ↓reduceIte, haw] at heq
              by_cases ham : a.val < m
              · exact greedyStep_indep H U n a (hA0_sub a ha' heq ham) w hwG hadj
              · exact hBempty a ha' heq (not_lt.mp ham) hadj.symm
            · have haw : a ≠ w := fun h => hwS (h ▸ ha')
              have hbw : b ≠ w := fun h => hwS (h ▸ hb')
              simp only [c', haw, hbw, ↓reduceIte] at heq
              exact hc a ha' b hb' hadj heq
          · intro u huG hum
            rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
            · have hu := hP u huG hlt
              have huw : u ≠ w := ne_of_lt hlt
              exact ⟨Finset.mem_insert_of_mem hu.1, by simp [c', huw, hu.2]⟩
            · have : u = w := Fin.ext heq
              subst this
              exact ⟨Finset.mem_insert_self _ _, by simp [c', z]⟩
    · refine ⟨S, c, hSU, hcard, hc, ?_⟩
      intro u huG hum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
      · exact hP u huG hlt
      · have : u = w := Fin.ext heq
        exact absurd (this ▸ huG) hwG

private def remSet {n : ℕ} [DecidableEq (Fin n)] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => U
  | t + 1 => remSet H U t \ greedyIS H (remSet H U t)

private lemma remSet_succ_shift {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (U : Finset (Fin n)) (t : ℕ) :
    remSet H U (t + 1) = remSet H (U \ greedyIS H U) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change remSet H U (t + 1) \ greedyIS H (remSet H U (t + 1)) =
      remSet H (U \ greedyIS H U) t \ greedyIS H (remSet H (U \ greedyIS H U) t)
    rw [ih]

private lemma remSet_subset {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (U : Finset (Fin n)) :
    ∀ t, remSet H U t ⊆ U := by
  intro t
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact Finset.sdiff_subset.trans ih

private lemma remSet_card_le {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (U : Finset (Fin n)) :
    ∀ t, (remSet H U t).card ≤ U.card - t := by
  intro t
  induction t with
  | zero => simp [remSet]
  | succ t ih =>
    by_cases hne : (remSet H U t).Nonempty
    · have hpos : 0 < (greedyIS H (remSet H U t)).card :=
        Finset.card_pos.mpr (greedyIS_nonempty_of_nonempty H hne)
      have hsub : greedyIS H (remSet H U t) ⊆ remSet H U t :=
        greedyStep_subset H (remSet H U t) n
      have hsd : (remSet H U (t + 1)).card =
          (remSet H U t).card - (greedyIS H (remSet H U t)).card :=
        Finset.card_sdiff_of_subset hsub
      omega
    · have hemp : remSet H U t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [remSet, hemp]

private lemma cls_disjoint {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (U : Finset (Fin n))
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂) :
    Disjoint (greedyIS H (remSet H U t₁)) (greedyIS H (remSet H U t₂)) := by
  have hsub_rem : ∀ a b, a ≤ b → remSet H U b ⊆ remSet H U a := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | @step m _ ih => exact Finset.sdiff_subset.trans ih
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv_rem : v ∈ remSet H U (t₁ + 1) :=
    hsub_rem (t₁ + 1) t₂ hlt (greedyStep_subset H (remSet H U t₂) n hv2)
  exact (Finset.mem_sdiff.mp hv_rem).2 hv1

private lemma indiff_greedy_sum_bound {n : ℕ} [DecidableEq (Fin n)]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hind : IsIndiff H) :
    ∀ (k : ℕ) (U S : Finset (Fin n)), S ⊆ U →
      ∀ (κ' : Fin n → ℕ), (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → κ' x ≠ κ' y) →
      ∀ (T : Finset ℕ), T.card ≤ k →
        (S.filter fun v => κ' v ∈ T).card ≤
          ∑ t ∈ Finset.range k, (greedyIS H (remSet H U t)).card := by
  intro k
  induction k with
  | zero =>
    intro U S _ κ' _ T hTk
    have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTk)
    simp [hT]
  | succ k ih =>
    intro U S hSU κ' hκ' T hTk
    let S₀ : Finset (Fin n) := S.filter fun v => κ' v ∈ T
    have hS₀U : S₀ ⊆ U := (Finset.filter_subset _ _).trans hSU
    let eT : T ≃ Fin T.card := T.equivFin
    let c₀ : Fin n → Fin (k + 1) := fun v =>
      if hv : κ' v ∈ T then ⟨(eT ⟨κ' v, hv⟩).val, lt_of_lt_of_le (eT ⟨κ' v, hv⟩).isLt hTk⟩
      else ⟨0, Nat.succ_pos k⟩
    have hc₀ : ∀ x ∈ S₀, ∀ y ∈ S₀, H.Adj x y → c₀ x ≠ c₀ y := by
      intro x hx y hy hadj heq
      have hxT : κ' x ∈ T := (Finset.mem_filter.mp hx).2
      have hyT : κ' y ∈ T := (Finset.mem_filter.mp hy).2
      simp only [c₀, hxT, hyT, ↓reduceDIte, Fin.mk.injEq] at heq
      have hfin : eT ⟨κ' x, hxT⟩ = eT ⟨κ' y, hyT⟩ := Fin.ext heq
      have hval : κ' x = κ' y := congrArg Subtype.val (eT.injective hfin)
      exact hκ' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hadj hval
    obtain ⟨S', c', hS'U, hcard, hc', hP⟩ :=
      exchange_induction H hind U (Nat.succ_pos k) S₀ hS₀U c₀ hc₀ n le_rfl
    have hGsub : greedyIS H U ⊆ S' := fun u hu => (hP u hu u.isLt).1
    have hzero_eq : ∀ v ∈ S', c' v = ⟨0, Nat.succ_pos k⟩ → v ∈ greedyIS H U := by
      intro v hvS hcv
      by_contra hvnot
      obtain ⟨u, huG, _, hadj⟩ := greedyIS_max H U (hS'U hvS) hvnot
      have hu := hP u huG u.isLt
      exact hc' u hu.1 v hvS hadj (hu.2.trans hcv.symm)
    let S₁ : Finset (Fin n) := S' \ greedyIS H U
    have hS₁U : S₁ ⊆ U \ greedyIS H U := fun v hv =>
      Finset.mem_sdiff.mpr ⟨hS'U (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
    let T₁ : Finset ℕ := (Finset.range (k + 1)).erase 0
    have hT₁card : T₁.card ≤ k := by
      have : T₁.card = k := by simp [T₁]
      omega
    have hS₁_eq : S₁.filter (fun v => (c' v).val ∈ T₁) = S₁ := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hv
      have hvS' := (Finset.mem_sdiff.mp hv).1
      have hvnotG := (Finset.mem_sdiff.mp hv).2
      have hne0 : (c' v).val ≠ 0 := fun h0 => hvnotG (hzero_eq v hvS' (Fin.ext h0))
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_range.mpr (c' v).isLt⟩
    have hIH := ih (U \ greedyIS H U) S₁ hS₁U (fun v => (c' v).val)
      (fun x hx y hy hadj heq => hc' x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
        hadj (Fin.ext heq)) T₁ hT₁card
    rw [hS₁_eq] at hIH
    have hsum_shift : ∑ t ∈ Finset.range (k + 1), (greedyIS H (remSet H U t)).card =
        (greedyIS H U).card +
          ∑ t ∈ Finset.range k, (greedyIS H (remSet H (U \ greedyIS H U) t)).card := by
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [remSet_succ_shift]
    have hsplit : S'.card = (greedyIS H U).card + S₁.card := by
      have hsd : S₁.card = S'.card - (greedyIS H U).card := Finset.card_sdiff_of_subset hGsub
      have hle := Finset.card_le_card hGsub
      omega
    rw [hsum_shift]
    change S₀.card ≤ _
    omega

lemma unitInterval_cds :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsUnitIntervalGraph G → IsCDSColorable G := by
  intro V _ G ⟨f, hf⟩
  classical
  let n : ℕ := Fintype.card V
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => f (e₀ i))
  let e : Fin n ≃ V := σ.trans e₀
  have hmono : Monotone (fun i : Fin n => f (e i)) := fun _ _ hab =>
    Tuple.monotone_sort (fun i : Fin n => f (e₀ i)) hab
  let H : SimpleGraph (Fin n) := G.comap e
  have hind : IsIndiff H := by
    intro i j k hij hjk hik
    have h1 : f (e i) ≤ f (e j) := hmono hij.le
    have h2 : f (e j) ≤ f (e k) := hmono hjk.le
    have hd : |f (e i) - f (e k)| ≤ 1 := ((hf (e i) (e k)).mp hik).2
    rw [abs_le] at hd
    constructor
    · exact (hf (e i) (e j)).mpr ⟨fun h => ne_of_lt hij (e.injective h), abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact (hf (e j) (e k)).mpr ⟨fun h => ne_of_lt hjk (e.injective h), abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let cls : ℕ → Finset (Fin n) := fun t => greedyIS H (remSet H Finset.univ t)
  have hcover : ∀ v : Fin n, ∃ t ∈ Finset.range n, v ∈ cls t := by
    intro v
    have hv_not : v ∉ remSet H Finset.univ n := by
      have hle := remSet_card_le H Finset.univ n
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.le_zero,
        Finset.card_eq_zero] at hle
      rw [hle]; simp
    have haux : ∀ m, v ∉ remSet H Finset.univ m → ∃ t ∈ Finset.range m, v ∈ cls t := by
      intro m
      induction m with
      | zero => intro h; exact absurd (Finset.mem_univ v) h
      | succ m ih =>
        intro hnot
        by_cases hm : v ∈ remSet H Finset.univ m
        · have hmem : v ∈ cls m := by
            by_contra hc
            exact hnot (Finset.mem_sdiff.mpr ⟨hm, hc⟩)
          exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hmem⟩
        · obtain ⟨t, ht, hmem⟩ := ih hm
          exact ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)), hmem⟩
    exact haux n hv_not
  let κH : Fin n → ℕ := fun v => ∑ t ∈ Finset.range n, if v ∈ cls t then t else 0
  have hκH_eq : ∀ v t, t ∈ Finset.range n → v ∈ cls t → κH v = t := by
    intro v t ht hmem
    simp only [κH]
    rw [Finset.sum_eq_single t]
    · simp [hmem]
    · intro s _ hne
      have hdisj : Disjoint (cls s) (cls t) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact cls_disjoint H Finset.univ hlt
        · exact (cls_disjoint H Finset.univ hgt).symm
      have : v ∉ cls s := Finset.disjoint_right.mp hdisj hmem
      simp [this]
    · intro h; exact absurd ht h
  let κ : V → ℕ := fun u => κH (e.symm u)
  refine ⟨κ, ?_, ?_⟩
  · intro u v huv heq
    have hHadj : H.Adj (e.symm u) (e.symm v) := by
      simpa [H] using huv
    obtain ⟨t₁, ht₁, hm₁⟩ := hcover (e.symm u)
    obtain ⟨t₂, ht₂, hm₂⟩ := hcover (e.symm v)
    have ht : t₁ = t₂ := by
      rw [← hκH_eq (e.symm u) t₁ ht₁ hm₁, ← hκH_eq (e.symm v) t₂ ht₂ hm₂]
      exact heq
    subst ht
    exact greedyStep_indep H (remSet H Finset.univ t₁) n _ hm₁ _ hm₂ hHadj
  · intro κ' hκ' k T hTk
    refine ⟨Finset.range k, by simp, ?_⟩
    have hLHS : (Finset.univ.filter fun u : V => κ' u ∈ T).card =
        (Finset.univ.filter fun v : Fin n => κ' (e v) ∈ T).card := by
      refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu; simpa using hu
      · intro u _ v _ h; exact e.symm.injective h
      · intro v hv; exact ⟨e v, by simpa using hv, by simp⟩
    have hbound := indiff_greedy_sum_bound H hind k Finset.univ Finset.univ (Finset.Subset.refl _)
      (fun v => κ' (e v)) (fun x _ y _ hadj => hκ' (e x) (e y) hadj) T hTk
    have hRHS : ∑ t ∈ Finset.range k, (cls t).card =
        (Finset.univ.filter fun u : V => κ u ∈ Finset.range k).card := by
      have hbi : (Finset.univ.filter fun v : Fin n => κH v ∈ Finset.range k) =
          (Finset.range k).biUnion cls := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        obtain ⟨t, ht, hmem⟩ := hcover v
        have hkt := hκH_eq v t ht hmem
        constructor
        · intro hk; exact ⟨t, hkt ▸ hk, hmem⟩
        · rintro ⟨s, hs, hms⟩
          have hs_lt : s < n := by
            by_contra hge
            have hle := remSet_card_le H Finset.univ s
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            have hemp : remSet H Finset.univ s = ∅ :=
              Finset.card_eq_zero.mp (by omega)
            have : v ∈ remSet H Finset.univ s := greedyStep_subset H _ n hms
            rw [hemp] at this; simp at this
          rw [hκH_eq v s (Finset.mem_range.mpr hs_lt) hms]
          exact hs
      have hsum : ∑ t ∈ Finset.range k, (cls t).card =
          ((Finset.range k).biUnion cls).card := by
        rw [Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact cls_disjoint H Finset.univ hlt
        · exact (cls_disjoint H Finset.univ hgt).symm
      rw [hsum, ← hbi]
      refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
      · intro v hv; simpa [κ] using hv
      · intro v _ w _ h; exact e.injective h
      · intro u hu; exact ⟨e.symm u, by simpa [κ] using hu, by simp⟩
    rw [hLHS, ← hRHS]
    exact hbound

end OMA.P_mo_223548_c2

theorem OMA.solution : type_of% @OMA.S_mo_223548_c2.main :=
  ⟨OMA.P_mo_223548_c2.completeMultipartite_cds,
   OMA.P_mo_223548_c2.unbalancedSplit_cds,
   OMA.P_mo_223548_c2.scd_incomp_cds,
   OMA.P_mo_223548_c2.hasSCD_finset,
   OMA.P_mo_223548_c2.hasSCD_pi_fin,
   OMA.P_mo_223548_c2.unitInterval_cds⟩
