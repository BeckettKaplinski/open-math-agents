import OMAReductions.R_aharoni_berger_ziv_common_independent_set_cover_R1

-- Credit: @Qwert-ly
-- Credit: @para1lel
-- Credit: @cenyejinxi
-- R. Aharoni, E. Berger and R. Ziv (The edge covering number of the intersection of two matroids,
-- Discrete Math. 312 (2012) 81–85)

namespace ABZTwo

open Set ENat

variable {α : Type*} [Finite α] {M : Matroid α} {A B C D U V X : Set α}

private lemma card_union (h : Disjoint A B) :
    (A ∪ B).ncard = A.ncard + B.ncard := by
  have he := encard_union_eq h
  rw [← (toFinite (A ∪ B)).cast_ncard_eq, ← (toFinite A).cast_ncard_eq,
    ← (toFinite B).cast_ncard_eq] at he
  exact_mod_cast he

private lemma card_lt (h : A ⊂ B) : A.ncard < B.ncard := by
  obtain ⟨x, hx, hx'⟩ := exists_of_ssubset h
  have hc := ncard_le_ncard (insert_subset hx h.subset) (toFinite B)
  rw [ncard_insert_of_notMem hx' (toFinite A)] at hc
  exact hc

-- Work with natural ranks so the arithmetic below also permits cancellation.
private noncomputable def r (N : Matroid α) (T : Set α) : ℕ := (N.eRk T).toNat

private lemma cast_r (N : Matroid α) (T : Set α) : (r N T : ℕ∞) = N.eRk T := by
  obtain ⟨I, hI⟩ := N.exists_isBasis' T
  unfold r
  rw [← hI.encard_eq_eRk, ← ncard_def, (toFinite I).cast_ncard_eq]

omit [Finite α] in
private lemma r_indep (h : M.Indep A) : r M A = A.ncard := by
  rw [r, h.eRk_eq_encard, ncard_def]

private lemma indep_of_le (h : A.ncard ≤ r M A) : M.Indep A := by
  apply (M.isRkFinite_of_finite (toFinite A)).indep_of_encard_le_eRk
  rw [← (toFinite A).cast_ncard_eq, ← cast_r]
  exact_mod_cast h

private lemma r_mono (N : Matroid α) (h : A ⊆ B) : r N A ≤ r N B := by
  have ht := N.eRk_mono h
  rw [← cast_r N A, ← cast_r N B] at ht
  exact_mod_cast ht

private lemma r_bound (N : Matroid α) (S T : Set α) :
    r N (S ∪ T) ≤ r N S + T.ncard := by
  have ht := N.eRk_union_le_eRk_add_encard S T
  rw [← cast_r N (S ∪ T), ← cast_r N S, ← (toFinite T).cast_ncard_eq] at ht
  exact_mod_cast ht

private lemma submod (N : Matroid α) (S T : Set α) :
    r N (S ∩ T) + r N (S ∪ T) ≤ r N S + r N T := by
  have ht := N.eRk_inter_add_eRk_union_le S T
  rw [← cast_r N (S ∩ T), ← cast_r N (S ∪ T), ← cast_r N S, ← cast_r N T] at ht
  exact_mod_cast ht

private lemma diminishing (N : Matroid α) (h : C ⊆ D) (T : Set α) :
    r N C + r N (D ∪ T) ≤ r N D + r N (C ∪ T) := by
  have h₁ := r_mono N (show C ⊆ D ∩ (C ∪ T) by tauto_set)
  have h₂ := submod N D (C ∪ T)
  rw [show D ∪ (C ∪ T) = D ∪ T by tauto_set] at h₂
  omega

-- The two available rank increments must pay for every subset of X.
private def Enough (N : Matroid α) (L R S : Set α) : Prop :=
  ∀ T ⊆ S, r N L + r N R + T.ncard ≤ r N (L ∪ T) + r N (R ∪ T)

private def Split (N : Matroid α) (L R S : Set α) : Prop :=
  ∃ P Q : Set α, P ∪ Q = S ∧ Disjoint P Q ∧
    r N L + P.ncard ≤ r N (L ∪ P) ∧ r N R + Q.ncard ≤ r N (R ∪ Q)

-- For a tight set T, assigning its parts P and Q leaves enough rank on X ∖ T.
private lemma after_tight {T P Q : Set α} (h : Enough M U V X) (ht : T ⊆ X)
    (he : r M U + r M V + T.ncard = r M (U ∪ T) + r M (V ∪ T))
    (hpq : P ∪ Q = T) : Enough M (U ∪ P) (V ∪ Q) (X \ T) := by
  intro Y hy
  have h₀ := h (T ∪ Y) (by tauto_set)
  rw [card_union (show Disjoint T Y by tauto_set), ← union_assoc, ← union_assoc] at h₀
  have h₁ := diminishing M (show U ∪ P ⊆ U ∪ T by tauto_set) Y
  have h₂ := diminishing M (show V ∪ Q ⊆ V ∪ T by tauto_set) Y
  omega

omit [Finite α] in
private lemma split_singleton {x : α} (hx : x ∈ X) (h : Enough M U V X) :
    Split M U V {x} := by
  have h₀ := h {x} (singleton_subset_iff.mpr hx)
  rw [ncard_singleton] at h₀
  by_cases hu : r M U + 1 ≤ r M (U ∪ {x})
  · refine ⟨{x}, ∅, by simp, by simp, ?_, by simp⟩
    rw [ncard_singleton]
    exact hu
  · refine ⟨∅, {x}, by simp, by simp, by simp, ?_⟩
    rw [ncard_singleton]
    omega

-- In the absence of a proper nonempty tight set, one unit of slack suffices.
private lemma after_singleton {x : α} {P Q : Set α} (hx : x ∈ X)
    (hs : ∀ T : Set α, T ⊂ X → T.Nonempty →
      r M U + r M V + T.ncard < r M (U ∪ T) + r M (V ∪ T))
    (hpq : P ∪ Q = {x}) (hd : Disjoint P Q) :
    Enough M (U ∪ P) (V ∪ Q) (X \ {x}) := by
  intro Y hy
  rcases Y.eq_empty_or_nonempty with rfl | hn
  · simp
  have hproper : Y ⊂ X :=
    ⟨hy.trans sdiff_subset, fun hxy => (hy (hxy hx)).2 (mem_singleton x)⟩
  have h₀ := hs Y hproper hn
  have hc := card_union hd
  rw [hpq, ncard_singleton] at hc
  have h₁ := r_bound M U P
  have h₂ := r_bound M V Q
  have h₃ := r_mono M (show U ∪ Y ⊆ (U ∪ P) ∪ Y by tauto_set)
  have h₄ := r_mono M (show V ∪ Y ⊆ (V ∪ Q) ∪ Y by tauto_set)
  omega

private lemma combine {T P Q : Set α} (ht : T ⊆ X) (hpq : P ∪ Q = T)
    (hd : Disjoint P Q) (hp : r M U + P.ncard ≤ r M (U ∪ P))
    (hq : r M V + Q.ncard ≤ r M (V ∪ Q))
    (hs : Split M (U ∪ P) (V ∪ Q) (X \ T)) : Split M U V X := by
  obtain ⟨I, J, hij, hd', hi, hj⟩ := hs
  refine ⟨P ∪ I, Q ∪ J, ?_, ?_, ?_, ?_⟩
  · calc
      P ∪ I ∪ (Q ∪ J) = (P ∪ Q) ∪ (I ∪ J) := by ac_rfl
      _ = T ∪ (X \ T) := by rw [hpq, hij]
      _ = X := union_sdiff_cancel ht
  · have hPT : P ⊆ T := by rw [← hpq]; exact subset_union_left
    have hQT : Q ⊆ T := by rw [← hpq]; exact subset_union_right
    have hI : I ⊆ X \ T := by rw [← hij]; exact subset_union_left
    have hJ : J ⊆ X \ T := by rw [← hij]; exact subset_union_right
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hx with hxP | hxI
    · rcases hy with hyQ | hyJ
      · exact Set.disjoint_left.mp hd hxP hyQ
      · exact (hJ hyJ).2 (hPT hxP)
    · rcases hy with hyQ | hyJ
      · exact (hI hxI).2 (hQT hyQ)
      · exact Set.disjoint_left.mp hd' hxI hyJ
  · rw [card_union (show Disjoint P I by tauto_set), ← union_assoc]
    omega
  · rw [card_union (show Disjoint Q J by tauto_set), ← union_assoc]
    omega

private lemma partition_rank (h : Enough M U V X) : Split M U V X := by
  suffices main : ∀ k : ℕ, ∀ S L R : Set α, S.ncard = k →
      Enough M L R S → Split M L R S from main X.ncard X U V rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S L R hk hall
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, ∅, by simp⟩
    have finish : ∀ T P Q : Set α, T ⊆ S → T.Nonempty → P ∪ Q = T → Disjoint P Q →
        r M L + P.ncard ≤ r M (L ∪ P) → r M R + Q.ncard ≤ r M (R ∪ Q) →
        Enough M (L ∪ P) (R ∪ Q) (S \ T) → Split M L R S := by
      intro T P Q ht hn hpq hd hp hq hrest
      obtain ⟨y, hy⟩ := hn
      have hlt : S \ T ⊂ S := ⟨sdiff_subset, fun hs => (hs (ht hy)).2 hy⟩
      exact combine ht hpq hd hp hq
        (ih _ ((card_lt hlt).trans_eq hk) (S \ T) (L ∪ P) (R ∪ Q) rfl hrest)
    by_cases tight : ∃ T : Set α, T ⊂ S ∧ T.Nonempty ∧
        r M L + r M R + T.ncard = r M (L ∪ T) + r M (R ∪ T)
    · obtain ⟨T, ht, hn, he⟩ := tight
      obtain ⟨P, Q, hpq, hd, hp, hq⟩ :=
        ih T.ncard ((card_lt ht).trans_eq hk) T L R rfl
          (fun Y hy => hall Y (hy.trans ht.subset))
      exact finish T P Q ht.subset hn hpq hd hp hq (after_tight hall ht.subset he hpq)
    · have hs : ∀ T : Set α, T ⊂ S → T.Nonempty →
          r M L + r M R + T.ncard < r M (L ∪ T) + r M (R ∪ T) := by
        intro T ht hn
        exact lt_of_le_of_ne (hall T ht.subset) fun he => tight ⟨T, ht, hn, he⟩
      obtain ⟨P, Q, hpq, hd, hp, hq⟩ := split_singleton hx hall
      exact finish {x} P Q (singleton_subset_iff.mpr hx) ⟨x, mem_singleton x⟩
        hpq hd hp hq (after_singleton hx hs hpq hd)

private lemma extend_indep (hu : M.Indep U) (hd : Disjoint U X)
    (hr : r M U + X.ncard ≤ r M (U ∪ X)) : M.Indep (U ∪ X) := by
  apply indep_of_le
  rw [card_union hd, ← r_indep hu]
  exact hr

-- Hold U and V fixed on opposite sides, then redistribute A.
private lemma redistribute (ha : M.Indep A) (hb : M.Indep (U ∪ V))
    (hd : Disjoint U V) (hd' : Disjoint A (U ∪ V)) :
    ∃ P Q : Set α, P ∪ Q = A ∧ Disjoint P Q ∧ M.Indep (U ∪ P) ∧ M.Indep (V ∪ Q) := by
  have hu := hb.subset (show U ⊆ U ∪ V from subset_union_left)
  have hv := hb.subset (show V ⊆ U ∪ V from subset_union_right)
  have hall : Enough M U V A := by
    intro T ht
    have hr := submod M (U ∪ T) (V ∪ T)
    rw [show (U ∪ T) ∩ (V ∪ T) = T by tauto_set,
      show (U ∪ T) ∪ (V ∪ T) = (U ∪ V) ∪ T by tauto_set, r_indep (ha.subset ht)] at hr
    have hm := r_mono M (show U ∪ V ⊆ (U ∪ V) ∪ T from subset_union_left)
    rw [r_indep hb, card_union hd] at hm
    rw [r_indep hu, r_indep hv]
    omega
  obtain ⟨P, Q, hpq, hdis, hp, hq⟩ := partition_rank hall
  exact ⟨P, Q, hpq, hdis, extend_indep hu (by tauto_set) hp,
    extend_indep hv (by tauto_set) hq⟩

private def Good (N : Matroid α) (S : Set α) : Prop := N.Indep S ∧ N.Indep Sᶜ

-- Move U into A. Extend the new first class to a basis of U ∪ A so that
-- the set W moved in the other direction has at most as many elements as U.
private lemma exchange_block (ha : Good M A) (hu : U ⊆ Aᶜ) :
    ∃ W ⊆ A, W.ncard ≤ U.ncard ∧ Good M (U ∪ (A \ W)) := by
  let V := Aᶜ \ U
  have hv : U ∪ V = Aᶜ := union_sdiff_cancel hu
  have hd : Disjoint U V := disjoint_sdiff_right
  obtain ⟨P, Q, hpq, _, hp, hq⟩ :=
    redistribute ha.1 (show M.Indep (U ∪ V) by rw [hv]; exact ha.2)
      hd (by rw [hv]; tauto_set)
  obtain ⟨J, hj, hsub⟩ :=
    hp.subset_isBasis'_of_subset (show U ∪ P ⊆ U ∪ A by tauto_set)
  have hj' := hj.subset
  have hr := r_mono M (show A ⊆ U ∪ A from subset_union_right)
  have he : r M (U ∪ A) = J.ncard := by
    rw [r, ← hj.encard_eq_eRk, ncard_def]
  rw [r_indep ha.1, he] at hr
  have hUJ : U ⊆ J := subset_union_left.trans hsub
  have hJU : J ⊆ U ∪ A := hj.subset
  have h1 : J ∪ (A \ J) = J ∪ A := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hx | ⟨hxA, _⟩)
      · exact Or.inl hx
      · exact Or.inr hxA
    · rintro (hx | hxA)
      · exact Or.inl hx
      · by_cases hxJ : x ∈ J
        · exact Or.inl hxJ
        · exact Or.inr ⟨hxA, hxJ⟩
  have h2 : J ∪ A = U ∪ A := by
    apply Subset.antisymm
    · exact union_subset hJU subset_union_right
    · exact union_subset (hUJ.trans subset_union_left) subset_union_right
  have hc := card_union (show Disjoint J (A \ J) from disjoint_sdiff_right)
  have hdUA : Disjoint U A :=
    Set.disjoint_left.mpr fun x hx hxA => (hu hx) hxA
  have hcUA := card_union hdUA
  rw [h1, h2, hcUA] at hc
  refine ⟨A \ J, sdiff_subset, ?_, ?_⟩
  · clear * - hr hc
    omega
  have h3 : U ∪ (A \ (A \ J)) = J := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hxU | ⟨hxA, hxAJ⟩)
      · exact hUJ hxU
      · by_contra hxJ
        exact hxAJ ⟨hxA, hxJ⟩
    · intro hxJ
      rcases hJU hxJ with hxU | hxA
      · exact Or.inl hxU
      · exact Or.inr ⟨hxA, fun h => h.2 hxJ⟩
  rw [h3]
  refine ⟨hj.indep, hq.subset ?_⟩
  intro x hx
  have hxJ : x ∉ J := by simpa using hx
  by_cases hxA : x ∈ A
  · right
    rcases (show x ∈ P ∪ Q by rwa [hpq]) with hxP | hxQ
    · exact (hxJ (hsub (Or.inr hxP))).elim
    · exact hxQ
  · left
    have hxUV : x ∈ U ∪ V := by
      rw [hv]
      exact hxA
    rcases hxUV with hxU | hxV
    · exact (hxJ (hUJ hxU)).elim
    · exact hxV

private def mismatch (S T : Set α) := (S \ T) ∪ (T \ S)

omit [Finite α] in
private lemma mismatch_comm (S T : Set α) : mismatch S T = mismatch T S :=
  union_comm _ _

-- All of B ∖ A now agree. Moving even one element of A ∖ B back would
-- strictly decrease the number of disagreements.
private lemma optimum_indep (ha : Good M A)
    (hmin : ∀ S, Good M S → (mismatch A B).ncard ≤ (mismatch S B).ncard) :
    M.Indep (mismatch A B) := by
  obtain ⟨W, _, hc, hs⟩ := exchange_block ha (show B \ A ⊆ Aᶜ by tauto_set)
  have hm := hmin _ hs
  have sub : mismatch ((B \ A) ∪ (A \ W)) B ⊆ ((A \ B) \ W) ∪ W := by
    unfold mismatch
    tauto_set
  have hle := hm.trans (ncard_le_ncard sub (toFinite _))
  unfold mismatch at hle
  rw [card_union (show Disjoint (A \ B) (B \ A) by tauto_set),
    card_union (show Disjoint ((A \ B) \ W) W by tauto_set)] at hle
  have hin : A \ B ⊆ (A \ B) \ W := by
    by_contra hn
    have hlt := card_lt (show (A \ B) \ W ⊂ A \ B from ⟨sdiff_subset, hn⟩)
    omega
  apply hs.1.subset
  unfold mismatch
  tauto_set

private lemma best_pair {N : Matroid α} (ha : Good M A) (hb : Good N B) :
    ∃ S T : Set α, Good M S ∧ Good N T ∧
      M.Indep (mismatch S T) ∧ N.Indep (mismatch S T) := by
  classical
  have hex : ∃ k : ℕ, ∃ S T : Set α, Good M S ∧ Good N T ∧ (mismatch S T).ncard = k :=
    ⟨_, A, B, ha, hb, rfl⟩
  obtain ⟨S, T, hs, ht, he⟩ := Nat.find_spec hex
  refine ⟨S, T, hs, ht, optimum_indep hs ?_, ?_⟩
  · intro C hc
    rw [he]
    exact Nat.find_min' hex ⟨C, T, hc, ht, rfl⟩
  · rw [mismatch_comm]
    apply optimum_indep ht
    intro C hc
    rw [mismatch_comm T S, mismatch_comm C S, he]
    exact Nat.find_min' hex ⟨S, C, hs, hc, rfl⟩

omit [Finite α] in
private lemma first_class {I : Fin 2 → Set α} (hi : ∀ j, M.Indep (I j))
    (hcov : (⋃ j, I j) = univ) : Good M (I 0) := by
  refine ⟨hi 0, (hi 1).subset ?_⟩
  intro x hx
  have hx' : x ∈ ⋃ j, I j := by rw [hcov]; exact mem_univ x
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
  fin_cases j
  · exact (hx hj).elim
  · exact hj

private lemma three {N : Matroid α} (ha : Good M A) (hb : Good N B) :
    ∃ S : Fin 3 → Set α, (∀ j, M.Indep (S j) ∧ N.Indep (S j)) ∧ (⋃ j, S j) = univ := by
  obtain ⟨P, Q, hp, hq, hm, hn⟩ := best_pair ha hb
  let S : Fin 3 → Set α := ![P ∩ Q, Pᶜ ∩ Qᶜ, mismatch P Q]
  refine ⟨S, ?_, eq_univ_of_forall ?_⟩
  · intro j
    fin_cases j
    · exact ⟨hp.1.subset inter_subset_left, hq.1.subset inter_subset_right⟩
    · exact ⟨hp.2.subset inter_subset_left, hq.2.subset inter_subset_right⟩
    · exact ⟨hm, hn⟩
  · intro x
    apply mem_iUnion.mpr
    by_cases hxp : x ∈ P
    · by_cases hxq : x ∈ Q
      · exact ⟨0, hxp, hxq⟩
      · exact ⟨2, Or.inl ⟨hxp, hxq⟩⟩
    · by_cases hxq : x ∈ Q
      · exact ⟨2, Or.inr ⟨hxq, hxp⟩⟩
      · exact ⟨1, hxp, hxq⟩

end ABZTwo

theorem OMA.solution : OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1.H1 := by
  intro n M₁ M₂ _ _ _ _ h₁ h₂
  obtain ⟨I, hi, _, hI⟩ := h₁
  obtain ⟨J, hj, _, hJ⟩ := h₂
  exact ABZTwo.three (ABZTwo.first_class hi hI) (ABZTwo.first_class hj hJ)
