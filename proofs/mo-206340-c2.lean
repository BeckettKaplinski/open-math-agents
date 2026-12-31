import OMAStatements.S_mo_206340_c2

open Polynomial Module OMA.S_mo_206340_c2

private theorem countBound {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0)
    (A B : Finset K) (hB : B ⊆ A) (ha : ∀ x ∈ A, p.IsRoot x)
    (hb : ∀ x ∈ B, (derivative p).IsRoot x) :
    A.card + B.card ≤ p.natDegree := by
  classical
  have hs : A ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (ha x hx))
  calc
    A.card + B.card = ∑ x ∈ A, (1 + if x ∈ B then 1 else 0 : ℕ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        show A.filter (· ∈ B) = B from by ext x; simp only [Finset.mem_filter]; exact
          ⟨And.right, fun h => ⟨hB h, h⟩⟩]
      simp
    _ ≤ ∑ x ∈ A, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      rw [count_roots]
      split
      · rename_i h
        exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨ha x hx, hb x h⟩
      · exact (rootMultiplicity_pos hp).mpr (ha x hx)
    _ ≤ ∑ x ∈ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _)
    _ ≤ p.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' p

theorem OMA.solution : type_of% @OMA.S_mo_206340_c2.main := by
  classical
  intro K _ d S T
  let F := conditions K d S T
  constructor
  · have h := F.finrank_range_add_finrank_ker
    rw [(degreeLTEquiv K (d+1)).finrank_eq, finrank_pi, Fintype.card_fin] at h
    have hr := F.range.finrank_le
    simp only [finrank_pi, Fintype.card_sum, Fintype.card_coe] at hr
    change d + 1 - (S.card + T.card) ≤ finrank K F.ker
    omega
  · let n := d + 1 - (S.card + (S ∩ T).card)
    obtain ⟨R, hR, hc⟩ := Finset.exists_subset_card_eq
      (min_le_left (T \ S).card (n / 2))
    have hd : Disjoint S R := Finset.disjoint_left.mpr fun _ hs hr =>
      (Finset.mem_sdiff.mp (hR hr)).2 hs
    let m := S.card + (S ∩ T).card + 2 * R.card
    -- Record the missing values and the coefficients starting at degree m.
    let incl := (degreeLT K (d+1)).subtype.comp F.ker.subtype
    let E : F.ker →ₗ[K] (↥R → K) × (Fin (d+1-m) → K) :=
      (LinearMap.pi fun x : ↥R => (leval (x : K)).comp incl).prod
        (LinearMap.pi fun i : Fin (d+1-m) => (lcoeff K (m+i.val)).comp incl)
    have hin : ∀ f, E f = 0 → f = 0 := by
      intro f hf
      let p : K[X] := f.val.val
      suffices p = 0 from Subtype.ext (Subtype.ext this)
      by_contra hp
      have hF := LinearMap.mem_ker.mp f.property
      have ha : ∀ x ∈ S ∪ R, p.IsRoot x := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact congrFun hF (Sum.inl ⟨x,h⟩)
        · exact congrFun (congrArg Prod.fst hf) ⟨x,h⟩
      have hb : ∀ x ∈ (S ∩ T) ∪ R, (derivative p).IsRoot x := by
        intro x hx
        have ht : x ∈ T := (Finset.mem_union.mp hx).elim
          (fun h => (Finset.mem_inter.mp h).2) (fun h => (Finset.mem_sdiff.mp (hR h)).1)
        exact congrFun hF (Sum.inr ⟨x,ht⟩)
      have h := countBound hp _ _ (Finset.union_subset_union Finset.inter_subset_left
        (Finset.Subset.refl R)) ha hb
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint (hd.mono_left Finset.inter_subset_left)] at h
      have hm : m ≤ p.natDegree := by unfold m; omega
      have hu : p.natDegree < d+1 :=
        (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp f.val.property)
      let i : Fin (d+1-m) := ⟨p.natDegree-m, by omega⟩
      have hz : p.coeff (m + (p.natDegree-m)) = 0 :=
        congrFun (congrArg Prod.snd hf) i
      rw [Nat.add_sub_of_le hm] at hz
      exact leadingCoeff_ne_zero.mpr hp hz
    have hi : Function.Injective E := by
      intro a b hab
      apply sub_eq_zero.mp
      apply hin
      suffices E (a - b) + E b = 0 + E b from add_right_cancel this
      exact (E.map_add (a-b) b).symm.trans ((congrArg E (sub_add_cancel a b)).trans
        (hab.trans (zero_add (E b)).symm))
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_coe, Fintype.card_fin] at h
    change finrank K F.ker ≤ n - min (T \ S).card (n / 2)
    unfold m at h
    unfold n at *
    omega
