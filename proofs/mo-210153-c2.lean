import OMAStatements.S_mo_210153_c2

open OMA.S_mo_210153_c2
open scoped RealInnerProductSpace

namespace DistanceSelection

variable {N d n : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))

/-- 把两个索引集间的距离和化成两个二阶矩和一个内积。 -/
private lemma crossSum (T B : Finset (Fin N)) :
    (∑ i ∈ T, weight X B i) =
      (B.card : ℝ) * (∑ i ∈ T, ‖X i‖ ^ 2) -
      2 * ⟪∑ i ∈ T, X i, ∑ j ∈ B, X j⟫ +
      (T.card : ℝ) * (∑ j ∈ B, ‖X j‖ ^ 2) := by
  simp only [weight, norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, ← sum_inner]

/-- 线性上界的精确误差，等势条件使两个二阶矩的系数分别相等。 -/
private lemma gap (T B : Finset (Fin N)) (h : T.card = B.card) :
    score X T + 2 * ‖(∑ i ∈ T, X i) - ∑ i ∈ B, X i‖ ^ 2 + score X B =
      2 * ∑ i ∈ T, weight X B i := by
  change (∑ i ∈ T, weight X T i) + _ + (∑ i ∈ B, weight X B i) = _
  rw [crossSum, crossSum, crossSum, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, h]
  ring

private lemma weights_le (w : Fin N → ℝ) (t : ℝ) {A U T : Finset (Fin N)}
    (hT : T.card = n) (hA : A ⊆ T) (hU : T ⊆ A ∪ U) :
    (∑ i ∈ T, w i) ≤ upper n w A U t := by
  have hd : T \ A ⊆ U := by
    intro i hi
    obtain ⟨hit, hia⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (hU hit)).resolve_left hia
  calc
    (∑ i ∈ T, w i) = (n : ℝ) * t + ∑ i ∈ T, (w i - t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT]
      ring
    _ = (n : ℝ) * t + (∑ i ∈ A, (w i - t)) + ∑ i ∈ T \ A, (w i - t) := by
      rw [← Finset.sum_sdiff hA]
      ring
    _ ≤ upper n w A U t := by
      unfold upper
      apply add_le_add_right
      calc
        _ ≤ ∑ i ∈ T \ A, max (w i - t) 0 :=
          Finset.sum_le_sum (fun _ _ => le_max_left _ _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => le_max_right _ _)

/-- 一次成功的剪枝同时约束该节点下的所有可行解。 -/
private lemma prune_sound {A U B T : Finset (Fin N)} (hB : B.card = n)
    (hp : prune X n A U B = true) (hT : T.card = n) (hA : A ⊆ T) (hU : T ⊆ A ∪ U) :
    score X T + 2 * ‖(∑ i ∈ T, X i) - ∑ i ∈ B, X i‖ ^ 2 ≤ score X B := by
  unfold prune at hp
  obtain ⟨i, _, hi⟩ := of_decide_eq_true hp
  have hw := (weights_le (weight X B) (weight X B i) hT hA hU).trans hi
  linarith only [hw, gap X T B (hT.trans hB.symm)]

/-- B 的最小权重恰好分隔内外两组点，此阈值使根节点的上界取等。 -/
private lemma root_prune {B : Finset (Fin N)} (hB : B.card = n)
    (hs : ∀ i ∈ B, ∀ j ∉ B, weight X B j ≤ weight X B i) (hn : 0 < n) :
    prune X n ∅ Finset.univ B = true := by
  obtain ⟨i, hi, hmin⟩ := B.exists_min_image (weight X B)
    (Finset.card_pos.mp (hB.symm ▸ hn))
  unfold prune
  apply decide_eq_true
  refine ⟨i, Finset.mem_univ _, ?_⟩
  let t := weight X B i
  have he : (∑ j : Fin N, max (weight X B j - t) 0) =
      ∑ j ∈ B, (weight X B j - t) := by
    calc
      _ = ∑ j ∈ B, max (weight X B j - t) 0 := by
        symm
        exact Finset.sum_subset (Finset.subset_univ B)
          (fun j _ hj => max_eq_right (sub_nonpos.mpr (hs i hi j hj)))
      _ = _ := Finset.sum_congr rfl (fun j hj => max_eq_left (sub_nonneg.mpr (hmin j hj)))
  change upper n (weight X B) ∅ Finset.univ t ≤ ∑ j ∈ B, weight X B j
  unfold upper
  rw [Finset.sum_empty, add_zero, he, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, hB]
  exact le_of_eq (by ring)

/-- 对任意节点，输出可行且不劣于原解 B，并支配该分支的所有可行解。
B 本身无需满足该分支的限制，因而可以在两个子树间传递。 -/
private lemma search_correct (L : List (Fin N)) (A B : Finset (Fin N)) (hB : B.card = n) :
    (search X n L A B).card = n ∧
    score X B ≤ score X (search X n L A B) ∧
    ∀ T : Finset (Fin N), T.card = n → A ⊆ T → T ⊆ A ∪ L.toFinset →
      score X T ≤ score X (search X n L A B) := by
  induction L generalizing A B with
  | nil =>
    rw [search]
    split
    · rename_i h
      refine ⟨h.1, h.2.le, fun T _ hA hU => ?_⟩
      have he : T = A := Finset.Subset.antisymm (by simpa using hU) hA
      rw [he]
    · rename_i h
      refine ⟨hB, le_rfl, fun T hT hA hU => ?_⟩
      have he : T = A := Finset.Subset.antisymm (by simpa using hU) hA
      subst T
      exact le_of_not_gt (fun ht => h ⟨hT, ht⟩)
  | cons i L ih =>
    rw [search]
    split
    · rename_i ha
      have onlyA : ∀ T : Finset (Fin N), T.card = n → A ⊆ T → A = T :=
        fun _ ht hs => Finset.eq_of_subset_of_card_le hs (ht.trans ha.symm).le
      split
      · rename_i h
        refine ⟨ha, h.le, fun T ht hs _ => ?_⟩
        rw [onlyA T ht hs]
      · rename_i h
        refine ⟨hB, le_rfl, fun T ht hs _ => ?_⟩
        rw [← onlyA T ht hs]
        exact le_of_not_gt h
    split
    · rename_i hshort
      refine ⟨hB, le_rfl, fun T ht _ hu => ?_⟩
      have hcard := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
      have hlen := (i :: L).toFinset_card_le
      rw [List.length_cons] at hlen
      omega
    split
    · rename_i hp
      refine ⟨hB, le_rfl, fun T ht ha hu => ?_⟩
      refine le_trans ?_ (prune_sound X hB hp ht ha hu)
      exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨hc, hbc, hinc⟩ := ih (insert i A) B hB
      obtain ⟨hd, hcd, hexc⟩ := ih A _ hc
      refine ⟨hd, hbc.trans hcd, fun T ht ha hu => ?_⟩
      rw [List.toFinset_cons, Finset.union_insert] at hu
      by_cases hi : i ∈ T
      · refine le_trans (hinc T ht (Finset.insert_subset hi ha) ?_) hcd
        rw [Finset.insert_union]
        exact hu
      · apply hexc T ht ha
        intro j hj
        exact (Finset.mem_insert.mp (hu hj)).resolve_left (fun hji => hi (hji ▸ hj))

end DistanceSelection

open DistanceSelection

theorem OMA.solution : type_of% @OMA.S_mo_210153_c2.main := by
  intro N d n hn X
  have hinit : ((List.finRange N).take n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist n _) (List.nodup_finRange N)),
      List.length_take, List.length_finRange, min_eq_left hn]
  obtain ⟨hc, _, hopt⟩ := search_correct X (List.finRange N) ∅ _ hinit
  refine ⟨hc, ?_, ?_⟩
  · intro T ht
    apply hopt T ht (Finset.empty_subset _)
    rw [List.toFinset_finRange, Finset.empty_union]
    exact Finset.subset_univ _
  · intro B hb hs
    have hp := root_prune X hb hs
    refine ⟨hp, fun T ht => ?_⟩
    rcases Nat.eq_zero_or_pos n with hzero | hpos
    · rw [Finset.card_eq_zero.mp (ht.trans hzero), Finset.card_eq_zero.mp (hb.trans hzero)]
      simp
    · apply prune_sound X hb (hp hpos) ht (Finset.empty_subset _)
      rw [Finset.empty_union]
      exact Finset.subset_univ _
