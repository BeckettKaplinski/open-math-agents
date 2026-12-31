import OMAStatements.S_mo_123502_c2

open Finset OMA.S_mo_123502_c2

namespace ProgressionCount

private lemma expand (n k : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (z : ℤ) :
    (1 + z) ^ (aps n k A).card =
      ∑ S ∈ (aps n k (Icc 1 n)).powerset,
        z ^ S.card * (if S.biUnion (terms k) ⊆ A then 1 else 0) := by
  let P := aps n k (Icc 1 n)
  have he : aps n k A = P.filter (fun p => terms k p ⊆ A) := by
    ext p
    simp only [P, aps, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hA⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he, ← prod_const, prod_filter]
  let f := fun p => z * (if terms k p ⊆ A then 1 else 0)
  calc
    _ = ∏ p ∈ P, (1 + f p) := by
      apply prod_congr rfl
      intro p _
      by_cases h : terms k p ⊆ A <;> simp [f, h]
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro S _
      simp only [f, prod_mul_distrib, prod_const, prod_boole, biUnion_subset_iff_forall_subset]

private lemma covered {n k : ℕ} {S : Finset (ℕ × ℕ)}
    (h : S ∈ (aps n k (Icc 1 n)).powerset) :
    S.biUnion (terms k) ⊆ Icc 1 n := by
  apply biUnion_subset_iff_forall_subset.mpr
  intro p hp
  exact (mem_filter.mp (mem_powerset.mp h hp)).2

private lemma countCover {n : ℕ} (U V : Finset ℕ)
    (h : U ∪ V ⊆ Icc 1 n) (x y : ℤ) :
    (∑ A ∈ (Icc 1 n).powerset,
      x * (if U ⊆ A then 1 else 0) * (y * (if V ⊆ A then 1 else 0))) =
      x * y * 2 ^ (n - (U ∪ V).card) := by
  have he : (Icc 1 n).powerset.filter (fun A => U ∪ V ⊆ A) =
      Icc (U ∪ V) (Icc 1 n) := by
    ext A
    simp [and_comm]
  calc
    _ = x * y * ∑ A ∈ (Icc 1 n).powerset, (if U ∪ V ⊆ A then (1 : ℤ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A _
      by_cases hu : U ⊆ A <;> by_cases hv : V ⊆ A <;> simp [union_subset_iff, hu, hv]
    _ = _ := by rw [sum_boole, he, card_Icc_finset h, Nat.card_Icc]; simp

private def good (n k : ℕ) :=
  (Icc 1 n).powerset.filter (fun A => aps n (k+1) A = ∅)

private lemma identity (n k : ℕ) :
    total n k = ↑(∑ A ∈ good n k, base n ^ (aps n k A).card : ℕ) := by
  symm
  push_cast
  unfold good
  rw [sum_filter]
  calc
    _ = ∑ A ∈ (Icc 1 n).powerset,
        (1 + ((base n : ℤ) - 1)) ^ (aps n k A).card *
        (1 + (-1 : ℤ)) ^ (aps n (k+1) A).card := by
      apply sum_congr rfl
      intro A _
      by_cases h : aps n (k+1) A = ∅
      · simp [h]
      · have hc : (aps n (k+1) A).card ≠ 0 := by simpa using h
        simp [h, zero_pow hc]
    _ = _ := by
      -- 对每个候选集合展开两个乘积。
      let F := fun (A : Finset ℕ) (j : ℕ) (z : ℤ) =>
        ∑ S ∈ (aps n j (Icc 1 n)).powerset,
          z ^ S.card * (if S.biUnion (terms j) ⊆ A then 1 else 0)
      trans ∑ A ∈ (Icc 1 n).powerset, F A k (base n - (1 : ℤ)) * F A (k+1) (-1)
      · apply sum_congr rfl
        intro A hA
        rw [expand n k A (mem_powerset.mp hA), expand n (k+1) A (mem_powerset.mp hA)]
      · unfold F total
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        apply sum_congr rfl
        intro T hT
        exact countCover _ _ (union_subset (covered hS) (covered hT)) _ _

end ProgressionCount

open ProgressionCount

theorem OMA.solution : type_of% @OMA.S_mo_123502_c2.main := by
  intro n k hk
  have h₀ : aps n (k+1) ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have ht : p.1 + 0 * p.2 ∈ terms (k+1) p :=
      mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
    exact notMem_empty _ ((mem_filter.mp hp).2 ht)
  have hn : (good n k).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), h₀⟩⟩
  let f := fun A => (aps n k A).card
  obtain ⟨A, ha, hmax⟩ := exists_max_image (good n k) f hn
  have hb : (good n k).card < base n := by
    have h := card_le_card (filter_subset (fun A => aps n (k+1) A = ∅) (Icc 1 n).powerset)
    rw [card_powerset, Nat.card_Icc] at h
    simpa [base, good] using Nat.lt_succ_of_le h
  have hp : 0 < base n := Nat.succ_pos _
  have hl : base n ^ f A ≤ ∑ B ∈ good n k, base n ^ f B :=
    single_le_sum (f := fun B => base n ^ f B) (fun _ _ => Nat.zero_le _) ha
  have hu : (∑ B ∈ good n k, base n ^ f B) < base n ^ (f A + 1) := by
    calc
      _ ≤ (good n k).card • (base n ^ f A) :=
        sum_le_card_nsmul _ _ _ (fun B hB => Nat.pow_le_pow_right hp (hmax B hB))
      _ < _ := by
        rw [smul_eq_mul, pow_succ, mul_comm (base n ^ f A)]
        exact Nat.mul_lt_mul_of_pos_right hb (pow_pos hp _)
  rw [identity, Int.toNat_natCast, Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  obtain ⟨hs, he⟩ := mem_filter.mp ha
  refine ⟨⟨A, mem_powerset.mp hs, he, rfl⟩, ?_⟩
  rintro m ⟨B, hB, h, rfl⟩
  exact hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB, h⟩)
