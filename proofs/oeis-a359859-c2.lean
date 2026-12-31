import OMAStatements.S_oeis_a359859_c2

open OMA.S_oeis_a359859_c2 Finset
open scoped BigOperators

private def span (n i : ℕ) : ℕ := max i (n - 1 - i)

private theorem radiusCount {n : ℕ} (hn : 1 < n) (c : Center n) :
    (centerRadii c).card = 2 * span n c.2.val := by
  let m := span n c.2.val
  have hi := c.2.isLt
  have hm : 1 ≤ m := by dsimp [m, span]; omega
  have hbound (j : Fin n) : horizontal c.2 j ≤ m := by
    have hj := j.isLt
    dsimp [horizontal, m, span]
    omega
  have hreal (k : ℕ) (hk : k ≤ m) : ∃ j : Fin n, horizontal c.2 j = k := by
    dsimp [m, span] at hk
    by_cases h : k ≤ c.2.val
    · exact ⟨⟨c.2.val - k, by omega⟩, by simp [horizontal]; omega⟩
    · exact ⟨⟨c.2.val + k, by omega⟩, by simp [horizontal]⟩
  let s := Icc 1 m
  have hr : centerRadii c =
      s.image (fun k => k ^ 2) ∪ s.image (fun k => k ^ 2 + 1) := by
    ext r
    simp only [centerRadii, mem_image, mem_erase, mem_univ, and_true, mem_union,
      s, mem_Icc]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hb := hbound p.2
      by_cases he : c.1 = p.1
      · left
        have hk : 1 ≤ horizontal c.2 p.2 := by
          by_contra! hz
          apply hp
          apply Prod.ext he.symm
          apply Fin.ext
          dsimp [horizontal] at hz
          omega
        exact ⟨_, ⟨hk, hb⟩, by simp [squaredRadius, he]⟩
      · by_cases hz : horizontal c.2 p.2 = 0
        · exact Or.inl ⟨1, ⟨le_rfl, hm⟩, by simp [squaredRadius, he, hz]⟩
        · exact Or.inr ⟨_, ⟨by omega, hb⟩, by simp [squaredRadius, he]⟩
    · rintro (⟨k, ⟨hk, hb⟩, rfl⟩ | ⟨k, ⟨_, hb⟩, rfl⟩)
      · obtain ⟨j, hj⟩ := hreal k hb
        refine ⟨(c.1, j), ?_, by simp [squaredRadius, hj]⟩
        intro he
        have hjc : j = c.2 := congrArg Prod.snd he
        simp [hjc, horizontal] at hj
        omega
      · obtain ⟨j, hj⟩ := hreal k hb
        have he : c.1 ≠ !c.1 := by cases c.1 <;> decide
        exact ⟨(!c.1, j), fun e => he (congrArg Prod.fst e).symm,
          by simp [squaredRadius, hj, he]⟩
  have hmono : StrictMono (fun k : ℕ => k ^ 2) :=
    fun _ _ h => Nat.pow_lt_pow_left h (by decide)
  have hd : Disjoint (s.image (fun k => k ^ 2)) (s.image (fun k => k ^ 2 + 1)) := by
    refine disjoint_left.mpr ?_
    intro r ha hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb, he⟩ := mem_image.mp hb
    have hpos := (mem_Icc.mp hb).1
    have hba : b < a := by
      by_contra! h
      have := hmono.monotone h
      omega
    have hle := hmono.monotone (show b + 1 ≤ a by omega)
    change (b + 1) ^ 2 ≤ a ^ 2 at hle
    nlinarith
  rw [hr, card_union_of_disjoint hd, card_image_of_injective _ hmono.injective,
    card_image_of_injective _ (fun a b h => hmono.injective (Nat.add_right_cancel h))]
  simp [s, m, Nat.card_Icc, two_mul]

private def spanSum (n : ℕ) : ℕ := ∑ i ∈ range n, span n i

private theorem spanStep (n : ℕ) : spanSum (n + 2) = spanSum n + 3 * n + 2 := by
  unfold spanSum
  rw [sum_range_succ, sum_range_succ']
  have hmid : (∑ i ∈ range n, span (n + 2) (i + 1)) =
      ∑ i ∈ range n, (span n i + 1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold span
    omega
  rw [hmid]
  simp only [sum_add_distrib]
  have hfirst : span (n + 2) 0 = n + 1 := by unfold span; omega
  have hlast : span (n + 2) (n + 1) = n + 1 := by unfold span; omega
  change (∑ i ∈ range n, span n i) + (∑ _i ∈ range n, (1 : ℕ)) + span (n + 2) 0 +
    span (n + 2) (n + 1) = _
  rw [hfirst, hlast, sum_const, card_range, nsmul_eq_mul, mul_one]
  clear hmid hfirst hlast
  simp only [Nat.cast_id]
  omega

private theorem formulaStep (m : ℕ) :
    a001859 (m + 2) = a001859 m + 3 * m + 5 := by
  unfold a001859
  have h₁ : (m + 2) * (m + 2 + 1) = m * (m + 1) + 2 * (2 * m + 3) := by ring
  have h₂ : (m + 2 + 1) ^ 2 = (m + 1) ^ 2 + 4 * (m + 2) := by ring
  rw [h₁, h₂]
  omega

private theorem spanFormula (m : ℕ) : spanSum (m + 1) = a001859 m := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih _ =>
    change spanSum ((m + 1) + 2) = a001859 (m + 2)
    rw [spanStep, formulaStep, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a359859_c2.main := by
  intro n hn
  have hs : spanSum n = a001859 (n - 1) := by
    have h := spanFormula (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  rw [circles, card_sigma]
  simp only [radiusCount hn]
  rw [← univ_product_univ, sum_product]
  simp only [Fintype.univ_bool, sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    sum_singleton, ← mul_sum, Fin.sum_univ_eq_sum_range]
  change 2 * spanSum n + 2 * spanSum n = _
  rw [hs]
  omega
