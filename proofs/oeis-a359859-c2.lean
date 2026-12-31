import OMAStatements.S_oeis_a359859_c2

/-!
Proof for oeis-a359859-c2.

Known result: @chalu72 published a Lean proof (30 Nov 2026), https://github.com/lefttosolve2/open-math-agents/issues/115702. This proof was
written independently.

Idea: from a centre in column `i` the horizontal distances 1, ..., m occur, with m = max(i, n-1-i) >= 1. The squared radii are the
h^2 (same row) and the h^2 + 1 (other row, h = 0 gives 1 = 1^2 again), so there are 2 m of them. Summing m over the columns gives
A001859(n-1).
-/

open OMA.S_oeis_a359859_c2

namespace OMA.P_oeis_a359859_c2

/-- The largest horizontal distance from column `i`. -/
def far (n i : ℕ) : ℕ := max i (n - 1 - i)

lemma radii {n : ℕ} (hn : 1 < n) (c : Center n) : centerRadii c =
    (Finset.Icc 1 (far n c.2)).image (fun h => h ^ 2) ∪ (Finset.Icc 1 (far n c.2)).image (fun h => h ^ 2 + 1) := by
  obtain ⟨r, i, hi⟩ := c
  have hf : 1 ≤ far n i := by unfold far; omega
  ext v
  simp only [centerRadii, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Icc, ne_eq]
  constructor
  · rintro ⟨⟨q, j, hj⟩, hne, rfl⟩
    have hh : horizontal (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ ≤ far n i := by simp only [horizontal, far]; omega
    simp only [squaredRadius]
    by_cases e : r = q
    · subst e
      refine Or.inl ⟨_, ⟨?_, hh⟩, by simp⟩
      have : i ≠ j := fun h => hne (by subst h; rfl)
      simp only [horizontal]; omega
    · rw [if_neg e]
      by_cases z : horizontal (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ = 0
      · exact Or.inl ⟨1, ⟨le_rfl, hf⟩, by rw [z]; norm_num⟩
      · exact Or.inr ⟨_, ⟨by omega, hh⟩, rfl⟩
  · have ex : ∀ h, 1 ≤ h → h ≤ far n i → ∃ j : Fin n, horizontal (⟨i, hi⟩ : Fin n) j = h ∧ j.val ≠ i := by
      intro h h1 h2
      unfold far at h2
      by_cases q : h ≤ i
      · exact ⟨⟨i - h, by omega⟩, by simp only [horizontal]; omega, by simp only; omega⟩
      · exact ⟨⟨i + h, by omega⟩, by simp only [horizontal]; omega, by simp only; omega⟩
    rintro (⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩)
    · obtain ⟨j, e, ne⟩ := ex h h1 h2
      exact ⟨(r, j), fun q => ne (by rw [Prod.mk.injEq] at q; rw [q.2]), by simp [squaredRadius, e]⟩
    · obtain ⟨j, e, ne⟩ := ex h h1 h2
      refine ⟨(!r, j), fun q => ne (by rw [Prod.mk.injEq] at q; rw [q.2]), ?_⟩
      simp [squaredRadius, e]

lemma radii_card {n : ℕ} (hn : 1 < n) (c : Center n) : (centerRadii c).card = 2 * far n c.2 := by
  rw [radii hn, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro x _ y _ h
    exact Nat.pow_left_injective (n := 2) (by norm_num) (by simpa using h)
  · intro x _ y _ h
    exact Nat.pow_left_injective (n := 2) (by norm_num) h
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h2
    have := (Finset.mem_Icc.mp hy).1
    have e : y ^ 2 + 1 = x ^ 2 := e
    rcases Nat.lt_or_ge y x with g | g
    · nlinarith
    · nlinarith

lemma far_sum : ∀ n, 1 ≤ n → ∑ i ∈ Finset.range n, far n i = a001859 (n - 1) := by
  have key : ∀ n, ∑ i ∈ Finset.range n, far n i = n * (n - 1) / 2 + n ^ 2 / 4 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have e : ∀ i ∈ Finset.range n, far (n + 2) (i + 1) = far n i + 1 := fun i hi => by
        have := Finset.mem_range.mp hi
        unfold far; omega
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have f1 : far (n + 2) 0 = n + 1 := by unfold far; omega
      have f2 : far (n + 2) (n + 1) = n + 1 := by unfold far; omega
      have g1 : (n + 2) * (n + 2 - 1) / 2 = n * (n - 1) / 2 + (2 * n + 1) := by
        have : (n + 2) * (n + 2 - 1) = n * (n - 1) + (2 * n + 1) * 2 := by
          rcases n with _ | m
          · rfl
          · simp only [Nat.add_sub_cancel, show m + 1 + 2 - 1 = m + 2 by omega]; ring
        rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
      have g2 : (n + 2) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) := by
        rw [show (n + 2) ^ 2 = n ^ 2 + (n + 1) * 4 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
      rw [f1, f2, g1, g2]; ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [key, a001859, Nat.add_sub_cancel, mul_comm m]

theorem result : Conjecture := by
  intro n hn
  rw [circles, Finset.card_sigma, Finset.sum_congr rfl fun c _ => radii_card hn c, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← far_sum n (by omega), ← Finset.mul_sum, Finset.sum_range]
  ring

end OMA.P_oeis_a359859_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a359859_c2.main :=
  OMA.P_oeis_a359859_c2.result
