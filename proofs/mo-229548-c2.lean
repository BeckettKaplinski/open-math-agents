import OMAStatements.S_mo_229548_c2

open Finset OMA.S_mo_229548_c2

namespace CoverBound

variable {n m k : ℕ} {c : ℝ}

abbrev layer (n m : ℕ) := powersetCard m (univ : Finset (Fin n))

lemma size_layer (n m : ℕ) : (layer n m).card = n.choose m := by
  simp [layer]

lemma threshold_le (hc0 : 0 < c) (hc : c < 1) (hm : 1 ≤ m) : threshold c m ≤ m := by
  apply Nat.succ_le_of_lt
  apply (Nat.floor_lt (by positivity : 0 ≤ c * m)).2
  simpa using mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < m)

lemma lower (hc : 0 < c) (S : Finset (Finset (Fin n))) (hs : Covers n c S)
    (hm : m ≤ n) (hk : k ≤ m) (hp : 1 ≤ m) (he : k = threshold c m) :
    (n.choose k : ℝ) / m.choose k ≤ S.card := by
  classical
  have aux (B : Finset (Fin n)) :
      ∃ T : Finset (Fin n), T.card = k ∧ (k ≤ B.card → T ⊆ B) := by
    by_cases h : k ≤ B.card
    · obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (powersetCard k B).card by
        rw [card_powersetCard]; exact Nat.choose_pos h)
      exact ⟨T, (mem_powersetCard.mp ht).2, fun _ => (mem_powersetCard.mp ht).1⟩
    · obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (layer n k).card by
        rw [size_layer]; exact Nat.choose_pos (hk.trans hm))
      exact ⟨T, (mem_powersetCard.mp ht).2, fun a => (h a).elim⟩
  choose T ht hsub using aux
  let F := fun B => (powersetCard (m-k) (univ \ T B)).image (fun D => D ∪ T B)
  have hcov : layer n m ⊆ S.biUnion F := by
    intro A ha
    have ac := (mem_powersetCard.mp ha).2
    obtain ⟨B, hb, hba, hlt⟩ := hs A (card_pos.mp (by omega))
    rw [ac] at hlt
    have hkb : k ≤ B.card := by
      rw [he, threshold]
      exact Nat.succ_le_of_lt (Nat.floor_lt (by positivity : (0 : ℝ) ≤ c * m) |>.mpr hlt)
    have hta := (hsub B hkb).trans hba
    refine mem_biUnion.mpr ⟨B, hb, mem_image.mpr ⟨A \ T B, ?_, sdiff_union_of_subset hta⟩⟩
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset hta, ac, ht]⟩
  have count : n.choose m ≤ S.card * (n-k).choose (m-k) := by
    rw [← size_layer]
    refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _B ∈ S, (n-k).choose (m-k) := by
        apply sum_le_sum
        intro B _
        exact card_image_le.trans (by rw [card_powersetCard, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, ht])
      _ = _ := by simp
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk : (0 : ℝ) < m.choose k)).2
  suffices n.choose k ≤ S.card * m.choose k by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (show m-k ≤ n-k by omega))
  rw [← Nat.choose_mul hk, mul_assoc, ← mul_assoc S.card, mul_right_comm S.card]
  exact Nat.mul_le_mul_right _ count

lemma incidence (U : Finset (Finset (Fin n))) (hu : U ⊆ layer n m)
    (hm : m ≤ n) (hk : k ≤ m) :
    ∃ B ∈ layer n k, U.card * m.choose k ≤
      n.choose k * (U.filter fun A => B ⊆ A).card := by
  obtain ⟨B, hb, hmax⟩ := exists_max_image (layer n k)
    (fun B => (U.filter fun A => B ⊆ A).card)
    (card_pos.mp (by rw [size_layer]; exact Nat.choose_pos (hk.trans hm)))
  refine ⟨B, hb, ?_⟩
  have h (A) (ha : A ∈ U) : ((layer n k).filter fun D => D ⊆ A) = powersetCard k A := by
    ext D
    simp [layer, and_comm]
  calc
    _ = ∑ A ∈ U, ∑ D ∈ layer n k, if D ⊆ A then 1 else 0 := by
      simp_rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      symm
      calc
        _ = ∑ _A ∈ U, m.choose k := sum_congr rfl fun A ha => by
          rw [h A ha, card_powersetCard, (mem_powersetCard.mp (hu ha)).2]
        _ = _ := by simp
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (sum_le_sum hmax).trans (by simp)


lemma greedy (hm : m ≤ n) (hk : k ≤ m) (t : ℕ) :
    ∃ S U : Finset (Finset (Fin n)), S.card ≤ t ∧ U ⊆ layer n m ∧
      (∀ A ∈ layer n m, A ∉ U → ∃ B ∈ S, B ⊆ A ∧ B.card = k) ∧
      (U.card : ℝ) * (1 + (m.choose k : ℝ) / n.choose k) ^ t ≤ 2 ^ n := by
  induction t with
  | zero =>
    refine ⟨∅, layer n m, by simp, Subset.refl _, by simp, ?_⟩
    rw [pow_zero, mul_one]
    have hh := card_le_univ (layer n m)
    rw [Fintype.card_finset, Fintype.card_fin] at hh
    exact_mod_cast hh
  | succ t ih =>
    obtain ⟨S,U,hs,hu,hcov,hsize⟩ := ih
    obtain ⟨B,hb,hcount⟩ := incidence U hu hm hk
    let V := U.filter fun A => ¬ B ⊆ A
    refine ⟨insert B S, V, (card_insert_le _ _).trans (Nat.succ_le_succ hs),
      (filter_subset _ _).trans hu, ?_, ?_⟩
    · intro A ha hv
      by_cases ha' : A ∈ U
      · exact ⟨B, mem_insert_self _ _, by_contra fun h => hv (mem_filter.mpr ⟨ha', h⟩),
          (mem_powersetCard.mp hb).2⟩
      obtain ⟨D,hd,hd'⟩ := hcov A ha ha'
      exact ⟨D, mem_insert_of_mem hd, hd'⟩
    · have hn : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (hk.trans hm)
      have key : (V.card : ℝ) * (1 + (m.choose k : ℝ) / n.choose k) ≤ U.card := by
        rw [mul_add, mul_one, ← mul_div_assoc]
        have hh : (V.card : ℝ) * m.choose k / n.choose k ≤
            (U.filter fun A => B ⊆ A).card := by
          apply (div_le_iff₀ hn).2
          rw [mul_comm _ (n.choose k : ℝ)]
          exact_mod_cast (Nat.mul_le_mul_right (m.choose k)
            (show V.card ≤ U.card from card_le_card (filter_subset _ _))).trans hcount
        refine (add_le_add_right hh _).trans ?_
        rw [add_comm]
        exact_mod_cast (card_filter_add_card_filter_not (s := U) (fun A => B ⊆ A)).le
      rw [pow_succ', ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right key (by positivity)).trans hsize

lemma build (hm : m ≤ n) (hk : k ≤ m) :
    ∃ S : Finset (Finset (Fin n)),
      (∀ A ∈ layer n m, ∃ B ∈ S, B ⊆ A ∧ B.card = k) ∧
      (S.card : ℝ) ≤ 2 * (n + 1 : ℝ) * ((n.choose k : ℝ) / m.choose k) := by
  have hn : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (hk.trans hm)
  have hd : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  let R := (n.choose k : ℝ) / m.choose k
  let q := (m.choose k : ℝ) / n.choose k
  have hr : 1 ≤ R := (one_le_div hd).2 (by exact_mod_cast Nat.choose_le_choose k hm)
  have hq : 0 < q := by unfold q; positivity
  have hpow : 2 ≤ (1 + q) ^ ⌈R⌉₊ := by
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil R) hq.le
    have he : R * q = 1 := by unfold R q; field_simp
    linarith [one_add_mul_le_pow (show -2 ≤ q by linarith) ⌈R⌉₊]
  obtain ⟨S,U,hs,_,hc,hsize⟩ := greedy hm hk (⌈R⌉₊ * (n+1))
  refine ⟨S, fun A ha => hc A ha ?_, ?_⟩
  · intro h
    have hu : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨A,h⟩)
    have hh : (2 : ℝ) ^ (n+1) ≤ 2 ^ n := by
      rw [pow_mul] at hsize
      exact (pow_le_pow_left₀ (by norm_num) hpow _).trans
        ((le_mul_of_one_le_left (by positivity) hu).trans hsize)
    rw [pow_succ] at hh
    linarith [show (0 : ℝ) < 2 ^ n by positivity]
  · apply (Nat.cast_le.mpr hs : (S.card : ℝ) ≤ _).trans
    push_cast
    have hceil : (⌈R⌉₊ : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]
    exact (mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ n+1)).trans
      (by unfold R; exact le_of_eq (by ring))


lemma binom_lower (hc : 0 < c) (hc1 : c < 1) (h : (k : ℝ) ≤ c * m) :
    1 ≤ (m.choose k : ℝ) * c ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => simp at h; linarith [Nat.cast_nonneg (α := ℝ) k]
    | succ m =>
      push_cast at h
      have prev := ih (m := m) (by linarith)
      have eq : ((m+1).choose (k+1) : ℝ) * (k+1 : ℝ) = (m+1 : ℝ) * m.choose k := by
        have he := Nat.choose_mul (n := m+1) (k := k+1) (s := 1) (by omega)
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at he
        exact_mod_cast he
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < k+1)
      calc
        _ ≤ 1 * (c * (m + 1 : ℝ)) := by simpa using h
        _ ≤ (m.choose k * c ^ k) * (c * (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right prev (by positivity)
        _ = _ := by rw [pow_succ]; linear_combination -c ^ k * c * eq

lemma estimate (hc : 0 < c) (hc1 : c < 1) (hp : 1 ≤ m) (hm : m ≤ n) :
    ratio n c m ≤ (n + 1 : ℝ) * (1 + c) ^ n := by
  let j := ⌊c * m⌋₊
  have hj : j + 1 ≤ m := threshold_le hc hc1 hp
  have hd : (0 : ℝ) < m.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  have hl := binom_lower hc hc1 (show (j : ℝ) ≤ c * m from Nat.floor_le (by positivity))
  have hb : (n.choose j : ℝ) * c ^ j ≤ (1 + c) ^ n := by
    rw [add_comm, add_pow]
    simpa [mul_comm] using single_le_sum (f := fun i => c ^ i * 1 ^ (n-i) * (n.choose i : ℝ))
      (fun i _ => by positivity) (show j ∈ range (n+1) by simp; omega)
  have hlow : (n.choose j : ℝ) ≤ (1+c)^n * m.choose j := by
    calc
      _ ≤ n.choose j * ((m.choose j : ℝ) * c ^ j) :=
        le_mul_of_one_le_right (by positivity) hl
      _ = (n.choose j * c ^ j) * m.choose j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  change (n.choose (j+1) : ℝ) / m.choose (j+1) ≤ _
  apply (div_le_iff₀ hd).2
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ↑(j+1 : ℕ))
  have step (a : ℕ) : (a.choose (j+1) : ℝ) * ↑(j+1 : ℕ) = a.choose j * (↑(a-j) : ℝ) :=
    by exact_mod_cast Nat.choose_succ_right_eq a j
  rw [step, mul_assoc (_ * _) _ _, step]
  calc
    _ ≤ ((1+c)^n * m.choose j) * (n+1 : ℝ) :=
      mul_le_mul hlow (by exact_mod_cast (show n-j ≤ n+1 by omega)) (by positivity) (by positivity)
    _ = (n+1 : ℝ) * (1+c)^n * m.choose j := by ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ m-j by omega))


end CoverBound

open CoverBound

theorem OMA.solution : type_of% @OMA.S_mo_229548_c2.main := by
  classical
  intro n c hc hc1
  constructor
  · intro S hs m h
    obtain ⟨hp,hm⟩ := mem_Icc.mp h
    exact lower hc S hs hm (threshold_le hc hc1 hp) hp rfl
  have each (m : ℕ) (h : m ∈ Icc 1 n) :
      ∃ S : Finset (Finset (Fin n)),
        (∀ A ∈ layer n m, ∃ B ∈ S, B ⊆ A ∧ B.card = threshold c m) ∧
        (S.card : ℝ) ≤ 2 * (n + 1 : ℝ) * ratio n c m :=
    build (mem_Icc.mp h).2 (threshold_le hc hc1 (mem_Icc.mp h).1)
  choose! S hcover hsize using each
  refine ⟨(Icc 1 n).biUnion S, ?_, ?_⟩
  · intro A ha
    have hm : A.card ∈ Icc 1 n := mem_Icc.mpr
      ⟨card_pos.mpr ha, by simpa using card_le_univ A⟩
    obtain ⟨B,hb,hba,he⟩ := hcover A.card hm A (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩)
    refine ⟨B, mem_biUnion.mpr ⟨_,hm,hb⟩, hba, ?_⟩
    rw [he, threshold, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · have bound : (((Icc 1 n).biUnion S).card : ℝ) ≤
        2 * (n + 1 : ℝ) * ∑ m ∈ Icc 1 n, ratio n c m := by
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum hsize)
      exact_mod_cast (card_biUnion_le (s := Icc 1 n) (t := S))
    refine ⟨bound, bound.trans ?_⟩
    have total : ∑ m ∈ Icc 1 n, ratio n c m ≤
        (n+1 : ℝ) * ((n+1 : ℝ) * (1+c)^n) := by
      calc
        _ ≤ ∑ _m ∈ Icc 1 n, (n+1 : ℝ) * (1+c)^n :=
          sum_le_sum fun m h => estimate hc hc1 (mem_Icc.mp h).1 (mem_Icc.mp h).2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left total (by positivity : (0 : ℝ) ≤ 2 * (n+1 : ℝ))).trans
      (by exact le_of_eq (by ring))

