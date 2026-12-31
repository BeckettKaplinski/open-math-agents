import OMAStatements.S_mo_134715_c2

open Polynomial OMA.S_mo_134715_c2

private lemma descPochhammer_smeval_int_eq_prod (y : ℤ) :
    ∀ k : ℕ, (descPochhammer ℤ k).smeval y = ∏ a ∈ Finset.range k, (y - (a : ℤ))
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast,
        Finset.prod_range_succ, descPochhammer_smeval_int_eq_prod y k]
    simp

private lemma ring_choose_int_cast_rat (y : ℤ) (k : ℕ) :
    ((Ring.choose y k : ℤ) : ℚ) =
      (∏ a ∈ Finset.range k, ((y : ℚ) - (a : ℚ))) / (k.factorial : ℚ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have h1 : (descPochhammer ℤ k).smeval y = (k.factorial : ℤ) * Ring.choose y k := by
    have := Ring.descPochhammer_eq_factorial_smul_choose y k
    simpa [nsmul_eq_mul] using this
  rw [descPochhammer_smeval_int_eq_prod] at h1
  have h2 : (k.factorial : ℚ) * ((Ring.choose y k : ℤ) : ℚ) =
      ∏ a ∈ Finset.range k, ((y : ℚ) - (a : ℚ)) := by
    have hq := congrArg (Int.cast (R := ℚ)) h1
    rw [Int.cast_prod, Int.cast_mul, Int.cast_natCast] at hq
    rw [← hq]
    refine Finset.prod_congr rfl fun a _ => by push_cast; rfl
  rw [eq_div_iff hk, mul_comm, h2]

private lemma part1 (t n q : ℕ) (x : ℤ) :
    (lloydPoly t n q).eval (x : ℚ) = (lloyd t n q x : ℚ) := by
  unfold lloydPoly lloyd
  rw [eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
  have hp1 : (∏ a ∈ Finset.range j, (X - C (1 + (a : ℚ))).eval (x : ℚ)) =
      ∏ a ∈ Finset.range j, (((x - 1 : ℤ) : ℚ) - (a : ℚ)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [sub_sub]
  have hp2 : (∏ b ∈ Finset.range (t - j), (C ((n : ℚ) - (b : ℚ)) - X).eval (x : ℚ)) =
      ∏ b ∈ Finset.range (t - j), ((((n : ℤ) - x : ℤ) : ℚ) - (b : ℚ)) := by
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [eval_sub, eval_C, eval_X, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hp1, hp2, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      ring_choose_int_cast_rat (x - 1) j,
      ring_choose_int_cast_rat ((n : ℤ) - x) (t - j)]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast,
             Nat.cast_mul]
  ring

private lemma my_coeff_X_sub_C_mul (c : ℚ) (p : ℚ[X]) (m : ℕ) :
    ((X - C c) * p).coeff m = (if m = 0 then 0 else p.coeff (m - 1)) - c * p.coeff m := by
  cases m with
  | zero => simp [sub_mul]
  | succ k => simp [sub_mul, coeff_X_mul, coeff_C_mul]

private lemma coeff_prod_range_X_sub_C (f : ℕ → ℚ) :
    ∀ k : ℕ,
      (∀ m : ℕ, k < m → (∏ i ∈ Finset.range k, (X - C (f i))).coeff m = 0) ∧
      (∏ i ∈ Finset.range k, (X - C (f i))).coeff k = 1 ∧
      (1 ≤ k → (∏ i ∈ Finset.range k, (X - C (f i))).coeff (k - 1) =
        - ∑ i ∈ Finset.range k, f i)
  | 0 => ⟨fun m hm => by simp [coeff_one, Nat.ne_of_gt hm], by simp, fun h => by omega⟩
  | k + 1 => by
    obtain ⟨ihgt, ihtop, ihsub⟩ := coeff_prod_range_X_sub_C f k
    have hmul : (∏ i ∈ Finset.range (k + 1), (X - C (f i))) =
        (X - C (f k)) * ∏ i ∈ Finset.range k, (X - C (f i)) := by
      rw [Finset.prod_range_succ, mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rw [hmul, my_coeff_X_sub_C_mul]
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte]
      rw [ihgt (m - 1) (by omega), ihgt m (by omega)]
      ring
    · rw [hmul, my_coeff_X_sub_C_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ihtop,
                 ihgt (k + 1) (Nat.lt_succ_self _)]
      ring
    · intro _
      rw [hmul, my_coeff_X_sub_C_mul, Nat.add_sub_cancel, Finset.sum_range_succ]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        rw [ihsub (Nat.pos_of_ne_zero hk), ihtop]
        ring

private lemma coeff_mul_prod_left (f : ℕ → ℚ) (Q : ℚ[X]) (k : ℕ)
    (hQgt : ∀ m, k < m → Q.coeff m = 0) (hQtop : Q.coeff k = 1) :
    ∀ j : ℕ,
      (∀ m, j + k < m → ((∏ a ∈ Finset.range j, (X - C (f a))) * Q).coeff m = 0) ∧
      ((∏ a ∈ Finset.range j, (X - C (f a))) * Q).coeff (j + k) = 1 ∧
      (1 ≤ j + k → ((∏ a ∈ Finset.range j, (X - C (f a))) * Q).coeff (j + k - 1) =
        -(∑ a ∈ Finset.range j, f a) + (if k = 0 then 0 else Q.coeff (k - 1)))
  | 0 => by
    refine ⟨fun m hm => by simp [hQgt m (by omega)], by simp [hQtop], fun h => ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  | j + 1 => by
    obtain ⟨ihgt, ihtop, ihsub⟩ := coeff_mul_prod_left f Q k hQgt hQtop j
    have hmul : (∏ a ∈ Finset.range (j + 1), (X - C (f a))) * Q =
        (X - C (f j)) * ((∏ a ∈ Finset.range j, (X - C (f a))) * Q) := by
      rw [Finset.prod_range_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rw [hmul, my_coeff_X_sub_C_mul]
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte]
      rw [ihgt (m - 1) (by omega), ihgt m (by omega)]
      ring
    · rw [hmul, my_coeff_X_sub_C_mul]
      have h0 : j + 1 + k ≠ 0 := by omega
      simp only [h0, ↓reduceIte]
      rw [show j + 1 + k - 1 = j + k by omega, ihtop, ihgt (j + 1 + k) (by omega)]
      ring
    · intro _
      rw [hmul, my_coeff_X_sub_C_mul, Finset.sum_range_succ]
      rw [show j + 1 + k - 1 = j + k by omega]
      by_cases hjk0 : j + k = 0
      · have hj0 : j = 0 := by omega
        have hk0 : k = 0 := by omega
        subst hj0; subst hk0
        simp [hQtop]
      · simp only [hjk0, ↓reduceIte]
        rw [ihsub (by omega), ihtop]
        ring

private lemma coeff_mul_prod_range (f g : ℕ → ℚ) (j k : ℕ) (hjk : 1 ≤ j + k) :
    ((∏ a ∈ Finset.range j, (X - C (f a))) * (∏ b ∈ Finset.range k, (X - C (g b)))).coeff
        (j + k - 1) =
      - ((∑ a ∈ Finset.range j, f a) + (∑ b ∈ Finset.range k, g b)) := by
  have ⟨hQgt, hQtop, hQsub⟩ := coeff_prod_range_X_sub_C g k
  have h := (coeff_mul_prod_left f _ k hQgt hQtop j).2.2 hjk
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    rw [hQsub (Nat.pos_of_ne_zero hk)]
    ring

private lemma coeff_multiset_prod_X_sub_C (rs : Multiset ℤ) :
    (∀ m : ℕ, rs.card < m → (rs.map (fun r : ℤ => X - C (r : ℚ))).prod.coeff m = 0) ∧
    (rs.map (fun r : ℤ => X - C (r : ℚ))).prod.coeff rs.card = 1 ∧
    (1 ≤ rs.card →
      (rs.map (fun r : ℤ => X - C (r : ℚ))).prod.coeff (rs.card - 1) = - (rs.sum : ℚ)) := by
  induction rs using Multiset.induction_on with
  | empty =>
    refine ⟨fun m hm => ?_, by simp, fun h => by simp at h⟩
    have hm0 : m ≠ 0 := by simp at hm; omega
    simp [coeff_one, hm0]
  | @cons a s ih =>
    obtain ⟨ihgt, ihtop, ihsub⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rw [my_coeff_X_sub_C_mul]
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte]
      rw [ihgt (m - 1) (by omega), ihgt m (by omega)]
      ring
    · rw [my_coeff_X_sub_C_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ihtop,
                 ihgt (s.card + 1) (Nat.lt_succ_self _)]
      ring
    · intro _
      rw [my_coeff_X_sub_C_mul, Nat.add_sub_cancel]
      by_cases hs : s.card = 0
      · have hse : s = 0 := Multiset.card_eq_zero.mp hs
        subst hse
        simp
      · simp only [hs, ↓reduceIte]
        rw [ihsub (Nat.pos_of_ne_zero hs), ihtop]
        push_cast
        ring

private lemma binom_sum_pow (y : ℚ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * y ^ (t - j) = (1 + y) ^ t := by
  have := add_pow (1 : ℚ) y t
  simp only [one_pow, one_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma binom_sum_j_pow (y : ℚ) : ∀ t : ℕ, 1 ≤ t →
    ∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * (j : ℚ) * y ^ (t - j) =
      (t : ℚ) * (1 + y) ^ (t - 1)
  | 0, h => by omega
  | t + 1, _ => by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hstep : ∀ j ∈ Finset.range (t + 1),
        ((t + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) * y ^ (t + 1 - (j + 1)) =
          ((t + 1 : ℕ) : ℚ) * ((t.choose j : ℚ) * y ^ (t - j)) := by
      intro j _
      have hc : (t + 1).choose (j + 1) * (j + 1) = (t + 1) * t.choose j :=
        (Nat.add_one_mul_choose_eq t j).symm
      have hcq : ((t + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          ((t + 1 : ℕ) : ℚ) * (t.choose j : ℚ) := by exact_mod_cast hc
      rw [Nat.add_sub_add_right, hcq]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, binom_sum_pow]

private lemma binom_sum_j_sub_one_pow (y : ℚ) : ∀ t : ℕ,
    ∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * (j : ℚ) * ((j : ℚ) - 1) * y ^ (t - j) =
      (t : ℚ) * ((t : ℚ) - 1) * (1 + y) ^ (t - 2)
  | 0 => by simp
  | 1 => by rw [Finset.sum_range_succ, Finset.sum_range_succ]; norm_num
  | t + 2 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
    have hstep : ∀ j ∈ Finset.range (t + 1),
        ((t + 2).choose (j + 2) : ℚ) * ((j + 2 : ℕ) : ℚ) * (((j + 2 : ℕ) : ℚ) - 1) *
            y ^ (t + 2 - (j + 2)) =
          ((t + 2 : ℕ) : ℚ) * (((t + 2 : ℕ) : ℚ) - 1) * ((t.choose j : ℚ) * y ^ (t - j)) := by
      intro j _
      have hc1 : (t + 2).choose (j + 2) * (j + 2) = (t + 2) * (t + 1).choose (j + 1) :=
        (Nat.add_one_mul_choose_eq (t + 1) (j + 1)).symm
      have hc2 : (t + 1).choose (j + 1) * (j + 1) = (t + 1) * t.choose j :=
        (Nat.add_one_mul_choose_eq t j).symm
      have h1 : ((t + 2).choose (j + 2) : ℚ) * ((j + 2 : ℕ) : ℚ) =
          ((t + 2 : ℕ) : ℚ) * ((t + 1).choose (j + 1) : ℚ) := by exact_mod_cast hc1
      have h2 : ((t + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          ((t + 1 : ℕ) : ℚ) * (t.choose j : ℚ) := by exact_mod_cast hc2
      rw [Nat.add_sub_add_right]
      push_cast at h1 h2 ⊢
      calc ((t + 2).choose (j + 2) : ℚ) * (j + 2) * (j + 2 - 1) * y ^ (t - j)
          = ((t + 2).choose (j + 2) : ℚ) * (j + 2) * (j + 1) * y ^ (t - j) := by ring
        _ = (t + 2) * (((t + 1).choose (j + 1) : ℚ) * (j + 1)) * y ^ (t - j) := by rw [h1]; ring
        _ = (t + 2) * ((t + 1) * (t.choose j : ℚ)) * y ^ (t - j) := by rw [h2]
        _ = (t + 2) * (t + 2 - 1) * ((t.choose j : ℚ) * y ^ (t - j)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, binom_sum_pow]
    simp only [Nat.add_sub_cancel]

private lemma binom_sum_rev_j_pow (y : ℚ) (t : ℕ) (ht : 1 ≤ t) :
    ∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * y ^ (t - j) =
      (t : ℚ) * y * (1 + y) ^ (t - 1) := by
  have hrev := Finset.sum_range_reflect
    (fun j => (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * y ^ (t - j)) (t + 1)
  rw [← hrev]
  have hrew : ∀ k ∈ Finset.range (t + 1),
      (t.choose (t + 1 - 1 - k) : ℚ) * ((t - (t + 1 - 1 - k) : ℕ) : ℚ) *
          y ^ (t - (t + 1 - 1 - k)) =
        (t.choose k : ℚ) * (k : ℚ) * y ^ k := by
    intro k hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkt, Nat.choose_symm hkt]
  rw [Finset.sum_congr rfl hrew]
  cases t with
  | zero => omega
  | succ s =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hstep : ∀ j ∈ Finset.range (s + 1),
        ((s + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) * y ^ (j + 1) =
          ((s + 1 : ℕ) : ℚ) * y * ((s.choose j : ℚ) * y ^ j) := by
      intro j _
      have hc : (s + 1).choose (j + 1) * (j + 1) = (s + 1) * s.choose j :=
        (Nat.add_one_mul_choose_eq s j).symm
      have hcq : ((s + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          ((s + 1 : ℕ) : ℚ) * (s.choose j : ℚ) := by exact_mod_cast hc
      rw [pow_succ]
      calc ((s + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) * (y ^ j * y)
          = (((s + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ)) * (y ^ j * y) := by ring
        _ = (((s + 1 : ℕ) : ℚ) * (s.choose j : ℚ)) * (y ^ j * y) := by rw [hcq]
        _ = ((s + 1 : ℕ) : ℚ) * y * ((s.choose j : ℚ) * y ^ j) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hp := add_pow y (1 : ℚ) s
    simp only [one_pow, mul_one] at hp
    rw [add_comm (1 : ℚ) y, hp]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma binom_sum_rev_j_sub_one_pow (y : ℚ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
        (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) - 1) * y ^ (t - j) =
      (t : ℚ) * ((t : ℚ) - 1) * y ^ 2 * (1 + y) ^ (t - 2) := by
  have hrev := Finset.sum_range_reflect
    (fun j => (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) - 1) * y ^ (t - j))
    (t + 1)
  rw [← hrev]
  have hrew : ∀ k ∈ Finset.range (t + 1),
      (t.choose (t + 1 - 1 - k) : ℚ) * ((t - (t + 1 - 1 - k) : ℕ) : ℚ) *
          (((t - (t + 1 - 1 - k) : ℕ) : ℚ) - 1) * y ^ (t - (t + 1 - 1 - k)) =
        (t.choose k : ℚ) * (k : ℚ) * ((k : ℚ) - 1) * y ^ k := by
    intro k hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkt, Nat.choose_symm hkt]
  rw [Finset.sum_congr rfl hrew]
  cases t with
  | zero => simp
  | succ t' =>
    cases t' with
    | zero => rw [Finset.sum_range_succ, Finset.sum_range_succ]; norm_num
    | succ s =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
      have hstep : ∀ j ∈ Finset.range (s + 1),
          ((s + 2).choose (j + 2) : ℚ) * ((j + 2 : ℕ) : ℚ) * (((j + 2 : ℕ) : ℚ) - 1) *
              y ^ (j + 2) =
            ((s + 2 : ℕ) : ℚ) * (((s + 2 : ℕ) : ℚ) - 1) * y ^ 2 * ((s.choose j : ℚ) * y ^ j) := by
        intro j _
        have hc1 : (s + 2).choose (j + 2) * (j + 2) = (s + 2) * (s + 1).choose (j + 1) :=
          (Nat.add_one_mul_choose_eq (s + 1) (j + 1)).symm
        have hc2 : (s + 1).choose (j + 1) * (j + 1) = (s + 1) * s.choose j :=
          (Nat.add_one_mul_choose_eq s j).symm
        have h1 : ((s + 2).choose (j + 2) : ℚ) * ((j + 2 : ℕ) : ℚ) =
            ((s + 2 : ℕ) : ℚ) * ((s + 1).choose (j + 1) : ℚ) := by exact_mod_cast hc1
        have h2 : ((s + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
            ((s + 1 : ℕ) : ℚ) * (s.choose j : ℚ) := by exact_mod_cast hc2
        push_cast at h1 h2 ⊢
        calc ((s + 2).choose (j + 2) : ℚ) * (j + 2) * (j + 2 - 1) * y ^ (j + 2)
            = ((s + 2).choose (j + 2) : ℚ) * (j + 2) * (j + 1) * (y ^ 2 * y ^ j) := by
              rw [pow_add]; ring
          _ = (s + 2) * (((s + 1).choose (j + 1) : ℚ) * (j + 1)) * (y ^ 2 * y ^ j) := by
              rw [h1]; ring
          _ = (s + 2) * ((s + 1) * (s.choose j : ℚ)) * (y ^ 2 * y ^ j) := by rw [h2]
          _ = (s + 2) * (s + 2 - 1) * y ^ 2 * ((s.choose j : ℚ) * y ^ j) := by ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      have hp := add_pow y (1 : ℚ) s
      simp only [one_pow, mul_one] at hp
      rw [show s + 1 + 1 - 2 = s by omega, add_comm (1 : ℚ) y, hp]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring

private lemma lloydPoly_mul_fact (t n q : ℕ) :
    C (t.factorial : ℚ) * lloydPoly t n q =
      C ((-1 : ℚ) ^ t) *
        ∑ j ∈ Finset.range (t + 1),
          C ((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j)) *
            ((∏ a ∈ Finset.range j, (X - C (1 + (a : ℚ)))) *
              (∏ b ∈ Finset.range (t - j), (X - C ((n : ℚ) - (b : ℚ))))) := by
  unfold lloydPoly
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hflip : (∏ b ∈ Finset.range (t - j), (C ((n : ℚ) - (b : ℚ)) - X)) =
      C ((-1 : ℚ) ^ (t - j)) * ∏ b ∈ Finset.range (t - j), (X - C ((n : ℚ) - (b : ℚ))) := by
    have : ∀ b : ℕ, C ((n : ℚ) - (b : ℚ)) - X = C (-1 : ℚ) * (X - C ((n : ℚ) - (b : ℚ))) := by
      intro b; simp [neg_sub]
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]
  rw [hflip]
  have hch : (t.factorial : ℚ) / ((j.factorial * (t - j).factorial : ℕ) : ℚ) =
      (t.choose j : ℚ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hjt
    have h2 : (t.choose j : ℚ) * ((j.factorial * (t - j).factorial : ℕ) : ℚ) =
        (t.factorial : ℚ) := by
      exact_mod_cast (by linarith : t.choose j * (j.factorial * (t - j).factorial) = t.factorial)
    have hne : ((j.factorial * (t - j).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hne, h2]
  have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (t - j) = (-1 : ℚ) ^ t := by
    rw [← pow_add, Nat.add_sub_of_le hjt]
  set c1 : ℚ := (-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (t - j) / ((j.factorial * (t - j).factorial : ℕ) : ℚ)
  set P1 : ℚ[X] := ∏ a ∈ Finset.range j, (X - C (1 + (a : ℚ)))
  set P2 : ℚ[X] := ∏ b ∈ Finset.range (t - j), (X - C ((n : ℚ) - (b : ℚ)))
  have hc_eq : (t.factorial : ℚ) * c1 * (-1 : ℚ) ^ (t - j) =
      (-1 : ℚ) ^ t * ((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j)) := by
    simp only [c1]
    rw [← hch, ← hsign]
    ring
  calc C (t.factorial : ℚ) * (C c1 * P1 * (C ((-1 : ℚ) ^ (t - j)) * P2))
      = (C (t.factorial : ℚ) * C c1 * C ((-1 : ℚ) ^ (t - j))) * (P1 * P2) := by ring
    _ = C ((t.factorial : ℚ) * c1 * (-1 : ℚ) ^ (t - j)) * (P1 * P2) := by
          rw [← map_mul C, ← map_mul C]
    _ = C ((-1 : ℚ) ^ t * ((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j))) * (P1 * P2) := by
          rw [hc_eq]
    _ = C ((-1 : ℚ) ^ t) * (C ((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j)) * (P1 * P2)) := by
          rw [C_mul]; ring

private lemma sum_range_add_one (j : ℕ) :
    2 * ∑ a ∈ Finset.range j, (1 + (a : ℚ)) = (j : ℚ) * ((j : ℚ) - 1) + 2 * (j : ℚ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

private lemma sum_range_sub (n k : ℕ) :
    2 * ∑ b ∈ Finset.range k, ((n : ℚ) - (b : ℚ)) =
      2 * (n : ℚ) * (k : ℚ) - (k : ℚ) * ((k : ℚ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

private lemma part2 (t n q : ℕ) (ht : 1 ≤ t) (hq : 2 ≤ q) (hint : HasOnlyIntRoots t n q) :
    (2 * (q : ℤ)) ∣ (t : ℤ) * (2 * ((q : ℤ) - 1) * (n : ℤ) - ((q : ℤ) - 2) * (t : ℤ) + (q : ℤ)) ∧
    ((q : ℤ) ^ t) ∣ (∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ))) ∧
    (∀ m : ℤ, ((q : ℤ) ^ t) ∣ ((t.factorial : ℤ) * lloyd t n q m)) := by
  obtain ⟨rs, hcard, heq⟩ := hint
  have hfact_ne : (t.factorial : ℚ) ≠ 0 := by positivity
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  have hpoly : C (t.factorial : ℚ) * lloydPoly t n q =
      C ((-(q : ℚ)) ^ t) * (rs.map (fun r : ℤ => X - C (r : ℚ))).prod := by
    rw [heq, ← mul_assoc, ← C_mul]
    congr 2
    field_simp [hfact_ne]
  have hsum_rel :
      (2 * (q : ℤ)) * rs.sum =
        (t : ℤ) * (2 * ((q : ℤ) - 1) * (n : ℤ) - ((q : ℤ) - 2) * (t : ℤ) + (q : ℤ)) := by
    have hL := congrArg (fun p : ℚ[X] => p.coeff (t - 1)) hpoly
    have hrs1 : 1 ≤ rs.card := by omega
    have hrc : (rs.map (fun r : ℤ => X - C (r : ℚ))).prod.coeff (t - 1) = - (rs.sum : ℚ) := by
      have := (coeff_multiset_prod_X_sub_C rs).2.2 hrs1
      rwa [hcard] at this
    rw [coeff_C_mul, coeff_C_mul, hrc] at hL
    have hL2 : (C (t.factorial : ℚ) * lloydPoly t n q).coeff (t - 1) =
        - ((-(q : ℚ)) ^ t) * (rs.sum : ℚ) := by
      rw [coeff_C_mul, hL]; ring
    rw [lloydPoly_mul_fact, coeff_C_mul, finsetSum_coeff] at hL2
    have hterm : ∀ j ∈ Finset.range (t + 1),
        (C ((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j)) *
          ((∏ a ∈ Finset.range j, (X - C (1 + (a : ℚ)))) *
            (∏ b ∈ Finset.range (t - j), (X - C ((n : ℚ) - (b : ℚ)))))).coeff (t - 1) =
        -((t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j) *
          ((∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
            (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ))))) := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_C_mul, show t - 1 = j + (t - j) - 1 from by omega,
          coeff_mul_prod_range (fun a => 1 + (a : ℚ)) (fun b => (n : ℚ) - (b : ℚ))
            j (t - j) (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at hL2
    have hneg_cancel :
        (q : ℚ) ^ t * (rs.sum : ℚ) =
          ∑ j ∈ Finset.range (t + 1),
            (t.choose j : ℚ) * ((q : ℚ) - 1) ^ (t - j) *
              ((∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
                (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ)))) := by
      have h1 : (-1 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      have h2 : (-(q : ℚ)) ^ t = (-1 : ℚ) ^ t * (q : ℚ) ^ t := by rw [← mul_pow]; norm_num
      rw [h2] at hL2
      exact mul_left_cancel₀ h1 (by linarith)
    set y : ℚ := (q : ℚ) - 1
    have hy1 : 1 + y = (q : ℚ) := by simp [y]
    have h2S : 2 * ∑ j ∈ Finset.range (t + 1),
        (t.choose j : ℚ) * y ^ (t - j) *
          ((∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
            (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ)))) =
        (∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * (j : ℚ) * ((j : ℚ) - 1) * y ^ (t - j)) +
        2 * (∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * (j : ℚ) * y ^ (t - j)) +
        2 * (n : ℚ) *
          (∑ j ∈ Finset.range (t + 1), (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * y ^ (t - j)) -
        (∑ j ∈ Finset.range (t + 1),
          (t.choose j : ℚ) * ((t - j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) - 1) * y ^ (t - j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hA := sum_range_add_one j
      have hB := sum_range_sub n (t - j)
      calc 2 * ((t.choose j : ℚ) * y ^ (t - j) *
            ((∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
              (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ)))))
          = (t.choose j : ℚ) * y ^ (t - j) *
            (2 * (∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
              2 * (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ)))) := by ring
        _ = (t.choose j : ℚ) * y ^ (t - j) *
            (((j : ℚ) * ((j : ℚ) - 1) + 2 * (j : ℚ)) +
              (2 * (n : ℚ) * ((t - j : ℕ) : ℚ) -
                ((t - j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) - 1))) := by rw [hA, hB]
        _ = _ := by ring
    rw [binom_sum_j_sub_one_pow y t, binom_sum_j_pow y t ht,
        binom_sum_rev_j_pow y t ht, binom_sum_rev_j_sub_one_pow y t, hy1] at h2S
    have hqeq : (q : ℚ) ^ (t - 1) * (2 * (q : ℚ) * (rs.sum : ℚ)) =
        (q : ℚ) ^ (t - 1) *
          ((t : ℚ) * (2 * ((q : ℚ) - 1) * (n : ℚ) - ((q : ℚ) - 2) * (t : ℚ) + (q : ℚ))) := by
      have hqt1 : (q : ℚ) ^ t = (q : ℚ) ^ (t - 1) * (q : ℚ) := by
        rw [← pow_succ, Nat.sub_add_cancel ht]
      by_cases ht1 : t = 1
      · subst ht1
        simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add, sub_zero, pow_zero,
                   one_mul, Nat.sub_self, pow_one, y] at h2S hneg_cancel ⊢
        linarith
      · have hqt1' : (q : ℚ) ^ (t - 1) = (q : ℚ) ^ (t - 2) * (q : ℚ) := by
          rw [← pow_succ]; congr 1; omega
        calc (q : ℚ) ^ (t - 1) * (2 * (q : ℚ) * (rs.sum : ℚ))
            = 2 * ((q : ℚ) ^ t * (rs.sum : ℚ)) := by rw [hqt1]; ring
          _ = 2 * ∑ j ∈ Finset.range (t + 1),
              (t.choose j : ℚ) * y ^ (t - j) *
                ((∑ a ∈ Finset.range j, (1 + (a : ℚ))) +
                  (∑ b ∈ Finset.range (t - j), ((n : ℚ) - (b : ℚ)))) := by rw [hneg_cancel]
          _ = (t : ℚ) * ((t : ℚ) - 1) * (q : ℚ) ^ (t - 2) +
              2 * ((t : ℚ) * (q : ℚ) ^ (t - 1)) +
              2 * (n : ℚ) * ((t : ℚ) * y * (q : ℚ) ^ (t - 1)) -
              (t : ℚ) * ((t : ℚ) - 1) * y ^ 2 * (q : ℚ) ^ (t - 2) := h2S
          _ = (q : ℚ) ^ (t - 2) * (q : ℚ) *
              ((t : ℚ) * (2 * ((q : ℚ) - 1) * (n : ℚ) - ((q : ℚ) - 2) * (t : ℚ) + (q : ℚ))) := by
              rw [hqt1']; simp only [y]; ring
          _ = (q : ℚ) ^ (t - 1) *
              ((t : ℚ) * (2 * ((q : ℚ) - 1) * (n : ℚ) - ((q : ℚ) - 2) * (t : ℚ) + (q : ℚ))) := by
              rw [← hqt1']
    have hQ : 2 * (q : ℚ) * (rs.sum : ℚ) =
        (t : ℚ) * (2 * ((q : ℚ) - 1) * (n : ℚ) - ((q : ℚ) - 2) * (t : ℚ) + (q : ℚ)) :=
      mul_left_cancel₀ (pow_ne_zero _ hq_ne) hqeq
    exact Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hQ]
      push_cast; rfl)
  have h1 : ((q : ℤ) ^ t) ∣ (∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ))) := by
    have hev1 : (((q : ℤ) - 1) ^ t * ∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ)) : ℤ) =
        ((q : ℤ) ^ t) * (rs.map (fun r : ℤ => r - 1)).prod := by
      have hl : (C (t.factorial : ℚ) * lloydPoly t n q).eval 1 =
          ((((q : ℤ) - 1) ^ t * ∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ)) : ℤ) : ℚ) := by
        rw [lloydPoly_mul_fact, eval_mul, eval_C, eval_finsetSum]
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul,
                     Finset.range_zero, Finset.prod_empty, eval_mul, eval_C, eval_prod,
                     eval_sub, eval_X]
          have hfp : (∏ b ∈ Finset.range t, ((1 : ℚ) - ((n : ℚ) - (b : ℚ)))) =
              (-1 : ℚ) ^ t * ∏ b ∈ Finset.range t, ((n : ℚ) - 1 - (b : ℚ)) := by
            have : ∀ b : ℕ, (1 : ℚ) - ((n : ℚ) - (b : ℚ)) = (-1 : ℚ) * ((n : ℚ) - 1 - (b : ℚ)) := by
              intro b; ring
            simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          rw [hfp]
          have hs : (-1 : ℚ) ^ t * (-1 : ℚ) ^ t = 1 := by rw [← mul_pow]; norm_num
          push_cast
          calc (-1 : ℚ) ^ t * (((q : ℚ) - 1) ^ t *
                ((-1 : ℚ) ^ t * ∏ b ∈ Finset.range t, ((n : ℚ) - 1 - (b : ℚ))))
              = ((-1 : ℚ) ^ t * (-1 : ℚ) ^ t) *
                (((q : ℚ) - 1) ^ t * ∏ b ∈ Finset.range t, ((n : ℚ) - 1 - (b : ℚ))) := by ring
            _ = ((q : ℚ) - 1) ^ t * ∏ b ∈ Finset.range t, ((n : ℚ) - 1 - (b : ℚ)) := by
                rw [hs, one_mul]
        · intro j _ hj0
          rw [eval_mul, eval_C, eval_mul, eval_prod]
          have h0 : (0 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr (Nat.pos_of_ne_zero hj0)
          rw [Finset.prod_eq_zero h0 (by simp)]
          ring
        · intro h; simp at h
      have hre : (C ((-(q : ℚ)) ^ t) * (rs.map (fun r : ℤ => X - C (r : ℚ))).prod).eval 1 =
          (q : ℚ) ^ t * ((rs.map (fun r : ℤ => r - 1)).prod : ℚ) := by
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        have hp : ∀ s : Multiset ℤ,
            (s.map ((fun p : ℚ[X] => p.eval 1) ∘ fun r : ℤ => X - C (r : ℚ))).prod =
              (-1 : ℚ) ^ s.card * ((s.map (fun r : ℤ => r - 1)).prod : ℚ) := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
                       Function.comp_apply, eval_sub, eval_X, eval_C, pow_succ,
                       Int.cast_mul, Int.cast_sub, Int.cast_one]
            simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at ih
            rw [ih]; ring
        rw [hp rs, hcard, ← mul_assoc]
        congr 1
        rw [← mul_pow]; norm_num
      have hcmp : ((((q : ℤ) - 1) ^ t * ∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ)) : ℤ) : ℚ) =
          (((q : ℤ) ^ t * (rs.map (fun r : ℤ => r - 1)).prod : ℤ) : ℚ) := by
        rw [← hl, hpoly, hre]; push_cast; rfl
      exact Int.cast_injective (α := ℚ) hcmp
    have hcop : IsCoprime ((q : ℤ) ^ t) (((q : ℤ) - 1) ^ t) :=
      IsCoprime.pow ⟨1, -1, by ring⟩
    exact hcop.dvd_of_dvd_mul_left ⟨(rs.map (fun r : ℤ => r - 1)).prod, hev1⟩
  have hm : ∀ m : ℤ, ((q : ℤ) ^ t) ∣ ((t.factorial : ℤ) * lloyd t n q m) := by
    intro m
    have hev := congrArg (fun p : ℚ[X] => p.eval (m : ℚ)) hpoly
    rw [eval_mul, eval_C, part1 t n q m, eval_mul, eval_C, eval_multiset_prod,
        Multiset.map_map] at hev
    have hp : ∀ s : Multiset ℤ,
        (s.map ((fun p : ℚ[X] => p.eval (m : ℚ)) ∘ fun r : ℤ => X - C (r : ℚ))).prod =
          ((s.map (fun r : ℤ => m - r)).prod : ℚ) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Function.comp_apply, eval_sub,
                   eval_X, eval_C, Int.cast_mul, Int.cast_sub]
        simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at ih
        rw [ih]
    rw [hp rs] at hev
    have hZ : (t.factorial : ℤ) * lloyd t n q m =
        (-(q : ℤ)) ^ t * (rs.map (fun r : ℤ => m - r)).prod :=
      Int.cast_injective (α := ℚ) (by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_natCast]
        exact hev)
    rw [hZ]
    have hneg : (q : ℤ) ^ t ∣ (-(q : ℤ)) ^ t := by
      rw [neg_eq_neg_one_mul, mul_pow]
      exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left hneg _
  exact ⟨⟨rs.sum, hsum_rel.symm⟩, h1, hm⟩

private lemma part3 (t n : ℕ) :
    (lloydPoly t n 2).comp (C ((n : ℚ) + 1) - X) = C ((-1 : ℚ) ^ t) * lloydPoly t n 2 := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_comp, eval_sub, eval_C, eval_X, eval_mul]
  unfold lloydPoly
  rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect _ (t + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hj_eq : t + 1 - 1 - k = t - k := by omega
  have htj : t - (t - k) = k := by omega
  simp only [hj_eq, htj, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hp1 : (∏ a ∈ Finset.range (t - k), ((n : ℚ) + 1 - x - (1 + (a : ℚ)))) =
      ∏ a ∈ Finset.range (t - k), ((n : ℚ) - (a : ℚ) - x) :=
    Finset.prod_congr rfl fun a _ => by ring
  have hp2 : (∏ b ∈ Finset.range k, ((n : ℚ) - (b : ℚ) - ((n : ℚ) + 1 - x))) =
      ∏ b ∈ Finset.range k, (x - (1 + (b : ℚ))) :=
    Finset.prod_congr rfl fun b _ => by ring
  rw [hp1, hp2]
  have hsign : (-1 : ℚ) ^ (t - k) = (-1 : ℚ) ^ t * (-1 : ℚ) ^ k := by
    have h1 : (-1 : ℚ) ^ t = (-1 : ℚ) ^ (t - k) * (-1 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkt]
    have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℚ) ^ (t - k) = (-1 : ℚ) ^ (t - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by
          rw [h2, mul_one]
      _ = ((-1 : ℚ) ^ (t - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
      _ = (-1 : ℚ) ^ t * (-1 : ℚ) ^ k := by rw [← h1]
  have h2sub : ((2 : ℕ) : ℚ) - 1 = 1 := by norm_num
  rw [h2sub, one_pow, one_pow, hsign, mul_comm ((t - k).factorial) (k.factorial)]
  ring

private lemma part4 (t n : ℕ) (ht : Odd t) :
    (lloydPoly t n 2).eval (((n : ℚ) + 1) / 2) = 0 ∧
    (HasOnlyIntRoots t n 2 → Odd n) := by
  have ht1 : 1 ≤ t := by obtain ⟨k, hk⟩ := ht; omega
  constructor
  · have h := congrArg (fun p : ℚ[X] => p.eval (((n : ℚ) + 1) / 2)) (part3 t n)
    rw [eval_comp, eval_sub, eval_C, eval_X, eval_mul, eval_C, ht.neg_one_pow] at h
    have hx : (n : ℚ) + 1 - ((n : ℚ) + 1) / 2 = ((n : ℚ) + 1) / 2 := by ring
    rw [hx] at h
    linarith
  · intro hint
    have hd := (part2 t n 2 ht1 (by norm_num) hint).1
    obtain ⟨c, hc⟩ := hd
    have hc' : (t : ℤ) * ((n : ℤ) + 1) = 2 * c := by
      have : (2 * 2 : ℤ) * c = (t : ℤ) * (2 * (n : ℤ) + 2) := by
        simpa using hc.symm
      linarith
    obtain ⟨k, hk⟩ := ht
    have hmul : (((2 * k + 1 : ℕ) : ℤ) * ((n : ℤ) + 1)) % 2 =
        ((((2 * k + 1 : ℕ) : ℤ) % 2) * (((n : ℤ) + 1) % 2)) % 2 := Int.mul_emod _ _ 2
    have hmod0 : (((2 * k + 1 : ℕ) : ℤ) * ((n : ℤ) + 1)) % 2 = 0 := by
      rw [← hk, hc']; omega
    have hodd_t : (((2 * k + 1 : ℕ) : ℤ) % 2) = 1 := by omega
    rw [hodd_t, one_mul, Int.emod_emod] at hmul
    have hne : (n : ℤ) % 2 = 1 := by omega
    exact ⟨n / 2, by omega⟩

private lemma lloydPoly_one (n q : ℕ) :
    lloydPoly 1 n q = C (-(q : ℚ)) * X + C (((q : ℚ) - 1) * (n : ℚ) + 1) := by
  refine Polynomial.funext fun x => ?_
  unfold lloydPoly
  rw [eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  ring

private lemma part5 (q n : ℕ) (_hq : 2 ≤ q) :
    HasOnlyIntRoots 1 n q ↔ (q : ℤ) ∣ (n : ℤ) - 1 := by
  constructor
  · intro ⟨rs, hcard, heq⟩
    obtain ⟨r, rfl⟩ := Multiset.card_eq_one.mp hcard
    rw [lloydPoly_one, Multiset.map_singleton, Multiset.prod_singleton] at heq
    have h0 := congrArg (fun p : ℚ[X] => p.eval 0) heq
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, mul_zero, zero_add, zero_sub,
               Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h0
    have hZ : (q : ℤ) * r = ((q : ℤ) - 1) * (n : ℤ) + 1 :=
      Int.cast_injective (α := ℚ) (by push_cast; linarith)
    exact ⟨(n : ℤ) - r, by linarith⟩
  · intro ⟨k, hk⟩
    refine ⟨{(n : ℤ) - k}, rfl, ?_⟩
    rw [lloydPoly_one, Multiset.map_singleton, Multiset.prod_singleton]
    refine Polynomial.funext fun x => ?_
    have hkQ : (n : ℚ) - 1 = (q : ℚ) * (k : ℚ) := by exact_mod_cast hk
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, Nat.factorial_one,
               Nat.cast_one, div_one, pow_one, Int.cast_sub, Int.cast_natCast]
    nlinarith

private lemma lloydPoly_two (n q : ℕ) :
    C (8 : ℚ) * lloydPoly 2 n q =
      (C (2 * (q : ℚ)) * X - C (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ))) ^ 2 -
        C (4 * ((q : ℚ) - 1) * ((n : ℚ) - 1) + ((q : ℚ) - 2) ^ 2) := by
  refine Polynomial.funext fun x => ?_
  unfold lloydPoly
  rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X,
             Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, zero_add,
             Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
             Nat.factorial_zero, Nat.factorial_one, show (2 : ℕ).factorial = 2 by rfl]
  push_cast
  ring

private lemma part6 (q n : ℕ) (_hq : 2 ≤ q) :
    HasOnlyIntRoots 2 n q ↔
      ∃ s : ℤ, s ^ 2 = 4 * ((q : ℤ) - 1) * ((n : ℤ) - 1) + ((q : ℤ) - 2) ^ 2 ∧
        (2 * (q : ℤ)) ∣ (2 * ((q : ℤ) - 1) * (n : ℤ) + 4 - (q : ℤ) + s) ∧
        (2 * (q : ℤ)) ∣ (2 * ((q : ℤ) - 1) * (n : ℤ) + 4 - (q : ℤ) - s) := by
  set b : ℤ := 2 * ((q : ℤ) - 1) * (n : ℤ) + 4 - (q : ℤ)
  set D : ℤ := 4 * ((q : ℤ) - 1) * ((n : ℤ) - 1) + ((q : ℤ) - 2) ^ 2
  constructor
  · intro ⟨rs, hcard, heq⟩
    obtain ⟨r1, r2, rfl⟩ := Multiset.card_eq_two.mp hcard
    have h8 : ∀ x : ℚ, (2 * (q : ℚ) * x - (b : ℚ)) ^ 2 - (D : ℚ) =
        4 * (q : ℚ) ^ 2 * ((x - (r1 : ℚ)) * (x - (r2 : ℚ))) := by
      intro x
      have hm := congrArg (fun p : ℚ[X] => (C (8 : ℚ) * p).eval x) heq
      rw [lloydPoly_two] at hm
      simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X,
                 Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                 Multiset.prod_cons, Multiset.prod_singleton, Nat.factorial_two,
                 Nat.cast_ofNat] at hm
      push_cast [b, D]
      linarith
    have h0 := h8 0
    have h1 := h8 1
    have hq_ne : (q : ℚ) ≠ 0 := by positivity
    have hprodQ : 4 * (q : ℚ) ^ 2 * ((r1 : ℚ) * (r2 : ℚ)) = (b : ℚ) ^ 2 - (D : ℚ) := by linarith
    have hsumQ : (q : ℚ) * ((r1 : ℚ) + (r2 : ℚ)) = (b : ℚ) := by
      have : 4 * (q : ℚ) * ((q : ℚ) * ((r1 : ℚ) + (r2 : ℚ)) - (b : ℚ)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hq_ne)
      linarith
    have hsumZ : (q : ℤ) * (r1 + r2) = b := Int.cast_injective (α := ℚ) (by push_cast; exact hsumQ)
    have hprodZ : 4 * (q : ℤ) ^ 2 * (r1 * r2) = b ^ 2 - D :=
      Int.cast_injective (α := ℚ) (by push_cast; exact hprodQ)
    refine ⟨(q : ℤ) * (r1 - r2), ?_, ⟨r1, by linarith⟩, ⟨r2, by linarith⟩⟩
    nlinarith
  · intro ⟨s, hs, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    refine ⟨{r1, r2}, rfl, ?_⟩
    refine Polynomial.funext fun x => ?_
    have hm := congrArg (fun p : ℚ[X] => p.eval x) (lloydPoly_two n q)
    simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X,
               Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
               Multiset.prod_cons, Multiset.prod_singleton, Nat.factorial_two,
               Nat.cast_ofNat] at hm ⊢
    have hsQ : (s : ℚ) ^ 2 = 4 * ((q : ℚ) - 1) * ((n : ℚ) - 1) + ((q : ℚ) - 2) ^ 2 := by
      have h := congrArg (Int.cast (R := ℚ)) hs
      push_cast [D] at h
      exact h
    have hr1Q : 2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ) + (s : ℚ) = 2 * (q : ℚ) * (r1 : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) hr1
      push_cast [b] at h; exact h
    have hr2Q : 2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ) - (s : ℚ) = 2 * (q : ℚ) * (r2 : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) hr2
      push_cast [b] at h; exact h
    have hf1 : 2 * (q : ℚ) * x - (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ)) - (s : ℚ) =
        2 * (q : ℚ) * (x - (r1 : ℚ)) := by linarith
    have hf2 : 2 * (q : ℚ) * x - (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ)) + (s : ℚ) =
        2 * (q : ℚ) * (x - (r2 : ℚ)) := by linarith
    have h8 : 8 * eval x (lloydPoly 2 n q) =
        8 * ((-(q : ℚ)) ^ 2 / 2 * ((x - (r1 : ℚ)) * (x - (r2 : ℚ)))) := by
      rw [hm, ← hsQ]
      calc (2 * (q : ℚ) * x - (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ))) ^ 2 - (s : ℚ) ^ 2
          = (2 * (q : ℚ) * x - (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ)) - (s : ℚ)) *
            (2 * (q : ℚ) * x - (2 * ((q : ℚ) - 1) * (n : ℚ) + 4 - (q : ℚ)) + (s : ℚ)) := by ring
        _ = _ := by rw [hf1, hf2]; ring
    linarith

private lemma lloydPoly_three_binary (n : ℕ) :
    C (6 : ℚ) * lloydPoly 3 n 2 =
      - (C (2 : ℚ) * X - C ((n : ℚ) + 1)) *
        ((C (2 : ℚ) * X - C ((n : ℚ) + 1)) ^ 2 - C (3 * (n : ℚ) - 5)) := by
  refine Polynomial.funext fun x => ?_
  unfold lloydPoly
  rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [eval_mul, eval_neg, eval_sub, eval_pow, eval_C, eval_X,
             Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, zero_add,
             Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl,
             show (3 : ℕ) - 2 = 1 by rfl, Nat.factorial_zero, Nat.factorial_one,
             show (2 : ℕ).factorial = 2 by rfl, show (3 : ℕ).factorial = 6 by rfl]
  push_cast
  ring

private lemma part7 (n : ℕ) :
    HasOnlyIntRoots 3 n 2 ↔ Odd n ∧ ∃ m : ℤ, m ^ 2 = 3 * (n : ℤ) - 5 := by
  constructor
  · intro hint
    have hodd : Odd n := (part4 3 n ⟨1, rfl⟩).2 hint
    obtain ⟨rs, hcard, heq⟩ := hint
    have h6 : (C (2 : ℚ) * X - C ((n : ℚ) + 1)) *
        ((C (2 : ℚ) * X - C ((n : ℚ) + 1)) ^ 2 - C (3 * (n : ℚ) - 5)) =
        C (8 : ℚ) * (rs.map (fun r : ℤ => X - C (r : ℚ))).prod := by
      have hmul := congrArg (fun p : ℚ[X] => C (6 : ℚ) * p) heq
      rw [lloydPoly_three_binary, ← mul_assoc, ← C_mul] at hmul
      have hc' : (6 : ℚ) * ((-((2 : ℕ) : ℚ)) ^ 3 / ((3 : ℕ).factorial : ℚ)) = -8 := by
        norm_num [Nat.factorial]
      rw [hc'] at hmul
      have hneg := congrArg Neg.neg hmul
      rw [neg_mul, neg_neg] at hneg
      simpa [map_neg, neg_mul] using hneg
    obtain ⟨k, hk⟩ := hodd
    have hmid_eq : (((k : ℤ) + 1 : ℤ) : ℚ) = ((n : ℚ) + 1) / 2 := by
      push_cast [hk]; ring
    have hmid_root : (k : ℤ) + 1 ∈ rs := by
      have hev := congrArg (fun p : ℚ[X] => p.eval (((n : ℚ) + 1) / 2)) h6
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_multiset_prod, Multiset.map_map] at hev
      have hz : 2 * (((n : ℚ) + 1) / 2) - ((n : ℚ) + 1) = 0 := by ring
      rw [hz, zero_mul] at hev
      have hp0 : (rs.map ((fun p : ℚ[X] => p.eval (((n : ℚ) + 1) / 2)) ∘
          fun r : ℤ => X - C (r : ℚ))).prod = 0 :=
        (mul_eq_zero.mp hev.symm).resolve_left (by norm_num)
      obtain ⟨x, hxmem, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp0)
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hx0
      have hx_eq : x = (k : ℤ) + 1 :=
        Int.cast_injective (α := ℚ) (by rw [hmid_eq]; linarith)
      rwa [← hx_eq]
    obtain ⟨rs', hrs'⟩ := Multiset.exists_cons_of_mem hmid_root
    have hcard' : rs'.card = 2 := by
      have := congrArg Multiset.card hrs'
      simp only [Multiset.card_cons] at this
      omega
    obtain ⟨r1, r2, rfl⟩ := Multiset.card_eq_two.mp hcard'
    rw [hrs'] at h6
    have hquad : ∀ x : ℚ, (2 * x - ((n : ℚ) + 1)) ^ 2 - (3 * (n : ℚ) - 5) =
        4 * ((x - (r1 : ℚ)) * (x - (r2 : ℚ))) := by
      intro x
      by_cases hx : 2 * x - ((n : ℚ) + 1) = 0
      · have hmul := congrArg (fun p : ℚ[X] => p.eval (x + 1)) h6
        have hfac : C (2 : ℚ) * X - C ((n : ℚ) + 1) =
            C (2 : ℚ) * (X - C (((k : ℤ) + 1 : ℤ) : ℚ)) := by
          rw [hmid_eq, mul_sub, ← map_mul]; congr 2; ring
        rw [hfac] at h6
        have hne : C (2 : ℚ) * (X - C (((k : ℤ) + 1 : ℤ) : ℚ)) ≠ 0 :=
          mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _)
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                   Multiset.prod_cons, Multiset.prod_singleton] at h6
        have hrew : (C (2 : ℚ) * (X - C (((k : ℤ) + 1 : ℤ) : ℚ))) *
            ((C (2 : ℚ) * (X - C (((k : ℤ) + 1 : ℤ) : ℚ))) ^ 2 - C (3 * (n : ℚ) - 5)) =
            (C (2 : ℚ) * (X - C (((k : ℤ) + 1 : ℤ) : ℚ))) *
              (C (4 : ℚ) * ((X - C (r1 : ℚ)) * (X - C (r2 : ℚ)))) := by
          rw [h6, show (C (8 : ℚ) : ℚ[X]) = C (2 : ℚ) * C (4 : ℚ) by rw [← map_mul]; norm_num]
          ring
        have hq := congrArg (fun p : ℚ[X] => p.eval x) (mul_left_cancel₀ hne hrew)
        rw [← hfac] at hq
        simpa [eval_mul, eval_sub, eval_pow, eval_C, eval_X] using hq
      · have hq := congrArg (fun p : ℚ[X] => p.eval x) h6
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                   Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub,
                   eval_pow, eval_C, eval_X, hmid_eq] at hq
        have : (2 * x - ((n : ℚ) + 1)) *
            ((2 * x - ((n : ℚ) + 1)) ^ 2 - (3 * (n : ℚ) - 5) -
              4 * ((x - (r1 : ℚ)) * (x - (r2 : ℚ)))) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hx]
    have h0 := hquad 0
    have h1 := hquad 1
    have hsumZ : r1 + r2 = (n : ℤ) + 1 := Int.cast_injective (α := ℚ) (by push_cast; linarith)
    have hprodZ : 4 * (r1 * r2) = ((n : ℤ) + 1) ^ 2 - (3 * (n : ℤ) - 5) :=
      Int.cast_injective (α := ℚ) (by push_cast; linarith)
    exact ⟨⟨k, hk⟩, r1 - r2, by nlinarith⟩
  · intro ⟨⟨k, hk⟩, m, hm⟩
    have hsq_mod : ∀ z : ℤ, (z * z) % 2 = z % 2 := by
      intro z; rw [Int.mul_emod]
      have : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hmeven : (2 : ℤ) ∣ m := by
      have hmod : (m * m) % 2 = 0 := by
        rw [← sq, hm, hk]; push_cast; omega
      rw [hsq_mod] at hmod
      exact Int.dvd_of_emod_eq_zero hmod
    obtain ⟨d, rfl⟩ := hmeven
    let r0 : ℤ := (k : ℤ) + 1
    let r1 : ℤ := (k : ℤ) + 1 + d
    let r2 : ℤ := (k : ℤ) + 1 - d
    refine ⟨{r0, r1, r2}, rfl, ?_⟩
    refine Polynomial.funext fun x => ?_
    have hm' := congrArg (fun p : ℚ[X] => p.eval x) (lloydPoly_three_binary n)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
               Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_neg, eval_sub,
               eval_pow, eval_C, eval_X, show (3 : ℕ).factorial = 6 by rfl] at hm' ⊢
    have hmQ : (2 * (d : ℚ)) ^ 2 = 3 * (n : ℚ) - 5 := by
      have h := congrArg (Int.cast (R := ℚ)) hm
      simp only [Int.cast_pow, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h
      exact h
    have hnQ : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
    have h6 : 6 * eval x (lloydPoly 3 n 2) =
        6 * ((-2) ^ 3 / 6 * ((x - (r0 : ℚ)) * ((x - (r1 : ℚ)) * (x - (r2 : ℚ))))) := by
      rw [hm', ← hmQ, hnQ]
      push_cast [r0, r1, r2]
      ring
    push_cast at h6 ⊢
    linarith

private lemma lloydPoly_four_binary (n : ℕ) :
    C (24 : ℚ) * lloydPoly 4 n 2 =
      (C (2 : ℚ) * X - C ((n : ℚ) + 1)) ^ 4 -
        C (2 * (3 * (n : ℚ) - 7)) * (C (2 : ℚ) * X - C ((n : ℚ) + 1)) ^ 2 +
        C (3 * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
  refine Polynomial.funext fun x => ?_
  unfold lloydPoly
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X,
             Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             Finset.prod_range_succ, Finset.prod_empty, one_mul, mul_one,
             Nat.sub_zero, Nat.sub_self, show (4 : ℕ) - 1 = 3 by rfl,
             show (4 : ℕ) - 2 = 2 by rfl, show (4 : ℕ) - 3 = 1 by rfl,
             Nat.factorial_zero, Nat.factorial_one, show (2 : ℕ).factorial = 2 by rfl,
             show (3 : ℕ).factorial = 6 by rfl, show (4 : ℕ).factorial = 24 by rfl]
  push_cast
  ring

private lemma multiset_roots_eq_of_prod_eq (s t : Multiset ℚ)
    (h : (s.map (fun r : ℚ => X - C r)).prod = (t.map (fun r : ℚ => X - C r)).prod) : s = t := by
  have hr : ∀ u : Multiset ℚ, (u.map (fun r : ℚ => X - C r)).prod.roots = u := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a v ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hne : (X - C a) * (v.map (fun r : ℚ => X - C r)).prod ≠ 0 :=
        mul_ne_zero (X_sub_C_ne_zero a) (Multiset.prod_ne_zero fun h0 => by
          obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
          exact X_sub_C_ne_zero r hr0)
      rw [roots_mul hne, roots_X_sub_C, ih, Multiset.singleton_add]
  have := congrArg Polynomial.roots h
  rwa [hr s, hr t] at this

private lemma sym_multiset_two (w : Multiset ℤ) (hcard : w.card = 2)
    (hsym : w.map Neg.neg = w) : ∃ b : ℤ, w = {b, -b} := by
  obtain ⟨b, c, hbc⟩ := Multiset.card_eq_two.mp hcard
  rw [hbc] at hsym
  have hmem : -b ∈ ({b, c} : Multiset ℤ) := by
    rw [← hsym]; simp
  have hsum : (-b) + (-c) = b + c := by
    have := congrArg Multiset.sum hsym
    simpa [Multiset.insert_eq_cons] using this
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hc : c = -b := by omega
  exact ⟨b, by rw [hbc, hc]⟩

private lemma sym_multiset_four (w : Multiset ℤ) (hcard : w.card = 4)
    (hsym : w.map Neg.neg = w) :
    ∃ u v : ℤ, w = {u, -u, v, -v} := by
  have hne : w ≠ 0 := by intro h; simp [h] at hcard
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hna : -a ∈ w := by rw [← hsym]; exact Multiset.mem_map_of_mem _ ha
  by_cases ha0 : a = 0
  · subst ha0
    have hcnt_even : Even (w.count 0) := by
      have h0 : w.card = w.count 0 + (w.filter (· ≠ 0)).card := by
        have hsp := congrArg Multiset.card (Multiset.filter_add_not (fun x : ℤ => x = 0) w)
        rw [Multiset.card_add] at hsp
        have hcnt : (w.filter (fun x : ℤ => x = 0)).card = w.count 0 := by
          rw [Multiset.count_eq_card_filter_eq]
          congr 1; exact Multiset.filter_congr fun x _ => eq_comm
        rw [hcnt] at hsp
        exact hsp.symm
      have hf_sym : (w.filter (· ≠ 0)).map Neg.neg = w.filter (· ≠ 0) := by
        have h1 : (w.filter (· ≠ 0)).map Neg.neg = (w.map Neg.neg).filter (· ≠ 0) := by
          rw [Multiset.filter_map]
          congr 1; exact Multiset.filter_congr fun x _ => by simp
        rw [h1, hsym]
      have hf_even : ∀ s : Multiset ℤ, (∀ x ∈ s, x ≠ 0) → s.map Neg.neg = s → Even s.card := by
        intro s
        induction hn : s.card using Nat.strong_induction_on generalizing s with
        | _ k ih =>
          intro hnz hs
          by_cases hk : k = 0
          · rw [hk]; exact Even.zero
          · have hsn : s ≠ 0 := by intro h; simp [h] at hn; omega
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hsn
            have hxnz : x ≠ 0 := hnz x hx
            have hnx : -x ∈ s := by rw [← hs]; exact Multiset.mem_map_of_mem _ hx
            have hnx_ne : -x ≠ x := by omega
            let s1 := s.erase x
            have hnx1 : -x ∈ s1 := (Multiset.mem_erase_of_ne hnx_ne).mpr hnx
            let s2 := s1.erase (-x)
            have hs_eq : s = x ::ₘ (-x) ::ₘ s2 := by
              rw [Multiset.cons_erase hnx1, Multiset.cons_erase hx]
            have hs2_card : s2.card + 2 = k := by
              have := congrArg Multiset.card hs_eq
              simp only [Multiset.card_cons] at this
              omega
            have hs2_sym : s2.map Neg.neg = s2 := by
              have htmp := hs
              rw [hs_eq] at htmp
              simp only [Multiset.map_cons, neg_neg] at htmp
              rw [Multiset.cons_swap (-x) x _] at htmp
              exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp htmp)
            have hs2_nz : ∀ y ∈ s2, y ≠ 0 := fun y hy => hnz y (by rw [hs_eq]; simp [hy])
            obtain ⟨c, hc⟩ := ih s2.card (by omega) s2 rfl hs2_nz hs2_sym
            exact ⟨c + 1, by omega⟩
      obtain ⟨c, hc⟩ := hf_even (w.filter (· ≠ 0)) (fun x hx => (Multiset.mem_filter.mp hx).2) hf_sym
      exact ⟨2 - c, by omega⟩
    obtain ⟨c, hc⟩ := hcnt_even
    have hc2 : 2 ≤ w.count 0 := by
      have : 0 < w.count 0 := Multiset.count_pos.mpr ha
      omega
    let w1 := w.erase 0
    have h01 : (0 : ℤ) ∈ w1 := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    let w2 := w1.erase 0
    have hw_eq : w = 0 ::ₘ 0 ::ₘ w2 := by
      rw [Multiset.cons_erase h01, Multiset.cons_erase ha]
    have hw2_card : w2.card = 2 := by
      have := congrArg Multiset.card hw_eq
      simp only [Multiset.card_cons] at this
      omega
    have hw2_sym : w2.map Neg.neg = w2 := by
      have htmp := hsym
      rw [hw_eq] at htmp
      simp only [Multiset.map_cons, neg_zero] at htmp
      exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp htmp)
    obtain ⟨b, hb⟩ := sym_multiset_two w2 hw2_card hw2_sym
    refine ⟨0, b, ?_⟩
    rw [hw_eq, hb]
    simp only [Multiset.insert_eq_cons, neg_zero]
  · have hna_ne : -a ≠ a := by omega
    let w1 := w.erase a
    have hna1 : -a ∈ w1 := (Multiset.mem_erase_of_ne hna_ne).mpr hna
    let w2 := w1.erase (-a)
    have hw_eq : w = a ::ₘ (-a) ::ₘ w2 := by
      rw [Multiset.cons_erase hna1, Multiset.cons_erase ha]
    have hw2_card : w2.card = 2 := by
      have := congrArg Multiset.card hw_eq
      simp only [Multiset.card_cons] at this
      omega
    have hw2_sym : w2.map Neg.neg = w2 := by
      have htmp := hsym
      rw [hw_eq] at htmp
      simp only [Multiset.map_cons, neg_neg] at htmp
      rw [Multiset.cons_swap (-a) a _] at htmp
      exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp htmp)
    obtain ⟨b, hb⟩ := sym_multiset_two w2 hw2_card hw2_sym
    refine ⟨a, b, ?_⟩
    rw [hw_eq, hb]
    simp only [Multiset.insert_eq_cons]

private lemma part8 (n : ℕ) :
    HasOnlyIntRoots 4 n 2 ↔
      ∃ u v : ℤ, u ^ 2 + v ^ 2 = 2 * (3 * (n : ℤ) - 7) ∧
        u ^ 2 * v ^ 2 = 3 * ((n : ℤ) - 1) * ((n : ℤ) - 3) := by
  constructor
  · intro ⟨rs, hcard, heq⟩
    have hsym_p := part3 4 n
    simp only [show (-1 : ℚ) ^ 4 = 1 by norm_num, map_one, one_mul] at hsym_p
    have heq' := heq
    rw [← hsym_p, heq, mul_comp, C_comp, multiset_prod_comp] at heq'
    have hflip : ∀ s : Multiset ℤ,
        (s.map (fun r : ℤ => (X - C (r : ℚ)).comp (C ((n : ℚ) + 1) - X))).prod =
        C ((-1 : ℚ) ^ s.card) *
          (s.map (fun r : ℤ => X - C ((((n : ℤ) + 1 - r : ℤ) : ℚ)))).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.card_cons, pow_succ, map_mul, ih]
        have hf : (X - C (a : ℚ)).comp (C ((n : ℚ) + 1) - X) =
            C (-1 : ℚ) * (X - C ((((n : ℤ) + 1 - a : ℤ) : ℚ))) := by
          refine Polynomial.funext fun x => ?_
          simp only [eval_comp, eval_sub, eval_mul, eval_X, eval_C, Int.cast_sub, Int.cast_add,
                     Int.cast_natCast, Int.cast_one]
          ring
        rw [hf]; ring
    have hcomp_prod :
        ((rs.map (fun r : ℤ => X - C (r : ℚ))).map (fun p => p.comp (C ((n : ℚ) + 1) - X))).prod =
          ((rs.map (fun r : ℤ => (n : ℤ) + 1 - r)).map (fun r : ℤ => X - C (r : ℚ))).prod := by
      rw [Multiset.map_map, Multiset.map_map]
      have hf := hflip rs
      rw [hcard] at hf
      simp only [show (-1 : ℚ) ^ 4 = 1 by norm_num, map_one, one_mul] at hf
      exact hf
    rw [hcomp_prod] at heq'
    have hcoeff_ne : (C (((-((2 : ℕ) : ℚ)) ^ 4) / ((4 : ℕ).factorial : ℚ)) : ℚ[X]) ≠ 0 :=
      C_ne_zero.mpr (by norm_num [Nat.factorial])
    have hprod_eq := mul_left_cancel₀ hcoeff_ne heq'
    have hrs_symQ := multiset_roots_eq_of_prod_eq
      (rs.map (Int.cast : ℤ → ℚ))
      ((rs.map (fun r : ℤ => (n : ℤ) + 1 - r)).map (Int.cast : ℤ → ℚ))
      (by
        rw [Multiset.map_map, Multiset.map_map]
        exact hprod_eq.symm)
    have hrs_sym : rs.map (fun r : ℤ => (n : ℤ) + 1 - r) = rs :=
      Multiset.map_injective (Int.cast_injective (α := ℚ)) hrs_symQ.symm
    let w : Multiset ℤ := rs.map (fun r : ℤ => 2 * r - ((n : ℤ) + 1))
    have hw_card : w.card = 4 := by simp [w, hcard]
    have hw_sym : w.map Neg.neg = w := by
      simp only [w, Multiset.map_map]
      have h1 : rs.map (Neg.neg ∘ fun r : ℤ => 2 * r - ((n : ℤ) + 1)) =
          (rs.map (fun r : ℤ => (n : ℤ) + 1 - r)).map (fun r : ℤ => 2 * r - ((n : ℤ) + 1)) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun r _ => by simp; ring
      rw [h1, hrs_sym]
    obtain ⟨u, v, huv⟩ := sym_multiset_four w hw_card hw_sym
    have hval : ∀ z : ℚ,
        z ^ 4 - 2 * (3 * (n : ℚ) - 7) * z ^ 2 + 3 * ((n : ℚ) - 1) * ((n : ℚ) - 3) =
        (z - (u : ℚ)) * (z + (u : ℚ)) * (z - (v : ℚ)) * (z + (v : ℚ)) := by
      intro z
      let x : ℚ := (z + (n : ℚ) + 1) / 2
      have hm := congrArg (fun p : ℚ[X] => p.eval x) (lloydPoly_four_binary n)
      have he := congrArg (fun p : ℚ[X] => p.eval x) heq
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
                 eval_multiset_prod, Multiset.map_map] at hm he
      have hzx : 2 * x - ((n : ℚ) + 1) = z := by simp [x]; ring
      rw [hzx, he] at hm
      have hscale : ∀ s : Multiset ℤ,
          (2 : ℚ) ^ s.card * (s.map ((fun p : ℚ[X] => p.eval x) ∘
            fun r : ℤ => X - C (r : ℚ))).prod =
          (s.map (fun r : ℤ => z - ((2 * r - ((n : ℤ) + 1) : ℤ) : ℚ))).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons,
                     Function.comp_apply, eval_sub, eval_X, eval_C, Int.cast_sub,
                     Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one]
          have hlin : 2 * (x - (a : ℚ)) = z - (2 * (a : ℚ) - ((n : ℚ) + 1)) := by simp [x]; ring
          simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at ih
          calc (2 : ℚ) ^ s.card * 2 * ((x - (a : ℚ)) * (s.map (fun r : ℤ => x - (r : ℚ))).prod)
              = (2 * (x - (a : ℚ))) * ((2 : ℚ) ^ s.card * (s.map (fun r : ℤ => x - (r : ℚ))).prod) := by ring
            _ = (z - (2 * (a : ℚ) - ((n : ℚ) + 1))) *
                (s.map (fun r : ℤ => z - ((2 * r - ((n : ℤ) + 1) : ℤ) : ℚ))).prod := by rw [hlin, ih]
            _ = (z - (2 * (a : ℚ) - ((n : ℚ) + 1))) *
                (s.map (fun r : ℤ => z - (2 * (r : ℚ) - ((n : ℚ) + 1)))).prod := by
                  congr 1; congr 1; refine Multiset.map_congr rfl fun r _ => by push_cast; rfl
      have hs := hscale rs
      rw [hcard, show (2 : ℚ) ^ 4 = 16 by norm_num] at hs
      have hprod_eq_z :
          (rs.map (fun r : ℤ => z - ((2 * r - ((n : ℤ) + 1) : ℤ) : ℚ))).prod =
          (w.map (fun a : ℤ => z - (a : ℚ))).prod := by
        simp [w, Multiset.map_map]
      rw [hprod_eq_z, huv] at hs
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                 Multiset.prod_cons, Multiset.prod_singleton, Int.cast_neg] at hs
      have hc : (24 : ℚ) * ((-((2 : ℕ) : ℚ)) ^ 4 / ((4 : ℕ).factorial : ℚ)) = 16 := by
        norm_num [Nat.factorial]
      have h24 : 24 * ((-((2 : ℕ) : ℚ)) ^ 4 / ((4 : ℕ).factorial : ℚ) *
          (rs.map ((fun p : ℚ[X] => p.eval x) ∘ fun r : ℤ => X - C (r : ℚ))).prod) =
          16 * (rs.map ((fun p : ℚ[X] => p.eval x) ∘ fun r : ℤ => X - C (r : ℚ))).prod := by
        rw [← mul_assoc, hc]
      linarith
    have h0 := hval 0
    have h1 := hval 1
    exact ⟨u, v,
      Int.cast_injective (α := ℚ) (by push_cast; linarith),
      Int.cast_injective (α := ℚ) (by push_cast; linarith)⟩
  · intro ⟨u, v, hsum, hprod⟩
    have hsq_mod : ∀ z : ℤ, (z * z) % 2 = z % 2 := by
      intro z; rw [Int.mul_emod]
      have : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hpar_eq : u % 2 = v % 2 := by
      have h1 : (u * u + v * v) % 2 = 0 := by rw [← sq, ← sq, hsum]; omega
      have hadd := Int.add_emod (u * u) (v * v) 2
      rw [hsq_mod u, hsq_mod v] at hadd
      omega
    have hpar_n : (n : ℤ) % 2 ≠ u % 2 := by
      have h2 : (u * u * (v * v)) % 2 = (3 * ((n : ℤ) - 1) * ((n : ℤ) - 3)) % 2 := by
        rw [← sq, ← sq, hprod]
      have hL := Int.mul_emod (u * u) (v * v) 2
      rw [hsq_mod u, hsq_mod v, ← hpar_eq] at hL
      have hu2 : (u % 2 * (u % 2)) % 2 = u % 2 := by
        have : u % 2 = 0 ∨ u % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [hu2] at hL
      have hR : (3 * ((n : ℤ) - 1) * ((n : ℤ) - 3)) % 2 = ((n : ℤ) + 1) % 2 := by
        have : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
        rcases this with hn | hn <;> simp [Int.mul_emod, Int.sub_emod, Int.add_emod, hn]
      omega
    obtain ⟨r1, hr1⟩ : (2 : ℤ) ∣ (n : ℤ) + 1 + u := by omega
    obtain ⟨r2, hr2⟩ : (2 : ℤ) ∣ (n : ℤ) + 1 - u := by omega
    obtain ⟨r3, hr3⟩ : (2 : ℤ) ∣ (n : ℤ) + 1 + v := by omega
    obtain ⟨r4, hr4⟩ : (2 : ℤ) ∣ (n : ℤ) + 1 - v := by omega
    refine ⟨{r1, r2, r3, r4}, rfl, ?_⟩
    refine Polynomial.funext fun x => ?_
    have hm := congrArg (fun p : ℚ[X] => p.eval x) (lloydPoly_four_binary n)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
               Multiset.prod_cons, Multiset.prod_singleton, eval_add, eval_mul, eval_sub,
               eval_pow, eval_C, eval_X, show (4 : ℕ).factorial = 24 by rfl] at hm ⊢
    have hsumQ : (u : ℚ) ^ 2 + (v : ℚ) ^ 2 = 2 * (3 * (n : ℚ) - 7) := by exact_mod_cast hsum
    have hprodQ : (u : ℚ) ^ 2 * (v : ℚ) ^ 2 = 3 * ((n : ℚ) - 1) * ((n : ℚ) - 3) := by
      exact_mod_cast hprod
    have hr1Q : (n : ℚ) + 1 + (u : ℚ) = 2 * (r1 : ℚ) := by exact_mod_cast hr1
    have hr2Q : (n : ℚ) + 1 - (u : ℚ) = 2 * (r2 : ℚ) := by exact_mod_cast hr2
    have hr3Q : (n : ℚ) + 1 + (v : ℚ) = 2 * (r3 : ℚ) := by exact_mod_cast hr3
    have hr4Q : (n : ℚ) + 1 - (v : ℚ) = 2 * (r4 : ℚ) := by exact_mod_cast hr4
    have hz1 : 2 * x - ((n : ℚ) + 1) - (u : ℚ) = 2 * (x - (r1 : ℚ)) := by linarith
    have hz2 : 2 * x - ((n : ℚ) + 1) + (u : ℚ) = 2 * (x - (r2 : ℚ)) := by linarith
    have hz3 : 2 * x - ((n : ℚ) + 1) - (v : ℚ) = 2 * (x - (r3 : ℚ)) := by linarith
    have hz4 : 2 * x - ((n : ℚ) + 1) + (v : ℚ) = 2 * (x - (r4 : ℚ)) := by linarith
    have hbiq : (2 * x - ((n : ℚ) + 1)) ^ 4 -
        2 * (3 * (n : ℚ) - 7) * (2 * x - ((n : ℚ) + 1)) ^ 2 +
        3 * ((n : ℚ) - 1) * ((n : ℚ) - 3) =
        16 * ((x - (r1 : ℚ)) * ((x - (r2 : ℚ)) * ((x - (r3 : ℚ)) * (x - (r4 : ℚ))))) := by
      rw [← hsumQ, ← hprodQ]
      calc (2 * x - ((n : ℚ) + 1)) ^ 4 -
            ((u : ℚ) ^ 2 + (v : ℚ) ^ 2) * (2 * x - ((n : ℚ) + 1)) ^ 2 +
            (u : ℚ) ^ 2 * (v : ℚ) ^ 2
          = (2 * x - ((n : ℚ) + 1) - (u : ℚ)) * (2 * x - ((n : ℚ) + 1) + (u : ℚ)) *
            (2 * x - ((n : ℚ) + 1) - (v : ℚ)) * (2 * x - ((n : ℚ) + 1) + (v : ℚ)) := by ring
        _ = _ := by rw [hz1, hz2, hz3, hz4]; ring
    linarith

private lemma part9 (n : ℕ) : (∃ x : ℤ, lloyd 2 n 2 x = 0) ↔ ∃ l : ℕ, n = l ^ 2 + 1 := by
  have hident : ∀ x : ℤ, 2 * lloyd 2 n 2 x = (2 * x - (n : ℤ) - 1) ^ 2 - ((n : ℤ) - 1) := by
    intro x
    have hQ : (2 * lloyd 2 n 2 x : ℚ) =
        ((2 * x - (n : ℤ) - 1) ^ 2 - ((n : ℤ) - 1) : ℚ) := by
      have hm := congrArg (fun p : ℚ[X] => p.eval (x : ℚ)) (lloydPoly_two n 2)
      simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X, part1 2 n 2 x] at hm
      push_cast at hm ⊢
      linarith
    exact Int.cast_injective (α := ℚ) (by push_cast; exact hQ)
  constructor
  · intro ⟨x, hx⟩
    have h := hident x
    rw [hx, mul_zero] at h
    refine ⟨(2 * x - (n : ℤ) - 1).natAbs, ?_⟩
    have habs : ((2 * x - (n : ℤ) - 1).natAbs : ℤ) ^ 2 = (2 * x - (n : ℤ) - 1) ^ 2 := by
      rw [Int.natAbs_sq]
    have hZ : (n : ℤ) = ((2 * x - (n : ℤ) - 1).natAbs : ℤ) ^ 2 + 1 := by linarith
    exact_mod_cast hZ
  · intro ⟨l, hl⟩
    have hev : (2 : ℤ) ∣ (l : ℤ) ^ 2 + (l : ℤ) + 2 := by
      have hsq : ((l : ℤ) * (l : ℤ)) % 2 = (l : ℤ) % 2 := by
        rw [Int.mul_emod]
        have : (l : ℤ) % 2 = 0 ∨ (l : ℤ) % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hmod : ((l : ℤ) ^ 2 + (l : ℤ) + 2) % 2 = 0 := by
        rw [sq, show (l : ℤ) * (l : ℤ) + (l : ℤ) + 2 = (l : ℤ) * (l : ℤ) + ((l : ℤ) + 2) by ring,
            Int.add_emod, hsq]
        have : (l : ℤ) % 2 = 0 ∨ (l : ℤ) % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      exact Int.dvd_of_emod_eq_zero hmod
    obtain ⟨x, hx⟩ := hev
    refine ⟨x, ?_⟩
    have h := hident x
    have hlZ : (n : ℤ) = (l : ℤ) ^ 2 + 1 := by exact_mod_cast hl
    have : (2 * x - (n : ℤ) - 1) ^ 2 - ((n : ℤ) - 1) = 0 := by
      rw [show 2 * x - (n : ℤ) - 1 = (l : ℤ) by linarith, hlZ]
      ring
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_134715_c2.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7, part8, part9⟩
