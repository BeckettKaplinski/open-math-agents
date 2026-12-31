import OMAStatements.S_mo_150688_c2
import Mathlib

/-!
Proof. The number of x ∈ [−T, T]^k with sum 0 is the coefficient of X^(kT) in (1 + X + … + X^(2T))^k = (1 − X^(2T+1))^k (1 − X)^(−k). For two
different non-empty sets I, J the two conditions fix two coordinates, so both hold with probability at most 1/(2T+1)². The rest is the
Bonferroni inequality.
-/

namespace OMA.MO150688

open OMA.S_mo_150688_c2 Finset

noncomputable abbrev Cu (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Icc (-(T : ℤ)) T

lemma card_Icc (T : ℕ) : (Icc (-(T : ℤ)) T).card = 2 * T + 1 := by rw [Int.card_Icc]; omega

lemma card_Cu (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) : (Cu ι T).card = (2 * T + 1) ^ Fintype.card ι := by
  rw [Fintype.card_piFinset]
  simp only [card_Icc, prod_const, card_univ]

/-! ### Counting vectors with sum 0 -/

open PowerSeries in
lemma gen (T : ℕ) : ∑ a ∈ Icc (-(T : ℤ)) T, (X : ℤ⟦X⟧) ^ (a + T).toNat = ∑ m ∈ range (2 * T + 1), X ^ m := by
  refine sum_nbij' (fun a => (a + T).toNat) (fun m => (m : ℤ) - T) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_Icc] at ha; rw [mem_range]; omega
  · intro m hm; rw [mem_range] at hm; rw [mem_Icc]; omega
  · intro a ha; rw [mem_Icc] at ha; omega
  · intro m hm; omega
  · intro a _; rfl

open PowerSeries in
lemma count (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : ℕ) :
    (((Cu ι T).filter fun c => ∑ i, c i = 0).card : ℤ) = Z (Fintype.card ι) T := by
  set k := Fintype.card ι with hk
  have hk0 : 0 < k := Fintype.card_pos
  set M := 2 * T + 1 with hM
  set G : ℤ⟦X⟧ := ∑ m ∈ range M, X ^ m with hG
  have h1 : (1 - X) * G = 1 - X ^ M := mul_neg_geom_sum _ _
  have h3 : G ^ k = ∑ c ∈ Cu ι T, (X : ℤ⟦X⟧) ^ (∑ i, (c i + T).toNat) := by
    have := prod_univ_sum (fun _ : ι => Icc (-(T : ℤ)) T) (fun _ a => (X : ℤ⟦X⟧) ^ (a + T).toNat)
    simp only [gen, prod_const, card_univ, prod_pow_eq_pow_sum] at this
    exact this
  have h4 : coeff (k * T) (G ^ k) = (((Cu ι T).filter fun c => ∑ i, c i = 0).card : ℤ) := by
    rw [h3, map_sum, card_filter]
    push_cast
    refine sum_congr rfl fun c hc => ?_
    rw [coeff_X_pow]
    have hc' : ∀ i, -(T : ℤ) ≤ c i := fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 hc i)).1
    have e : ((∑ i, (c i + T).toNat : ℕ) : ℤ) = ∑ i, c i + k * T := by
      push_cast
      rw [sum_congr rfl fun i _ => Int.toNat_of_nonneg (by linarith [hc' i] : 0 ≤ c i + T), sum_add_distrib]
      simp [hk]
    have : (k * T = ∑ i, (c i + T).toNat) ↔ ∑ i, c i = 0 := by
      constructor
      · intro h
        rw [← h] at e
        push_cast at e
        linarith
      · intro h
        rw [h] at e
        have e' : ((∑ i, (c i + T).toNat : ℕ) : ℤ) = ((k * T : ℕ) : ℤ) := by rw [e]; push_cast; ring
        exact (Int.ofNat_inj.1 e').symm
    simp only [this]
  have h5 : G ^ k = (1 - X ^ M) ^ k * (PowerSeries.mk fun n => ((k - 1 + n).choose (k - 1) : ℤ)) := by
    have e1 : (invOneSubPow ℤ k).val = PowerSeries.mk fun n => ((k - 1 + n).choose (k - 1) : ℤ) := invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ k hk0
    have e2 : (1 - X : ℤ⟦X⟧) ^ k * (invOneSubPow ℤ k).val = 1 := by
      rw [← invOneSubPow_inv_eq_one_sub_pow]; exact (invOneSubPow ℤ k).inv_val
    rw [← e1, ← h1, mul_pow, mul_right_comm, e2, one_mul]
  have h6 : (1 - X ^ M : ℤ⟦X⟧) ^ k = ∑ j ∈ range (k + 1), C ((-1) ^ j * (k.choose j : ℤ)) * X ^ (j * M) := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm M j, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [← h4, h5, h6, sum_mul, map_sum]
  unfold Z
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk]
  · rw [mul_zero]

variable {n : ℕ}

lemma countI (I : Finset (Fin n)) (hI : I.Nonempty) (T : ℕ) :
    (((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card : ℤ) = Z I.card T * (2 * (T : ℤ) + 1) ^ (n - I.card) := by
  haveI : Nonempty {i // i ∈ I} := hI.to_subtype
  have h1 : ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card =
      (((Cu {i // i ∈ I} T).filter fun c => ∑ i, c i = 0) ×ˢ Cu {i // i ∉ I} T).card := by
    refine card_nbij' (fun c => (fun i => c i, fun i => c i))
      (fun q i => if h : i ∈ I then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩) ?_ ?_ ?_ ?_
    · intro c hc
      have hc := mem_filter.1 hc
      have h2 := fun i => Fintype.mem_piFinset.1 hc.1 i
      refine mem_product.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => h2 i, ?_⟩, Fintype.mem_piFinset.2 fun i => h2 i⟩
      show ∑ i : {i // i ∈ I}, c i = 0
      rw [← hc.2]
      exact sum_coe_sort I c
    · intro q hq
      have hq := mem_product.1 hq
      have h2 := mem_filter.1 hq.1
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact Fintype.mem_piFinset.1 h2.1 ⟨i, h⟩
        · exact Fintype.mem_piFinset.1 hq.2 ⟨i, h⟩
      · rw [← h2.2, ← sum_coe_sort I]
        exact sum_congr rfl fun i _ => by simp [i.2]
    · intro c _
      funext i
      dsimp only
      split_ifs <;> rfl
    · intro q _
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [i.2]
      · simp [i.2]
  rw [h1, card_product, card_Cu]
  push_cast
  rw [count, Fintype.card_coe]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- One condition fixes one coordinate. -/
lemma one (I : Finset (Fin n)) (hI : I.Nonempty) (T : ℕ) :
    ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card * (2 * T + 1) ≤ (2 * T + 1) ^ n := by
  obtain ⟨i, hi⟩ := hI
  have h : (((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0) ×ˢ Icc (-(T : ℤ)) T).card ≤ (Cu (Fin n) T).card := by
    refine card_le_card_of_injOn (fun q => Function.update q.1 i q.2) ?_ ?_
    · intro q hq
      have hq := mem_product.1 hq
      refine Fintype.mem_piFinset.2 fun l => ?_
      by_cases hl : l = i
      · subst hl; simpa using hq.2
      · simpa [hl] using Fintype.mem_piFinset.1 (mem_filter.1 hq.1).1 l
    · rintro ⟨c, a⟩ hq ⟨d, b⟩ hr he
      have hq := (mem_filter.1 (mem_product.1 hq).1).2
      have hr := (mem_filter.1 (mem_product.1 hr).1).2
      dsimp only at hq hr he
      have hab : a = b := by simpa using congrFun he i
      have hcd : ∀ l, l ≠ i → c l = d l := fun l hl => by simpa [hl] using congrFun he l
      have h1 : c i = d i := by
        rw [← add_sum_erase _ _ hi] at hq hr
        have := sum_congr (s₁ := I.erase i) rfl fun l hl => hcd l (mem_erase.1 hl).1
        linarith
      refine Prod.ext (funext fun l => ?_) hab
      by_cases hl : l = i
      · rw [hl]; exact h1
      · exact hcd l hl
  rw [card_product, card_Icc, card_Cu, Fintype.card_fin] at h
  exact h

lemma two_aux (I J : Finset (Fin n)) {i j : Fin n} (hi : i ∈ I) (hi' : i ∉ J) (hj : j ∈ J) (T : ℕ) :
    ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0 ∧ ∑ i ∈ J, c i = 0).card * (2 * T + 1) ^ 2 ≤ (2 * T + 1) ^ n := by
  have hij : i ≠ j := fun h => hi' (h ▸ hj)
  have h : (((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0 ∧ ∑ i ∈ J, c i = 0) ×ˢ (Icc (-(T : ℤ)) T ×ˢ Icc (-(T : ℤ)) T)).card ≤
      (Cu (Fin n) T).card := by
    refine card_le_card_of_injOn (fun q => Function.update (Function.update q.1 i q.2.1) j q.2.2) ?_ ?_
    · intro q hq
      have hq := mem_product.1 hq
      have hq2 := mem_product.1 hq.2
      refine Fintype.mem_piFinset.2 fun l => ?_
      by_cases hl : l = j
      · subst hl; simpa using hq2.2
      · by_cases hl' : l = i
        · subst hl'; simpa [hl] using hq2.1
        · simpa [hl, hl'] using Fintype.mem_piFinset.1 (mem_filter.1 hq.1).1 l
    · rintro ⟨c, a, a'⟩ hq ⟨d, b, b'⟩ hr he
      have hq := (mem_filter.1 (mem_product.1 hq).1).2
      have hr := (mem_filter.1 (mem_product.1 hr).1).2
      dsimp only at hq hr he
      have hab' : a' = b' := by simpa using congrFun he j
      have hab : a = b := by simpa [hij] using congrFun he i
      have hcd : ∀ l, l ≠ i → l ≠ j → c l = d l := fun l hl hl' => by simpa [hl, hl'] using congrFun he l
      have h1 : c j = d j := by
        have q2 := hq.2
        have r2 := hr.2
        rw [← add_sum_erase _ _ hj] at q2 r2
        have := sum_congr (s₁ := J.erase j) rfl fun l hl => hcd l (fun h => hi' (h ▸ (mem_erase.1 hl).2)) (mem_erase.1 hl).1
        linarith
      have hcd' : ∀ l, l ≠ i → c l = d l := fun l hl => by
        by_cases hl' : l = j
        · rw [hl']; exact h1
        · exact hcd l hl hl'
      have h2 : c i = d i := by
        have q1 := hq.1
        have r1 := hr.1
        rw [← add_sum_erase _ _ hi] at q1 r1
        have := sum_congr (s₁ := I.erase i) rfl fun l hl => hcd' l (mem_erase.1 hl).1
        linarith
      refine Prod.ext (funext fun l => ?_) (Prod.ext hab hab')
      by_cases hl : l = i
      · rw [hl]; exact h2
      · exact hcd' l hl
  rw [card_product, card_product, card_Icc, card_Cu, Fintype.card_fin, ← sq] at h
  exact h

/-- Two conditions fix two coordinates. -/
lemma two (I J : Finset (Fin n)) (hI : I.Nonempty) (hJ : J.Nonempty) (hne : I ≠ J) (T : ℕ) :
    ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0 ∧ ∑ i ∈ J, c i = 0).card * (2 * T + 1) ^ 2 ≤ (2 * T + 1) ^ n := by
  by_cases h : I ⊆ J
  · obtain ⟨j, hj, hj'⟩ := not_subset.1 fun h' => hne (h.antisymm h')
    obtain ⟨i, hi⟩ := hI
    have := two_aux J I hj hj' hi T
    simpa only [and_comm] using this
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 h
    obtain ⟨j, hj⟩ := hJ
    exact two_aux I J hi hi' hj T

/-! ### Bonferroni -/

open Classical in
/-- Indicator of the event that the entries in `I` have sum 0. -/
noncomputable def z (c : Fin n → ℤ) (I : Finset (Fin n)) : ℝ := if ∑ i ∈ I, c i = 0 then 1 else 0

lemma z_sq (c : Fin n → ℤ) (I : Finset (Fin n)) : z c I * z c I = z c I := by unfold z; split_ifs <;> simp

lemma z_nonneg (c : Fin n → ℤ) (I : Finset (Fin n)) : 0 ≤ z c I := by unfold z; split_ifs <;> simp

noncomputable abbrev Sets (n : ℕ) : Finset (Finset (Fin n)) := univ.filter fun I => I.Nonempty

open Classical in
noncomputable def bad (c : Fin n → ℤ) : ℝ := if ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, c i ≠ 0 then 0 else 1

lemma bad_le (c : Fin n → ℤ) : bad c ≤ ∑ I ∈ Sets n, z c I := by
  unfold bad
  split_ifs with h
  · exact sum_nonneg fun I _ => z_nonneg c I
  · push Not at h
    obtain ⟨I, hI, h0⟩ := h
    have : z c I = 1 := by simp [z, h0]
    rw [← this]
    exact single_le_sum (f := fun I => z c I) (fun I _ => z_nonneg c I) (mem_filter.2 ⟨mem_univ _, hI⟩)

lemma pairs (c : Fin n → ℤ) : ∑ I ∈ Sets n, ∑ J ∈ Sets n, (if I = J then 0 else z c I * z c J) =
    (∑ I ∈ Sets n, z c I) ^ 2 - ∑ I ∈ Sets n, z c I := by
  have h : ∀ I J, (if I = J then 0 else z c I * z c J) = z c I * z c J - if I = J then z c I * z c J else 0 := by
    intro I J; split_ifs <;> ring
  simp only [h, sum_sub_distrib]
  rw [sq, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun I hI => ?_
  rw [sum_ite_eq, if_pos hI, z_sq]

lemma le_bad (c : Fin n → ℤ) : 2 * ∑ I ∈ Sets n, z c I ≤
    2 * bad c + ∑ I ∈ Sets n, ∑ J ∈ Sets n, (if I = J then 0 else z c I * z c J) := by
  rw [pairs]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ I ∈ Sets n, z c I = m := by
    classical
    refine ⟨((Sets n).filter fun I => ∑ i ∈ I, c i = 0).card, ?_⟩
    unfold z
    rw [sum_boole]
  rw [hm]
  rcases Nat.eq_zero_or_pos m with h | h
  · have : 0 ≤ bad c := by unfold bad; split_ifs <;> simp
    rw [h]; push_cast; linarith
  · have hb : bad c = 1 := by
      unfold bad
      rw [if_neg]
      intro hcon
      have : ∑ I ∈ Sets n, z c I = 0 := sum_eq_zero fun I hI => by simp [z, hcon I (mem_filter.1 hI).2]
      rw [hm] at this
      have : m = 0 := by exact_mod_cast this
      omega
    rw [hb]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      rw [this]; norm_num
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h2
      nlinarith

lemma sum_z (I : Finset (Fin n)) (T : ℕ) : ∑ c ∈ Cu (Fin n) T, z c I = ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card := by
  classical
  unfold z
  rw [sum_boole]

lemma sum_zz (I J : Finset (Fin n)) (T : ℕ) : ∑ c ∈ Cu (Fin n) T, z c I * z c J =
    ((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0 ∧ ∑ i ∈ J, c i = 0).card := by
  classical
  rw [← sum_boole]
  refine sum_congr rfl fun c _ => ?_
  unfold z
  by_cases h1 : ∑ i ∈ I, c i = 0 <;> by_cases h2 : ∑ i ∈ J, c i = 0 <;> simp [h1, h2]

lemma P_eq (n T : ℕ) : P n T = 1 - (∑ c ∈ Cu (Fin n) T, bad c) / (2 * (T : ℝ) + 1) ^ n := by
  classical
  have hM : (0 : ℝ) < (2 * (T : ℝ) + 1) ^ n := by positivity
  have h1 : ∑ c ∈ Cu (Fin n) T, bad c = (Cu (Fin n) T).card -
      (((Cu (Fin n) T).filter fun c => ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, c i ≠ 0).card : ℝ) := by
    rw [card_eq_sum_ones, ← sum_boole]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold bad
    split_ifs <;> simp
  rw [h1, card_Cu, Fintype.card_fin]
  unfold P
  push_cast
  rw [sub_div, div_self hM.ne']
  ring

lemma total (n T : ℕ) : (∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I) / (2 * (T : ℝ) + 1) ^ n = 1 - approx n T := by
  have hM : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  let f : ℕ → ℝ := fun k => if k = 0 then 0 else (Z k T : ℝ) / (2 * (T : ℝ) + 1) ^ k
  have h1 : (∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I) / (2 * (T : ℝ) + 1) ^ n = ∑ I : Finset (Fin n), f I.card := by
    rw [sum_div, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · have hc : I.card ≠ 0 := card_ne_zero.2 hI
      have hle : I.card ≤ n := by simpa using card_le_univ I
      have h2 : ((((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card : ℤ) : ℝ) =
          ((Z I.card T * (2 * (T : ℤ) + 1) ^ (n - I.card) : ℤ) : ℝ) := by rw [countI I hI T]
      push_cast at h2
      rw [sum_z, h2]
      simp only [f, if_neg hc]
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · rw [not_nonempty_iff_eq_empty] at hI
      simp [f, hI]
  have h2 : ∑ I : Finset (Fin n), f I.card = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f k := by
    have := sum_powerset_apply_card f (x := (univ : Finset (Fin n)))
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    simpa only [nsmul_eq_mul] using this
  rw [h1, h2]
  unfold approx
  rw [sub_sub_cancel]
  symm
  refine (sum_congr rfl fun k hk => ?_).trans (sum_subset (s₁ := Icc 1 n) (fun k hk => ?_) fun k _ hk => ?_)
  · have : k ≠ 0 := by have := (mem_Icc.1 hk).1; omega
    simp only [f, if_neg this]
    ring
  · rw [mem_range]; have := (mem_Icc.1 hk).2; omega
  · rename_i h3
    have : k = 0 := by
      by_contra h0
      exact hk (mem_Icc.2 ⟨by omega, by have := mem_range.1 h3; omega⟩)
    simp [f, this]

theorem bounds (n T : ℕ) : approx n T ≤ P n T ∧ P n T ≤ approx n T + 4 ^ n / (2 * (2 * (T : ℝ) + 1) ^ 2) := by
  have hM : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hMn : (0 : ℝ) < (2 * (T : ℝ) + 1) ^ n := by positivity
  have ht := total n T
  have hP := P_eq n T
  have h1 : ∑ c ∈ Cu (Fin n) T, bad c ≤ ∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I := by
    rw [sum_comm]
    exact sum_le_sum fun c _ => bad_le c
  have h2 : 2 * ∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I ≤
      2 * ∑ c ∈ Cu (Fin n) T, bad c + 4 ^ n * ((2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) ^ 2) := by
    have e1 : 2 * ∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I = ∑ c ∈ Cu (Fin n) T, 2 * ∑ I ∈ Sets n, z c I := by
      rw [sum_comm, mul_sum]
    have e2 : ∑ c ∈ Cu (Fin n) T, ∑ I ∈ Sets n, ∑ J ∈ Sets n, (if I = J then 0 else z c I * z c J) ≤
        4 ^ n * ((2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) ^ 2) := by
      rw [sum_comm]
      have e3 : ∀ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, ∑ J ∈ Sets n, (if I = J then 0 else z c I * z c J) ≤
          2 ^ n * ((2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) ^ 2) := by
        intro I hI
        rw [sum_comm]
        have e4 : ∀ J ∈ Sets n, ∑ c ∈ Cu (Fin n) T, (if I = J then 0 else z c I * z c J) ≤
            (2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) ^ 2 := by
          intro J hJ
          by_cases h : I = J
          · simp only [if_pos h, sum_const_zero]; positivity
          · simp only [if_neg h]
            rw [sum_zz, le_div_iff₀ (by positivity)]
            exact_mod_cast two I J (mem_filter.1 hI).2 (mem_filter.1 hJ).2 h T
        refine (sum_le_card_nsmul _ _ _ e4).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Sets n).card ≤ 2 ^ n := (card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      refine (sum_le_card_nsmul _ _ _ e3).trans ?_
      rw [nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Sets n).card ≤ 2 ^ n := (card_filter_le _ _).trans (by simp)
      have h' : ((Sets n).card : ℝ) ≤ 2 ^ n := by exact_mod_cast this
      calc ((Sets n).card : ℝ) * 2 ^ n ≤ 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_right h' (by positivity)
        _ = 4 ^ n := by rw [← mul_pow]; norm_num
    have e5 : ∑ c ∈ Cu (Fin n) T, 2 * ∑ I ∈ Sets n, z c I ≤ ∑ c ∈ Cu (Fin n) T,
        (2 * bad c + ∑ I ∈ Sets n, ∑ J ∈ Sets n, (if I = J then 0 else z c I * z c J)) := sum_le_sum fun c _ => le_bad c
    rw [← e1, sum_add_distrib, ← mul_sum] at e5
    linarith
  constructor
  · have := div_le_div_of_nonneg_right h1 hMn.le
    linarith
  · have h3 := div_le_div_of_nonneg_right h2 hMn.le
    rw [add_div, mul_div_assoc, mul_div_assoc, ht] at h3
    have h4 : 4 ^ n * ((2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) ^ 2) / (2 * (T : ℝ) + 1) ^ n = 2 * (4 ^ n / (2 * (2 * (T : ℝ) + 1) ^ 2)) := by
      field_simp
    rw [h4] at h3
    linarith

theorem simple (n T : ℕ) (hn : 1 ≤ n) : 1 / (2 * (T : ℝ) + 1) ≤ 1 - P n T ∧ 1 - P n T ≤ (2 ^ n - 1) / (2 * (T : ℝ) + 1) := by
  have hM : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hMn : (0 : ℝ) < (2 * (T : ℝ) + 1) ^ n := by positivity
  rw [P_eq, sub_sub_cancel]
  constructor
  · let I : Finset (Fin n) := {⟨0, hn⟩}
    have hI : I.Nonempty := singleton_nonempty _
    have h1 : ∑ c ∈ Cu (Fin n) T, z c I ≤ ∑ c ∈ Cu (Fin n) T, bad c := by
      refine sum_le_sum fun c _ => ?_
      unfold z bad
      split_ifs with h2 h3 h3
      · exact absurd h2 (h3 I hI)
      · exact le_rfl
      · exact le_rfl
      · exact zero_le_one
    have h2 : ((((Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0).card : ℤ) : ℝ) = ((Z I.card T * (2 * (T : ℤ) + 1) ^ (n - I.card) : ℤ) : ℝ) := by
      rw [countI I hI T]
    have h3 : Z I.card T = 1 := by
      have : ¬ (2 * T + 1 ≤ T) := by omega
      simp [I, Z, sum_range_succ, this]
    rw [h3, show I.card = 1 from card_singleton _] at h2
    push_cast at h2
    rw [sum_z, h2] at h1
    rw [div_le_div_iff₀ hM hMn, one_mul]
    calc (2 * (T : ℝ) + 1) ^ n = 1 * (2 * (T : ℝ) + 1) ^ (n - 1) * (2 * (T : ℝ) + 1) := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM.le
  · have h1 : ∑ c ∈ Cu (Fin n) T, bad c ≤ ∑ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I := by
      rw [sum_comm]
      exact sum_le_sum fun c _ => bad_le c
    have h2 : ∀ I ∈ Sets n, ∑ c ∈ Cu (Fin n) T, z c I ≤ (2 * (T : ℝ) + 1) ^ n / (2 * (T : ℝ) + 1) := by
      intro I hI
      rw [sum_z, le_div_iff₀ hM]
      exact_mod_cast one I (mem_filter.1 hI).2 T
    have h3 := h1.trans (sum_le_card_nsmul _ _ _ h2)
    have h4 : ((Sets n).card : ℝ) = 2 ^ n - 1 := by
      have e : Sets n = univ.erase ∅ := by ext I; simp [nonempty_iff_ne_empty]
      rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [nsmul_eq_mul, h4] at h3
    rw [div_le_iff₀ hMn]
    refine h3.trans (le_of_eq ?_)
    ring

end OMA.MO150688

open OMA.MO150688 in
theorem OMA.solution : type_of% @OMA.S_mo_150688_c2.main :=
  fun n T => ⟨fun I hI => countI I hI T, bounds n T, simple n T⟩
