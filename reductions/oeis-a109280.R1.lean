import OMAStatements.S_oeis_a109280

-- Reduction oeis-a109280.R1 of A109280: Numbers n such that z(n) and z(n+1) are both prime, where z(n) = a^d + b^d + c^d + ..., where a*b*c* ... is the prime factorizatio
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a109280_R1

open OMA.S_oeis_a109280
open Finset Filter
open scoped Classical

/- For a fixed exponent nine, weight each pair by the product of the two
logarithms. An output a passes the sieve R if it exceeds one and has no
prime divisor at most its cube root. A passing composite has the form
p*q with p and q prime and p ≤ q < p^2.

The reference count includes inputs with at least three prime factors
on each side, counting multiplicities. The lemmas below show why no
other input can survive and give a linear lower bound for that count.

The two estimates leave at least 13/5 - 2*(5/4) = 1/10 of the reference
count in weight. Pairs of two surviving composites are charged twice.
The cost of excluding missing decimal nines and any fixed initial
segment is eventually smaller than this difference. -/

-- Lower bound for the full sifted weight at arbitrarily large scales.
def H1 : Prop :=
  let f : ℕ → ℕ := fun n : ℕ => (n.primeFactorsList.map (fun p => p^9)).sum
  let R := fun a : ℕ => 1 < a ∧ a < a.minFac^3
  let w := fun n : ℕ => Real.log (f n) * Real.log (f (n+1))
  let eligible := fun n : ℕ =>
    3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
    let I := range (10^m - 1)
    13 * (((I.filter eligible).card) : ℝ) ≤
      5 * ∑ n ∈ I with R (f n) ∧ R (f (n+1)), w n

-- Upper bound for a balanced product of two primes on either specified
-- side, with only the divisor cutoff imposed on the other output.
def H2 : Prop :=
  let f : ℕ → ℕ := fun n : ℕ => (n.primeFactorsList.map (fun p => p^9)).sum
  let R := fun a : ℕ => 1 < a ∧ a < a.minFac^3
  let w := fun n : ℕ => Real.log (f n) * Real.log (f (n+1))
  let eligible := fun n : ℕ =>
    3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length
  let B := fun a : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ a = p*q
  ∃ k : ℕ, ∀ m : ℕ, k ≤ m → ∀ j : ℕ, j ≤ 1 →
    let T := (range (10^m - 1)).filter eligible
    4 * (∑ n ∈ T with B (f (n+j)) ∧ R (f (n+(1-j))), w n) ≤ 5 * (T.card : ℝ)

-- Split a number into its quotient and remainder modulo ten.
lemma few_without_nine (m : ℕ) :
    ((range (10^m)).filter (fun i => (Nat.digits 10 i).foldr max 0 < 9)).card ≤ 9^m := by
  induction m with
  | zero => exact (card_filter_le _ _).trans (by simp)
  | succ m ih =>
    let B := (range (10^m)).filter fun i => (Nat.digits 10 i).foldr max 0 < 9
    have hb : (B ×ˢ range 9).card ≤ 9^(m+1) := by
      rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right 9 ih
    refine le_trans (card_le_card_of_injOn (fun i : ℕ => (i/10, i%10)) ?_ ?_) hb
    · intro i hi
      obtain ⟨hi, hd⟩ := mem_filter.mp hi
      rw [mem_range, pow_succ] at hi
      have hdiv : i/10 < 10^m := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
      change (i/10, i%10) ∈ B ×ˢ range 9
      unfold B
      rw [mem_product, mem_filter, mem_range, mem_range]
      by_cases hi0 : i = 0
      · subst i
        exact ⟨⟨hdiv, by decide⟩, by decide⟩
      · rw [Nat.digits_def' (by decide) (by omega : 0 < i), List.foldr_cons,
          max_lt_iff] at hd
        exact ⟨⟨hdiv, hd.2⟩, hd.1⟩
    · intro i _ j _ he
      have h₁ : i/10 = j/10 := congrArg Prod.fst he
      have h₂ : i%10 = j%10 := congrArg Prod.snd he
      omega

-- Control the logarithmic weights even on exceptional inputs.
lemma list_bound (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) :
    (l.map (fun p => p^9)).sum ≤ l.prod^9 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : 2 ≤ p := hl _ (by simp)
    have ht : ∀ q ∈ l, 2 ≤ q := fun q h => hl q (by simp [h])
    rw [List.map_cons, List.sum_cons, List.prod_cons, mul_pow]
    by_cases he : l = []
    · simp [he]
    have htwo : 2 ≤ l.prod := by
      obtain ⟨q, t, rfl⟩ := List.exists_cons_of_ne_nil he
      rw [List.prod_cons]
      exact (ht q (by simp)).trans (Nat.le_mul_of_pos_right _ (List.prod_pos
        (fun r hr => (show 0 < 2 by decide).trans_le (ht r (by simp [hr])))))
    have hp' : 2 ≤ p^9 := (by decide : 2 ≤ 2^9).trans (Nat.pow_le_pow_left hp 9)
    have hl' : 2 ≤ l.prod^9 := (by decide : 2 ≤ 2^9).trans (Nat.pow_le_pow_left htwo 9)
    have hb := ih ht
    nlinarith [Nat.mul_le_mul_right (l.prod^9) hp', Nat.mul_le_mul_left (p^9) hl']

lemma sum_bound (n : ℕ) : (n.primeFactorsList.map (fun p => p^9)).sum ≤ n^9 := by
  by_cases hn : n = 0
  · simp [hn]
  have h := list_bound n.primeFactorsList fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
  rwa [Nat.prod_primeFactorsList hn] at h

-- If the cofactor were composite, its least prime divisor would have
-- to be smaller than the least prime divisor of the original number.
lemma rough_split {a : ℕ} (ha : 1 < a) (hs : a < a.minFac^3) (hc : ¬a.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ a = p*q := by
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd a
  have h1 : a.minFac ≤ q := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < a) hc
    rw [sq] at h
    exact le_of_mul_le_mul_left (h.trans_eq hq) hp.pos
  have h2 : q < a.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a.minFac)
    calc
      a.minFac*q = a := hq.symm
      _ < a.minFac^3 := hs
      _ = a.minFac * a.minFac^2 := by ring
  refine ⟨a.minFac, q, hp, ?_, h1, h2, hq⟩
  have hq2 := hp.two_le.trans h1
  by_contra h
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd q).trans (show q ∣ a from ⟨a.minFac, by rw [mul_comm]; exact hq⟩))
  exact (not_le.mpr h2) ((Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (by omega) h))

lemma log_bound {a m : ℕ} (h : a ≤ (10^m)^9) :
    Real.log a ≤ 9 * Real.log 10 * m := by
  by_cases ha : a = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (by positivity)
  have h' : (a : ℝ) ≤ ((10:ℝ)^m)^9 := by exact_mod_cast h
  calc
    Real.log a ≤ Real.log (((10:ℝ)^m)^9) := Real.log_le_log (by positivity) h'
    _ = _ := by rw [Real.log_pow, Real.log_pow]; push_cast; ring

lemma eventual_gap (t : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ((t:ℝ) + 2 * 9^m) * (9 * Real.log 10 * m)^2 < (10:ℝ)^m / 5000 := by
  have he := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  have h := (he.const_mul (((t:ℝ) + 2) * (9 * Real.log 10)^2)).eventually
    (gt_mem_nhds (show ((t:ℝ) + 2) * (9 * Real.log 10)^2 * 0 < (1:ℝ)/5000 by norm_num))
  filter_upwards [h] with m hm
  have h1 : (1:ℝ) ≤ 9^m := one_le_pow₀ (by norm_num)
  have ht : (t:ℝ) + 2 * 9^m ≤ ((t:ℝ)+2)*9^m := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) t)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hm
  convert hm using 1 <;> ring

lemma short_sum (w : ℕ → ℝ) (hn : ∀ i, 0 ≤ w i) (S A B E : Finset ℕ)
    (h : S ⊆ A ∪ B ∪ E) :
    ∑ i ∈ S, w i ≤ (∑ i ∈ A, w i) + (∑ i ∈ B, w i) + ∑ i ∈ E, w i := by
  have hu (X Y : Finset ℕ) :
      ∑ i ∈ X ∪ Y, w i ≤ (∑ i ∈ X, w i) + ∑ i ∈ Y, w i := by
    have h0 : 0 ≤ ∑ i ∈ X ∩ Y, w i := sum_nonneg fun i _ => hn i
    linarith [sum_union_inter (s₁ := X) (s₂ := Y) (f := w)]
  exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hn i)).trans
    ((hu _ _).trans (add_le_add_left (hu A B) _))

lemma count_exceptions (m t : ℕ) :
    ((range (10^m-1)).filter (fun i =>
      (Nat.digits 10 i).foldr max 0 < 9 ∨ (Nat.digits 10 (i+1)).foldr max 0 < 9 ∨ i ≤ t)).card
      ≤ (t+1) + 2 * 9^m := by
  let I := range (10^m-1)
  let B := (range (10^m)).filter (fun i => (Nat.digits 10 i).foldr max 0 < 9)
  let C := I.filter (fun i => (Nat.digits 10 (i+1)).foldr max 0 < 9)
  have hb : B.card ≤ 9^m := few_without_nine m
  have hc : C.card ≤ 9^m := by
    refine le_trans (card_le_card_of_injOn (fun i : ℕ => i+1) ?_ ?_) hb
    · intro i hi
      obtain ⟨hi, hd⟩ := mem_filter.mp hi
      have hi' : i < 10^m-1 := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (show i + 1 < 10^m by omega), hd⟩
    · intro i _ j _ h
      exact Nat.add_right_cancel h
  apply le_trans _ (show (B ∪ C ∪ range (t+1)).card ≤ (t+1) + 2 * 9^m from by
    have h := card_union_le (B ∪ C) (range (t+1))
    rw [card_range] at h
    have := card_union_le B C
    omega)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  rw [mem_union, mem_union]
  rcases hd with h | h | h
  · exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩))
  · exact Or.inl (Or.inr (mem_filter.mpr ⟨hi,h⟩))
  · exact Or.inr (mem_range.mpr (by omega))

lemma digit_bound (L : List ℕ) (h : ∀ d ∈ L, d < 10) : L.foldr max 0 ≤ 9 := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    rw [List.foldr_cons]
    exact max_le (Nat.le_of_lt_succ (h d (by simp))) (ih fun i hi => h i (by simp [hi]))

lemma exception_cost (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n^9) (m t : ℕ) :
    (∑ i ∈ range (10^m-1) with (Nat.digits 10 i).foldr max 0 < 9 ∨
      (Nat.digits 10 (i+1)).foldr max 0 < 9 ∨ i ≤ t, Real.log (f i) * Real.log (f (i+1))) ≤
    (((t+1 : ℕ):ℝ) + 2 * 9^m) * (9 * Real.log 10 * m)^2 := by
  let E := (range (10^m-1)).filter (fun i =>
    (Nat.digits 10 i).foldr max 0 < 9 ∨ (Nat.digits 10 (i+1)).foldr max 0 < 9 ∨ i ≤ t)
  have hcard : (E.card:ℝ) ≤ ((t+1 : ℕ):ℝ) + 2*9^m := by
    exact_mod_cast (show E.card ≤ (t+1)+2*9^m from count_exceptions m t)
  have hu (i : ℕ) (hi : i ∈ E) :
      Real.log (f i) * Real.log (f (i+1)) ≤ (9 * Real.log 10 * m)^2 := by
    have hi' : i < 10^m-1 := mem_range.mp (mem_filter.mp hi).1
    have hb (j : ℕ) (hj : j ≤ 10^m) : Real.log (f j) ≤ 9 * Real.log 10 * m :=
      log_bound ((hf j).trans (Nat.pow_le_pow_left hj _))
    rw [sq]
    exact mul_le_mul (hb i (by omega)) (hb (i+1) (by omega)) (Real.log_natCast_nonneg _)
      ((Real.log_natCast_nonneg _).trans (hb i (by omega)))
  have h := sum_le_card_nsmul E (fun i => Real.log (f i) * Real.log (f (i+1))) _ hu
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))

-- For n = 216*j + 80 we have 8 dividing n and 27 dividing n+1.
lemma many_inputs (m : ℕ) :
    10^m / 216 ≤ ((range (10^m-1)).filter (fun n =>
      3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length)).card := by
  have h (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h3 : 3 ≤ a.primeFactorsList.length) :
      3 ≤ (a*b).primeFactorsList.length := by
    rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]
    omega
  rw [← card_range (10^m/216)]
  apply card_le_card_of_injOn (fun j : ℕ => 216*j+80)
  · intro j hj
    have hlt := mem_range.mp hj
    change 216*j+80 ∈ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
    · rw [show 216*j+80 = 8*(27*j+10) by ring]
      exact h _ _ (by decide) (by omega) (by decide +kernel)
    · rw [show 216*j+80+1 = 27*(8*j+3) by ring]
      exact h _ _ (by decide) (by omega) (by decide +kernel)
  · intro i _ j _ h
    change 216*i+80 = 216*j+80 at h
    omega

-- For two prime factors, p+q supplies an obstructing small divisor.
lemma two_factor_obstruction (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (p^9+q^9).minFac^3 ≤ p^9+q^9 := by
  have h := Nat.minFac_le_of_dvd (show 2 ≤ p+q by omega)
    ((show Odd 9 by decide).nat_add_dvd_pow_add_pow p q)
  have hu (x y : ℕ) (hx : 2 ≤ x) (hy : y ≤ x) : (x+y)^3 ≤ x^9 := by
    calc
      (x+y)^3 ≤ (2*x)^3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8*x^3 := by ring
      _ ≤ x^6*x^3 := Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2^6).trans
        (Nat.pow_le_pow_left hx _))
      _ = _ := by ring
  apply le_trans (Nat.pow_le_pow_left h 3)
  rcases le_total p q with h'|h'
  · rw [add_comm p q]
    exact (hu q p hq h').trans (Nat.le_add_left _ _)
  · exact (hu p q hp h').trans (Nat.le_add_right _ _)

lemma enough_factors (n : ℕ) (a : ℕ)
    (ha : a = (n.primeFactorsList.map fun p => p^9).sum) (ha1 : 1 < a)
    (h : a < a.minFac^3) : 3 ≤ n.primeFactorsList.length := by
  have hp : ∀ p ∈ n.primeFactorsList, 2 ≤ p :=
    fun _ hmem => (Nat.prime_of_mem_primeFactorsList hmem).two_le
  generalize n.primeFactorsList = l at *
  match l with
  | [] => simp at ha; omega
  | [p] =>
    simp at ha
    have h2 := hp p (by simp)
    have hm := Nat.minFac_le_of_dvd h2 (show p ∣ a by rw [ha]; exact dvd_pow_self _ (by decide))
    have h3 := Nat.pow_le_pow_left hm 3
    have h4 : p^3 ≤ a := ha.symm ▸ Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 3 ≤ 9)
    omega
  | [p,q] =>
    simp at ha
    have h3 := two_factor_obstruction p q (hp p (by simp)) (hp q (by simp))
    rw [ha] at h
    omega
  | _ :: _ :: _ :: _ => simp

lemma lower_for_inputs (m : ℕ) (hm : 3 ≤ m) :
    (10:ℝ)^m ≤ 432 * (((range (10^m-1)).filter (fun n =>
      3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length)).card : ℝ) := by
  have ht : 10^3 ≤ (10:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have hl := many_inputs m
  have h : 10^m ≤ 432 * ((range (10^m-1)).filter (fun n =>
      3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length)).card := by omega
  exact_mod_cast h

lemma value_if_nine (n : ℕ) (h : ¬ (Nat.digits 10 n).foldr max 0 < 9) :
    z n = (n.primeFactorsList.map (fun p => p^9)).sum := by
  have he : (Nat.digits 10 n).foldr max 0 = 9 :=
    le_antisymm (digit_bound _ fun _ hd => Nat.digits_lt_base (by decide) hd) (le_of_not_gt h)
  unfold z
  rw [he]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109280.main := by
  intro h1 h2
  let f : ℕ → ℕ := fun n : ℕ => (n.primeFactorsList.map (fun p => p^9)).sum
  let R := fun a : ℕ => 1 < a ∧ a < a.minFac^3
  let w := fun n : ℕ => Real.log (f n) * Real.log (f (n+1))
  let eligible := fun n : ℕ =>
    3 ≤ n.primeFactorsList.length ∧ 3 ≤ (n+1).primeFactorsList.length
  let B := fun a : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ a = p*q
  apply Set.infinite_of_forall_exists_gt
  intro t
  obtain ⟨k, hk⟩ := h2
  obtain ⟨k', hk'⟩ := eventually_atTop.mp (eventual_gap (t+1))
  obtain ⟨m, hm, hm1⟩ := h1 (max (max k k') 3)
  have hk0 : k ≤ m := by omega
  have hk1 : k' ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  let I := range (10^m - 1)
  let T := I.filter eligible
  let S := I.filter fun n => R (f n) ∧ R (f (n+1))
  let A := T.filter fun n => B (f n) ∧ R (f (n+1))
  let C := T.filter fun n => B (f (n+1)) ∧ R (f n)
  let E := I.filter fun i => (Nat.digits 10 i).foldr max 0 < 9 ∨
    (Nat.digits 10 (i+1)).foldr max 0 < 9 ∨ i ≤ t
  have hs : 13 * (T.card : ℝ) ≤ 5 * S.sum w := hm1
  have ha : 4 * A.sum w ≤ 5 * (T.card : ℝ) := hk m hk0 0 (by decide)
  have hc : 4 * C.sum w ≤ 5 * (T.card : ℝ) := hk m hk0 1 (by decide)
  have he : E.sum w < (10:ℝ)^m / 5000 :=
    (exception_cost f sum_bound m t).trans_lt (hk' m hk1)
  have ht : (10:ℝ)^m ≤ 432 * (T.card : ℝ) := lower_for_inputs m hm3
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hns : ¬S ⊆ A ∪ C ∪ E := by
    intro hsub
    have hu := short_sum w hw S A C E hsub
    have hpos : (0:ℝ) < 10^m := by positivity
    linarith only [hs, ha, hc, he, ht, hu, hpos]
  obtain ⟨n, hn, hn'⟩ := Set.not_subset.mp (show ¬ (S : Set ℕ) ⊆ ↑(A ∪ C ∪ E) from hns)
  change n ∈ S at hn
  change n ∉ A ∪ C ∪ E at hn'
  obtain ⟨hi, hn0, hn1⟩ := mem_filter.mp hn
  have hT : n ∈ T := mem_filter.mpr ⟨hi,
    enough_factors n (f n) rfl hn0.1 hn0.2,
    enough_factors (n+1) (f (n+1)) rfl hn1.1 hn1.2⟩
  have hp : (f n).Prime := by
    by_contra h
    exact hn' (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr
      ⟨hT, rough_split hn0.1 hn0.2 h, hn1⟩)))))
  have hq : (f (n+1)).Prime := by
    by_contra h
    exact hn' (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨hT, rough_split hn1.1 hn1.2 h, hn0⟩)))))
  have hnot : ¬ ((Nat.digits 10 n).foldr max 0 < 9 ∨
      (Nat.digits 10 (n+1)).foldr max 0 < 9 ∨ n ≤ t) :=
    fun h => hn' (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi, h⟩)))
  push Not at hnot
  refine ⟨n, ?_, hnot.2.2⟩
  change (z n).Prime ∧ (z (n+1)).Prime
  rw [value_if_nine n (not_lt.mpr hnot.1), value_if_nine (n+1) (not_lt.mpr hnot.2.1)]
  exact ⟨hp, hq⟩

end OMA.R_oeis_a109280_R1
