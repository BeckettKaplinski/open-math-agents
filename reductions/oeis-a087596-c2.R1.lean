import OMAStatements.S_oeis_a087596_c2

-- Reduction oeis-a087596-c2.R1 of A087596: Largest n-digit member of A087593. Define dd(k) = the number formed by concatenating the absolute difference of successive digits
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a087596_c2_R1

/-
For a nonnegative integer s, prefix its decimal expansion with a zero
and let F s be the number formed by the absolute differences. Extra
initial zeros are immaterial. If s < 10^k, then 10^(k + 1) - 1 - s
complements this padded expansion digit by digit and has the same
differences. The restrictions on s exclude factors 2, 3 and 5 of
all these complementary numbers.

Each estimate concerns primality on only one side of this map. The first counts
strings with a prime output, with multiplicity. The second concerns
only primes among the complementary numbers. It bounds the total
number of strings in large classes with no such representative,
where a class consists of all eligible strings with equal output.

To discard small classes we prove that the total number of possible
outputs at width n is at most 59 * 9^n. Hence the strings in classes
of size below 2^(n/10) have negligible mass even on the prime scale.
-/

def H1 : Prop :=
  let F : ℕ → ℕ := fun s : ℕ => Nat.ofDigits 10
    (List.zipWith Nat.dist (Nat.digits 10 s) ((Nat.digits 10 s).tail ++ [0]))
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let A : Finset ℕ := (Finset.range (10 ^ n)).filter fun s => (s + 1).Coprime 10 ∧ ¬ 3 ∣ s
    10 ^ n ≤ 40 * n * (A.filter fun s => (F s).Prime).card

def H2 : Prop :=
  let F : ℕ → ℕ := fun s : ℕ => Nat.ofDigits 10
    (List.zipWith Nat.dist (Nat.digits 10 s) ((Nat.digits 10 s).tail ++ [0]))
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let A : Finset ℕ := (Finset.range (10 ^ n)).filter fun s => (s + 1).Coprime 10 ∧ ¬ 3 ∣ s
    80 * n * (A.filter fun s =>
      2 ^ (n / 10) ≤ (A.filter fun t => F t = F s).card ∧
      ∀ t ∈ A, F t = F s → ∀ k ∈ Finset.Icc n (2 * n),
        ¬ (10 ^ (k + 1) - 1 - t).Prime).card ≤ 10 ^ n

open OMA.S_oeis_a087596_c2

private lemma differences_step {a t : ℕ} (ha : a < 10) (ht : t ≠ 0) :
    dd (a + 10 * t) = (if a ≤ t % 10 then t % 10 - a else a - t % 10) + 10 * dd t := by
  unfold dd
  rw [Nat.digits_add 10 (by decide) a t ha (.inr ht),
    Nat.digits_eq_cons_digits_div (by decide : 1 < 10) ht]
  rfl

private lemma complement_step {n s : ℕ} (hs : s < 10 ^ (n + 1)) :
    dd (10 ^ (n + 2) - 1 - s) =
      (if s % 10 ≤ s / 10 % 10 then s / 10 % 10 - s % 10 else s % 10 - s / 10 % 10) +
      10 * dd (10 ^ (n + 1) - 1 - s / 10) := by
  have ht : 10 ^ (n + 1) - 1 - s / 10 ≠ 0 := by
    rw [pow_succ] at *
    have : 0 < 10 ^ n := by positivity
    omega
  have hlast : (10 ^ (n + 1) - 1 - s / 10) % 10 = 9 - s / 10 % 10 := by
    rw [pow_succ] at *
    omega
  have heq : 10 ^ (n + 2) - 1 - s =
      (9 - s % 10) + 10 * (10 ^ (n + 1) - 1 - s / 10) := by
    rw [pow_succ 10 (n + 1)]
    omega
  rw [heq, differences_step (by omega) ht, hlast]
  split_ifs <;> omega

private lemma path_step (s : ℕ) :
    Nat.ofDigits 10 (List.zipWith Nat.dist (Nat.digits 10 s) ((Nat.digits 10 s).tail ++ [0])) =
      Nat.dist (s % 10) (s / 10 % 10) +
      10 * Nat.ofDigits 10 (List.zipWith Nat.dist (Nat.digits 10 (s / 10))
        ((Nat.digits 10 (s / 10)).tail ++ [0])) := by
  by_cases hs : s = 0
  · subst s; decide
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hs]
  by_cases ht : s / 10 = 0
  · rw [ht, Nat.digits_zero]
    simp [Nat.ofDigits_cons]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) ht]
  rfl

private lemma complement_identity (n s : ℕ) (hs : s < 10 ^ n) :
    dd (10 ^ (n + 1) - 1 - s) =
      Nat.ofDigits 10 (List.zipWith Nat.dist (Nat.digits 10 s) ((Nat.digits 10 s).tail ++ [0])) := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    subst s
    decide
  | succ n ih =>
    rw [complement_step hs, path_step, ih (s / 10) (by rw [pow_succ] at hs; omega)]
    simp only [Nat.dist]
    split_ifs <;> omega

private lemma length_complement (n s : ℕ) (hs : s < 10 ^ n) :
    (Nat.digits 10 (10 ^ (n + 1) - 1 - s)).length = n + 1 := by
  have lo : 10 ^ n ≤ 10 ^ (n + 1) - 1 - s := by rw [pow_succ]; omega
  have hi : 10 ^ (n + 1) - 1 - s < 10 ^ (n + 1) := by
    have : 0 < 10 ^ (n + 1) := by positivity
    omega
  have hpos : 10 ^ (n + 1) - 1 - s ≠ 0 := by
    have : 0 < 10 ^ n := by positivity
    omega
  rw [Nat.length_digits _ _ (by decide) hpos, Nat.log_eq_of_pow_le_of_lt_pow lo hi]

/- Fold a digit and its nine's complement together. A mask records the set of
possible current classes. For each difference, move to all possible next classes.
For each nonempty mask, the weights of its successors sum to at most
nine times its weight. Starting all nonempty masks at one and repeatedly
raising each weight to at least the ceiling of that sum divided by nine
gives the table below. The inequalities are checked directly. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
private lemma mask_certificate :
    ∃ (inside : ℕ → ℕ → Bool) (move : ℕ → ℕ → ℕ) (w : ℕ → ℕ),
      (∀ x < 10, inside 31 x = true) ∧ w 31 = 59 ∧
      (∀ u < 32, ∀ x < 10, inside u x = true → 0 < w u) ∧
      (∀ u < 32, ∀ d < 10, move u d < 32) ∧
      (∀ u < 32, ∀ x < 10, ∀ y < 10,
        inside u x = true → inside (move u (Nat.dist x y)) y = true) ∧
      (∀ u < 32, (∑ d ∈ Finset.range 10, w (move u d)) ≤ 9 * w u) := by
  let inside := fun u x : ℕ => decide (u / 2 ^ min x (9 - x) % 2 = 1)
  let bit := fun u d j : ℕ =>
    if (j + d < 10 ∧ inside u (j + d) = true) ∨ (d ≤ j ∧ inside u (j - d) = true)
    then 2 ^ j else 0
  let move := fun u d : ℕ =>
    bit u d 0 + bit u d 1 + bit u d 2 + bit u d 3 + bit u d 4
  let w := fun u : ℕ => [0, 31, 29, 41, 28, 43, 39, 49, 27, 44, 42, 51, 38, 51, 48, 55,
    23, 43, 41, 50, 38, 51, 48, 56, 34, 50, 47, 56, 44, 55, 52, 59].getD u 0
  refine ⟨inside, move, w, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · have h : ∀ a : Fin 10, inside 31 a.val = true := by decide +kernel
    exact fun x hx => h ⟨x, hx⟩
  · have h : ∀ a : Fin 32, ∀ b : Fin 10, inside a.val b.val = true → 0 < w a.val := by
      decide +kernel
    exact fun u hu x hx => h ⟨u, hu⟩ ⟨x, hx⟩
  · have h : ∀ a : Fin 32, ∀ b : Fin 10, move a.val b.val < 32 := by decide +kernel
    exact fun u hu d hd => h ⟨u, hu⟩ ⟨d, hd⟩
  · have h : ∀ a : Fin 32, ∀ b c : Fin 10,
        inside a.val b.val = true → inside (move a.val (Nat.dist b.val c.val)) c.val = true := by
      decide +kernel
    exact fun u hu x hx y hy => h ⟨u, hu⟩ ⟨x, hx⟩ ⟨y, hy⟩
  · have h : ∀ a : Fin 32, (∑ d ∈ Finset.range 10, w (move a.val d)) ≤ 9 * w a.val := by
      decide +kernel
    exact fun u hu => h ⟨u, hu⟩

private lemma output_count (F : ℕ → ℕ)
    (hf : ∀ s, F s = Nat.dist (s % 10) (s / 10 % 10) + 10 * F (s / 10)) (n : ℕ) :
    ((Finset.range (10 ^ n)).image F).card ≤ 59 * 9 ^ n := by
  obtain ⟨inside, move, w, hall, h59, hpos, hmove, hstep, hsum⟩ := mask_certificate
  let words := fun k u : ℕ =>
    ((Finset.range (10 ^ k)).filter fun s => inside u (s % 10) = true).image F
  have bound (k : ℕ) : ∀ u < 32, (words k u).card ≤ w u * 9 ^ k := by
    induction k with
    | zero =>
      intro u hu
      by_cases hzero : inside u 0 = true
      · simpa [words, Finset.filter_singleton, hzero] using Nat.succ_le_of_lt (hpos u hu 0 (by decide) hzero)
      · simp [words, Finset.filter_singleton, hzero]
    | succ k ih =>
      intro u hu
      let block := fun d : ℕ => (words k (move u d)).image fun t => d + 10 * t
      have cover : words (k + 1) u ⊆ (Finset.range 10).biUnion block := by
        intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hs
        rw [Finset.mem_range, pow_succ] at hs
        let d := Nat.dist (s % 10) (s / 10 % 10)
        have hd : d < 10 := by unfold d Nat.dist; omega
        refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd, ?_⟩
        refine Finset.mem_image.mpr ⟨F (s / 10), ?_, (hf s).symm⟩
        refine Finset.mem_image.mpr ⟨s / 10, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_range.mpr (by omega)
        · exact hstep u hu _ (by omega) _ (by omega) hi
      calc
        _ ≤ _ := Finset.card_le_card cover
        _ ≤ ∑ d ∈ Finset.range 10, (block d).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.range 10, w (move u d) * 9 ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact Finset.card_image_le.trans (ih _ (hmove u hu d (Finset.mem_range.mp hd)))
        _ = (∑ d ∈ Finset.range 10, w (move u d)) * 9 ^ k := (Finset.sum_mul ..).symm
        _ ≤ 9 * w u * 9 ^ k := Nat.mul_le_mul_right _ (hsum u hu)
        _ = w u * 9 ^ (k + 1) := by ring
  have heq : (Finset.range (10 ^ n)).image F = words n 31 := by
    unfold words
    rw [Finset.filter_true_of_mem (fun s _ => hall _ (by omega))]
  rw [heq, ← h59]
  exact bound n 31 (by decide)

private lemma scarce_count (F : ℕ → ℕ)
    (hf : ∀ s, F s = Nat.dist (s % 10) (s / 10 % 10) + 10 * F (s / 10))
    (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range (10 ^ n)) :
    (A.filter fun s => (A.filter fun t => F t = F s).card < 2 ^ (n / 10)).card ≤
      2 ^ (n / 10) * (59 * 9 ^ n) := by
  let S := A.filter fun s => (A.filter fun t => F t = F s).card < 2 ^ (n / 10)
  have hs : S ⊆ A := Finset.filter_subset ..
  have b : ∀ q ∈ S.image F, (S.filter fun s => F s = q).card ≤ 2 ^ (n / 10) := by
    intro q hq
    obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans
      (Finset.mem_filter.mp h).2.le
  have limage : (S.image F).card ≤ 59 * 9 ^ n :=
    (Finset.card_le_card (Finset.image_mono F (hs.trans hA))).trans (output_count F hf n)
  exact (Finset.card_le_mul_card_image S (2 ^ (n / 10)) b).trans (Nat.mul_le_mul_left _ limage)

private lemma scarce_limit :
    ∃ N : ℕ, ∀ n ≥ N, 80 * n * (2 ^ (n / 10) * (59 * 9 ^ n)) < 10 ^ n := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0 : ℝ) ≤ 99 / 100 by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4720 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have small : (n : ℝ) * (99 / 100 : ℝ) ^ n < 1 / 4720 := by
    simpa using hN n hn
  have hu : (2 : ℝ) ^ (n / 10) ≤ (11 / 10 : ℝ) ^ n := by
    calc
      _ ≤ ((11 / 10 : ℝ) ^ 10) ^ (n / 10) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (11 / 10 : ℝ) ^ (10 * (n / 10)) := (pow_mul ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr : (80 : ℝ) * n * (2 ^ (n / 10) * (59 * 9 ^ n)) < 10 ^ n := by
    calc
      _ ≤ (80 : ℝ) * n * ((11 / 10 : ℝ) ^ n * (59 * 9 ^ n)) := by gcongr
      _ = 4720 * ((n : ℝ) * (99 / 100 : ℝ) ^ n) * 10 ^ n := by
        rw [show (99 / 100 : ℝ) = (11 / 10) * 9 / 10 by norm_num,
          div_pow ((11 / 10 : ℝ) * 9), mul_pow]
        field_simp
        ring
      _ < 4720 * (1 / 4720 : ℝ) * 10 ^ n := by gcongr
      _ = _ := by ring
  exact_mod_cast hr

private lemma combine_counts (n : ℕ) (A : Finset ℕ) (F : ℕ → ℕ)
    (hprime : 10 ^ n ≤ 40 * n * (A.filter fun s => (F s).Prime).card)
    (hsmall : 80 * n *
      (A.filter fun s => (A.filter fun t => F t = F s).card < 2 ^ (n / 10)).card < 10 ^ n)
    (hmiss : 80 * n * (A.filter fun s =>
      2 ^ (n / 10) ≤ (A.filter fun t => F t = F s).card ∧
      ∀ t ∈ A, F t = F s → ∀ k ∈ Finset.Icc n (2 * n),
        ¬ (10 ^ (k + 1) - 1 - t).Prime).card ≤ 10 ^ n) :
    ∃ t ∈ A, (F t).Prime ∧ ∃ k ∈ Finset.Icc n (2 * n),
      (10 ^ (k + 1) - 1 - t).Prime := by
  by_contra! no
  let P := A.filter fun s => (F s).Prime
  let S := A.filter fun s => (A.filter fun t => F t = F s).card < 2 ^ (n / 10)
  let M := A.filter fun s =>
      2 ^ (n / 10) ≤ (A.filter fun t => F t = F s).card ∧
      ∀ t ∈ A, F t = F s → ∀ k ∈ Finset.Icc n (2 * n),
        ¬ (10 ^ (k + 1) - 1 - t).Prime
  have sub : P ⊆ S ∪ M := by
    intro s hs
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
    apply Finset.mem_union.mpr
    rcases lt_or_ge (A.filter fun t => F t = F s).card (2 ^ (n / 10)) with h | h
    · exact .inl (Finset.mem_filter.mpr ⟨hs, h⟩)
    · refine .inr (Finset.mem_filter.mpr ⟨hs, h, ?_⟩)
      intro t ht heq
      exact no t ht (heq.symm ▸ hp)
  have hc : P.card ≤ S.card + M.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have impossible : 2 * 10 ^ n < 2 * 10 ^ n := by
    calc
      _ ≤ 2 * (40 * n * P.card) := Nat.mul_le_mul_left _ hprime
      _ = 80 * n * P.card := by ring
      _ ≤ 80 * n * (S.card + M.card) := Nat.mul_le_mul_left _ hc
      _ = 80 * n * S.card + 80 * n * M.card := Nat.mul_add ..
      _ < 10 ^ n + 10 ^ n := Nat.add_lt_add_of_lt_of_le hsmall hmiss
      _ = 2 * 10 ^ n := (two_mul _).symm
  exact absurd impossible (lt_irrefl _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087596_c2.main := by
  intro h₁ h₂
  let F := fun s : ℕ => Nat.ofDigits 10
    (List.zipWith Nat.dist (Nat.digits 10 s) ((Nat.digits 10 s).tail ++ [0]))
  obtain ⟨N, hN⟩ := h₂
  obtain ⟨L, hL⟩ := scarce_limit
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨n, hn, hprime⟩ := h₁ (N + L + b + 1)
  let A := (Finset.range (10 ^ n)).filter fun s => (s + 1).Coprime 10 ∧ ¬ 3 ∣ s
  have hA : A ⊆ Finset.range (10 ^ n) := Finset.filter_subset ..
  have hsmall := lt_of_le_of_lt
    (Nat.mul_le_mul_left (80 * n) (scarce_count F path_step n A hA)) (hL n (by omega))
  obtain ⟨t, ht, hF, k, hk, hp⟩ :=
    combine_counts n A F hprime hsmall (hN n (by omega))
  have hnk := (Finset.mem_Icc.mp hk).1
  have ht' : t < 10 ^ k := lt_of_lt_of_le (Finset.mem_range.mp (hA ht))
    (Nat.pow_le_pow_right (by decide) hnk)
  refine ⟨k + 1, ⟨by omega, 10 ^ (k + 1) - 1 - t, hp, length_complement k t ht', ?_⟩, by omega⟩
  rw [complement_identity k t ht']
  exact hF

end OMA.R_oeis_a087596_c2_R1
