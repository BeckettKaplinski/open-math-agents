import OMAReductions.R_Erdos413_erdos_413_parts_i_R1
import Mathlib

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R3 of Erdős Problem 413 (ω-barriers)
-- Credit: @granaria

/-
Dyadic 60-wheel with six factorised lags and a divisor-moment tail bound.

Scale: n = 60 * t in the dyadic block [2 ^ k, 2 ^ (k + 1)], with L = Nat.log 2 k + 1.
The lags 1 ≤ d ≤ Nat.log 2 n ≤ k + 1 are split into four ranges without a gap:

* 1 ≤ d ≤ 6: proved here from the exact factorisations
  60 t - 1, 2 (30 t - 1), 3 (20 t - 1), 4 (15 t - 1), 5 (12 t - 1), 6 (10 t - 1).
* 7 ≤ d ≤ 3 * L: part of the candidate condition, counted by H1.
* 3 * L < d < 4 * L ^ 2: the half-survival hypothesis H2.
* 4 * L ^ 2 ≤ d ≤ k + 1: proved here. A violated lag d gives m = n - d with
  d < ω(m), and (ω(m) - J) * 2 ^ J ≤ 2 ^ ω(m) ≤ d(m); summing the divisor function over
  m ≤ 2 ^ (k + 1) in ℕ bounds the number of such n by 2 ^ (k + 1) * (k + 2) / 2 ^ J,
  which for J = 4 * L ^ 2 is below 2 ^ (k - 2 * L ^ 2).
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3

/-- **Abundance of 60-wheel short-lag candidates.** At arbitrarily large dyadic scales `k`
there are more than `2 * 2 ^ (k - 2 * L ^ 2)` candidates `t`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.log 2 k + 1
    2 * 2 ^ (k - 2 * L ^ 2) <
      ((Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
        (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
        (20 * t - 1).primeFactors.card ≤ 2 ∧
        (15 * t - 1).primeFactors.card ≤ 3 ∧
        (12 * t - 1).primeFactors.card ≤ 4 ∧
        (10 * t - 1).primeFactors.card ≤ 4 ∧
        ∀ d ≤ 3 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d).card

/-- **Half-survival across the middle band.** From some scale on, at most half of the
candidates have a violated lag `d` with `3 * L < d < 4 * L ^ 2`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
      (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
      (20 * t - 1).primeFactors.card ≤ 2 ∧
      (15 * t - 1).primeFactors.card ≤ 3 ∧
      (12 * t - 1).primeFactors.card ≤ 4 ∧
      (10 * t - 1).primeFactors.card ≤ 4 ∧
      ∀ d ≤ 3 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d
    2 * (A.filter fun t =>
      ∃ d < 4 * L ^ 2, 3 * L < d ∧ d < (60 * t - d).primeFactors.card).card ≤ A.card

section

private theorem primeFactors_card_mul_le (a b : ℕ) :
    (a * b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  exact Finset.card_union_le _ _

private theorem card_primeFactors_prime {p : ℕ} (hp : p.Prime) : p.primeFactors.card = 1 := by
  rw [hp.primeFactors, Finset.card_singleton]

private theorem six_lags {t : ℕ} (h1 : (60 * t - 1).Prime) (h2 : (30 * t - 1).Prime)
    (h3 : (20 * t - 1).primeFactors.card ≤ 2) (h4 : (15 * t - 1).primeFactors.card ≤ 3)
    (h5 : (12 * t - 1).primeFactors.card ≤ 4) (h6 : (10 * t - 1).primeFactors.card ≤ 4) :
    ∀ d, 1 ≤ d → d ≤ 6 → (60 * t - d).primeFactors.card ≤ d := by
  intro d hd1 hd6
  have c2 : (2 : ℕ).primeFactors.card = 1 := card_primeFactors_prime Nat.prime_two
  have c3 : (3 : ℕ).primeFactors.card = 1 := card_primeFactors_prime Nat.prime_three
  have c5 : (5 : ℕ).primeFactors.card = 1 := card_primeFactors_prime Nat.prime_five
  have c4 : (4 : ℕ).primeFactors.card = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two,
      Finset.card_singleton]
  have c6 : (6 : ℕ).primeFactors.card ≤ 2 := by
    have h := primeFactors_card_mul_le 2 3
    rw [c2, c3] at h
    exact h
  interval_cases d
  · exact (card_primeFactors_prime h1).le
  · have e : 60 * t - 2 = 2 * (30 * t - 1) := by omega
    have h := primeFactors_card_mul_le 2 (30 * t - 1)
    rw [← e, c2, card_primeFactors_prime h2] at h
    exact h
  · have e : 60 * t - 3 = 3 * (20 * t - 1) := by omega
    have h := primeFactors_card_mul_le 3 (20 * t - 1)
    rw [← e, c3] at h
    omega
  · have e : 60 * t - 4 = 4 * (15 * t - 1) := by omega
    have h := primeFactors_card_mul_le 4 (15 * t - 1)
    rw [← e, c4] at h
    omega
  · have e : 60 * t - 5 = 5 * (12 * t - 1) := by omega
    have h := primeFactors_card_mul_le 5 (12 * t - 1)
    rw [← e, c5] at h
    omega
  · have e : 60 * t - 6 = 6 * (10 * t - 1) := by omega
    have h := primeFactors_card_mul_le 6 (10 * t - 1)
    rw [← e] at h
    omega

private theorem two_pow_card_primeFactors_le_divisors {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors hm, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
    (Nat.dvd_of_mem_primeFactors hp)
  omega

private theorem harm_block (N j : ℕ) :
    ∑ e ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), N / e ≤ N := by
  calc ∑ e ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), N / e
      ≤ ∑ _e ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), N / 2 ^ j :=
        Finset.sum_le_sum fun e he =>
          Nat.div_le_div_left (Finset.mem_Ico.1 he).1 (Nat.two_pow_pos j)
    _ = 2 ^ j * (N / 2 ^ j) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_succ, Nat.mul_two,
          Nat.add_sub_cancel]
    _ ≤ N := Nat.mul_div_le N (2 ^ j)

private theorem harm_pow (N r : ℕ) : ∑ e ∈ Finset.Ico 1 (2 ^ r), N / e ≤ N * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)), Nat.mul_succ]
    exact Nat.add_le_add ih (harm_block N r)

private theorem divisor_sum (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, m.divisors.card ≤ N * (Nat.log 2 N + 1) := by
  have h1 : ∀ m ∈ Finset.Ioc 0 N,
      m.divisors.card ≤ ∑ e ∈ Finset.Ioc 0 N, if e ∣ m then 1 else 0 := by
    intro m hm
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun e he => ?_
    have hm' := Finset.mem_Ioc.1 hm
    have hd := (Nat.mem_divisors.1 he).1
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2
      ⟨Nat.pos_of_dvd_of_pos hd hm'.1, (Nat.le_of_dvd hm'.1 hd).trans hm'.2⟩, hd⟩
  calc ∑ m ∈ Finset.Ioc 0 N, m.divisors.card
      ≤ ∑ m ∈ Finset.Ioc 0 N, ∑ e ∈ Finset.Ioc 0 N, if e ∣ m then 1 else 0 :=
        Finset.sum_le_sum h1
    _ = ∑ e ∈ Finset.Ioc 0 N, ∑ m ∈ Finset.Ioc 0 N, if e ∣ m then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ e ∈ Finset.Ioc 0 N, N / e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ e ∈ Finset.Ico 1 (2 ^ (Nat.log 2 N + 1)), N / e := by
        refine Finset.sum_le_sum_of_subset fun e he => ?_
        have he' := Finset.mem_Ioc.1 he
        exact Finset.mem_Ico.2
          ⟨he'.1, he'.2.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) N)⟩
    _ ≤ N * (Nat.log 2 N + 1) := harm_pow N _

private theorem loss (r J : ℕ) : (r - J) * 2 ^ J ≤ 2 ^ r := by
  rcases Nat.lt_or_ge r J with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_mul]
    exact Nat.zero_le _
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem countTail (D : Finset ℕ) (N J : ℕ)
    (hD : ∀ n ∈ D, n ≤ N ∧ ∃ m < n, J ≤ n - m ∧ n - m < m.primeFactors.card) :
    D.card * 2 ^ J ≤ N * (Nat.log 2 N + 1) := by
  have hsub : D ⊆ (Finset.Ioc 0 N).biUnion fun m =>
      Finset.Ico (m + J) (m + m.primeFactors.card) := by
    intro n hn
    obtain ⟨hnN, m, hmn, hJ, hc⟩ := hD n hn
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hc
      · exact h
    exact Finset.mem_biUnion.2 ⟨m, Finset.mem_Ioc.2 ⟨hm0, by omega⟩,
      Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  calc D.card * 2 ^ J
      ≤ (∑ m ∈ Finset.Ioc 0 N, (m.primeFactors.card - J)) * 2 ^ J := by
        refine Nat.mul_le_mul_right _
          ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_))
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Nat.card_Ico]
        omega
    _ = ∑ m ∈ Finset.Ioc 0 N, (m.primeFactors.card - J) * 2 ^ J := Finset.sum_mul _ _ _
    _ ≤ ∑ m ∈ Finset.Ioc 0 N, m.divisors.card :=
        Finset.sum_le_sum fun m hm => (loss _ _).trans
          (two_pow_card_primeFactors_le_divisors (Finset.mem_Ioc.1 hm).1.ne')
    _ ≤ N * (Nat.log 2 N + 1) := divisor_sum N

private theorem two_mul_sq_le_two_pow : ∀ l : ℕ, 8 ≤ l → 2 * (l + 1) ^ 2 ≤ 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h : (l + 1 + 1) ^ 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
    rw [pow_succ 2 l]
    omega

private theorem tail (k : ℕ) (hk : 256 ≤ k) (T : Finset ℕ)
    (hT : ∀ t ∈ T, 60 * t ≤ 2 ^ (k + 1) ∧
      ∃ d, 4 * (Nat.log 2 k + 1) ^ 2 ≤ d ∧ d < (60 * t - d).primeFactors.card) :
    T.card < 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) := by
  have hl8 : 8 ≤ Nat.log 2 k := by
    have := Nat.log_mono_right (b := 2) hk
    rwa [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.log_pow (by norm_num)] at this
  have hkL : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hLk : 2 * (Nat.log 2 k + 1) ^ 2 ≤ k :=
    (two_mul_sq_le_two_pow _ hl8).trans (Nat.pow_log_le_self 2 (by omega))
  have hL9 : 9 ≤ Nat.log 2 k + 1 := by omega
  generalize Nat.log 2 k + 1 = L at hT hkL hLk hL9 ⊢
  have hcount := countTail (T.image fun t => 60 * t) (2 ^ (k + 1)) (4 * L ^ 2) (by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨hle, d, hd, hc⟩ := hT t ht
    have hne : 60 * t - d ≠ 0 := by
      intro h0
      rw [h0] at hc
      simp at hc
    have hJ : 0 < 4 * L ^ 2 := by positivity
    refine ⟨hle, 60 * t - d, by omega, ?_⟩
    rw [show 60 * t - (60 * t - d) = d by omega]
    exact ⟨hd, hc⟩)
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Nat.log_pow (by norm_num)] at hcount
  have hsmall : 2 * (k + 2) < 2 ^ (2 * L ^ 2) := by
    have h1 : 2 * (k + 2) ≤ 2 ^ (L + 2) := by
      rw [pow_add]
      omega
    exact h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  have hsplit : 2 ^ k = 2 ^ (k - 2 * L ^ 2) * 2 ^ (2 * L ^ 2) := by
    rw [← pow_add, Nat.sub_add_cancel hLk]
  have hfour : (2 : ℕ) ^ (4 * L ^ 2) = 2 ^ (2 * L ^ 2) * 2 ^ (2 * L ^ 2) := by
    rw [← pow_add]
    congr 1
    omega
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (4 * L ^ 2)) ?_
  calc T.card * 2 ^ (4 * L ^ 2) ≤ 2 ^ (k + 1) * (k + 1 + 1) := hcount
    _ = 2 ^ k * (2 * (k + 2)) := by rw [pow_succ, Nat.mul_assoc]
    _ < 2 ^ k * 2 ^ (2 * L ^ 2) := Nat.mul_lt_mul_of_pos_left hsmall (Nat.two_pow_pos k)
    _ = 2 ^ (k - 2 * L ^ 2) * 2 ^ (4 * L ^ 2) := by rw [hfour, ← Nat.mul_assoc, ← hsplit]

private theorem exists_good (A : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (M : ℕ) (h1 : 2 * M < A.card) (h2 : 2 * (A.filter P).card ≤ A.card)
    (h3 : (A.filter Q).card < M) : ∃ t ∈ A, ¬ P t ∧ ¬ Q t := by
  have hsub : A ⊆ (A.filter P ∪ A.filter Q) ∪ A.filter fun t => ¬ P t ∧ ¬ Q t := by
    intro t ht
    by_cases hP : P t
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, hP⟩))
    · by_cases hQ : Q t
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hQ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hP, hQ⟩)
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hpos : 0 < (A.filter fun t => ¬ P t ∧ ¬ Q t).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1.H2 := by
  intro h1 h2 N
  obtain ⟨K₀, hK⟩ := h2
  obtain ⟨k, hk, hA⟩ := h1 (max N (max K₀ 256))
  have hkN : N ≤ k := (le_max_left _ _).trans hk
  have hkK : K₀ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk256 : 256 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hB := hK k hkK
  dsimp only at hA hB
  obtain ⟨t, htA, hP, hQ⟩ := exists_good _ _
    (fun t => ∃ d < k + 2, 4 * (Nat.log 2 k + 1) ^ 2 ≤ d ∧
      d < (60 * t - d).primeFactors.card) _ hA hB
    (tail k hk256 _ (by
      intro t ht
      obtain ⟨htA, d, -, hd, hc⟩ := Finset.mem_filter.1 ht
      have hhi := (Finset.mem_Icc.1 (Finset.mem_filter.1 htA).1).2
      exact ⟨by omega, d, hd, hc⟩))
  obtain ⟨hI, p1, p2, p3, p4, p5, p6, hmid⟩ := Finset.mem_filter.1 htA
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hI
  have hlo' : 2 ^ k ≤ 60 * t := by omega
  have hhi' : 60 * t ≤ 2 ^ (k + 1) := by omega
  refine ⟨60 * t, hkN.trans (Nat.lt_two_pow_self.le.trans hlo'), fun d hd1 hdlog => ?_⟩
  have hdk : d ≤ k + 1 := by
    have := Nat.log_mono_right (b := 2) hhi'
    rw [Nat.log_pow (by norm_num)] at this
    exact hdlog.trans this
  rcases Nat.lt_or_ge d 7 with h7 | h7
  · exact six_lags p1 p2 p3 p4 p5 p6 d hd1 (by omega)
  rcases Nat.lt_or_ge (3 * (Nat.log 2 k + 1)) d with h3L | h3L
  · refine Nat.le_of_not_lt fun hc => ?_
    rcases Nat.lt_or_ge d (4 * (Nat.log 2 k + 1) ^ 2) with h4 | h4
    · exact hP ⟨d, h4, h3L, hc⟩
    · exact hQ ⟨d, by omega, h4, hc⟩
  · exact hmid d h3L h7

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3
