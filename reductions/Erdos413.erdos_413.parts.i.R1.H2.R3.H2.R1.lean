import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R3

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R3.H2.R1 of step Erdos413.erdos_413.parts.i.R1.H2.R3.H2
-- Credit: @granaria

/-
Disjoint band split of the middle lags `3 * L < d < 4 * L ^ 2` at `6 * L`.

* Lower band `3 * L < d ≤ 6 * L`: a prime `p ≤ 5` dividing `60 * t - d` divides `d`, and at
  most `L` prime factors of `60 * t - d ≤ 2 ^ (k + 1)` exceed
  `B = 2 ^ ((k + 1) / (L + 1) + 1)`. A violated lag therefore has
  `d < #{p ∣ d, p ≤ 5} + L + #{p ∣ 60 * t - d, 5 < p ≤ B}`; the number of candidates with
  such a lag is at most the first moment bounded by `H1`.
* Upper band `6 * L < d < 4 * L ^ 2`: a violated lag has
  `2 ^ (6 * L + 2) ≤ 2 ^ ω(60 * t - d) ≤ d(60 * t - d)`, so `2 ^ (6 * L + 2)` times the
  number of such candidates is at most the shifted divisor moment bounded by `H2`.

Each band loses at most a quarter of the candidates, together at most half.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3_H2_R1

/-- **First moment on the lower band.** From some scale on, the number of pairs `(t, d)`
with `3 * L < d ≤ 6 * L` at which the pinned small primes of `d`, the roughness allowance
`L` and the medium primes `5 < p ≤ B` of `60 * t - d` exceed `d` is at most a quarter of
the candidate count. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
      (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
      (20 * t - 1).primeFactors.card ≤ 2 ∧
      (15 * t - 1).primeFactors.card ≤ 3 ∧
      (12 * t - 1).primeFactors.card ≤ 4 ∧
      (10 * t - 1).primeFactors.card ≤ 4 ∧
      ∀ d ≤ 3 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d
    4 * (∑ t ∈ A, ((Finset.Icc (3 * L + 1) (6 * L)).filter fun d =>
      d < (d.primeFactors.filter fun p => p ≤ 5).card + L +
        ((60 * t - d).primeFactors.filter fun p => 5 < p ∧ p ≤ B).card).card) ≤ A.card

/-- **Shifted divisor moment on the upper band.** From some scale on, four times the sum of
the divisor counts of `60 * t - d` over candidates `t` and lags `6 * L < d < 4 * L ^ 2` is
at most `2 ^ (6 * L + 2)` times the candidate count. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
      (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
      (20 * t - 1).primeFactors.card ≤ 2 ∧
      (15 * t - 1).primeFactors.card ≤ 3 ∧
      (12 * t - 1).primeFactors.card ≤ 4 ∧
      (10 * t - 1).primeFactors.card ≤ 4 ∧
      ∀ d ≤ 3 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d
    4 * (∑ t ∈ A, ∑ d ∈ Finset.Ico (6 * L + 1) (4 * L ^ 2),
      (60 * t - d).divisors.card) ≤ 2 ^ (6 * L + 2) * A.card

section

private theorem small_pin_30 {t d : ℕ} (hd : 1 ≤ d) :
    ((60 * t - d).primeFactors.filter fun p => p ≤ 5).card ≤
      (d.primeFactors.filter fun p => p ≤ 5).card := by
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hp, hp5⟩ := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : 60 * t - d ≠ 0 := (Nat.mem_primeFactors.1 hp).2.2
  have h60 : p ∣ 60 := by
    have h2 := hpp.two_le
    interval_cases p
    · norm_num
    · norm_num
    · exact absurd hpp (by norm_num)
    · norm_num
  have hd' : p ∣ d := by
    have h := Nat.dvd_sub (Dvd.dvd.mul_right h60 t) hdvd
    rwa [show 60 * t - (60 * t - d) = d by omega] at h
  exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hd', by omega⟩, hp5⟩

private theorem rough_card_le {x k r : ℕ} (hx : x ≤ 2 ^ (k + 1)) :
    (x.primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p).card ≤ r := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  refine Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hc => ?_)
  have h1 : (2 ^ ((k + 1) / (r + 1) + 1)) ^ (r + 1) ≤ (2 ^ ((k + 1) / (r + 1) + 1)) ^
      (x.primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p).card :=
    Nat.pow_le_pow_right (Nat.two_pow_pos _) hc
  have h2 : (2 ^ ((k + 1) / (r + 1) + 1)) ^
      (x.primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p).card ≤
      ∏ p ∈ x.primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      (Finset.mem_filter.1 hp).2.le
  have h3 : ∏ p ∈ x.primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p, p ≤ x :=
    Nat.le_of_dvd hx0 ((Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd x))
  have h4 : 2 ^ (k + 1) < (2 ^ ((k + 1) / (r + 1) + 1)) ^ (r + 1) := by
    rw [← pow_mul]
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ (k + 1) (Nat.succ_pos r)
  omega

private theorem double_pin_30 {t d k r : ℕ} (hd : 1 ≤ d) (ht : 60 * t ≤ 2 ^ (k + 1)) :
    (60 * t - d).primeFactors.card ≤ (d.primeFactors.filter fun p => p ≤ 5).card + r +
      ((60 * t - d).primeFactors.filter fun p =>
        5 < p ∧ p ≤ 2 ^ ((k + 1) / (r + 1) + 1)).card := by
  have hsub : (60 * t - d).primeFactors ⊆
      (((60 * t - d).primeFactors.filter fun p => p ≤ 5) ∪
        ((60 * t - d).primeFactors.filter fun p => 2 ^ ((k + 1) / (r + 1) + 1) < p)) ∪
      ((60 * t - d).primeFactors.filter fun p =>
        5 < p ∧ p ≤ 2 ^ ((k + 1) / (r + 1) + 1)) := by
    intro p hp
    rcases Nat.lt_or_ge 5 p with h5 | h5
    · rcases Nat.lt_or_ge (2 ^ ((k + 1) / (r + 1) + 1)) p with hB | hB
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, hB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h5, hB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h5⟩))
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hsmall := small_pin_30 (t := t) hd
  have hrough := rough_card_le (x := 60 * t - d) (k := k) (r := r) ((Nat.sub_le _ _).trans ht)
  omega

private theorem two_pow_card_primeFactors_le_divisors {u : ℕ} (hu : u ≠ 0) :
    2 ^ u.primeFactors.card ≤ u.divisors.card := by
  rw [Nat.card_divisors hu, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hu
    (Nat.dvd_of_mem_primeFactors hp)
  omega

private theorem first_moment (A I : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ t, DecidablePred (P t)] :
    (A.filter fun t => ∃ d ∈ I, P t d).card ≤ ∑ t ∈ A, (I.filter (P t)).card := by
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h
  · obtain ⟨d, hd, hP⟩ := h
    exact Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨hd, hP⟩⟩
  · exact Nat.zero_le _

private theorem divisor_moment (A I : Finset ℕ) (J : ℕ) (hI : ∀ d ∈ I, J ≤ d + 1) :
    2 ^ J * (A.filter fun t => ∃ d ∈ I, d < (60 * t - d).primeFactors.card).card ≤
      ∑ t ∈ A, ∑ d ∈ I, (60 * t - d).divisors.card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h
  · obtain ⟨d, hd, hc⟩ := h
    have hne : 60 * t - d ≠ 0 := by
      intro h0
      rw [h0] at hc
      simp at hc
    rw [Nat.mul_one]
    calc 2 ^ J ≤ 2 ^ (60 * t - d).primeFactors.card :=
          Nat.pow_le_pow_right (by norm_num) ((hI d hd).trans hc)
      _ ≤ (60 * t - d).divisors.card := two_pow_card_primeFactors_le_divisors hne
      _ ≤ ∑ d ∈ I, (60 * t - d).divisors.card :=
          Finset.single_le_sum (f := fun d => (60 * t - d).divisors.card)
            (fun _ _ => Nat.zero_le _) hd
  · exact Nat.zero_le _

private theorem combine (A : Finset ℕ) (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (hsub : ∀ t ∈ A, P t → Q t ∨ R t)
    (hQ : 4 * (A.filter Q).card ≤ A.card) (hR : 4 * (A.filter R).card ≤ A.card) :
    2 * (A.filter P).card ≤ A.card := by
  have hs : A.filter P ⊆ A.filter Q ∪ A.filter R := by
    intro t ht
    obtain ⟨htA, hP⟩ := Finset.mem_filter.1 ht
    rcases hsub t htA hP with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htA, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨htA, h⟩)
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3.H2 := by
  intro h1 h2
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have ha := h1 k ((le_max_left _ _).trans hk)
  have hb := h2 k ((le_max_right _ _).trans hk)
  dsimp only at ha hb ⊢
  have hlo := (Nat.mul_le_mul_left 4 (first_moment _ _ _)).trans ha
  have hmom := divisor_moment
    ((Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
      (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
      (20 * t - 1).primeFactors.card ≤ 2 ∧
      (15 * t - 1).primeFactors.card ≤ 3 ∧
      (12 * t - 1).primeFactors.card ≤ 4 ∧
      (10 * t - 1).primeFactors.card ≤ 4 ∧
      ∀ d ≤ 3 * (Nat.log 2 k + 1), 7 ≤ d → (60 * t - d).primeFactors.card ≤ d)
    (Finset.Ico (6 * (Nat.log 2 k + 1) + 1) (4 * (Nat.log 2 k + 1) ^ 2))
    (6 * (Nat.log 2 k + 1) + 2) (fun d hd => by
      have := (Finset.mem_Ico.1 hd).1
      omega)
  have hhi := Nat.le_of_mul_le_mul_left
    (((Nat.mul_left_comm _ _ _).le.trans (Nat.mul_le_mul_left 4 hmom)).trans hb)
    (Nat.two_pow_pos _)
  refine combine _ _ _ _ (fun t htA hbad => ?_) hlo hhi
  obtain ⟨d, hd4, hd3, hc⟩ := hbad
  have hhi' := (Finset.mem_Icc.1 (Finset.mem_filter.1 htA).1).2
  have hle : 60 * t ≤ 2 ^ (k + 1) := by omega
  rcases Nat.lt_or_ge (6 * (Nat.log 2 k + 1)) d with h6 | h6
  · exact Or.inr ⟨d, Finset.mem_Ico.2 ⟨h6, hd4⟩, hc⟩
  · have hpin := double_pin_30 (t := t) (d := d) (k := k) (r := Nat.log 2 k + 1)
      (by omega) hle
    exact Or.inl ⟨d, Finset.mem_Icc.2 ⟨hd3, h6⟩, hc.trans_le hpin⟩

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3_H2_R1
