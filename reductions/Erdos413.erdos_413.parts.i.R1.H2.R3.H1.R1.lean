import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R3

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R3.H1.R1 of step Erdos413.erdos_413.parts.i.R1.H2.R3.H1
-- Credit: @granaria

/-
Multi-roughness `minFac` elimination on the lags 3-6 and a 30-wheel double-pinning
smooth/rough split on the upper short lags `2 * L < d ≤ 3 * L`.

* Lags 3-6: `u < u.minFac ^ (c + 1)` forces `u.primeFactors.card ≤ c`, so the four
  `primeFactors.card` conditions of the parent follow from `minFac`-power roughness.
* Lags `7 ≤ d ≤ 2 * L`: kept verbatim in the candidate condition of `H1`.
* Lags `2 * L < d ≤ 3 * L`: a prime `p ≤ 5` dividing `60 * t - d` divides `d`; at most
  `r = L / 5` prime factors of `60 * t - d ≤ 2 ^ (k + 1)` exceed
  `B = 2 ^ ((k + 1) / (r + 1) + 1)`. Hence
  `ω(60 * t - d) ≤ #{p ∣ d, p ≤ 5} + r + #{p ∣ 60 * t - d, 5 < p ≤ B}`, and `H2` says that
  at most half of the candidates have a lag at which this bound exceeds `d`.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3_H1_R1

/-- **Abundance of `minFac`-rough candidates.** At arbitrarily large dyadic scales `k` there
are more than `4 * 2 ^ (k - 2 * L ^ 2)` candidates `t` with `minFac`-power roughness on the
lags 3-6 and the short-lag condition for `7 ≤ d ≤ 2 * L`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.log 2 k + 1
    4 * 2 ^ (k - 2 * L ^ 2) <
      ((Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
        (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
        20 * t - 1 < (20 * t - 1).minFac ^ 3 ∧
        15 * t - 1 < (15 * t - 1).minFac ^ 4 ∧
        12 * t - 1 < (12 * t - 1).minFac ^ 5 ∧
        10 * t - 1 < (10 * t - 1).minFac ^ 5 ∧
        ∀ d ≤ 2 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d).card

/-- **Half-survival on the upper short lags.** From some scale on, at most half of the
candidates have a lag `2 * L < d ≤ 3 * L` at which the pinned small primes of `d`, the
roughness allowance `L / 5` and the medium primes `5 < p ≤ B` of `60 * t - d` exceed `d`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L / 5 + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun t : ℕ =>
      (60 * t - 1).Prime ∧ (30 * t - 1).Prime ∧
      20 * t - 1 < (20 * t - 1).minFac ^ 3 ∧
      15 * t - 1 < (15 * t - 1).minFac ^ 4 ∧
      12 * t - 1 < (12 * t - 1).minFac ^ 5 ∧
      10 * t - 1 < (10 * t - 1).minFac ^ 5 ∧
      ∀ d ≤ 2 * L, 7 ≤ d → (60 * t - d).primeFactors.card ≤ d
    2 * (A.filter fun t => ∃ d ≤ 3 * L, 2 * L < d ∧
      d < (d.primeFactors.filter fun p => p ≤ 5).card + L / 5 +
        ((60 * t - d).primeFactors.filter fun p => 5 < p ∧ p ≤ B).card).card ≤ A.card

section

private theorem card_primeFactors_le_of_pow_lt {u c : ℕ} (h : u < u.minFac ^ (c + 1)) :
    u.primeFactors.card ≤ c := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  refine Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hc => ?_)
  have h1 : u.minFac ^ (c + 1) ≤ u.minFac ^ u.primeFactors.card :=
    Nat.pow_le_pow_right (Nat.minFac_pos u) hc
  have h2 : u.minFac ^ u.primeFactors.card ≤ ∏ p ∈ u.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)
  have h3 : ∏ p ∈ u.primeFactors, p ≤ u := Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)
  omega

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

private theorem half_survive (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (M : ℕ)
    (h1 : 4 * M < A.card) (h2 : 2 * (A.filter P).card ≤ A.card) :
    2 * M < (A.filter fun t => ¬ P t).card := by
  have hsub : A ⊆ A.filter P ∪ A.filter fun t => ¬ P t := by
    intro t ht
    by_cases hP : P t
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hP⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3.H1 := by
  intro h1 h2 K
  obtain ⟨K₀, hK⟩ := h2
  obtain ⟨k, hk, hA⟩ := h1 (max K K₀)
  have hB := hK k ((le_max_right _ _).trans hk)
  refine ⟨k, (le_max_left _ _).trans hk, ?_⟩
  dsimp only at hA hB ⊢
  refine lt_of_lt_of_le (half_survive _ _ _ hA hB) (Finset.card_le_card fun t ht => ?_)
  obtain ⟨htA, hgood⟩ := Finset.mem_filter.1 ht
  obtain ⟨hI, p1, p2, p3, p4, p5, p6, hshort⟩ := Finset.mem_filter.1 htA
  have hhi := (Finset.mem_Icc.1 hI).2
  have hle : 60 * t ≤ 2 ^ (k + 1) := by omega
  refine Finset.mem_filter.2 ⟨hI, p1, p2, card_primeFactors_le_of_pow_lt p3,
    card_primeFactors_le_of_pow_lt p4, card_primeFactors_le_of_pow_lt p5,
    card_primeFactors_le_of_pow_lt p6, fun d hd3 hd7 => ?_⟩
  rcases Nat.lt_or_ge (2 * (Nat.log 2 k + 1)) d with h2L | h2L
  · have hpin := double_pin_30 (t := t) (d := d) (k := k) (r := (Nat.log 2 k + 1) / 5)
      (by omega) hle
    refine hpin.trans (Nat.le_of_not_lt fun hc => hgood ⟨d, hd3, h2L, hc⟩)
  · exact hshort d h2L hd7

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R3_H1_R1
