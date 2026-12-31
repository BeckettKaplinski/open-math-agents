import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R1

-- Reduction Erdos413.erdos_413.variants.bigOmega.R1.H2.R2 of step
-- Erdos413.erdos_413.variants.bigOmega.R1.H2
-- Credit: @granaria

/-
Intermediate lags split at `8 * t`: smooth/rough first moment below, 2-adic charging above.

A candidate `n` in `C (4 * t)` that is not in `C (8 * t ^ 2)` has a witness lag
`4 * t < j ≤ 8 * t ^ 2` with `j < Ω (n - j)`. The lag band is cut at `8 * t`.

* Lower band `4 * t < j ≤ 8 * t`. Put `B = 2 ^ ((2 ^ t + 1) / (t + 1) + 1)`. Since
  `B ^ (t + 1) > 2 ^ (2 ^ t + 1) ≥ n - j`, the number `n - j` has at most `t` prime factors
  above `B`, counted with multiplicity. So `Ω (n - j)` is at most `t` plus the number of prime
  factors up to `B`, and a union bound over the lags turns the number of failing candidates
  into the first moment bounded by `H1`.

* Upper band `8 * t < j ≤ 8 * t ^ 2`. Write `u = n - j = 2 ^ v * u'` with `u'` odd, so
  `Ω u = v + Ω u'`. A witness has `Ω u ≥ 8 * t + 2`, hence `v ≥ 4 * t + 1` or
  `Ω u' ≥ 4 * t + 1`. In both cases
  `2 ^ (4 * t + 1) ≤ (if 2 ^ (4 * t + 1) ∣ u then 2 ^ (4 * t + 1) else 0) + 2 ^ Ω u'`,
  and summing this charge over the lags gives the exponential moment bounded by `H2`.

Each band then removes at most a quarter of `C (4 * t)`. No residue class of `n` and no
moment bound of the parent file is used.
-/

open ArithmeticFunction
open scoped BigOperators Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H2_R2

/-- **Lower band, smooth first moment.** From some `t` on, whenever more than
`2 * 2 ^ (2 ^ t - 4 * t ^ 2)` candidates pass the lags up to `4 * t`, they have on average at
most a quarter of a lag `4 * t < j ≤ 8 * t` at which `n - j` has more than `j - t` prime
factors up to `B = 2 ^ ((2 ^ t + 1) / (t + 1) + 1)`, counted with multiplicity. -/
def H1 : Prop :=
  ∃ T₁ : ℕ, ∀ t ≥ T₁,
    let C := fun J : ℕ => (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n : ℕ =>
      ∀ m ∈ Finset.range n, n - m ≤ J → m + Ω m ≤ n
    let B := 2 ^ ((2 ^ t + 1) / (t + 1) + 1)
    2 * 2 ^ (2 ^ t - 4 * t ^ 2) < (C (4 * t)).card →
    4 * (∑ n ∈ C (4 * t), ((Finset.Icc (4 * t + 1) (8 * t)).filter fun j =>
      j < t + ((n - j).primeFactorsList.filter fun p => decide (p ≤ B)).length).card) ≤
      (C (4 * t)).card

/-- **Upper band, capped 2-power and odd exponential moment.** From some `t` on, if more than
`2 * 2 ^ (2 ^ t - 4 * t ^ 2)` candidates pass the lags up to `4 * t`, then over these
candidates `n` and the lags `8 * t < j ≤ 8 * t ^ 2` the total charge, `2 ^ (4 * t + 1)` when
`2 ^ (4 * t + 1)` divides `n - j` plus `2 ^ Ω` of the odd part of `n - j`, is at most
`2 ^ (4 * t + 1) / 4` per candidate. -/
def H2 : Prop :=
  ∃ T₂ : ℕ, ∀ t ≥ T₂,
    let C := fun J : ℕ => (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n : ℕ =>
      ∀ m ∈ Finset.range n, n - m ≤ J → m + Ω m ≤ n
    2 * 2 ^ (2 ^ t - 4 * t ^ 2) < (C (4 * t)).card →
    4 * (∑ n ∈ C (4 * t), ∑ j ∈ Finset.Icc (8 * t + 1) (8 * t ^ 2),
      ((if 2 ^ (4 * t + 1) ∣ (n - j) then 2 ^ (4 * t + 1) else 0) +
        2 ^ Ω ((n - j) / 2 ^ (n - j).factorization 2))) ≤
      2 ^ (4 * t + 1) * (C (4 * t)).card

section

private def cand (t J : ℕ) : Finset ℕ :=
  (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n : ℕ =>
    ∀ m ∈ Finset.range n, n - m ≤ J → m + Ω m ≤ n

private theorem rough_bigOmega_le (t u : ℕ) (hu : u ≤ 2 ^ (2 ^ t + 1)) :
    Ω u ≤ t + (u.primeFactorsList.filter fun p =>
      decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).length := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp
  have hlen := List.length_eq_length_filter_add (l := u.primeFactorsList)
    (fun p => decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1)))
  have hpow : (2 ^ ((2 ^ t + 1) / (t + 1) + 1)) ^
      (u.primeFactorsList.filter fun p =>
        !decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).length ≤
      (u.primeFactorsList.filter fun p =>
        !decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).prod := by
    apply List.pow_card_le_prod
    intro x hx
    have hx2 := (List.mem_filter.1 hx).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hx2
    exact hx2.le
  have hprod : (u.primeFactorsList.filter fun p =>
      !decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).prod ≤ u := by
    have hdvd := (List.filter_sublist (l := u.primeFactorsList)
      (p := fun p => !decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1)))).prod_dvd_prod
    rw [Nat.prod_primeFactorsList hu0.ne'] at hdvd
    exact Nat.le_of_dvd hu0 hdvd
  have hbig : 2 ^ (2 ^ t + 1) < (2 ^ ((2 ^ t + 1) / (t + 1) + 1)) ^ (t + 1) := by
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos t)
  have hcount : (u.primeFactorsList.filter fun p =>
      !decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).length < t + 1 := by
    by_contra hcon
    have hmono := Nat.pow_le_pow_right
      (Nat.pos_of_ne_zero (pow_ne_zero ((2 ^ t + 1) / (t + 1) + 1) (by norm_num : (2 : ℕ) ≠ 0)))
      (not_lt.1 hcon)
    omega
  rw [cardFactors_apply]
  omega

private theorem first_moment {A I : Finset ℕ} (P : ℕ → ℕ → Prop)
    [∀ n, DecidablePred (P n)] :
    (A.filter fun n => (I.filter (P n)).Nonempty).card ≤ ∑ n ∈ A, (I.filter (P n)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro n _
  split_ifs with h
  · exact Finset.card_pos.2 h
  · exact Nat.zero_le _

private theorem bigOmega_split_two (u : ℕ) (hu : u ≠ 0) :
    Ω u = u.factorization 2 + Ω (u / 2 ^ u.factorization 2) := by
  have hpos : u / 2 ^ u.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hu).ne'
  have hsplit := cardFactors_mul
    (pow_ne_zero (u.factorization 2) (by norm_num : (2 : ℕ) ≠ 0)) hpos
  rw [Nat.ordProj_mul_ordCompl_eq_self u 2, cardFactors_apply_prime_pow Nat.prime_two] at hsplit
  exact hsplit

private theorem upper_charge (t u : ℕ) (h : 8 * t + 1 < Ω u) :
    2 ^ (4 * t + 1) ≤ (if 2 ^ (4 * t + 1) ∣ u then 2 ^ (4 * t + 1) else 0) +
      2 ^ Ω (u / 2 ^ u.factorization 2) := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
  have hsplit := bigOmega_split_two u hu
  by_cases hv : 4 * t + 1 ≤ u.factorization 2
  · rw [if_pos ((pow_dvd_pow 2 hv).trans (Nat.ordProj_dvd u 2))]
    exact Nat.le_add_right _ _
  · exact le_add_left (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem witness_of_sdiff {t n : ℕ} (hn : n ∈ cand t (4 * t) \ cand t (8 * t ^ 2)) :
    ∃ j ∈ Finset.Icc (4 * t + 1) (8 * t ^ 2), j < Ω (n - j) := by
  obtain ⟨hD, hE⟩ := Finset.mem_sdiff.1 hn
  obtain ⟨hI, hshort⟩ := Finset.mem_filter.1 hD
  have hfail : ¬ ∀ m ∈ Finset.range n, n - m ≤ 8 * t ^ 2 → m + Ω m ≤ n :=
    fun hall => hE (Finset.mem_filter.2 ⟨hI, hall⟩)
  push Not at hfail
  obtain ⟨m, hm, hlag, hbad⟩ := hfail
  have hmn : m < n := Finset.mem_range.1 hm
  have hlong : ¬ n - m ≤ 4 * t := fun hle => absurd (hshort m hm hle) (not_le.2 hbad)
  refine ⟨n - m, Finset.mem_Icc.2 ⟨by omega, hlag⟩, ?_⟩
  rw [Nat.sub_sub_self hmn.le]
  omega

private theorem lower_band (t : ℕ) :
    ((cand t (4 * t)).filter fun n =>
      ((Finset.Icc (4 * t + 1) (8 * t)).filter fun j => j < Ω (n - j)).Nonempty).card ≤
    ∑ n ∈ cand t (4 * t), ((Finset.Icc (4 * t + 1) (8 * t)).filter fun j =>
      j < t + ((n - j).primeFactorsList.filter fun p =>
        decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).length).card := by
  refine (first_moment fun n j => j < Ω (n - j)).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn2 : n ≤ 2 * 2 ^ (2 ^ t) := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hjI, hjΩ⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨hjI, hjΩ.trans_le (rough_bigOmega_le t (n - j) ?_)⟩
  rw [pow_succ]
  omega

private theorem upper_band (t : ℕ) :
    2 ^ (4 * t + 1) * ((cand t (4 * t)).filter fun n =>
      ((Finset.Icc (8 * t + 1) (8 * t ^ 2)).filter fun j => j < Ω (n - j)).Nonempty).card ≤
    ∑ n ∈ cand t (4 * t), ∑ j ∈ Finset.Icc (8 * t + 1) (8 * t ^ 2),
      ((if 2 ^ (4 * t + 1) ∣ (n - j) then 2 ^ (4 * t + 1) else 0) +
        2 ^ Ω ((n - j) / 2 ^ (n - j).factorization 2)) := by
  rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun n hn => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  obtain ⟨j, hjmem⟩ := (Finset.mem_filter.1 hn).2
  obtain ⟨hj, hjΩ⟩ := Finset.mem_filter.1 hjmem
  have hcharge := upper_charge t (n - j) (by have := (Finset.mem_Icc.1 hj).1; omega)
  exact hcharge.trans (Finset.single_le_sum
    (f := fun j => (if 2 ^ (4 * t + 1) ∣ (n - j) then 2 ^ (4 * t + 1) else 0) +
      2 ^ Ω ((n - j) / 2 ^ (n - j).factorization 2)) (fun _ _ => Nat.zero_le _) hj)

private theorem sdiff_card_le (t : ℕ) :
    (cand t (4 * t) \ cand t (8 * t ^ 2)).card ≤
      ((cand t (4 * t)).filter fun n =>
        ((Finset.Icc (4 * t + 1) (8 * t)).filter fun j => j < Ω (n - j)).Nonempty).card +
      ((cand t (4 * t)).filter fun n =>
        ((Finset.Icc (8 * t + 1) (8 * t ^ 2)).filter fun j => j < Ω (n - j)).Nonempty).card := by
  refine (Finset.card_le_card fun n hn => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨j, hj, hjΩ⟩ := witness_of_sdiff hn
  have hD := (Finset.mem_sdiff.1 hn).1
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  by_cases hcut : j ≤ 8 * t
  · exact Finset.mem_union_left _
      (Finset.mem_filter.2
        ⟨hD, j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hcut⟩, hjΩ⟩⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_filter.2
        ⟨hD, j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, hjΩ⟩⟩)

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R1.H2 := by
  rintro ⟨T₁, h1⟩ ⟨T₂, h2⟩
  refine ⟨max T₁ T₂, fun t ht hmany => ?_⟩
  have hlow : 4 * (∑ n ∈ cand t (4 * t), ((Finset.Icc (4 * t + 1) (8 * t)).filter fun j =>
      j < t + ((n - j).primeFactorsList.filter fun p =>
        decide (p ≤ 2 ^ ((2 ^ t + 1) / (t + 1) + 1))).length).card) ≤
      (cand t (4 * t)).card := h1 t ((le_max_left _ _).trans ht) hmany
  have hhigh : 4 * (∑ n ∈ cand t (4 * t), ∑ j ∈ Finset.Icc (8 * t + 1) (8 * t ^ 2),
      ((if 2 ^ (4 * t + 1) ∣ (n - j) then 2 ^ (4 * t + 1) else 0) +
        2 ^ Ω ((n - j) / 2 ^ (n - j).factorization 2))) ≤
      2 ^ (4 * t + 1) * (cand t (4 * t)).card := h2 t ((le_max_right _ _).trans ht) hmany
  have hlo := lower_band t
  have hhi := upper_band t
  have hhi4 : 4 * ((cand t (4 * t)).filter fun n =>
      ((Finset.Icc (8 * t + 1) (8 * t ^ 2)).filter fun j => j < Ω (n - j)).Nonempty).card ≤
      (cand t (4 * t)).card := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (4 * t + 1))
    calc 2 ^ (4 * t + 1) * (4 * ((cand t (4 * t)).filter fun n =>
          ((Finset.Icc (8 * t + 1) (8 * t ^ 2)).filter fun j => j < Ω (n - j)).Nonempty).card)
        = 4 * (2 ^ (4 * t + 1) * ((cand t (4 * t)).filter fun n =>
          ((Finset.Icc (8 * t + 1) (8 * t ^ 2)).filter fun j =>
            j < Ω (n - j)).Nonempty).card) := by ring
      _ ≤ 4 * _ := Nat.mul_le_mul_left 4 hhi
      _ ≤ _ := hhigh
  have hcard := sdiff_card_le t
  change 2 * (cand t (4 * t) \ cand t (8 * t ^ 2)).card ≤ (cand t (4 * t)).card
  omega

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H2_R2
