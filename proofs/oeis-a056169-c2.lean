import OMAStatements.S_oeis_a056169_c2

open OMA.S_oeis_a056169_c2

private theorem block {m : ℕ} (hm : 0 < m) :
    ∀ b : ℕ, ∃ t : ℕ, b < t ∧ t ≤ b + jacobsthal m ∧ Nat.Coprime t m := by
  let S := {L : ℕ | ∀ b : ℕ, ∃ t : ℕ, b < t ∧ t ≤ b + L ∧ Nat.Coprime t m}
  have hS : S.Nonempty := by
    refine ⟨m + 1, ?_⟩
    intro b
    refine ⟨1 + m * (b / m + 1), ?_, ?_,
      (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left m)⟩
    · have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (b / m))
      rw [Nat.mul_comm m]
      exact h.trans_le (Nat.le_add_left _ _)
    · rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mul_div_le b m
      omega
  exact Nat.sInf_mem hS

private theorem count {k t : ℕ} (ht : 0 < t) (hc : Nat.Coprime t (P k)) :
    k ≤ a (P k * t) := by
  let f := Nat.nth Nat.Prime
  have hinj : Function.Injective f :=
    (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective
  have hp : 0 < P k := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have hcard : ((Finset.range k).image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine le_trans hcard.ge (Finset.card_le_card (s := (Finset.range k).image f) (t :=
    (P k * t).divisors.filter fun p => p.Prime ∧ ¬ p ^ 2 ∣ P k * t) ?_)
  intro p h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  have hprime : (f i).Prime := Nat.prime_nth_prime i
  have hd : f i ∣ P k := Finset.dvd_prod_of_mem f hi
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_mul_of_dvd_left hd t, (Nat.mul_pos hp ht).ne'⟩, hprime, ?_⟩
  intro hsq
  let r := ((Finset.range k).erase i).prod f
  have he : P k = f i * r := by
    rw [mul_comm]
    exact (Finset.prod_erase_mul _ f hi).symm
  rw [he, mul_assoc, pow_two] at hsq
  rcases hprime.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hprime.pos hsq) with hr | ht'
  · obtain ⟨j, hj, hij⟩ := (hprime.prime.dvd_finsetProd_iff f).mp hr
    have eq : f i = f j := (Nat.prime_dvd_prime_iff_eq hprime (Nat.prime_nth_prime j)).mp hij
    exact (Finset.mem_erase.mp hj).1 (hinj eq).symm
  · exact (hprime.coprime_iff_not_dvd.mp (hc.of_dvd_right hd).symm) ht'

theorem OMA.solution : type_of% @OMA.S_oeis_a056169_c2.main := by
  intro k _ b
  have hp : 0 < P k := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  obtain ⟨t, hl, hu, hc⟩ := block hp (b / P k)
  refine ⟨P k * t, ?_, ?_, count (Nat.zero_lt_of_lt hl) hc⟩
  · rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp hl
  · refine (Nat.mul_le_mul_left (P k) hu).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_div_le b (P k)) _
