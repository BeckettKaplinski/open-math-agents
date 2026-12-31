import OMAReductions.R_oeis_a387865_R2

open OMA.S_oeis_a387865

theorem OMA.solution : OMA.R_oeis_a387865_R2.H1 := by
  classical
  intro a m hm hle
  have hmpos : 0 < m := hm.pos
  have hNpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.two_pow_pos a) hmpos
  refine ⟨hNpos, fun x hx => ?_⟩
  rcases hx.lt_or_eq with hx | hx
  · have hq : x / m < 2 ^ a := (Nat.div_lt_iff_lt_mul hmpos).2 hx
    have hr : x % m < 2 ^ (a + 1) := lt_of_lt_of_le (Nat.mod_lt _ hmpos) hle
    let q := (x / m).bitIndices.toFinset
    let r := (x % m).bitIndices.toFinset
    let f : ℕ → ℕ := fun i => 2 ^ i * m
    let g : ℕ → ℕ := fun j => 2 ^ j
    have hinj1 : Set.InjOn f (q : Set ℕ) := by
      intro i _ j _ h
      exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hmpos h)
    have hinj2 : Set.InjOn g (r : Set ℕ) := by
      intro i _ j _ h
      exact Nat.pow_right_injective le_rfl h
    have hdisj : Disjoint (q.image f) (r.image g) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hd2
      change 2 ^ j = 2 ^ i * m at hji
      have hm1 : m = 1 :=
        Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right j hm.coprime_two_right) (by
          rw [hji]
          exact Nat.dvd_mul_left m (2 ^ i))
      change j ∈ (x % m).bitIndices.toFinset at hj
      rw [hm1, Nat.mod_one] at hj
      simp at hj
    refine ⟨q.image f ∪ r.image g, ?_, ?_⟩
    · intro d hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hNpos.ne'⟩
      rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have hi' : 2 ^ i < 2 ^ a :=
          lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)) hq
        exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hi').le) m
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
        have hj' : 2 ^ j < 2 ^ (a + 1) :=
          lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hj)) hr
        exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hj'))) m
    · rw [Finset.sum_union hdisj]
      simp only [Finset.sum_image hinj1, Finset.sum_image hinj2]
      rw [← Finset.sum_mul, Finset.sum_toFinset_bitIndices_two_pow,
        Finset.sum_toFinset_bitIndices_two_pow]
      exact Nat.div_add_mod' x m
  · subst x
    refine ⟨{2 ^ a * m}, ?_, by simp⟩
    intro d hd
    rw [Finset.mem_singleton] at hd
    rw [hd]
    exact Nat.mem_divisors_self _ hNpos.ne'
