import OMAStatements.S_oeis_a215719_c2

open OMA.S_oeis_a215719_c2

/-! 按社区评审 #145524 的思路，从 7 开始累加周期序列。 -/

private def point (i : ℕ) : ℕ := 7 + ∑ j ∈ Finset.range i, wheel j

private theorem point_period (i : ℕ) : point (8 + i) = 30 + point i := by
  have shift : ∀ j, wheel (8 + j) = wheel j := by
    intro j
    unfold wheel
    rw [show (8 + j) % 8 = j % 8 by omega]
  have cycle : (∑ j ∈ Finset.range 8, wheel j) = 30 := by decide
  unfold point
  rw [Finset.sum_range_add, cycle]
  simp only [shift]
  omega

private theorem point_cycles (k i : ℕ) : point (8 * k + i) = 30 * k + point i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 8 * (k + 1) + i = 8 + (8 * k + i) by omega, point_period, ih]
    omega

/-- 只需检查从 7 到 36 的一个周期。 -/
private theorem first_cycle : ∀ m : Fin 30,
    ¬ 2 ∣ 7 + m.val → ¬ 3 ∣ 7 + m.val → ¬ 5 ∣ 7 + m.val →
    ∃ i : Fin 8, point i.val = 7 + m.val := by
  decide

private theorem prime_point {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    ∃ i, point i = p := by
  have h6 : p ≠ 6 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 6) hp
  let k := (p - 7) / 30
  let m : Fin 30 := ⟨(p - 7) % 30, Nat.mod_lt _ (by decide)⟩
  have decomp : 30 * k + (7 + m.val) = p := by
    dsimp [k, m]
    omega
  have avoid (d : ℕ) (hd : 1 < d) (hle : d ≤ 5) (hd30 : d ∣ 30) :
      ¬ d ∣ 7 + m.val := by
    intro hdiv
    have hdp : d ∣ p := decomp ▸ dvd_add (dvd_mul_of_dvd_left hd30 k) hdiv
    rcases hp.eq_one_or_self_of_dvd d hdp with h1 | heq <;> omega
  obtain ⟨i, hi⟩ := first_cycle m (avoid 2 (by decide) (by decide) (by decide))
    (avoid 3 (by decide) (by decide) (by decide)) (avoid 5 (by decide) (by decide) (by decide))
  exact ⟨8 * k + i.val, by rw [point_cycles, hi, decomp]⟩

private theorem wheel_segment {i j : ℕ} (h : point i < point j) :
    ∃ a : ℕ, 0 < a ∧ i + a = j ∧
      (∑ t ∈ Finset.range a, wheel (i + t)) = point j - point i := by
  have mono : Monotone point := monotone_nat_of_le_succ fun n => by
    simp only [point, Finset.sum_range_succ]
    omega
  have hij : i < j := lt_of_not_ge fun hji => (not_le_of_gt h) (mono hji)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, Nat.add_sub_of_le hij.le, ?_⟩
  have split := Finset.sum_range_add wheel i (j - i)
  rw [Nat.add_sub_of_le hij.le] at split
  unfold point
  omega

private theorem next_prime_eq {p q t : ℕ} (h : consecutivePrimes p q)
    (ht : t.Prime) (hlt : p < t) (hgap : ∀ n : Fin t, p < n.val → ¬ n.val.Prime) :
    q = t := by
  rcases lt_trichotomy q t with hq | hq | hq
  · exact (hgap ⟨q, hq⟩ h.2.2.1 h.2.1).elim
  · exact hq
  · exact (h.2.2.2 t hlt hq ht).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a215719_c2.main := by
  intro p q r s hp hpq hqr hrs
  by_cases h : p ≤ 5
  · have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hpq.1
    have : p = 5 := by omega
    subst p
    have : q = 7 := next_prime_eq hpq (by decide) (by decide) (by decide)
    subst q
    have : r = 11 := next_prime_eq hqr (by decide) (by decide) (by decide)
    subst r
    have : s = 13 := next_prime_eq hrs (by decide) (by decide) (by decide)
    subst s
    exact ⟨1, 1, 1, 1, by decide⟩
  · have hpq' := hpq.2.2.1
    have hqr' := hqr.2.2.1
    have hrs' := hrs.2.2.1
    obtain ⟨i, rfl⟩ := prime_point hpq.1 (by omega)
    obtain ⟨j, rfl⟩ := prime_point hqr.1 (by omega)
    obtain ⟨k, rfl⟩ := prime_point hrs.1 (by omega)
    obtain ⟨l, rfl⟩ := prime_point hrs.2.1 (by omega)
    obtain ⟨a, ha, rfl, h₁⟩ := wheel_segment hpq'
    obtain ⟨b, hb, rfl, h₂⟩ := wheel_segment hqr'
    obtain ⟨c, hc, rfl, h₃⟩ := wheel_segment hrs'
    exact ⟨i, a, b, c, ha, hb, hc, h₁, h₂, h₃⟩
