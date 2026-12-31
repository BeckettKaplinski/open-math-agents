import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R2

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R2.H1.R1 of step
-- Erdos413.erdos_413.parts.i.R1.H2.R2.H1
-- Credit: @granaria

/-
Primorial wheel with three structured head lags and double pinning on the top lags.

Scale: `s = max 2 (Nat.log 2 (Nat.log 2 k + 4))`, `P` the product of the primes up to `2 ^ s`,
`L = Nat.log 2 k + 1`, so that the lag range of the parent step is `1 ≤ d ≤ 4 * L`. Since
`2 ^ s ≥ 4`, both `2` and `3` divide `P`. The multiples of `P` in `[2 ^ k, 2 ^ (k + 1)]` are
`n = P * r` with `r` between `(2 ^ k + P - 1) / P` and `2 ^ (k + 1) / P`.

* `d = 1`: `P * r - 1` is prime.
* `d = 2`: `P * r - 2 = 2 * (P / 2 * r - 1)` with `P / 2 * r - 1` prime.
* `d = 3`: `P * r - 3 = 3 * (P / 3 * r - 1)`, and `u < u.minFac ^ 3` forces `u` to have at most
  two distinct prime factors.
* `4 ≤ d ≤ 5 * L / 2`: required directly of the candidate `r`.
* `5 * L / 2 < d ≤ 4 * L`: with `B = 2 ^ ((k + 1) / (L / 2 + 1) + 1)` the prime factors of
  `n - d` fall into three classes. Those up to `2 ^ s` divide `P`, hence `n`, hence `d`. Those
  above `B` number at most `L / 2`, because `B ^ (L / 2 + 1) > 2 ^ (k + 1) > n - d`. Those in
  between are counted. So `ω (n - d) ≤ ω d + L / 2 + #{p ∣ n - d : 2 ^ s < p ≤ B}`.

`H1` says that candidates `r` exist at arbitrarily large scales. `H2` says that from some
scale on at most half of the candidates have a top lag at which the three-class bound exceeds
`d`. A candidate outside that half gives the element required by the parent step.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2_H1_R1

/-- **Structured wheel candidates exist.** At arbitrarily large dyadic scales `k` some
multiplier `r` with `P * r` in `[2 ^ k, 2 ^ (k + 1)]` has `P * r - 1` and `P / 2 * r - 1` prime,
`P / 3 * r - 1` below the cube of its least prime factor, and `ω (P * r - d) ≤ d` for all lags
`4 ≤ d ≤ 5 * L / 2`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + P - 1) / P) (2 ^ (k + 1) / P)).filter fun r : ℕ =>
      (P * r - 1).Prime ∧ (P / 2 * r - 1).Prime ∧
      P / 3 * r - 1 < (P / 3 * r - 1).minFac ^ 3 ∧
      ∀ d ≤ 5 * L / 2, 4 ≤ d → (P * r - d).primeFactors.card ≤ d
    0 < A.card

/-- **Top lags fail for at most half of the candidates.** From some scale on, at most half of
the structured wheel candidates `r` have a lag `5 * L / 2 < d ≤ 4 * L` with
`d < ω d + L / 2 + #{p ∣ P * r - d : 2 ^ s < p ≤ B}`, where
`B = 2 ^ ((k + 1) / (L / 2 + 1) + 1)`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L / 2 + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + P - 1) / P) (2 ^ (k + 1) / P)).filter fun r : ℕ =>
      (P * r - 1).Prime ∧ (P / 2 * r - 1).Prime ∧
      P / 3 * r - 1 < (P / 3 * r - 1).minFac ^ 3 ∧
      ∀ d ≤ 5 * L / 2, 4 ≤ d → (P * r - d).primeFactors.card ≤ d
    2 * (A.filter fun r => ∃ d ≤ 4 * L, 5 * L / 2 < d ∧
      d < d.primeFactors.card + L / 2 +
        ((P * r - d).primeFactors.filter fun p => 2 ^ s < p ∧ p ≤ B).card).card ≤ A.card

section

private theorem wheel_pos (s : ℕ) : 0 < ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.1 hp).2.pos

private theorem prime_dvd_wheel {p s : ℕ} (hp : p.Prime) (hle : p ≤ 2 ^ s) :
    p ∣ ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.one_lt.le, hle⟩, hp⟩)

private theorem four_le_two_pow {s : ℕ} (hs : 2 ≤ s) : 4 ≤ 2 ^ s :=
  Nat.pow_le_pow_right (n := 2) (by norm_num) hs

private theorem card_primeFactors_mul_le (a b : ℕ) :
    (a * b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  exact Finset.card_union_le _ _

private theorem lag1_of_prime {m : ℕ} (h : m.Prime) : m.primeFactors.card ≤ 1 := by
  rw [h.primeFactors, Finset.card_singleton]

private theorem lag2_of_prime {P r : ℕ} (hP : 2 ∣ P) (h : (P / 2 * r - 1).Prime) :
    (P * r - 2).primeFactors.card ≤ 2 := by
  obtain ⟨c, rfl⟩ := hP
  rw [Nat.mul_div_cancel_left c (by norm_num : 0 < 2)] at h
  have heq : 2 * c * r - 2 = 2 * (c * r - 1) := by
    rw [Nat.mul_assoc]
    omega
  rw [heq]
  have hmul := card_primeFactors_mul_le 2 (c * r - 1)
  rw [Nat.prime_two.primeFactors, h.primeFactors, Finset.card_singleton,
    Finset.card_singleton] at hmul
  exact hmul

private theorem card_primeFactors_le_two_of_cube_lt {u : ℕ} (h : u < u.minFac ^ 3) :
    u.primeFactors.card ≤ 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at h
  have hmin : 2 ≤ u.minFac := (Nat.minFac_prime hu1).two_le
  have hpow : u.minFac ^ u.primeFactors.card ≤ u :=
    calc u.minFac ^ u.primeFactors.card = ∏ _p ∈ u.primeFactors, u.minFac :=
        (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ u.primeFactors, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
            (Nat.dvd_of_mem_primeFactors hp)
      _ ≤ u := Nat.le_of_dvd hu0 (Nat.prod_primeFactors_dvd u)
  have hexp := (Nat.pow_lt_pow_iff_right hmin).1 (hpow.trans_lt h)
  omega

private theorem lag3_of_cube_lt {P r : ℕ} (hP : 3 ∣ P)
    (h : P / 3 * r - 1 < (P / 3 * r - 1).minFac ^ 3) :
    (P * r - 3).primeFactors.card ≤ 3 := by
  obtain ⟨c, rfl⟩ := hP
  rw [Nat.mul_div_cancel_left c (by norm_num : 0 < 3)] at h
  have heq : 3 * c * r - 3 = 3 * (c * r - 1) := by
    rw [Nat.mul_assoc]
    omega
  rw [heq]
  have hmul := card_primeFactors_mul_le 3 (c * r - 1)
  have htwo := card_primeFactors_le_two_of_cube_lt h
  rw [Nat.prime_three.primeFactors, Finset.card_singleton] at hmul
  omega

private theorem large_prime_card_le {m a M : ℕ} (hm : m < 2 ^ a) :
    (m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p).card ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hpow : (2 ^ (a / (M + 1) + 1)) ^
      (m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p).card ≤ m :=
    calc (2 ^ (a / (M + 1) + 1)) ^
          (m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p).card
        = ∏ _p ∈ m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p,
            2 ^ (a / (M + 1) + 1) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          fun _ hp => (Finset.mem_filter.1 hp).2.le
      _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ m := Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
  rw [← pow_mul] at hpow
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hpow.trans_lt hm)
  by_contra hcon
  have hmono : (a / (M + 1) + 1) * (M + 1) ≤ (a / (M + 1) + 1) *
      (m.primeFactors.filter fun p => 2 ^ (a / (M + 1) + 1) < p).card :=
    Nat.mul_le_mul_left (a / (M + 1) + 1) (not_le.1 hcon)
  have hdiv : a < (M + 1) * (a / (M + 1) + 1) := Nat.lt_mul_div_succ a (Nat.succ_pos M)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem double_pinning {n d k s M : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hn : n ≤ 2 ^ (k + 1))
    (hd : 1 ≤ d) :
    (n - d).primeFactors.card ≤ d.primeFactors.card + M +
      ((n - d).primeFactors.filter fun p =>
        2 ^ s < p ∧ p ≤ 2 ^ ((k + 1) / (M + 1) + 1)).card := by
  rcases Nat.lt_or_ge n d with hlt | hdn
  · simp [Nat.sub_eq_zero_of_le hlt.le]
  have hsmall : ((n - d).primeFactors.filter fun p => p ≤ 2 ^ s) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hp, hle⟩ := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n - (n - d) :=
      Nat.dvd_sub ((prime_dvd_wheel hpp hle).trans hP) (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.sub_sub_self hdn] at hpd
    exact Nat.mem_primeFactors.2 ⟨hpp, hpd, Nat.one_le_iff_ne_zero.1 hd⟩
  have hlarge := large_prime_card_le (m := n - d) (a := k + 1) (M := M) (by omega)
  have hcover : (n - d).primeFactors ⊆
      ((n - d).primeFactors.filter fun p => p ≤ 2 ^ s) ∪
        (((n - d).primeFactors.filter fun p => 2 ^ ((k + 1) / (M + 1) + 1) < p) ∪
          ((n - d).primeFactors.filter fun p =>
            2 ^ s < p ∧ p ≤ 2 ^ ((k + 1) / (M + 1) + 1))) := by
    intro p hp
    by_cases h1 : p ≤ 2 ^ s
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h1⟩)
    by_cases h2 : p ≤ 2 ^ ((k + 1) / (M + 1) + 1)
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, not_le.1 h1, h2⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, not_le.1 h2⟩))
  have hcard := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hsmallc := Finset.card_le_card hsmall
  omega

private theorem wheel_multiple_mem {P k r : ℕ} (hP : 0 < P)
    (hr : r ∈ Finset.Icc ((2 ^ k + P - 1) / P) (2 ^ (k + 1) / P)) :
    P * r ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1)) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hr
  rw [Nat.div_le_iff_le_mul_add_pred hP] at hlo
  rw [Nat.le_div_iff_mul_le hP, Nat.mul_comm] at hhi
  exact Finset.mem_Icc.2 ⟨by omega, hhi⟩

private theorem exists_mem_not_of_half (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hA : 0 < A.card) (h : 2 * (A.filter p).card ≤ A.card) : ∃ r ∈ A, ¬ p r := by
  by_contra hcon
  push Not at hcon
  rw [Finset.filter_true_of_mem hcon] at h
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2.H1 := by
  rintro h1 ⟨K₀, h2⟩ K
  obtain ⟨k, hk, hpos⟩ := h1 (max K K₀)
  have hhalf := h2 k ((le_max_right _ _).trans hk)
  refine ⟨k, (le_max_left _ _).trans hk, ?_⟩
  dsimp only at hpos hhalf ⊢
  obtain ⟨r, hrA, hgood⟩ := exists_mem_not_of_half _ _ hpos hhalf
  obtain ⟨hrI, hp1, hp2, hp3, hmid⟩ := Finset.mem_filter.1 hrA
  have hs : 4 ≤ 2 ^ max 2 (Nat.log 2 (Nat.log 2 k + 4)) :=
    four_le_two_pow (le_max_left _ _)
  have hmem := wheel_multiple_mem (wheel_pos _) hrI
  refine Finset.card_pos.2
    ⟨_, Finset.mem_filter.2 ⟨hmem, Dvd.intro r rfl, fun d hdJ hd1 => ?_⟩⟩
  by_cases hd4 : 4 ≤ d
  · by_cases hdmid : d ≤ 5 * (Nat.log 2 k + 1) / 2
    · exact hmid d hdmid hd4
    · have hpin := double_pinning (d := d) (M := (Nat.log 2 k + 1) / 2) (Dvd.intro r rfl)
        (Finset.mem_Icc.1 hmem).2 hd1
      have hno : ¬ d < _ := fun hlt => hgood ⟨d, hdJ, not_le.1 hdmid, hlt⟩
      exact hpin.trans (not_lt.1 hno)
  · have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact lag1_of_prime hp1
    · exact lag2_of_prime (prime_dvd_wheel Nat.prime_two (by omega)) hp2
    · exact lag3_of_cube_lt (prime_dvd_wheel Nat.prime_three (by omega)) hp3

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2_H1_R1
