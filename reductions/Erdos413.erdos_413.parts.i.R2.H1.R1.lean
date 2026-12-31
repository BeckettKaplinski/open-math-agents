import OMAReductions.R_Erdos413_erdos_413_parts_i_R2

-- Reduction Erdos413.erdos_413.parts.i.R2.H1.R1 of Erdős Problem 413 (ω-barriers)
-- Credit: @granaria

/-
Cube-roughness wheel with a smooth/rough split of the upper short lags.

Candidates are the same t with 2 ^ k ≤ 6 t ≤ 2 ^ (k + 1) as in the parent, L = Nat.log 2 k + 1.

* The wheel condition ω (2t - 1) ≤ 2 is replaced by the cube-roughness condition
  2t - 1 < minFac (2t - 1) ^ 3. That it implies ω (2t - 1) ≤ 2 is proved here: three distinct
  prime factors have product at least minFac ^ 3.
* The sieve range 4 ≤ j ≤ 3 L of the parent is cut at 2 L. H1 keeps 4 ≤ j ≤ 2 L.
* For 2 L < j ≤ 3 L put r = L / 4 and B = 2 ^ ((k + 1) / (r + 1) + 1). It is proved here that
  every x < 2 ^ (k + 1) has at most r prime factors above B, because B ^ (r + 1) > 2 ^ (k + 1).
  So ω (6t - j) ≤ j can only fail if 6t - j has more than j - r prime factors up to B.
  H2 bounds the candidates with such a B-smooth excess by half of all candidates.

H1 asks for twice the parent threshold, 4 * 2 ^ (k - 2 L ^ 2), to pay for the half lost to H2.
-/

open ArithmeticFunction
open scoped omega

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1

/-- **Abundance of cube-rough wheel candidates.** At arbitrarily large dyadic scales `k`, more
than `4 * 2 ^ (k - 2 L ^ 2)` values `t` with `2 ^ k ≤ 6 t ≤ 2 ^ (k + 1)` have `6t - 1` prime,
`3t - 1` prime, `2t - 1` below the cube of its least prime factor, and `ω (6t - j) ≤ j` for
`4 ≤ j ≤ 2 L`, where `L = Nat.log 2 k + 1`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.log 2 k + 1
    4 * 2 ^ (k - 2 * L ^ 2) <
      ((Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
        (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ 2 * m - 1 < (2 * m - 1).minFac ^ 3 ∧
          ∀ j ≤ 2 * L, 4 ≤ j → ω (6 * m - j) ≤ j).card

/-- **Smooth excess is rare on the upper short lags.** From some scale on, at most half of the
candidates of `H1` have a lag `2 L < j ≤ 3 L` at which `6t - j` has more than `j - L / 4` prime
factors up to `B = 2 ^ ((k + 1) / (L / 4 + 1) + 1)`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L / 4 + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ 2 * m - 1 < (2 * m - 1).minFac ^ 3 ∧
        ∀ j ≤ 2 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    2 * (A.filter fun m : ℕ => ∃ j ≤ 3 * L, 2 * L < j ∧
      j < L / 4 + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card).card ≤ A.card

section

private theorem omega_le_two_of_cube_lt {u : ℕ} (h : u < u.minFac ^ 3) : ω u ≤ 2 := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  by_contra hcon
  have hpow : u.minFac ^ u.primeFactors.card ≤ u :=
    calc u.minFac ^ u.primeFactors.card = ∏ _p ∈ u.primeFactors, u.minFac :=
        (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ u.primeFactors, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
            (Nat.dvd_of_mem_primeFactors hp)
      _ ≤ u := Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)
  exact absurd ((Nat.pow_le_pow_right u.minFac_pos (by omega)).trans hpow) (not_le.2 h)

private theorem rough_card_le {x k r : ℕ} (hx : x < 2 ^ (k + 1)) :
    (x.primeFactors.filter fun p => ¬ p ≤ 2 ^ ((k + 1) / (r + 1) + 1)).card ≤ r := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  by_contra hcon
  have hpow : (2 ^ ((k + 1) / (r + 1) + 1)) ^
      (x.primeFactors.filter fun p => ¬ p ≤ 2 ^ ((k + 1) / (r + 1) + 1)).card ≤ x :=
    calc _ = ∏ _p ∈ x.primeFactors.filter fun p => ¬ p ≤ 2 ^ ((k + 1) / (r + 1) + 1),
          2 ^ ((k + 1) / (r + 1) + 1) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ x.primeFactors.filter fun p => ¬ p ≤ 2 ^ ((k + 1) / (r + 1) + 1), p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          fun _ hp => (not_le.1 (Finset.mem_filter.1 hp).2).le
      _ ≤ ∏ p ∈ x.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ x := Nat.le_of_dvd hx0 (Nat.prod_primeFactors_dvd x)
  have hmono : (2 ^ ((k + 1) / (r + 1) + 1)) ^ (r + 1) ≤ x :=
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)).trans hpow
  rw [← pow_mul] at hmono
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hmono.trans_lt hx)
  have hdiv := Nat.lt_mul_div_succ (k + 1) (Nat.succ_pos r)
  rw [Nat.mul_comm] at hdiv
  exact absurd hexp (not_lt.2 hdiv.le)

private theorem omega_le_of_no_smooth_excess {x j k r : ℕ} (hx : x < 2 ^ (k + 1))
    (h : ¬ j < r + (x.primeFactors.filter fun p => p ≤ 2 ^ ((k + 1) / (r + 1) + 1)).card) :
    ω x ≤ j := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := x.primeFactors) (fun p => p ≤ 2 ^ ((k + 1) / (r + 1) + 1))
  have hrough := rough_card_le (r := r) hx
  omega

private theorem half_survives {T a b g : ℕ} (h1 : 4 * T < a) (h2 : 2 * b ≤ a)
    (h3 : b + g = a) : 2 * T < g := by
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2.H1 := by
  intro h1 h2 K
  obtain ⟨K₀, hK₀⟩ := h2
  obtain ⟨k, hk, hA⟩ := h1 (max K K₀)
  have hbad := hK₀ k ((le_max_right _ _).trans hk)
  refine ⟨k, (le_max_left _ _).trans hk, ?_⟩
  dsimp only at hA hbad
  refine (half_survives hA hbad
    (Finset.card_filter_add_card_filter_not _)).trans_le (Finset.card_le_card ?_)
  intro m hm
  obtain ⟨hmA, hgood⟩ := Finset.mem_filter.1 hm
  obtain ⟨hmI, h61, h31, hcube, hlag⟩ := Finset.mem_filter.1 hmA
  refine Finset.mem_filter.2
    ⟨hmI, h61, h31, omega_le_two_of_cube_lt hcube, fun j hj3 hj4 => ?_⟩
  by_cases hj : j ≤ 2 * (Nat.log 2 k + 1)
  · exact hlag j hj hj4
  · have hlt : 6 * m - j < 2 ^ (k + 1) := by
      have hup := (Finset.mem_Icc.1 hmI).2
      have hdiv := Nat.div_mul_le_self (2 ^ (k + 1)) 6
      have hpos := Nat.two_pow_pos (k + 1)
      omega
    exact omega_le_of_no_smooth_excess hlt fun hex => hgood ⟨j, hj3, not_le.1 hj, hex⟩

end OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1
