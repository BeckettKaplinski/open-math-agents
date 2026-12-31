import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R2

/-
Split the middle window at twice the initial cutoff. In the first band,
wheel primes divide the lag and the product bounds the large primes.
In the second band, each defect contributes at least 2^(8M+2) divisors.
Each estimate spends at most one quarter of the candidate count.
The wheel argument follows the parent reduction by @granaria.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2_H2_R1

/-- Count lower-band lags using only the primes between the two cutoffs. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let M := Nat.log 2 k + 1
    let J₀ := 4 * M
    let L := k / s + Nat.log 2 (k + 1)
    let B := 2 ^ ((k + 1) / (M + 1) + 1)
    let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      P ∣ n ∧ ∀ d ≤ J₀, 1 ≤ d → (n - d).primeFactors.card ≤ d
    4 * (∑ n ∈ S, ((Finset.Ioc J₀ (min (2 * J₀) L)).filter fun d =>
      d < d.primeFactors.card + M +
        ((n - d).primeFactors.filter fun p => 2 ^ s < p ∧ p ≤ B).card).card) ≤ S.card

/-- Bound the full shifted divisor moment over the upper band. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let M := Nat.log 2 k + 1
    let J₀ := 4 * M
    let L := k / s + Nat.log 2 (k + 1)
    let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      P ∣ n ∧ ∀ d ≤ J₀, 1 ≤ d → (n - d).primeFactors.card ≤ d
    4 * (∑ n ∈ S, ∑ d ∈ Finset.Ioc (2 * J₀) L, (n - d).divisors.card) ≤
      2 ^ (8 * M + 2) * S.card

section

private theorem rough_le {u k M : ℕ} (hu : 0 < u) (huk : u ≤ 2 ^ (k + 1)) :
    (u.primeFactors.filter fun p => 2 ^ ((k + 1) / (M + 1) + 1) < p).card ≤ M := by
  let e := (k + 1) / (M + 1) + 1
  let R := u.primeFactors.filter fun p => 2 ^ e < p
  have he : k + 1 < e * (M + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mp (Nat.lt_succ_self _)
  have hprod : 2 ^ (e * R.card) ≤ 2 ^ (k + 1) := by
    calc
      _ = ∏ _p ∈ R, 2 ^ e := by rw [pow_mul, Finset.prod_const]
      _ ≤ ∏ p ∈ R, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        fun _ hp => (Finset.mem_filter.mp hp).2.le
      _ ≤ u := Nat.le_of_dvd hu ((Finset.prod_dvd_prod_of_subset R u.primeFactors
        (fun p => p) (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd u))
      _ ≤ _ := huk
  have hlt := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hprod
  change R.card ≤ M
  by_contra! h
  exact he.not_ge ((Nat.mul_le_mul_left e h).trans hlt)

private theorem double_pinned_le {n d k s M : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n)
    (hn : n ≤ 2 ^ (k + 1)) (hd : 1 ≤ d) :
    (n - d).primeFactors.card ≤ d.primeFactors.card + M +
      ((n - d).primeFactors.filter fun p =>
        2 ^ s < p ∧ p ≤ 2 ^ ((k + 1) / (M + 1) + 1)).card := by
  rcases le_or_gt n d with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  let F := (n - d).primeFactors
  let B := 2 ^ ((k + 1) / (M + 1) + 1)
  have hsub : F ⊆ d.primeFactors ∪ (F.filter fun p => B < p) ∪
      (F.filter fun p => 2 ^ s < p ∧ p ≤ B) := by
    intro p hp
    by_cases hlarge : B < p
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hp, hlarge⟩))))
    by_cases hmid : 2 ^ s < p
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hp, hmid, le_of_not_gt hlarge⟩))
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨pp.one_lt.le, le_of_not_gt hmid⟩, pp⟩)).trans hP
    have hpd := Nat.dvd_sub hpn (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.sub_sub_self h.le] at hpd
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
      (Nat.mem_primeFactors.mpr ⟨pp, hpd, Nat.ne_of_gt hd⟩))))
  have hr : (F.filter fun p => B < p).card ≤ M :=
    rough_le (Nat.sub_pos_of_lt h) ((Nat.sub_le n d).trans hn)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl hr)) le_rfl))

private theorem two_pow_card_le_divisors {u : ℕ} (hu : u ≠ 0) :
    2 ^ u.primeFactors.card ≤ u.divisors.card := by
  rw [← Finset.card_powerset]
  have recover (T : Finset ℕ) (hT : T ∈ u.primeFactors.powerset) :
      (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  apply Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p)
  · intro T hT
    exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset T u.primeFactors
      (fun p => p) (Finset.mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd u), hu⟩
  · intro A hA D hD heq
    exact (recover A hA).symm.trans ((congrArg Nat.primeFactors heq).trans (recover D hD))

private theorem upper_moment (S : Finset ℕ) (M L : ℕ) :
    2 ^ (8 * M + 2) * (∑ n ∈ S, ((Finset.Ioc (2 * (4 * M)) L).filter
      fun d => d < (n - d).primeFactors.card).card) ≤
    ∑ n ∈ S, ∑ d ∈ Finset.Ioc (2 * (4 * M)) L, (n - d).divisors.card := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let I := Finset.Ioc (2 * (4 * M)) L
  let D := I.filter fun d => d < (n - d).primeFactors.card
  calc
    _ = ∑ _d ∈ D, 2 ^ (8 * M + 2) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ d ∈ D, (n - d).divisors.card := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hd
      have hlow := (Finset.mem_Ioc.mp hi).1
      have hne : n - d ≠ 0 := by
        intro hz
        simp [hz] at hbad
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 8 * M + 2 ≤ (n - d).primeFactors.card by omega)).trans
          (two_pow_card_le_divisors hne)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem split_le {n k s M J L : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n)
    (hn : n ≤ 2 ^ (k + 1)) :
    ((Finset.Ioc J L).filter fun d => d < (n - d).primeFactors.card).card ≤
    ((Finset.Ioc J (min (2 * J) L)).filter fun d => d < d.primeFactors.card + M +
      ((n - d).primeFactors.filter fun p =>
        2 ^ s < p ∧ p ≤ 2 ^ ((k + 1) / (M + 1) + 1)).card).card +
    ((Finset.Ioc (2 * J) L).filter fun d => d < (n - d).primeFactors.card).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro d hd
  obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hd
  obtain ⟨hj, hl⟩ := Finset.mem_Ioc.mp hi
  apply Finset.mem_union.mpr
  rcases le_or_gt d (2 * J) with h | h
  · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj, le_min h hl⟩,
      hbad.trans_le (double_pinned_le hP hn (by omega))⟩)
  · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hl⟩, hbad⟩)

private theorem combine {a b c w v z : ℕ} (hs : a ≤ b + c) (hb : 4 * b ≤ z)
    (hw : 0 < w) (hc : w * c ≤ v) (hv : 4 * v ≤ w * z) : 2 * a ≤ z := by
  have h : 4 * c ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hw
    rw [Nat.mul_left_comm w]
    exact (Nat.mul_le_mul_left 4 hc).trans hv
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk
  let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
  let M := Nat.log 2 k + 1
  let L := k / s + Nat.log 2 (k + 1)
  let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
    ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n ∧
      ∀ d ≤ 4 * M, 1 ≤ d → (n - d).primeFactors.card ≤ d
  refine combine ?_ (h₁ k ((le_max_left _ _).trans hk)) (by positivity)
    (upper_moment S M L) (h₂ k ((le_max_right _ _).trans hk))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hi, hp, _⟩ := Finset.mem_filter.mp hn
  exact split_le hp (Finset.mem_Icc.mp hi).2

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2_H2_R1
