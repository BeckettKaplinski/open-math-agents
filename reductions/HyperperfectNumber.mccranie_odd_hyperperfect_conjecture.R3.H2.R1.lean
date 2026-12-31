import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3

-- Reduction HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R3.H2.R1 of step HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R3.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R1

open ArithmeticFunction HyperperfectNumber

/-
For k = 3 mod 4, the linear identity forces σ(n) = 2 mod 4.
Thus there is a unique exceptional prime q with odd exponent e,
both q and e are 1 mod 4, and n = m q^e with m an odd square.
Put T = k σ(m) and D = (k+1)m - T. Then D is positive and
  D q^e + k = T (1 + q + ... + q^(e-1)) + 1.
For e = 1 this fixes q exactly. For e > 1 it implies
  (q-1) D ≤ T < q D
and gives the exact remainder equation in H2. In particular, with k
and m fixed the larger-exponent search requires no prime enumeration.
-/
/-- Select a full prime power with even divisor sum. -/
lemma selectPower (n : ℕ) (hn : 0 < n) (he : Even (sigma 1 n)) :
    ∃ q e m : ℕ, q.Prime ∧ 0 < e ∧ n = q ^ e * m ∧ q.Coprime m ∧
      Even (sigma 1 (q ^ e)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [show sigma 1 1 = 1 by rw [sigma_one_apply]; decide] at he; simp at he
  | prime_pow q e hq h => exact ⟨q,e,1,hq,h,by simp, by simp,he⟩
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at he
    rcases Nat.even_mul.mp he with ea | eb
    · obtain ⟨q,e,m,hq,ep,rfl,hc,eh⟩ := ia (by omega) ea
      have hh := (Nat.coprime_pow_left_iff ep q b).mp (Nat.coprime_mul_iff_left.mp hab).1
      exact ⟨q,e,m*b,hq,ep,mul_assoc _ _ _,hc.mul_right hh,eh⟩
    · obtain ⟨q,e,m,hq,ep,rfl,hc,eh⟩ := ib (by omega) eb
      have hh := (Nat.coprime_pow_left_iff ep q a).mp (Nat.coprime_mul_iff_left.mp hab.symm).1
      exact ⟨q,e,m*a,hq,ep,by ring,hc.mul_right hh,eh⟩

lemma powerMod {q : ℕ} (pq : q.Prime) (oq : Odd q) (e : ℕ) :
    sigma 1 (q ^ e) % 4 = if q % 4 = 1 then (e + 1) % 4 else (e + 1) % 2 := by
  simp only [sigma_one_apply_prime_pow pq]
  rw [Nat.odd_iff] at oq
  induction e with
  | zero => simp
  | succ e ih =>
    rw [geom_sum_succ, Nat.add_mod, Nat.mul_mod, ih]
    split <;> rename_i h
    · rw [h]; omega
    · rw [show q % 4 = 3 by omega]
      rcases Nat.mod_two_eq_zero_or_one (e+1) with hh | hh <;> rw [hh] <;> omega

lemma squarePart (n : ℕ) (o : Odd n) (h : Odd (sigma 1 n)) : IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow q e pq he =>
    have oq := o.of_dvd_nat (dvd_pow_self q he.ne')
    have hm := powerMod pq oq e
    rw [Nat.odd_iff] at h
    have ee : Even e := by rw [Nat.even_iff]; split at hm <;> omega
    obtain ⟨u, hu⟩ := ee
    exact ⟨q ^ u, by rw [hu,pow_add]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    exact (ia (Nat.odd_mul.mp o).1 (Nat.odd_mul.mp h).1).mul
      (ib (Nat.odd_mul.mp o).2 (Nat.odd_mul.mp h).2)

lemma linear {n k : ℕ} (h : IsHyperperfect k n) :
    (k+1)*n + k = k * sigma 1 n + 1 := by
  obtain ⟨_, hn, he⟩ := h
  have hs : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rw [Nat.mul_sub, mul_one] at he
  rw [mul_add, add_mul, one_mul]
  have : k ≤ k * ∑ d ∈ n.properDivisors, d := Nat.le_mul_of_pos_right _ hs
  omega

lemma oddInput {n k : ℕ} (h : IsHyperperfect k n) (hk : 3 ≤ k) : Odd n := by
  by_contra no
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp no
  have hh := h.2.2
  have hp := h.2.1
  have lo : 1 < m := by
    by_contra! hle
    have h2 : n = 2 := by omega
    rw [h2, show (∑ d ∈ Nat.properDivisors 2, d) = 1 by decide] at hh
    simp at hh
  have hs : ({1,m} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr hp
    · exact Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hb
  have he := Nat.mul_le_mul hk (show m ≤ (∑ d ∈ n.properDivisors, d) - 1 by omega)
  omega

/-- For exponent at least two, Euclidean division recovers both the prime
and the coefficient of its full power. -/
lemma reconstruct {q e k T D : ℕ} (hq : 1 < q) (he : 2 ≤ e) (hk : 1 < k)
    (ht : k ≤ T) (_hd : 0 < D)
    (hb : D * q ^ e + k = T * (∑ i ∈ Finset.range e, q ^ i) + 1) :
    T / D + 1 = q ∧ T % D * q ^ e = T + (k - 1) * (q - 1) := by
  have hq' : 0 < q := by omega
  have upper : T < q * D := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hj' : 1 ≤ j := by omega
    rw [hj, pow_succ, Finset.sum_range_succ] at hb
    have hw : 1 ≤ ∑ i ∈ Finset.range j, q ^ i := by
      simpa using Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ Finset.range j from Finset.mem_range.mpr hj')
    by_contra! hn
    have hm := Nat.mul_le_mul_right (q ^ j) hn
    have hx := Nat.mul_le_mul ht hw
    nlinarith only [hm, hx, hb]
  have wg : (∑ i ∈ Finset.range e, q ^ i) * (q - 1) + 1 = q ^ e := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using geom_sum_mul_add (q - 1) e
  have exactId : D * (q - 1) * q ^ e + (T + (k - 1) * (q - 1)) = T * q ^ e := by
    have heq := congrArg (fun x => x * (q - 1)) hb
    have heq' := congrArg (fun x => T * x) wg
    have heq'' := congrArg (fun x => x * (q - 1)) (Nat.sub_add_cancel (by omega : 1 ≤ k))
    nlinarith only [heq, heq', heq'']
  have low : (q - 1) * D ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq' e)
    rw [mul_comm (q - 1), ← exactId]
    exact Nat.le_add_right _ _
  have div : T / D = q - 1 := Nat.div_eq_of_lt_le low (by rwa [Nat.sub_add_cancel hq'])
  have rem := Nat.mod_add_div T D
  rw [div] at rem
  refine ⟨by omega, ?_⟩
  nlinarith only [exactId, congrArg (fun x => x * q ^ e) rem]

/-- If the distinguished prime occurs once, the exact quotient must
give the predicted prime, and the remaining odd square is fixed. -/
def H1 : Prop :=
  ∀ k m : ℕ, k % 4 = 3 → 1 < k → Odd m → IsSquare m →
    let T := k * sigma 1 m
    let D := (k + 1) * m - T
    let q := (T + 1 - k) / D
    0 < D → D ∣ T + 1 - k → q.Prime → q % 4 = 1 → q.Coprime m →
      ((3 * k + 1) / 2).Prime ∧ q = 3 * k + 4 ∧ m = ((3 * k + 1) / 2) ^ 2

/-- In the remaining case only the next integer after T / D can occur.
The remainder must solve an exponential equation with exponent 1 mod 4. -/
def H2 : Prop :=
  ∀ k m : ℕ, k % 4 = 3 → 1 < k → Odd m → IsSquare m →
    let T := k * sigma 1 m
    let D := (k + 1) * m - T
    let q := T / D + 1
    0 < D → q.Prime → q % 4 = 1 → q.Coprime m →
      ∀ e : ℕ, 5 ≤ e → e % 4 = 1 → T % D * q ^ e ≠ T + (k - 1) * (q - 1)

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3.H2 := by
  intro h1 h2 k n hk hk1 hn
  have pos := hn.2.1
  have no := oddInput hn (by omega)
  have lin := linear hn
  have mod4 : sigma 1 n % 4 = 2 := by
    have hh := congrArg (fun a : ℕ => a % 4) lin
    rw [Nat.add_mod, Nat.mul_mod, show (k+1)%4 = 0 by omega, hk,
      Nat.add_mod (k * sigma 1 n), Nat.mul_mod k, hk] at hh
    omega
  obtain ⟨q,e,m,pq,he,eq,hc,even⟩ :=
    selectPower n (by omega) (Nat.even_iff.mpr (by omega))
  rw [eq] at no mod4 lin
  have oq := (Nat.odd_mul.mp no).1.of_dvd_nat (dvd_pow_self q he.ne')
  have om := (Nat.odd_mul.mp no).2
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e)] at mod4 lin
  have mp := powerMod pq oq e
  rw [Nat.mul_mod] at mod4
  rw [Nat.even_iff] at even
  have sm : sigma 1 (q ^ e) % 4 = 2 := by
    by_contra h
    rw [show sigma 1 (q ^ e) % 4 = 0 by omega] at mod4
    simp at mod4
  have os : Odd (sigma 1 m) := by
    rw [sm] at mod4
    rw [Nat.odd_iff]
    omega
  have sq := squarePart m om os
  have qm : q % 4 = 1 := by split at mp <;> omega
  have em : e % 4 = 1 := by rw [if_pos qm] at mp; omega
  let T := k * sigma 1 m
  let D := (k+1)*m - T
  let w := ∑ i ∈ Finset.range e, q ^ i
  have ht : k ≤ T := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun h => Nat.not_odd_zero (h ▸ os)))
  have hw : 1 ≤ w := by
    simpa [w] using Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ Finset.range e from Finset.mem_range.mpr he)
  rw [sigma_one_apply_prime_pow pq, Finset.sum_range_succ] at lin
  have base : ((k + 1)*m) * q ^ e + k = T * q ^ e + T * w + 1 := by
    dsimp only [T,w]
    nlinarith only [lin]
  have htw : k ≤ T * w := ht.trans (Nat.le_mul_of_pos_right T hw)
  have hlt : T < (k+1)*m := by
    by_contra! h
    have := Nat.mul_le_mul_right (q ^ e) h
    omega
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hb : D * q ^ e + k = T * w + 1 := by
    have hd' : D + T = (k+1)*m := Nat.sub_add_cancel hlt.le
    rw [← hd', add_mul] at base
    omega
  by_cases h : e = 1
  · have ha : T + 1 - k = D * q := by
      simp [h, w] at hb
      omega
    have hh := h1 k m hk hk1 om sq hd (show D ∣ T + 1 - k from ⟨q,ha⟩)
    have hv : (T + 1 - k) / D = q := by rw [ha, Nat.mul_div_cancel_left _ hd]
    unfold D T at hv
    rw [hv] at hh
    obtain ⟨hp,hq,hm⟩ := hh pq qm hc
    refine ⟨hp, hq ▸ pq, ?_⟩
    rw [eq,h,pow_one,hq,hm,mul_comm]
  · obtain ⟨hr,hw'⟩ := reconstruct pq.one_lt (by omega : 2 ≤ e) hk1 ht hd hb
    have hx := h2 k m hk hk1 om sq hd
    unfold D T at hr
    rw [hr] at hx
    exact (hx pq qm hc e (by omega) em hw').elim

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R1
