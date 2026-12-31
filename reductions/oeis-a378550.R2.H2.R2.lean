import OMAReductions.R_oeis_a378550_R2

-- Credit: @antanairesis
-- Parent reduction by @MBimrose. See also the odd-square descent in Proposition 11.31
-- of On the Almost Perfect Number Conjecture (viXra 2610.0070).
-- Here the missing prime and multiplicity are constrained by division on a smaller
-- even cofactor. We remove an odd prime with LEAST positive multiplicity.
namespace OMA.R_oeis_a378550_R2_H2_R2
open ArithmeticFunction Finset

/-- Test on the cofactor when an odd prime occurs exactly twice. -/
def H1 : Prop := ∀ d : ℕ, Even d → Odd (sigma 1 d) →
  let D := 2 * d - sigma 1 d
  let p := 2 * d / D
  let t := 2 * d % D
  1 < D → p.Prime → Odd p → ¬p ∣ d → 0 < t →
  D ≠ 1 + t * (p + 1)

/-- Higher even multiplicities. Only cofactors whose odd primes all occur
at least as often as the missing prime are needed here. -/
def H2 : Prop := ∀ d : ℕ, Even d → Odd (sigma 1 d) →
  let D := 2 * d - sigma 1 d
  let p := 2 * d / D
  let t := 2 * d % D
  1 < D → p.Prime → Odd p → ¬p ∣ d → 0 < t →
  ∀ e : ℕ, 4 ≤ e → Even e →
    (∀ r ∈ d.primeFactors.erase 2, e ≤ d.factorization r) →
    D ≠ 1 + t * ∑ i ∈ range e, p ^ i

lemma extract {n : ℕ} (hn : 0 < n) (h : ¬ ∃ k : ℕ, n = 2 ^ k) :
    ∃ p e d : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ ¬p ∣ d ∧ n = p ^ e * d ∧
      ∀ r ∈ d.primeFactors.erase 2, e ≤ d.factorization r := by
  have hex : (n.primeFactors.erase 2).Nonempty := by
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hm1 : m ≠ 1 := fun h1 => h ⟨k, by simpa [h1] using hkm⟩
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hm1
    exact ⟨q, mem_erase.mpr ⟨fun hq2 => hm.not_two_dvd_nat (hq2 ▸ hd),
      Nat.mem_primeFactors.mpr ⟨hq, hd.trans ⟨2 ^ k, hkm.trans (mul_comm _ _)⟩, hn.ne'⟩⟩⟩
  obtain ⟨p, hp', hmin⟩ := exists_min_image _ (fun r => n.factorization r) hex
  obtain ⟨hp2, hp'⟩ := mem_erase.mp hp'
  obtain ⟨hp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp'
  refine ⟨p, n.factorization p, ordCompl[p] n, hp, hp.odd_of_ne_two hp2,
    (hp.dvd_iff_one_le_factorization hn0).mp hpn, Nat.not_dvd_ordCompl hp hn0,
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm, ?_⟩
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hr).2
  have hrne : r ≠ p := fun heq => Nat.not_dvd_ordCompl hp hn0 (heq ▸ hrd)
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hrne]
  exact hmin r (mem_erase.mpr ⟨(mem_erase.mp hr).1,
    Nat.mem_primeFactors.mpr ⟨hrp, hrd.trans (Nat.ordCompl_dvd n p), hn0⟩⟩)

lemma oddLength {p e : ℕ} (ho : Odd p)
    (hs : Odd (∑ i ∈ range (e + 1), p ^ i)) : Even e := by
  simpa [Finset.odd_sum_iff_odd_card_odd, ho.pow, Nat.odd_add] using hs

lemma divideGap {d s p g : ℕ} (hg : 0 < g) (ho : Odd p) (hs : s < 2 * d)
    (h : (2 * d - s) * (p * g + 1) = 2 * d * g + 1) :
    let D := 2 * d - s
    1 < D ∧ 2 * d / D = p ∧ 0 < 2 * d % D ∧ D = 1 + 2 * d % D * g := by
  intro D
  have pos : 0 < D := Nat.sub_pos_of_lt hs
  change D * (p * g + 1) = _ at h
  rw [mul_add, mul_one, ← mul_assoc] at h
  have ne : D ≠ 1 := by
    intro hd
    have heq : p = 2 * d := Nat.eq_of_mul_eq_mul_right hg (by simpa [hd] using h)
    exact ho.not_two_dvd_nat ⟨d, heq⟩
  have lt : D * p < 2 * d := Nat.lt_of_mul_lt_mul_right (show D * p * g < 2 * d * g by omega)
  have rep : D = 1 + (2 * d - D * p) * g := by
    rw [Nat.sub_mul]
    omega
  have hrem : 2 * d - D * p < D := by
    have := Nat.le_mul_of_pos_right (2 * d - D * p) hg
    omega
  obtain ⟨hq, ht⟩ := (Nat.div_mod_unique pos).mpr ⟨Nat.sub_add_cancel lt.le, hrem⟩
  exact ⟨by omega, hq, by omega, ht.symm ▸ rep⟩

lemma descend {p e d : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hpd : ¬p ∣ d) (h : sigma 1 (p ^ e * d) + 1 = 2 * (p ^ e * d)) :
    let D := 2 * d - sigma 1 d
    let t := 2 * d % D
    Odd (sigma 1 d) ∧ Even e ∧ 1 < D ∧ 2 * d / D = p ∧ 0 < t ∧
      D = 1 + t * ∑ i ∈ range e, p ^ i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hpd).symm,
    sigma_one_apply_prime_pow hp] at h
  obtain ⟨hG, hσ⟩ : Odd (∑ i ∈ range (e + 1), p ^ i) ∧ Odd (sigma 1 d) :=
    Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega))
  have hg : 0 < ∑ i ∈ range e, p ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hp.pos i) (nonempty_range_iff.mpr he.ne')
  rw [geom_sum_succ'] at h
  have hs : sigma 1 d < 2 * d := lt_of_mul_lt_mul_left
    (show p ^ e * sigma 1 d < p ^ e * (2 * d) by nlinarith) (Nat.zero_le _)
  refine ⟨hσ, oddLength ho hG, divideGap hg ho hs ?_⟩
  rw [← geom_sum_succ, geom_sum_succ', Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add (by nlinarith)

theorem main : H1 → H2 → OMA.R_oeis_a378550_R2.H2 := by
  intro h₁ h₂ n hn hpos hσ
  by_contra h
  obtain ⟨p, e, d, hp, ho, he, hpd, rfl, hmin⟩ := extract hpos h
  have hd : Even d := (Nat.even_mul.mp hn).resolve_left (Nat.not_even_iff_odd.mpr ho.pow)
  obtain ⟨hs, hev, hD, hq, ht, hrep⟩ := descend hp ho he hpd (by omega)
  specialize h₁ d hd hs hD
  specialize h₂ d hd hs hD
  rw [hq] at h₁ h₂
  by_cases htwo : e = 2
  · exact h₁ hp ho hpd ht (by simpa only [htwo, geom_sum_two] using hrep)
  exact h₂ hp ho hpd ht e (by have := Nat.even_iff.mp hev; omega) hev hmin hrep

end OMA.R_oeis_a378550_R2_H2_R2
