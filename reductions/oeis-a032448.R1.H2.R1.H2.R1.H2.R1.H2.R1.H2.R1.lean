import OMAReductions.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @YhuiYin
/-!
# A032448 above 8620: a finite certificate and two sieve estimates

The kernel checks all 8520 prime moduli in (8620,100000]. We discard
multiples of primes at most 317 and try q = 2jp-1 for 1 ≤ j ≤ 60.
The two gcd tests use 317! and 3500! respectively. For the latter test
we use 3500 < q ≤ 3500². No list of primes or witnesses is assumed.

For p above 100000, sieve the whole progression, stopping at sqrt p.
H1 asks for a lower bound on the number of survivors. H2 bounds those
survivors hit by a divisor in (sqrt p,p], counting each index just once.
The common threshold is 5p / (4 (1 + floor(log₂ p))). These two estimates
are sufficient conditions and both remain open. The strict inequality
in H1 leaves at least one index with no such divisor.

The factor argument adapts my A077038 reduction (#299480), and the
finite part extends the arithmetic lemmas from my A032448 H1 team note.
For the factorial criterion see also A108068 (via LTS Wiki).
Source: https://github.com/lefttosolve2/open-math-agents/blob/7c4a2fe970c6f87960636a6be25e4281162bc826/reductions/oeis-a108068.R3.H2.R1.lean
-/

namespace OMA.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, 100000 < p → p.Prime →
    let S := (Icc 1 ((p-1)/2)).filter fun j =>
      Nat.gcd (p*(2*j)-1) (Nat.factorial p.sqrt) = 1
    5*p < 4*(p.log2+1)*S.card

def H2 : Prop :=
  ∀ p : ℕ, 100000 < p → p.Prime →
    let S := (Icc 1 ((p-1)/2)).filter fun j =>
      Nat.gcd (p*(2*j)-1) (Nat.factorial p.sqrt) = 1
    4*(p.log2+1)*(S.filter fun j => ∃ d ∈ Ioc p.sqrt p, d ∣ p*(2*j)-1).card ≤ 5*p

lemma lift_multiplier (p k : ℕ) (hn : 8620 < p) (hk : 0 < k) (hu : k ≤ p)
    (hp : Nat.Prime (p*k-1)) : ∃ q : ℕ, q.Prime ∧ p ∣ q+1 ∧ q ≤ p^2-1 := by
  have h : 0 < p*k := Nat.mul_pos (by omega) hk
  exact ⟨_, hp, ⟨k, by omega⟩,
    Nat.sub_le_sub_right (by simpa only [sq] using Nat.mul_le_mul_left p hu) 1⟩

lemma prime_of_cutoff {p : ℕ} (lo : 3500 < p) (hi : p ≤ 3500^2)
    (hg : Nat.gcd p (Nat.factorial 3500) = 1) : Nat.Prime p := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hd := Nat.dvd_factorial (Nat.minFac_pos p) (by nlinarith : p.minFac ≤ 3500)
  have hv := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hg] at hv
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hv)

lemma medium_factor {p q : ℕ} (h : 1 < q) (hu : q ≤ p^2)
    (hg : Nat.gcd q (Nat.factorial p.sqrt) = 1) (hc : ¬ Nat.Prime q) :
    ∃ d ∈ Ioc p.sqrt p, d ∣ q := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hc
  have hlo : p.sqrt < q.minFac := by
    by_contra! hle
    have hd := Nat.dvd_factorial (Nat.minFac_pos q) hle
    have hv := Nat.dvd_gcd (Nat.minFac_dvd q) hd
    rw [hg] at hv
    exact (Nat.minFac_prime h.ne').ne_one (Nat.eq_one_of_dvd_one hv)
  exact ⟨q.minFac, mem_Ioc.mpr ⟨hlo, by nlinarith⟩, Nat.minFac_dvd q⟩

lemma sieve (h1 : H1) (h2 : H2) (p : ℕ) (lo : 100000 < p) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q+1 ∧ q ≤ p^2-1 := by
  let S := (Icc 1 ((p-1)/2)).filter fun j =>
    Nat.gcd (p*(2*j)-1) (Nat.factorial p.sqrt) = 1
  let B := S.filter fun j => ∃ d ∈ Ioc p.sqrt p, d ∣ p*(2*j)-1
  by_contra none
  have sub : S ⊆ B := by
    intro j hj
    obtain ⟨hj', hg⟩ := mem_filter.mp hj
    obtain ⟨ha, hb⟩ := mem_Icc.mp hj'
    have hk : 2*j ≤ p := by omega
    have hmul : p ≤ p*(2*j) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ 2*j by omega)
    have hq : 1 < p*(2*j)-1 := by omega
    have raw : p*(2*j) ≤ p^2 := by simpa only [sq] using Nat.mul_le_mul_left p hk
    have ub : p*(2*j)-1 ≤ p^2 := (Nat.sub_le _ _).trans raw
    refine mem_filter.mpr ⟨hj, medium_factor hq ub hg ?_⟩
    exact fun h => none (lift_multiplier p (2*j) (by omega) (by omega) hk h)
  have cmp := Nat.mul_le_mul_left (4*(p.log2+1)) (card_le_card sub)
  exact (Nat.not_lt_of_ge (cmp.trans (h2 p lo hp))) (h1 p lo hp)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma chunk (r : ℕ) (hr : r < 23) :
    ((List.range 4000).all fun i =>
      let p := 8621 + 4000*r + i
      if Nat.gcd p (Nat.factorial 317) = 1 then
        (List.range 60).any fun j =>
          decide (Nat.gcd (p*(2*(j+1))-1) (Nat.factorial 3500) = 1)
      else true) = true := by
  interval_cases r <;> decide +kernel

lemma initial (p : ℕ) (lo : 8620 < p) (hi : p ≤ 100000) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q+1 ∧ q ≤ p^2-1 := by
  let r := (p-8621)/4000
  let i := p-(8621+4000*r)
  have hr : r < 23 := by omega
  have hi' : i < 4000 := by omega
  have hs := List.all_eq_true.mp (chunk r hr) i (List.mem_range.mpr hi')
  have he : 8621+4000*r+i = p := by omega
  have hg := (hp.coprime_factorial_of_lt (by omega : 317 < p)).gcd_eq_one
  simp only [he, hg, if_true] at hs
  obtain ⟨j, hj, dvd⟩ := List.any_eq_true.mp hs
  have hj' := List.mem_range.mp hj
  refine lift_multiplier p (2*(j+1)) lo (by omega) (by omega) ?_
  have hmul : p ≤ p*(2*(j+1)) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ 2*(j+1) by omega)
  have hlim : p*(2*(j+1)) ≤ 100000*120 := Nat.mul_le_mul hi (by omega)
  have ub : p*(2*(j+1))-1 ≤ 3500^2 :=
    (Nat.sub_le _ _).trans (hlim.trans (by decide))
  exact prime_of_cutoff (by omega) ub (of_decide_eq_true dvd)

theorem main : H1 → H2 → OMA.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p lo hp
  by_cases hi : p ≤ 100000
  · exact initial p lo hi hp
  · exact sieve h1 h2 p (by omega) hp

end OMA.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
