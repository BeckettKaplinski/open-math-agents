import OMAReductions.R_oeis_a054906_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a054906.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a054906.R1.H2.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ n : ℕ, 602 < n → n ≤ 1204 → aSigma n = aPrime n

/-! For each `n` in `603..1204`, a kernel check finds the least prime `p` with `p + 2n` prime
(at most 79) and verifies `σ(x + 2n) ≠ σ(x) + 2n` for every `0 < x < p`. `σ` is computed by
trial division over the primes up to 47 (`sg`), proved equal to `ArithmeticFunction.sigma 1`
below `53 ^ 2`, using multiplicativity of `σ` and `σ(p^(k+1)) = 1 + p σ(p^k)`. Primality is read
off from `σ m = m + 1`. Example: `n = 603` gives `p = 7` (`7` and `1213` prime). -/

namespace A054906Long

open ArithmeticFunction

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `σ (p ^ k)`. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((strip p f (m / p)).1, 1 + p * (strip p f (m / p)).2)
    else (m, 1)

/-- `σ` by trial division over a list of primes. -/
def sg : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else m + 1
  | p :: ps, m => (strip p 12 m).2 * sg ps (strip p 12 m).1

def P47 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

lemma P47_prime : ∀ p ∈ P47, p.Prime := by decide

lemma P47_cover : ∀ q, q < 53 → q.Prime → q ∈ P47 := by decide

lemma sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = 1 + p * sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  rw [h, show sigma 1 1 = 1 from isMultiplicative_sigma.map_one]; ring

lemma strip_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (strip p f m).1 ∧ (strip p f m).2 = sigma 1 (p ^ k) ∧
      ¬ p ∣ (strip p f m).1 ∧ 0 < (strip p f m).1
  | 0, m, hm, hlt => by simp at hlt; omega
  | f + 1, m, hm, hlt => by
    by_cases hd : m % p = 0
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have h2 := hp.two_le
      have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hmeq : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have h3 : 2 * (m / p) ≤ m := by
        calc 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ h2
          _ = m := Nat.mul_div_cancel' hdvd
      have hlt' : m / p < 2 ^ f := by rw [pow_succ] at hlt; omega
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp f (m / p) hq hlt'
      simp only [strip, if_pos hd]
      generalize strip p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2, sigma_pow_succ hp]
    · simp only [strip, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

lemma sg_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 2809 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 53 ≤ q) → sg L m = sigma 1 m
  | [], m, _, hm, hlt, hcov => by
    simp only [sg]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h53 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (sigma_prime hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp 12 m hm (by norm_num; omega)
    simp only [sg]
    generalize strip p 12 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := sg_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2]
    conv_rhs => rw [hk1]
    exact (isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma sgP_eq {m : ℕ} (hm : 0 < m) (hlt : m < 2809) : sg P47 m = sigma 1 m :=
  sg_spec P47 m P47_prime hm hlt fun q hq _ => by
    by_cases h : q < 53
    · exact Or.inl (P47_cover q h hq)
    · exact Or.inr (by omega)

lemma prime_of_sigma {m : ℕ} (hm : 2 ≤ m) (h : sigma 1 m = m + 1) : m.Prime := by
  rw [← Nat.sum_properDivisors_eq_one_iff_prime]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

/-- The check for one `n` and candidate `p`. -/
def ok (n p : ℕ) : Bool :=
  decide (2 ≤ p) && sg P47 p == p + 1 && sg P47 (p + 2 * n) == p + 2 * n + 1 &&
    (List.range p).all (fun x => x == 0 || sg P47 (x + 2 * n) != sg P47 x + 2 * n)

def chunk (a len : ℕ) : Bool :=
  (List.range' a len).all (fun n => (List.range 80).any (fun p => ok n p))

set_option maxRecDepth 100000 in
lemma chunk_all : chunk 603 602 = true := by decide +kernel

lemma sInf_eq {S : Set ℕ} {p : ℕ} (hp : p ∈ S) (hlt : ∀ x < p, x ∉ S) : sInf S = p :=
  le_antisymm (Nat.sInf_le hp) (Nat.le_of_not_lt fun h => hlt _ h (Nat.sInf_mem ⟨p, hp⟩))

lemma main_n (n : ℕ) (hlo : 602 < n) (hhi : n ≤ 1204) :
    OMA.S_oeis_a054906.aSigma n = OMA.S_oeis_a054906.aPrime n := by
  have hc := List.all_eq_true.mp chunk_all n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  obtain ⟨p, hpr, hok⟩ := List.any_eq_true.mp hc
  have hp80 : p < 80 := List.mem_range.mp hpr
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨h2, hsp⟩, hsq⟩, hall⟩ := hok
  rw [sgP_eq (by omega) (by omega)] at hsp
  rw [sgP_eq (by omega) (by omega)] at hsq
  have hP : p.Prime := prime_of_sigma h2 hsp
  have hQ : (p + 2 * n).Prime := prime_of_sigma (by omega) hsq
  have hx : ∀ x, 0 < x → x < p → sigma 1 (x + 2 * n) ≠ sigma 1 x + 2 * n := by
    intro x hx0 hxp
    have h := (hall x hxp).resolve_left (by omega)
    rwa [sgP_eq (by omega) (by omega), sgP_eq (by omega) (by omega)] at h
  have e1 : OMA.S_oeis_a054906.aSigma n = p := by
    unfold OMA.S_oeis_a054906.aSigma
    refine sInf_eq ⟨by omega, by rw [hsq, hsp]; ring⟩ ?_
    rintro x hxp ⟨hx0, hxe⟩
    exact hx x hx0 hxp hxe
  have e2 : OMA.S_oeis_a054906.aPrime n = p := by
    unfold OMA.S_oeis_a054906.aPrime
    refine sInf_eq ⟨hP, hQ⟩ ?_
    rintro x hxp ⟨hx1, hx2⟩
    exact hx x hx1.pos hxp (by rw [sigma_prime hx1, sigma_prime hx2]; ring)
  rw [e1, e2]

end A054906Long

theorem OMA.solution : OMA.R_oeis_a054906_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun n hlo hhi => A054906Long.main_n n hlo hhi
