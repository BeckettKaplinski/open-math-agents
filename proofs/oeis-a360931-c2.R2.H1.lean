import OMAReductions.R_oeis_a360931_c2_R2

-- Step oeis-a360931-c2.R2.H1: hypothesis H1 of reduction oeis-a360931-c2.R2
-- Credit: @PythonProgrammer77

/-!
# A dyadic prime count with an unbounded additive margin

We use Erdős's proof of Bertrand's postulate, retaining each prime in (n,2n].
The product estimate below adapts the proof of
`centralBinom_le_of_no_bertrand_prime` in Mathlib.NumberTheory.Bertrand
(Patrick Stevens and Bolton Bailey, copyright (c) 2020 Patrick Stevens,
Apache 2.0). The remaining estimates compare natural powers of two.
-/

namespace DyadicMargin

open Nat Finset

def interval (n : ℕ) := (Ioc n (2 * n)).filter Nat.Prime

lemma upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) *
      (2 * n) ^ (interval n).card := by
  let S := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hpos : 1 ≤ 2 * n := by omega
  have bound (p : ℕ) : f p ≤ 2 * n := pow_factorization_choose_le hpos
  have hdis : Disjoint S (interval n) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hs := mem_range.mp (mem_filter.mp hp).1
    have ht := mem_Ioc.mp (mem_filter.mp hq).1
    omega
  have decomp : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ interval n, f p := by
    rw [← prod_union hdis]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      simp only [S, interval, mem_union, mem_filter, mem_range, mem_Ioc] at hp ⊢
      omega
    intro p hp hnot
    simp only [S, interval, mem_union, mem_filter, mem_range, mem_Ioc] at hp hnot
    by_cases hprime : p.Prime
    · have hm : p ≤ n := by grind
      have hl : 2 * n < 3 * p := by grind
      unfold f
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hm hl, pow_zero]
    · unfold f
      rw [factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  rw [decomp, ← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
  · refine (prod_le_prod' fun p _ => bound p).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ hpos
    have hc : (Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by simp
    refine (card_le_card ?_).trans hc.le
    intro p hp
    obtain ⟨hpS, hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.one_lt.le, hle⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hpS, hgt⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hpS).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hgt))
    · exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun _ hp _ => (mem_filter.mp hp).2.one_lt.le)
  · exact (prod_le_prod' (s := interval n) (fun p _ => bound p)).trans (prod_const _).le

lemma bit_count {n : ℕ} (hn : 4 ≤ n) :
    2 * n < (Nat.log 2 n + 2) * (sqrt (2 * n) + (interval n).card + 1) +
      2 * (2 * n / 3) := by
  let L := Nat.log 2 n + 2
  have hx : 2 * n ≤ 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
    unfold L
    rw [pow_succ]
    omega
  have hy : n ≤ 2 ^ L := by omega
  have htop : (2 : ℕ) ^ (2 * n) <
      2 ^ (L * (sqrt (2 * n) + (interval n).card + 1) + 2 * (2 * n / 3)) := by
    calc
      _ = 4 ^ n := by norm_num [pow_mul]
      _ < n * n.centralBinom := four_pow_lt_mul_centralBinom n (by omega)
      _ ≤ 2 ^ L * (((2 ^ L) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) *
          (2 ^ L) ^ (interval n).card) := by
            refine Nat.mul_le_mul hy ((upper (show 2 < n by omega)).trans ?_)
            gcongr
      _ = _ := by
            conv_rhs => rw [pow_add, pow_mul, pow_mul, pow_add _ _ 1, pow_one,
              pow_add _ (sqrt (2 * n)) (interval n).card]
            ring
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp htop

lemma exponential_gap (m : ℕ) (hm : 32 ≤ m) :
    (32 * (m + 2)) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith [Nat.mul_le_mul_right m hm]

/-- The small primes and any prescribed additive margin use at most n/8
of the binary exponent budget. -/
lemma small_cost {n b : ℕ} (hn : 2 ^ 32 ≤ n) (hb : (b + 1) ^ 2 ≤ n) :
    8 * ((Nat.log 2 n + 2) * (sqrt (2 * n) + b + 1)) ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn
  have h : 32 * (Nat.log 2 n + 2) ≤ sqrt (2 * n) := by
    apply Nat.le_sqrt'.mpr
    exact (exponential_gap _ hlog).trans ((Nat.pow_log_le_self 2 hn0).trans (by omega))
  have h' : b + 1 ≤ sqrt (2 * n) := Nat.le_sqrt'.mpr (by omega)
  have ha := Nat.mul_le_mul h
    (show sqrt (2 * n) + b + 1 ≤ 2 * sqrt (2 * n) by omega)
  nlinarith only [ha, Nat.sqrt_le' (2 * n)]

lemma quotient_cost (n : ℕ) :
    2 * ((Nat.log 2 n + 2) * (n / (4 * (Nat.log 2 n + 1)))) ≤ n := by
  have h : 2 * (Nat.log 2 n + 2) ≤ 4 * (Nat.log 2 n + 1) := by omega
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le n _)

end DyadicMargin

open DyadicMargin

theorem OMA.solution : OMA.R_oeis_a360931_c2_R2.H1 := by
  intro b
  refine ⟨max (2 ^ 32) ((b + 1) ^ 2), ?_⟩
  intro n hn
  obtain ⟨hn, hb⟩ := max_le_iff.mp hn
  change n / (4 * (Nat.log 2 n + 1)) + b ≤ (interval n).card
  by_contra! h
  have hc := bit_count (show 4 ≤ n by omega)
  have hp := Nat.mul_le_mul_left (Nat.log 2 n + 2) h.le
  have he := small_cost hn hb
  have hq := quotient_cost n
  have hd : 3 * (2 * n / 3) ≤ 2 * n := by omega
  linarith only [hc, hp, he, hq, hd]
