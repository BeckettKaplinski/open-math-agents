import OMAReductions.R_SternPrime_stern_primes_finite_R2
import Mathlib

/-!
# Short divisors and balanced products on quadratic shifts

Cut both convolution factors at the twelfth root. For the short divisors,
replace each congruence test by its complete-period mean. A partial summation
bound pays for the incomplete periods, including the logarithmic weight.
Only a local main term and a signed sum over products with both factors
above the cutoff remain.
-/

namespace OMA.R_SternPrime_stern_primes_finite_R2_H1_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section

private lemma prefix_bound (d : ℕ) (hd : 0 < d) (g : ℕ → ℝ)
    (hper : ∀ i, g (d + i) = g i) (hz : ∑ i ∈ range d, g i = 0)
    (hg : ∀ i, |g i| ≤ 1) (n : ℕ) : |∑ i ∈ range n, g i| ≤ d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : d ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [sum_range_add, hz, zero_add]
      simpa only [hper] using ih m (by omega)
    · calc
        _ ≤ ∑ i ∈ range n, |g i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => hg i
        _ ≤ d := by simpa using (show (n : ℝ) ≤ d by exact_mod_cast (by omega : n ≤ d))

private lemma weighted_bound (g w : ℕ → ℝ) (D : ℝ)
    (hp : ∀ n, |∑ i ∈ range n, g i| ≤ D) (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) (n : ℕ) :
    |∑ i ∈ range n, g i * w i| ≤ D * w 0 := by
  let S (k : ℕ) := ∑ i ∈ range k, g i
  let T (k : ℕ) := ∑ i ∈ range k, g i * w i
  have aux (k : ℕ) : |T k - S k * w k| ≤ D * (w 0 - w k) := by
    induction k with
    | zero => simp [T, S]
    | succ k ih =>
      have h := sub_nonneg.mpr (hw (Nat.le_succ k))
      have step : T (k+1) - S (k+1) * w (k+1) =
          T k - S k * w k + S (k+1) * (w k - w (k+1)) := by
        simp only [T, S, sum_range_succ]
        ring
      rw [step]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h]
      have hh : |S (k+1)| * (w k - w (k+1)) ≤ D * (w k - w (k+1)) :=
        mul_le_mul_of_nonneg_right (hp _) h
      linarith
  have h := abs_add_le (T n - S n * w n) (S n * w n)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (hw0 n)] at h
  have hs : |S n| * w n ≤ D * w n := mul_le_mul_of_nonneg_right (hp _) (hw0 n)
  change |T n| ≤ _
  linarith [aux n]

private def hit (q d i : ℕ) : ℝ := if 2 * (i + 1) ^ 2 ≡ q [MOD d] then 1 else 0

private def density (q d : ℕ) : ℝ := (∑ i ∈ range d, hit q d i) / d

private lemma discrepancy (q d : ℕ) (hd : 0 < d) (n : ℕ) :
    |∑ i ∈ range n, (hit q d i - density q d)| ≤ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine prefix_bound d hd _ ?_ ?_ ?_ n
  · intro i
    have hi : d + i + 1 ≡ i + 1 [MOD d] := by
      rw [add_assoc]
      exact Nat.add_mod_left _ _
    have he := (hi.pow 2).mul_left 2
    have iff' : 2 * (d + i + 1) ^ 2 ≡ q [MOD d] ↔ 2 * (i + 1) ^ 2 ≡ q [MOD d] :=
      ⟨fun h => he.symm.trans h, fun h => he.trans h⟩
    simp only [hit, iff']
  · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, density,
      mul_div_cancel₀ _ hd'.ne', sub_self]
  · have bounds (i : ℕ) : 0 ≤ hit q d i ∧ hit q d i ≤ 1 := by
      unfold hit
      split <;> norm_num
    have lo : 0 ≤ density q d :=
      div_nonneg (sum_nonneg fun i _ => (bounds i).1) hd'.le
    have hi : density q d ≤ 1 := by
      apply (div_le_iff₀ hd').mpr
      simpa using (sum_le_sum (s := range d) fun i _ => (bounds i).2)
    intro i
    exact abs_le.mpr ⟨by linarith [(bounds i).1], by linarith [(bounds i).2]⟩

private def cut (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

private def a (u : ℕ) := cut u (μ : ArithmeticFunction ℝ)
private def c (u : ℕ) := a u * cut u vonMangoldt

private def largePairs (u n : ℕ) : ℝ :=
  ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => u < x.1 ∧ u < x.2),
    (∑ d ∈ x.1.divisors.filter (fun d => u < d), (μ d : ℝ)) * vonMangoldt x.2

private lemma tail_eq (u n : ℕ) :
    ((↑zeta * ((μ : ArithmeticFunction ℝ) - a u)) * (vonMangoldt - cut u vonMangoldt)) n =
      largePairs u n := by
  rw [mul_apply, largePairs, sum_filter]
  refine sum_congr rfl ?_
  intro x _
  rw [coe_zeta_mul_apply, sum_filter]
  have he : ∀ d, ((μ : ArithmeticFunction ℝ) - a u) d =
      if u < d then (μ d : ℝ) else 0 := by
    intro d
    rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
    by_cases h : u < d
    · simp [a, cut, h, not_le.mpr h]
    · simp [a, cut, h, not_lt.mp h]
  simp only [he]
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  by_cases h₂ : u < x.2
  · by_cases h₁ : u < x.1
    · simp [cut, h₁, h₂, not_le.mpr h₂]
    · have hz : ∑ d ∈ x.1.divisors, (if u < d then (μ d : ℝ) else 0) = 0 := by
        apply sum_eq_zero
        intro d hd
        exact if_neg (not_lt.mpr ((Nat.divisor_le hd).trans (not_lt.mp h₁)))
      simp [hz, h₁]
  · simp [cut, h₂, not_lt.mp h₂]

private lemma identity_split (u : ℕ) :
    vonMangoldt = a u * log - ↑zeta * c u + cut u vonMangoldt +
      (↑zeta * ((μ : ArithmeticFunction ℝ) - a u)) * (vonMangoldt - cut u vonMangoldt) := by
  rw [← vonMangoldt_mul_zeta, c,
    mul_sub _ (μ : ArithmeticFunction ℝ) (a u), coe_zeta_mul_coe_moebius]
  ring

private def lengthQ (q : ℕ) := Nat.sqrt ((q - 1) / 2)

private def shift (q i : ℕ) := q - 2 * (i + 1) ^ 2

private def weight (q d i : ℕ) := Real.log ((shift q i / d : ℕ) : ℝ)

private def term (q u d i : ℕ) := a u d * weight q d i - c u d

private lemma vanishes (q u d i : ℕ) (hd : u ^ 2 < d) : term q u d i = 0 := by
  have ha : a u d = 0 := by
    have h : ¬d ≤ u := by nlinarith
    simp [a, cut, h]
  have hc : c u d = 0 := by
    rw [c, mul_apply]
    apply sum_eq_zero
    intro x hx
    have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases h : x.1 ≤ u
    · have h' : ¬x.2 ≤ u := by
        intro he
        have := Nat.mul_le_mul h he
        rw [hx', ← sq] at this
        omega
      simp [cut, h']
    · simp [a, cut, h]
  simp [term, ha, hc]

private lemma short_sum (q u i : ℕ) (hi : 2 * (i + 1) ^ 2 < q) :
    (a u * log - ↑zeta * c u) (shift q i) =
      ∑ d ∈ Icc 1 (u ^ 2), hit q d i * term q u d i := by
  let n := shift q i
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hi
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    mul_apply, Nat.sum_divisorsAntidiagonal (fun j k => a u j * log k),
    coe_zeta_mul_apply, ← sub_eq_add_neg, ← sum_sub_distrib]
  change ∑ d ∈ n.divisors, term q u d i = _
  let S := n.divisors.filter (fun d => d ≤ u ^ 2)
  have hs : S = (Icc 1 (u ^ 2)).filter (fun d => 2 * (i + 1) ^ 2 ≡ q [MOD d]) := by
    ext d
    simp only [S, mem_filter, Nat.mem_divisors, mem_Icc, Nat.modEq_iff_dvd' hi.le]
    change (d ∣ n ∧ n ≠ 0) ∧ d ≤ u ^ 2 ↔ (1 ≤ d ∧ d ≤ u ^ 2) ∧ d ∣ n
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn), h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, hn⟩, h.1.2⟩⟩
  have he : ∑ d ∈ S, term q u d i = ∑ d ∈ n.divisors, term q u d i := by
    apply sum_subset (filter_subset _ _)
    intro d hd h
    exact vanishes q u d i (lt_of_not_ge fun hle => h (mem_filter.mpr ⟨hd, hle⟩))
  rw [← he, hs, sum_filter]
  simp [hit, ite_mul]

private lemma split_bound (q u i : ℕ) (hi : 2 * (i + 1) ^ 2 < q) :
    (∑ d ∈ Icc 1 (u ^ 2), hit q d i * term q u d i) + largePairs u (shift q i) ≤
      vonMangoldt (shift q i) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (shift q i)) (identity_split u)
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, tail_eq, short_sum q u i hi] at h
  have hpos : 0 ≤ cut u vonMangoldt (shift q i) := by
    simp only [cut, coe_mk]
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  linarith

private lemma log_nat_nonneg (k : ℕ) : 0 ≤ Real.log k := by
  by_cases hk : k = 0
  · simp [hk]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

private lemma weight_anti (q d : ℕ) : Antitone (weight q d) := by
  intro i j hij
  have he : shift q j / d ≤ shift q i / d := by
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_left
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.succ_le_succ hij) 2)
  by_cases h : shift q j / d = 0
  · simpa [weight, h] using log_nat_nonneg (shift q i / d)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast he)

/-- Complete-period prediction for one modulus, with a boundary allowance. -/
private def lowerTerm (q u d : ℕ) : ℝ :=
  density q d * (∑ i ∈ range (lengthQ q), term q u d i) -
    (|a u d| * (d * weight q d 0) + |c u d| * d)

private lemma lowerTerm_le (q u d : ℕ) (hd : 0 < d) :
    lowerTerm q u d ≤ ∑ i ∈ range (lengthQ q), hit q d i * term q u d i := by
  let g (i : ℕ) := hit q d i - density q d
  let N := lengthQ q
  have hp : ∀ n, |∑ i ∈ range n, g i| ≤ d := discrepancy q d hd
  have hw := weighted_bound g (weight q d) d hp (weight_anti q d)
    (fun _ => log_nat_nonneg _) N
  have ha := mul_le_mul_of_nonneg_left hw (abs_nonneg (a u d))
  have hc := mul_le_mul_of_nonneg_left (hp N) (abs_nonneg (c u d))
  rw [← abs_mul] at ha hc
  have he :
      (∑ i ∈ range N, hit q d i * term q u d i) -
        density q d * (∑ i ∈ range N, term q u d i) =
      a u d * (∑ i ∈ range N, g i * weight q d i) - c u d * ∑ i ∈ range N, g i := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold term g
    ring
  unfold lowerTerm
  dsimp only [N] at *
  linarith [(abs_le.mp ha).1, (abs_le.mp hc).2]

private lemma shift_range (q i : ℕ) (hi : i ∈ range (lengthQ q)) :
    2 * (i + 1) ^ 2 < q := by
  have h := Nat.le_sqrt.mp (show i+1 ≤ Nat.sqrt ((q - 1) / 2) from mem_range.mp hi)
  rw [← sq] at h
  have : 0 < (i+1)^2 := by positivity
  omega

private lemma shift_sum_le (q : ℕ) :
    (∑ i ∈ range (lengthQ q), vonMangoldt (shift q i)) ≤
      ∑ b ∈ (Icc 1 q).filter (fun b => 2 * b ^ 2 < q), vonMangoldt (q - 2 * b ^ 2) := by
  let S := (range (lengthQ q)).image (fun i => i + 1)
  have hs : S ⊆ (Icc 1 q).filter (fun b => 2 * b ^ 2 < q) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    have h := shift_range q i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by nlinarith⟩, h⟩
  refine le_trans (b := ∑ b ∈ S, vonMangoldt (q - 2 * b ^ 2)) ?_
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg))
  unfold S
  rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)]
  exact le_rfl

/-- The short-divisor prediction at the complete quadratic root densities,
after charging the explicit boundary errors. -/
def H1 : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime →
    let u := Nat.nthRoot 12 q
    2 * (Real.sqrt q / Real.log q) ≤ ∑ d ∈ Icc 1 (u ^ 2), lowerTerm q u d

/-- One-sided cancellation for the remaining large factor pairs.
Both coordinates of each pair exceed the twelfth root of the input. -/
def H2 : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime →
    -(Real.sqrt q / Real.log q) ≤
      ∑ i ∈ range (lengthQ q), largePairs (Nat.nthRoot 12 q) (shift q i)

theorem main : H1 → H2 → OMA.R_SternPrime_stern_primes_finite_R2.H1 := by
  intro hlocal hpairs
  filter_upwards [hlocal, hpairs] with q hq hpair
  intro hprime
  let u := Nat.nthRoot 12 q
  have hshort : 2 * (Real.sqrt q / Real.log q) ≤
      ∑ i ∈ range (lengthQ q), ∑ d ∈ Icc 1 (u ^ 2), hit q d i * term q u d i := by
    rw [sum_comm]
    exact (hq hprime).trans (sum_le_sum fun d hd => lowerTerm_le q u d (mem_Icc.mp hd).1)
  have hs := sum_le_sum (s := range (lengthQ q)) fun i hi =>
    split_bound q u i (shift_range q i hi)
  rw [sum_add_distrib] at hs
  refine le_trans ?_ (shift_sum_le q)
  have ht := add_le_add hshort (hpair hprime)
  exact le_trans (by linarith) (ht.trans hs)

end

end OMA.R_SternPrime_stern_primes_finite_R2_H1_R1
