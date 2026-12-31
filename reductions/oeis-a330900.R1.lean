import OMAStatements.S_oeis_a330900

-- Reduction oeis-a330900.R1
-- Credit: @al5ar8

/-!
# A330900 via two odd-input counts and halving

Source: Amiram Eldar, https://oeis.org/A330900, counting Joseph L. Pe's
https://oeis.org/A066038. Statement formalized by Sudharsan Rajendiran.
F. Luca and D. Moodley, Archivum Mathematicum 56 (2020), 49–64,
https://doi.org/10.5817/AM2020-1-49, §3.3, Conjecture 2 and the table on
p. 63. The table uses B′, which omits prime powers as required here.

Write β(m) for the sum of the distinct prime divisors and c = exp(γ)/2.
The two questions concern different primality tests on odd integers.
H1 uses β(m) with at least two distinct divisors at the original cutoffs.
H2 uses β(m)+2 on odd m > 1 up to ⌊x/2⌋ and compares its count S(⌊x/2⌋)
with c times the number of primes in (⌊x/2⌋,x]. H2 includes odd prime
powers as possible inputs. Excluding them here would lose valid terms
such as 18 = 2·9. Including m = 1 would incorrectly admit powers of two.

For E(x) the number of eligible even integers through x we prove exactly
  E(x) = E(⌊x/2⌋) + S(⌊x/2⌋).
Doubling an even input preserves the set of divisors that are prime.
Doubling an odd input adds just 2. This accounts for every positive
power of two multiplying an odd input with no multiplicity in β.

To sum the halving increments we prove a general transfer lemma. If the
increments of f and a nonnegative increasing divergent g are equivalent,
then for every ε > 0 there is a constant C with |f(x)−g(x)| ≤ ε g(x)+C
for every natural x. The error at scales above a fixed threshold telescopes.
The smaller scales cost one bounded remainder. Thus H2 transfers to E
with g = cπ directly, without an interchange of limits, a uniform error
rate, or an appeal to the prime number theorem. H1 then supplies the other
half. The hypotheses are separate sufficient estimates. Neither is proved here.
-/

namespace OMA.R_oeis_a330900_R1

open Finset Filter Asymptotics OMA.S_oeis_a330900

/-- The contribution of odd inputs at decimal cutoffs. -/
def H1 : Prop :=
  IsEquivalent atTop
    (fun n : ℕ => (((Icc 1 (10 ^ n)).filter
      (fun m : ℕ => IsA066038 m ∧ Odd m)).card : ℝ))
    (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / 2 * (Nat.primeCounting (10 ^ n) : ℝ))

/-- A shifted prime sum on odd inputs, compared to a single interval of primes. -/
def H2 : Prop :=
  IsEquivalent atTop
    (fun x : ℕ => (((Icc 1 (x / 2)).filter
      (fun m : ℕ => Odd m ∧ 1 < m ∧ (2 + ∑ p ∈ m.primeFactors, p).Prime)).card : ℝ))
    (fun x : ℕ => Real.exp Real.eulerMascheroniConstant / 2 *
      ((Nat.primeCounting x : ℝ) - Nat.primeCounting (x / 2)))

lemma double_support {m : ℕ} (hm : 0 < m) :
    (2 * m).primeFactors = insert 2 m.primeFactors := by
  rw [Nat.primeFactors_mul (by decide) hm.ne', Nat.prime_two.primeFactors]
  simp

lemma double_even {m : ℕ} (hm : 0 < m) (he : Even m) :
    IsA066038 (2 * m) ↔ IsA066038 m := by
  have hmem := Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp he) hm.ne'
  unfold IsA066038
  rw [double_support hm, insert_eq_of_mem hmem]

lemma double_odd {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    IsA066038 (2 * m) ↔ 1 < m ∧ (2 + ∑ p ∈ m.primeFactors, p).Prime := by
  have hn : 2 ∉ m.primeFactors := by
    intro h
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  unfold IsA066038
  rw [double_support hm, card_insert_of_notMem hn, sum_insert hn]
  have h : 0 < m.primeFactors.card ↔ 1 < m := card_pos.trans Nat.nonempty_primeFactors
  exact and_congr (by omega) Iff.rfl

/-- Partitioning a filtered count by parity preserves the endpoints. -/
lemma parity_split (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter P).card =
      (s.filter (fun m => P m ∧ Odd m)).card +
      (s.filter (fun m => P m ∧ Even m)).card := by
  simpa only [filter_filter, Nat.not_odd_iff_even] using
    (card_filter_add_card_filter_not (s := s.filter P) (p := Odd)).symm

lemma count_doubles (x : ℕ) :
    ((Icc 1 x).filter (fun m => IsA066038 m ∧ Even m)).card =
    ((Icc 1 (x / 2)).filter (fun m => IsA066038 (2 * m))).card := by
  symm
  apply card_bij (fun m _ => 2 * m)
  · intro m hm
    simp only [mem_filter, mem_Icc] at *
    exact ⟨⟨by omega, by omega⟩, hm.2, even_two_mul _⟩
  · intro m _ n _ he
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at *
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hn.2.2
    subst n
    exact ⟨m, ⟨⟨by omega, by omega⟩, hn.2.1⟩, rfl⟩

/-- Every doubling of an even integer leaves its support unchanged. Only
doubling an odd integer can introduce a new prime into the sum. -/
lemma even_recurrence (x : ℕ) :
    ((Icc 1 x).filter (fun m => IsA066038 m ∧ Even m)).card =
    ((Icc 1 (x / 2)).filter (fun m => Odd m ∧ 1 < m ∧
      (2 + ∑ p ∈ m.primeFactors, p).Prime)).card +
    ((Icc 1 (x / 2)).filter (fun m => IsA066038 m ∧ Even m)).card := by
  rw [count_doubles, parity_split]
  congr 1
  · apply congrArg Finset.card
    apply filter_congr
    intro m hm
    have h := (mem_Icc.mp hm).1
    exact ⟨fun ⟨a, o⟩ => ⟨o, (double_odd h o).mp a⟩,
           fun ⟨o, a⟩ => ⟨(double_odd h o).mpr a, o⟩⟩
  · apply congrArg Finset.card
    apply filter_congr
    intro m hm
    have h := (mem_Icc.mp hm).1
    exact ⟨fun ⟨a, e⟩ => ⟨(double_even h e).mp a, e⟩,
           fun ⟨a, e⟩ => ⟨(double_even h e).mpr a, e⟩⟩

/-- A single constant covers all the small arguments at which the increment
estimate is not available. The remaining error telescopes along halving. -/
lemma halving_bound {f g : ℕ → ℝ} (hg : Monotone g) (hp : ∀ x, 0 ≤ g x)
    (h : IsEquivalent atTop (fun x => f x - f (x / 2)) (fun x => g x - g (x / 2)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x, |f x - g x| ≤ ε * g x + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.isLittleO.def he)
  let C := ∑ i ∈ range (N + 1), |f i - g i|
  refine ⟨C, fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ N
    · have hC : |f x - g x| ≤ C :=
        single_le_sum (f := fun i => |f i - g i|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr (by omega : x < N + 1))
      exact hC.trans (le_add_of_nonneg_left (mul_nonneg he.le (hp x)))
    · have hinc := hN x (by omega)
      have hpos : 0 ≤ g x - g (x / 2) := sub_nonneg.mpr (hg (Nat.div_le_self x 2))
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hpos] at hinc
      have hsmall := ih (x / 2) (Nat.div_lt_self (by omega) (by decide))
      calc
        |f x - g x| =
            |((f x - f (x / 2)) - (g x - g (x / 2))) + (f (x / 2) - g (x / 2))| := by
              congr 1
              ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ ε * (g x - g (x / 2)) + (ε * g (x / 2) + C) :=
          add_le_add hinc hsmall
        _ = ε * g x + C := by ring

/-- Equivalence of the halving increments implies equivalence of the totals.
The comparison function only needs monotonicity, nonnegativity and divergence. -/
lemma halving_transfer {f g : ℕ → ℝ} (hg : Monotone g) (hp : ∀ x, 0 ≤ g x)
    (hdiv : Tendsto g atTop atTop)
    (h : IsEquivalent atTop (fun x => f x - f (x / 2)) (fun x => g x - g (x / 2))) :
    IsEquivalent atTop f g := by
  apply isLittleO_iff.mpr
  intro ε he
  have he' : 0 < ε / 2 := half_pos he
  obtain ⟨C, hC⟩ := halving_bound hg hp h he'
  filter_upwards [hdiv.eventually (eventually_ge_atTop (C / (ε / 2)))] with x hx
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hp x)]
  have hc := (div_le_iff₀ he').mp hx
  exact (hC x).trans (by linarith)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330900.main := by
  intro h₁ h₂
  let c := Real.exp Real.eulerMascheroniConstant / 2
  let g := fun x : ℕ => c * (Nat.primeCounting x : ℝ)
  let E := fun x : ℕ =>
    (((Icc 1 x).filter (fun m => IsA066038 m ∧ Even m)).card : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hg : Monotone g := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.monotone_primeCounting hxy)) hc.le
  have hp : ∀ x, 0 ≤ g x := fun _ => mul_nonneg hc.le (Nat.cast_nonneg _)
  have hdiv : Tendsto g atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  have hΔ : IsEquivalent atTop (fun x => E x - E (x / 2)) (fun x => g x - g (x / 2)) := by
    unfold H2 at h₂
    refine (h₂.congr_left ?_).congr_right ?_
    · filter_upwards with x
      dsimp only [E]
      rw [even_recurrence x, Nat.cast_add, add_sub_cancel_right]
    · filter_upwards with x
      exact mul_sub _ _ _
  have he := (halving_transfer hg hp hdiv hΔ).comp_tendsto
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 10 by decide))
  have hpos : 0 ≤ (fun n : ℕ => g (10 ^ n)) := fun _ => hp _
  unfold H1 at h₁
  have hs := IsEquivalent.add_add_of_nonneg hpos hpos h₁ he
  refine (hs.congr_left ?_).congr_right ?_
  · filter_upwards with n
    simp only [Pi.add_apply, Function.comp_apply, E, a, parity_split (Icc 1 (10 ^ n)) IsA066038,
      Nat.cast_add]
  · filter_upwards with n
    simp only [Pi.add_apply, g, c]
    ring

end OMA.R_oeis_a330900_R1
