import OMAStatements.S_oeis_a254669

/-!
# A254669 and the first appearance of primes in the Yellowstone permutation
Credit: @ksepehr with Codex
Source: https://oeis.org/A254669 and https://oeis.org/A098550

We prove Vladimir Shevelev's limit. In fact every sufficiently large prime p
first divides a term at the value 2p, and the prime itself occurs two positions
later (Yellow.eventual_normality). The position of 2p divided by p tends to 2
(Yellow.entry_limit). No conjecture on the order of the primes is assumed.

## Proof guide

Write U for a prefix of length N ≤ 4p before any multiple of p occurs.
With w a large power of log log p, Yellow.concentration bounds the number
of holes in [1,N] by 3⌊p/w^5⌋. The estimates explicitly specify the required
inequalities in Scale. Their eventual validity is proved in scale_eventually.

At a step, the term two places back is the anchor and the previous term is
the mask. Compare numbers whose difference is a unit at every prime ≤ w^300.
This symmetric relation has uniform row counts up to a period error. The
greedy rule usually forces almost every such neighbor of the mask below
the output to be already used. To see this, round the time and output on a
mesh and retain the small prime divisors of the mask. If many holes remain,
deleting the multiples of all large primes of the corresponding anchors
costs very little. The two sets now have disjoint large prime supports.
The harmonic product estimate product_bound makes the anchor set tiny.
A separate overlap argument big_outputs bounds the number of large terms.

Compare the row counts in time order and value order. Every charge in time
order corresponds to a different used pair in value order (paid_le).
It follows that very few related pairs have the lower value missing and
the higher one used. Common neighbors from the Chinese remainder theorem
make a gap between a typical hole and a typical higher used value impossible.
This gives concentration. Finally the forced band at the first entry of p
locates that entry. The prevalence of even anchors fills the lower evens.

For background see Applegate, Havermann, Selcoe, Shevelev, Sloane and
Zumkeller, The Yellowstone Permutation, JIS 18 (2015), arXiv:1501.01669,
and T. Haver's work on bounds for entries and large terms, in particular
Zenodo 10.5281/zenodo.23557280, 10.5281/zenodo.23558450 and
10.5281/zenodo.23604970. We include the arguments for all bounds needed
here. Credit for the earlier Lean permutation and finite counting lemmas
is given at their declarations.
-/

/- Parameters for the finite estimates -/
namespace Yellow
structure Scale (p w : ℕ) : Prop where
  big : 100000000 ≤ w
  pp : 10 ≤ p
  log_high : (w:ℝ)^5000 ≤ Real.log p
  log_low : (Real.log (Real.log p))^200 ≤ w
  log_gap : 10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)
  log_small : (Real.log p)^10 ≤ p
  w_small : w^5000 ≤ p

namespace Scale
variable {p w : ℕ} (s : Scale p w)
include s
theorem wp : 0 < w := by have := s.big; omega
theorem pn : 0 < p := by have := s.pp; omega
theorem w1 : 1 < (w:ℝ) := by exact_mod_cast (show 1 < w by have := s.big; omega)
theorem p1 : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by have := s.pp; omega)
theorem wr : (100000000:ℝ) ≤ w := by exact_mod_cast s.big
theorem pr : (10:ℝ) ≤ p := by exact_mod_cast s.pp
theorem lp : 1 < Real.log p :=
  lt_of_lt_of_le (one_lt_pow₀ s.w1 (by decide : (5000:ℕ) ≠ 0)) s.log_high
end Scale
end Yellow

/- Permutation theorem in reverse order -/
namespace Yellow

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/statements/oeis-a251716.lean#L20-L30 (via LTS Wiki)
/-- Next term, given the list of previous terms in reverse order (head = latest). -/
noncomputable def step (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1
  else sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ Nat.Coprime x (l.getD 0 0) ∧ ¬ Nat.Coprime x (l.getD 1 0)}

/-- The first k terms of A098550, latest first. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | k + 1 => step (build k) :: build k

/-- A098550 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).getD 0 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L6-L9 (via LTS Wiki)
theorem length_build (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L11-L11 (via LTS Wiki)
theorem a_succ (n : ℕ) : a (n + 1) = step (build n) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L13-L26 (via LTS Wiki)
theorem mem_build {x n : ℕ} :
    x ∈ build n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [build, List.mem_cons, ih, ← a_succ]
    constructor
    · rintro (rfl | ⟨i, hi, hn, rfl⟩)
      · exact ⟨n + 1, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hn, he⟩
      by_cases h : i = n + 1
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, hi, by omega, he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L28-L29 (via LTS Wiki)
def eligible (n x : ℕ) : Prop :=
  0 < x ∧ x ∉ build (n + 2) ∧ Nat.Coprime x (a (n + 2)) ∧ ¬ Nat.Coprime x (a (n + 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L31-L34 (via LTS Wiki)
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 3) = sInf {x | eligible n x} := by
  rw [a_succ, step, length_build, if_neg (by omega)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L36-L39 (via LTS Wiki)
theorem first_terms : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 := by
  have h (n : ℕ) (hn : n < 3) : a (n + 1) = n + 1 := by
    rw [a_succ, step, length_build, if_pos hn]
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L41-L60 (via LTS Wiki)
theorem eligible_exists {n : ℕ} (hp : 1 < a (n + 1)) (hv : 0 < a (n + 2))
    (hc : Nat.Coprime (a (n + 2)) (a (n + 1))) : ∃ x, eligible n x := by
  let B := (build (n + 2)).sum
  let k := a (n + 2) * (B + 1) + 1
  have hk : B < k := by
    dsimp [k]
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ a (n + 2) by omega)
    simp only [one_mul] at this
    omega
  let x := a (n + 1) * k
  have hx : k ≤ x := by
    dsimp [x]
    simpa using Nat.mul_le_mul_right k (show 1 ≤ a (n + 1) by omega)
  refine ⟨x, by omega, ?_, ?_, ?_⟩
  · intro hm
    have : x ≤ B := List.le_sum_of_mem hm
    omega
  · exact Nat.coprime_mul_iff_left.mpr
      ⟨hc.symm, (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)⟩
  · exact Nat.not_coprime_of_dvd_of_dvd hp (dvd_mul_right _ _) (dvd_refl _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L62-L83 (via LTS Wiki)
theorem state (n : ℕ) (hn : 1 ≤ n) :
    1 < a (n + 1) ∧ 1 < a (n + 2) ∧ Nat.Coprime (a (n + 2)) (a (n + 1)) ∧
      eligible n (a (n + 3)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have start : 1 < a (n + 1 + 1) ∧ 1 < a (n + 1 + 2) ∧
        Nat.Coprime (a (n + 1 + 2)) (a (n + 1 + 1)) := by
      by_cases h : n = 0
      · subst n
        rw [show 0 + 1 + 1 = 2 by decide, show 0 + 1 + 2 = 3 by decide,
          first_terms.2.1, first_terms.2.2]
        decide
      · obtain ⟨_, hp, _, he⟩ := ih (by omega)
        refine ⟨hp, ?_, he.2.2.1⟩
        change 1 < a (n + 3)
        by_contra! hh
        have heq : a (n + 3) = 1 := by have := he.1; omega
        exact he.2.2.2 (heq ▸ Nat.coprime_one_left _)
    refine ⟨start.1, start.2.1, start.2.2, ?_⟩
    rw [recurrence _ hn]
    exact Nat.sInf_mem (eligible_exists start.1 (by have := start.2.1; omega) start.2.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L85-L86 (via LTS Wiki)
theorem chosen {n : ℕ} (hn : 1 ≤ n) : eligible n (a (n + 3)) :=
  (state n hn).2.2.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L88-L90 (via LTS Wiki)
theorem greedy {n x : ℕ} (hn : 1 ≤ n) (h : eligible n x) : a (n + 3) ≤ x := by
  rw [recurrence n hn]
  exact Nat.sInf_le h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L92-L100 (via LTS Wiki)
theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  by_cases hj : j ≤ 3
  · obtain ⟨h1, h2, h3⟩ := first_terms
    interval_cases j <;> interval_cases i <;> simp_all
  · have he := chosen (n := j - 3) (by omega)
    have e : j - 3 + 3 = j := by omega
    rw [← e] at h
    exact he.2.1 (mem_build.mpr ⟨i, hi, by omega, h⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L102-L121 (via LTS Wiki)
theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  induction B with
  | zero =>
    refine ⟨4, fun i hi => ?_⟩
    have he := chosen (n := i - 3) (by omega)
    simpa [show i - 3 + 3 = i by omega] using he.1
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j ≥ N, a j = B + 1
    · obtain ⟨j, hj, he⟩ := h
      refine ⟨max 1 (j + 1), fun i hi => ?_⟩
      have := hN i (by omega)
      have hne := distinct (i := j) (j := i) (by
        have := hN 0
        by_contra! hz
        have : j = 0 := by omega
        subst j
        simp [a, build] at he) (by omega)
      omega
    · exact ⟨N, fun i hi => by have := hN i hi; have hn := not_exists.mp h i; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L123-L123 (via LTS Wiki)
def frequent (p : ℕ) : Prop := ∀ N : ℕ, ∃ i ≥ N, p ∣ a i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L125-L127 (via LTS Wiki)
theorem avoids_of_not_frequent {p : ℕ} (h : ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ¬ p ∣ a i := by
  simpa only [frequent, not_forall, not_exists, not_and] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L129-L133 (via LTS Wiki)
theorem successor_avoids {p i : ℕ} (pp : Nat.Prime p) (hi : 2 ≤ i)
    (hp : p ∣ a i) : ¬ p ∣ a (i + 1) := by
  have hc := (state (i - 1) (by omega)).2.2.1
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hc
  exact fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt h hp hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L135-L143 (via LTS Wiki)
theorem greedy_at {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x)
    (hu : x ∉ build (i + 1)) (hc : Nat.Coprime x (a (i + 1)))
    (hs : ¬ Nat.Coprime x (a i)) : a (i + 2) ≤ x := by
  have e₁ : i - 1 + 1 = i := by omega
  have e₂ : i - 1 + 2 = i + 1 := by omega
  have e₃ : i - 1 + 3 = i + 2 := by omega
  rw [← e₃]
  apply greedy (n := i - 1) (by omega)
  simpa only [eligible, e₁, e₂] using And.intro hx (And.intro hu (And.intro hc hs))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L147-L178 (via LTS Wiki)
theorem frequent_transfer {q p : ℕ} (qq : Nat.Prime q) (pp : Nat.Prime p)
    (hq : frequent q) : frequent p := by
  by_contra hf
  obtain ⟨N, hN⟩ := avoids_of_not_frequent hf
  let B := (build N).sum
  let x := p ^ (B + 1) * q
  have hx : B < x := by
    have hpw : B < p ^ (B + 1) := by
      exact (Nat.lt_two_pow_self (n := B + 1)).trans_le' (by omega) |>.trans_le
        (Nat.pow_le_pow_left pp.two_le _)
    have := Nat.mul_le_mul_left (p ^ (B + 1)) (show 1 ≤ q by have := qq.two_le; omega)
    simp only [mul_one] at this
    exact hpw.trans_le this
  have hpx : p ∣ x := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
  have hqx : q ∣ x := dvd_mul_left _ _
  obtain ⟨M, hM⟩ := escapes x
  obtain ⟨i, hi, hqi⟩ := hq (max 2 (max N M))
  have hu : x ∉ build (i + 1) := by
    intro hm
    obtain ⟨j, hj, _, he⟩ := mem_build.mp hm
    by_cases hjN : N ≤ j
    · exact hN j hjN (he ▸ hpx)
    · have := List.le_sum_of_mem ((mem_build (n := N)).mpr ⟨j, hj, by omega, he⟩)
      change x ≤ B at this
      omega
  have hc : Nat.Coprime x (a (i + 1)) := Nat.coprime_mul_iff_left.mpr
    ⟨(pp.coprime_pow_of_not_dvd (hN _ (by omega))).symm,
      qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
  have hs := Nat.not_coprime_of_dvd_of_dvd qq.one_lt hqx hqi
  have := greedy_at (i := i) (by omega) (by omega) hu hc hs
  have := hM (i + 2) (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L180-L196 (via LTS Wiki)
theorem avoid_small (B : ℕ) (h : ∀ p, Nat.Prime p → ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ∀ p ≤ B, Nat.Prime p → ¬ p ∣ a i := by
  induction B with
  | zero => exact ⟨0, fun i _ p hp pp => by have := pp.two_le; omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases pp : Nat.Prime (B + 1)
    · obtain ⟨M, hM⟩ := avoids_of_not_frequent (h _ pp)
      refine ⟨max N M, fun i hi p hb hp => ?_⟩
      by_cases e : p = B + 1
      · subst p
        exact hM i (by omega)
      · exact hN i (by omega) p (by omega) hp
    · exact ⟨N, fun i hi p hb hp => hN i hi p (by
        by_contra! hh
        have e : p = B + 1 := by omega
        exact pp (e ▸ hp)) hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L201-L259 (via LTS Wiki)
theorem frequent_two : frequent 2 := by
  by_contra h
  have hall (p : ℕ) (pp : Nat.Prime p) : ¬ frequent p :=
    fun hp => h (frequent_transfer pp Nat.prime_two hp)
  obtain ⟨N, hN⟩ := avoids_of_not_frequent h
  let B := (build N).sum
  obtain ⟨M, hM⟩ := avoid_small B hall
  let K := max 2 (max N M)
  have prime_late (i : ℕ) (hi : K ≤ i) : Nat.Prime (a (i + 2)) := by
    have he := chosen (n := i - 1) (by dsimp [K] at hi; omega)
    rw [show i - 1 + 3 = i + 2 by dsimp [K] at hi; omega] at he
    have hs := he.2.2.2
    rw [show i - 1 + 1 = i by dsimp [K] at hi; omega] at hs
    obtain ⟨q, qq, hqa, hqi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hs
    dsimp [K] at hi
    have hqB : B < q := by
      by_contra! hb
      exact hM i (by omega) q hb qq hqi
    have hu : 2 * q ∉ build (i + 1) := by
      intro hm
      obtain ⟨j, hj, _, hjq⟩ := mem_build.mp hm
      by_cases hjN : N ≤ j
      · exact hN j hjN (hjq ▸ dvd_mul_right _ _)
      · have hb := List.le_sum_of_mem ((mem_build (n := N)).mpr ⟨j, hj, by omega, hjq⟩)
        change 2 * q ≤ B at hb
        omega
    have hc := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (hN _ (by omega)),
        qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
    have hd : ¬ Nat.Coprime (2 * q) (a i) :=
      Nat.not_coprime_of_dvd_of_dvd qq.one_lt (dvd_mul_left _ _) hqi
    have hb := greedy_at (i := i) (by omega) (by omega) hu hc hd
    obtain ⟨k, hk⟩ := hqa
    have hk1 : k = 1 := by
      have hkp : 0 < k := by
        by_contra! hz
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        exact (Nat.ne_of_gt he.1) hk
      have hk2 : k ≤ 2 := by
        by_contra! hh
        have ht := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
        omega
      by_contra! hh
      have e : k = 2 := by omega
      exact hN (i + 2) (by omega) (hk ▸ e ▸ dvd_mul_left 2 q)
    simpa [hk, hk1] using qq
  have pi := prime_late K le_rfl
  have pj := prime_late (K + 2) (by omega)
  have he := chosen (n := K + 1) (by omega)
  obtain ⟨q, qq, hqj, hqi⟩ := Nat.Prime.not_coprime_iff_dvd.mp he.2.2.2
  have ei := (Nat.dvd_prime pi).mp hqi
  have ej := (Nat.dvd_prime pj).mp hqj
  change q ∣ a (K + 2) at hqi
  change q ∣ a (K + 4) at hqj
  change q = 1 ∨ q = a (K + 2) at ei
  change q = 1 ∨ q = a (K + 4) at ej
  have hne := qq.ne_one
  exact distinct (i := K + 2) (j := K + 4) (by omega) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L261-L273 (via LTS Wiki)
theorem occurs_prime {p : ℕ} (pp : Nat.Prime p) : ∃ i ≥ 1, a i = p := by
  by_contra h
  obtain ⟨M, hM⟩ := escapes p
  obtain ⟨i, hi, hp⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have hu : p ∉ build (i + 1) := by
    intro hm
    obtain ⟨j, hj, _, he⟩ := mem_build.mp hm
    exact h ⟨j, hj, he⟩
  have hc := pp.coprime_iff_not_dvd.mpr (successor_avoids pp (by omega) hp)
  have hd := pp.dvd_iff_not_coprime.mp hp
  have := greedy_at (i := i) (by omega) pp.pos hu hc hd
  have := hM (i + 2) (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L275-L309 (via LTS Wiki)
theorem occurs (m : ℕ) (hm : 1 ≤ m) : ∃ i ≥ 1, a i = m := by
  by_cases e : m = 1
  · exact ⟨1, le_rfl, first_terms.1.trans e.symm⟩
  by_contra h
  have missing (n : ℕ) : m ∉ build n := by
    intro hm
    obtain ⟨i, hi, _, he⟩ := mem_build.mp hm
    exact h ⟨i, hi, he⟩
  obtain ⟨M, hM⟩ := escapes m
  -- An omitted m forces the tail to share a prime factor with m
  -- as soon as one sufficiently late term shares such a factor.
  have propagate (i : ℕ) (hi : max 2 M ≤ i) (hd : ¬ Nat.Coprime m (a i)) :
      ¬ Nat.Coprime m (a (i + 1)) := by
    intro hc
    have := greedy_at (i := i) (by omega) (by omega) (missing _) hc hd
    have := hM (i + 2) (by omega)
    omega
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨i, hi, hpi⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have tail (j : ℕ) (hj : i ≤ j) : ¬ Nat.Coprime m (a j) := by
    induction j, hj using Nat.le_induction with
    | base => exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hp hpi
    | succ j hj ih => exact propagate j (hi.trans hj) ih
  let B := (build i).sum
  obtain ⟨q, hq, qq⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨j, hj, hej⟩ := occurs_prime qq
  have hij : i ≤ j := by
    by_contra! hj'
    have := List.le_sum_of_mem ((mem_build (n := i)).mpr ⟨j, hj, hj'.le, hej⟩)
    change q ≤ B at this
    omega
  have hmq : m < q := by omega
  apply tail j hij
  rw [hej]
  exact (Nat.coprime_of_lt_prime (by omega) hmq qq).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a251716.lean#L311-L318 (via LTS Wiki)
theorem permutation (m : ℕ) (hm : 1 ≤ m) : ∃! i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i, hi, he⟩ := occurs m hm
  refine ⟨i, ⟨hi, he⟩, ?_⟩
  rintro j ⟨hj, hje⟩
  rcases lt_trichotomy j i with h | h | h
  · exact False.elim (distinct hj h (hje.trans he.symm))
  · exact h
  · exact False.elim (distinct hi h (he.trans hje.symm))

end Yellow

/- Identification with A254669 and the greedy rule -/
namespace Yellow
open OMA.S_oeis_a254669 (ytab nextY Y)
open Finset

theorem rv (k i j : ℕ) (h : i+j+1=k) :
    (build k).reverse.getD i 0 = (build k).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse' (l:=build k) (j:=j) (by rwa [length_build])]

theorem a_large (i : ℕ) (hi : 2 ≤ i) : 1 < a i := by
  have h := (state (i-1) (by omega)).1
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem a_pos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
  rcases hi.eq_or_lt with rfl|ht
  · exact first_terms.1.symm ▸ Nat.zero_lt_one
  · exact Nat.lt_trans Nat.zero_lt_one (a_large _ ht)

theorem ystep (n : ℕ) :
    nextY (build (n+3)).reverse = step (build (n+3)) := by
  rw [nextY,step, length_build, if_neg (by omega), List.length_reverse, length_build,
    rv _ _ 1 (by omega), rv _ _ 0 (by omega)]
  change sInf {m : ℕ | m ∉ (build (n+3)).reverse ∧
    1 < Nat.gcd m (a (n+2)) ∧ Nat.gcd m (a (n+3)) = 1} =
    sInf {x : ℕ | 0 < x ∧ x ∉ build (n+3) ∧ Nat.Coprime x (a (n+3)) ∧
      ¬ Nat.Coprime x (a (n+2))}
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq,List.mem_reverse,Nat.Coprime]
  have hp := a_large (n+3) (by omega)
  have hg : 0 < m.gcd (a (n+2)) := Nat.gcd_pos_of_pos_right m (a_pos _ (by omega))
  cases m with
  | zero => simp only [Nat.gcd_zero_left];omega
  | succ m =>
    constructor
    · rintro ⟨hu,hd,hg'⟩
      exact ⟨Nat.succ_pos _,hu,hg',hd.ne'⟩
    · rintro ⟨_,hu,hg',hd⟩
      exact ⟨hu,by omega,hg'⟩

theorem ytab_eq (k : ℕ) : ytab k = (build (k+3)).reverse := by
  induction k with
  | zero =>
    change [1,2,3] = ([a 3, a 2, a 1] : List ℕ).reverse
    rw [first_terms.1,first_terms.2.1,first_terms.2.2]
    rfl
  | succ k ih =>
    rw [ytab, ih, ystep, show k+1+3 = (k+3)+1 by omega]
    exact (List.reverse_cons (a:=step (build (k+3))) (as:=build (k+3))).symm

theorem Y_eq (i : ℕ) (hi : 1 ≤ i) : Y i = a i := by
  rw [Y,ytab_eq,rv _ _ 3 (by omega)]
  rfl

noncomputable def used (n : ℕ) : Finset ℕ := (Icc 1 n).image a

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (distinct hi h' h)
  · exact h'
  · exact False.elim (distinct hj h' h.symm)

theorem a_injOn (n : ℕ) : Set.InjOn a ↑(Icc 1 n) :=
  fun _ hi _ hj => a_inj (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

theorem used_card (n : ℕ) : (used n).card = n := by
  rw [used,card_image_of_injOn (a_injOn n),Nat.card_Icc]
  omega

theorem mem_used {x n : ℕ} : x ∈ used n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  simp only [used, mem_image, mem_Icc, and_assoc]

theorem used_build {x n : ℕ} : x ∈ used n ↔ x ∈ build n := mem_used.trans mem_build.symm

theorem used_mono {n m : ℕ} (h : n ≤ m) : used n ⊆ used m :=
  image_mono a (Icc_subset_Icc_right h)

theorem a_mem {i n : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : a i ∈ used n :=
  mem_used.mpr ⟨i,h1,h2,rfl⟩

theorem used_pos {x n : ℕ} (h : x ∈ used n) : 0 < x := by
  obtain ⟨i,hi,_,rfl⟩ := mem_used.mp h
  exact a_pos _ hi

theorem adj {i : ℕ} (hi : 2 ≤ i) : Nat.Coprime (a i) (a (i+1)) := by
  have h := (state (i-1) (by omega)).2.2.1
  rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at h
  exact h.symm

theorem joins {i : ℕ} (hi : 2 ≤ i) : ¬ Nat.Coprime (a (i+2)) (a i) := by
  have h := (chosen (n:=i-1) (by omega)).2.2.2
  rwa [show i-1+1=i by omega, show i-1+3=i+2 by omega] at h

theorem force {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x)
    (hlt : x < a (i+2)) (hc : Nat.Coprime x (a (i+1)))
    (hs : ¬ Nat.Coprime x (a i)) : x ∈ used (i+1) := by
  contrapose! hlt
  exact greedy_at hi hx (fun hb => hlt (used_build.mpr hb)) hc hs

theorem force_mul {i q k : ℕ} (hi : 2 ≤ i) (hq : q.Prime) (hd : q ∣ a i)
    (hk : 0 < k) (hc : k.Coprime (a (i+1))) (hl : q*k < a (i+2)) :
    q*k ∈ used (i+1) := by
  apply force hi (Nat.mul_pos hq.pos hk) hl
  · exact Nat.Coprime.mul_left ((adj hi).of_dvd_left hd) hc
  · exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt (dvd_mul_right _ _) hd

end Yellow

/- Prefixes before the first multiple -/
namespace Yellow
open Finset

/-- An arbitrary prefix ending before the first entry of the prime p. -/
structure Window (p N : ℕ) : Prop where
  hp : p.Prime
  pp : 10 ≤ p
  size : N ≤ 4*p
  free : ∀ z ∈ used N, ¬p ∣ z

/-- A step with anchor sharing the prime q, and resulting value q*k. -/
def Route (N q k : ℕ) : Prop :=
  q.Prime ∧ ∃ i, 2 ≤ i ∧ i+2 ≤ N ∧ q ∣ a i ∧ a (i+2) = q*k

variable {p N i q k z : ℕ}
theorem connecting (hi : 2 ≤ i) : ∃ q : ℕ, q.Prime ∧ q ∣ a i ∧ q ∣ a (i+2) := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (a (i+2)) (a i) ≠ 1 from joins hi)
  exact ⟨q,hq,hd.trans (Nat.gcd_dvd_right ..),hd.trans (Nat.gcd_dvd_left ..)⟩

theorem route_of_mem (h : z ∈ used N) (hz : 3 < z) :
    ∃ q k, Route N q k ∧ z = q*k := by
  obtain ⟨j,hj,hn,rfl⟩ := mem_used.mp h
  have hl : 4 ≤ j := by
    by_contra! h'
    interval_cases j <;> simp_all only [first_terms.1,first_terms.2.1,first_terms.2.2] <;> omega
  let i := j-2
  have hi : 2 ≤ i := by omega
  have he : i+2 = j := by omega
  obtain ⟨q,hq,hd,k,heq⟩ := connecting hi
  exact ⟨q,k,⟨hq,i,hi,by omega,hd,heq⟩,he ▸ heq⟩

theorem Route.mem (r : Route N q k) : q*k ∈ used N := by
  obtain ⟨_,i,_,hn,_,he⟩ := r
  exact he ▸ a_mem (by omega : 1 ≤ i+2) hn

theorem Route.pos (r : Route N q k) : 0 < k := Nat.pos_of_mul_pos_left (used_pos r.mem)

namespace Window
variable (v : Window p N)
include v

theorem mask_coprime (h : i+1 ≤ N) : p.Coprime (a (i+1)) :=
  v.hp.coprime_iff_not_dvd.mpr (v.free _ (a_mem (by omega) h))

theorem cap (hi : 2 ≤ i) (hn : i+1 ≤ N) (hq : q.Prime) (hd : q ∣ a i) :
    a (i+2) ≤ q*p := by
  by_contra! h
  exact v.free _ (used_mono hn (force_mul hi hq hd v.hp.pos (v.mask_coprime hn) h))
    (dvd_mul_left p q)

theorem coeff (r : Route N q k) : k ≤ p := by
  obtain ⟨hq,i,hi,hn,hd,he⟩ := r
  apply Nat.le_of_mul_le_mul_left _ hq.pos
  rw [←he]
  exact v.cap hi (by omega) hq hd

theorem factors (hj : 1 ≤ i) (hn : i ≤ N) (hq : q.Prime) (hd : q ∣ a i) : q < p := by
  suffices q ≤ p by exact lt_of_le_of_ne this (by rintro rfl; exact v.free _ (a_mem hj hn) hd)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : i ≤ 3
    · have := Nat.le_of_dvd (a_pos i hj) hd
      have := v.pp
      interval_cases i <;> simp_all only [first_terms.1,first_terms.2.1,first_terms.2.2] <;> omega
    let j := i-2
    have hj' : 2 ≤ j := by omega
    have he : j+2 = i := by omega
    obtain ⟨r,hr,hdr,k,hk⟩ := connecting hj'
    have R : Route N r k := ⟨hr,j,hj',by omega,hdr,hk⟩
    rw [←he,hk] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      exact ih j (by omega) (by omega) (by omega) (hqr.symm ▸ hdr)
    · exact (Nat.le_of_dvd R.pos h).trans (v.coeff R)

theorem bounded (hj : 1 ≤ i) (hn : i ≤ N) : a i < p^2 := by
  by_cases hl : i ≤ 3
  · have hp : 100 ≤ p^2 := Nat.pow_le_pow_left v.pp 2
    interval_cases i <;> simp_all only [first_terms.1,first_terms.2.1,first_terms.2.2] <;> omega
  let j := i-2
  have hj' : 2 ≤ j := by omega
  have he : j+2 = i := by omega
  obtain ⟨r,hr,hdr,_⟩ := connecting hj'
  have hr' := v.factors (by omega : 1 ≤ j) (by omega) hr hdr
  rw [←he,sq]
  exact lt_of_le_of_lt (v.cap hj' (by omega) hr hdr)
    (Nat.mul_lt_mul_of_pos_right hr' v.hp.pos)

theorem small (h : z ∈ used N) : z < p^2 := by
  obtain ⟨j,hj,hn,rfl⟩ := mem_used.mp h
  exact v.bounded hj hn

omit v in
theorem force_all (hi : 2 ≤ i) (hn : i+1 ≤ N) (hq : q.Prime) (hd : q ∣ a i)
    (hk : 0 < k) (hc : k.Coprime (a (i+1))) (hl : q*k < a (i+2)) :
    q*k ∈ used N :=
  used_mono hn (force_mul hi hq hd hk hc hl)

theorem at_entry (hN : 3 ≤ N) (he : p ∣ a (N+1)) :
    ∃ q : ℕ, q.Prime ∧ a (N+1) = q*p ∧
      ∀ k, 1 ≤ k → k < p → Nat.Coprime k (a N) → q*k ∈ used N := by
  let i := N-1
  have hi : 2 ≤ i := by omega
  have h0 : i+1 = N := by omega
  have h1 : i+2 = N+1 := by omega
  obtain ⟨q,hq,hd,k,hk⟩ := connecting hi
  have hl : k ≤ p :=
    Nat.le_of_mul_le_mul_left (hk ▸ v.cap hi (by omega) hq hd) hq.pos
  have hq' := v.factors (by omega : 1 ≤ i) (by omega) hq hd
  rw [←h1,hk] at he
  have hk' : k = p := by
    have hn : ¬ p ∣ q := fun h => hq'.not_ge (Nat.le_of_dvd hq.pos h)
    have hpk := (v.hp.dvd_mul.mp he).resolve_left hn
    have hp : 0 < q*k := hk ▸ a_pos (i+2) (by omega)
    exact le_antisymm hl (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hp) hpk)
  subst k
  refine ⟨q,hq,h1 ▸ hk,?_⟩
  intro k hk0 hk1 hc
  apply force_all hi (by omega) hq hd hk0
  · rwa [h0]
  rw [hk]
  exact Nat.mul_lt_mul_of_pos_left hk1 hq.pos

end Window
end Yellow

/- Uniform residue counts -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5037b8d23a74b42f33d001bd0299219c20636b2d/reductions/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R2.lean#L948-L994 (via LTS Wiki)
theorem crt_card (s : Finset ℕ) (m : ℕ→ℕ) (B : ℕ→Finset ℕ)
    (nz : ∀ p∈s,0 < m p) (cop : Set.Pairwise (s:Set ℕ) (fun p q => Nat.Coprime (m p) (m q)))
    (valid : ∀ p∈s,B p⊆range (m p)) :
    ((range (∏ p∈s,m p)).filter (fun r => ∀ p∈s,r%m p∈B p)).card=∏ p∈s,(B p).card := by
  classical
  let M := ∏ p∈s,m p
  let box := (range M).filter (fun r => ∀ p∈s,r%m p∈B p)
  let coord (r : Fin M) (p : s) : Fin (m p) := ⟨r.val % m p,Nat.mod_lt _ (nz p p.prop)⟩
  have surj : Function.Surjective coord := by
    intro z
    let x (p : ℕ) := if hp : p∈s then (z ⟨p,hp⟩).val else 0
    let t := Nat.chineseRemainderOfFinset x m s (fun p hp => (nz p hp).ne') cop
    refine ⟨⟨t.val,Nat.chineseRemainderOfFinset_lt_prod ..⟩,?_⟩
    funext p
    apply Fin.ext
    have congr := t.prop p p.prop
    change t.val%m p = x p %m p at congr
    simpa [coord,x,p.prop,Nat.mod_eq_of_lt (z p).isLt] using congr
  have counts : Fintype.card (Fin M)=Fintype.card ((p:s)→Fin (m p)) := by
    simp only [Fintype.card_fin,Fintype.card_pi]
    exact (Finset.prod_attach s m).symm
  have inj : Function.Injective coord := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq counts)).mpr surj
  have inside (r : ℕ) : r∈box ↔ r<M ∧ ∀p∈s,r%m p∈B p := by
    simp only [box,mem_filter,mem_range]
  let project (r : ↥box) (p : s) : ↥(B p) :=
    let t : Fin M := ⟨r.val,((inside r).mp r.prop).1⟩
    ⟨(coord t p).val,((inside r).mp r.prop).2 p p.prop⟩
  have bij : Function.Bijective project := by
    constructor
    · intro a b eq
      let x : Fin M := ⟨a.val,((inside a).mp a.prop).1⟩
      let y : Fin M := ⟨b.val,((inside b).mp b.prop).1⟩
      have same : coord x=coord y := funext (fun p => Fin.ext (congrArg Subtype.val (congrFun eq p)))
      exact Subtype.ext (congrArg Fin.val (inj same))
    · intro z
      have lt (p : s) : (z p).val < m p := mem_range.mp (valid p p.prop (z p).prop)
      let y (p : s) : Fin (m p) := ⟨(z p).val,lt p⟩
      obtain ⟨r,eq⟩ := surj y
      have pass : r.val∈box := (inside _).mpr ⟨r.isLt,fun p hp => by
        have e := congrArg Fin.val (congrFun eq ⟨p,hp⟩)
        change r.val%m p=(z ⟨p,hp⟩).val at e
        rw [e]; exact (z ⟨p,hp⟩).prop⟩
      exact ⟨⟨r,pass⟩,funext fun p => Subtype.ext (congrArg Fin.val (congrFun eq p))⟩
  have res := Fintype.card_of_bijective bij
  simp only [Fintype.card_coe,Fintype.card_pi,←Finset.attach_eq_univ] at res
  exact res.trans (Finset.prod_attach s (fun p => (B p).card))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5037b8d23a74b42f33d001bd0299219c20636b2d/proofs/Erdos345.erdos_345.R1.H1.R1.H2.lean#L19-L21 (via LTS Wiki)
lemma card_dvd_Icc (M e : ℕ) : #{a ∈ Icc 1 M | e ∣ a} = M / e := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1

/-- Indicators of admissible displacements modulo the small primes. -/
def sep (w u v : ℕ) : Prop := ∀ r ∈ Nat.primesLE (w^300), u%r ≠ v%r
def period (w : ℕ) := ∏ r ∈ Nat.primesLE (w^300), r
def rho (w : ℕ) : ℝ := ∏ r ∈ Nat.primesLE (w^300), (1 - 1/(r:ℝ))

variable {p w u v : ℕ}

theorem sep_symm (h : sep w u v) : sep w v u := fun r hr => Ne.symm (h r hr)
theorem sep_par (s : Scale p w) (h : sep w u v) : u%2 ≠ v%2 :=
  h 2 (Nat.mem_primesLE.mpr ⟨le_trans (by have := s.big; omega : 2 ≤ w)
    (Nat.le_self_pow (by decide) w),Nat.prime_two⟩)

theorem period_pos (w : ℕ) : 0 < period w :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primesLE hr).pos

theorem sep_add (w u v : ℕ) : sep w (period w+u) v ↔ sep w u v := by
  have h (r : ℕ) (hr : r ∈ Nat.primesLE (w^300)) :
      (period w+u)%r = u%r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd
      (show r ∣ period w from dvd_prod_of_mem (fun j => j) hr),zero_add,Nat.mod_mod]
  exact forall_congr' fun r => forall_congr' fun hr => by rw [h r hr]

theorem rho_nonneg (w : ℕ) : 0 ≤ rho w := by
  refine prod_nonneg fun r hr => sub_nonneg.mpr ?_
  have hr' := (Nat.prime_of_mem_primesLE hr).one_lt
  exact (div_le_self (by norm_num : (0:ℝ) ≤ 1) (by exact_mod_cast hr'.le : (1:ℝ) ≤ r))

theorem rho_le (w : ℕ) : rho w ≤ 1 := by
  refine prod_le_one (fun r hr => ?_) (fun r _ => sub_le_self _ (by positivity))
  have hr' := (Nat.prime_of_mem_primesLE hr).one_lt
  exact sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hr'.le : (1:ℝ) ≤ r))

theorem crt_row (w u : ℕ) :
    (((range (period w)).filter (fun j => sep w j u)).card:ℝ) = rho w * period w := by
  let S := Nat.primesLE (w^300)
  let B (r : ℕ) := (range r).erase (u%r)
  have h (r : ℕ) (hr : r ∈ S) := Nat.prime_of_mem_primesLE hr
  have e : (range (period w)).filter (fun j => sep w j u) =
      (range (period w)).filter (fun j => ∀ r ∈ S, j%r ∈ B r) := by
    apply filter_congr
    intro j _
    exact forall_congr' fun r => forall_congr' fun hr => by
      simp [B,Nat.mod_lt j (h r hr).pos]
  erw [e,period,crt_card S (fun r => r) B (fun r hr => (h _ hr).pos)
      (fun r hr s hs hrs => (Nat.coprime_primes (h _ hr) (h _ hs)).mpr hrs)
      (fun r _ => erase_subset _ _),rho]
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  have rp := (h r hr).pos
  rw [show (B r).card = r-1 by
      dsimp [B]
      rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ rp)),card_range],
      Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_mul,one_mul,
      div_mul_cancel₀ _ (by positivity)]

theorem crt_common (w u v : ℕ) (hpar : u%2 = v%2) :
    rho w ^ 3 * period w ≤
      (((range (period w)).filter (fun j => sep w j u ∧ sep w j v)).card:ℝ) := by
  let S := Nat.primesLE (w^300)
  let B (r : ℕ) := ((range r).erase (u%r)).erase (v%r)
  have h (r : ℕ) (hr : r ∈ S) := Nat.prime_of_mem_primesLE hr
  have e : (range (period w)).filter (fun j => sep w j u ∧ sep w j v) =
      (range (period w)).filter (fun j => ∀ r ∈ S, j%r ∈ B r) := by
    apply filter_congr
    intro j _
    constructor
    · rintro ⟨hu,hv⟩ r hr
      exact mem_erase.mpr ⟨hv r hr,mem_erase.mpr ⟨hu r hr,mem_range.mpr (Nat.mod_lt _ (h r hr).pos)⟩⟩
    · intro hj
      exact ⟨fun r hr => (mem_erase.mp (mem_erase.mp (hj r hr)).2).1,
        fun r hr => (mem_erase.mp (hj r hr)).1⟩
  erw [e,period,crt_card S (fun r => r) B (fun r hr => (h _ hr).pos)
      (fun r hr s hs hrs => (Nat.coprime_primes (h _ hr) (h _ hs)).mpr hrs)
      (fun r _ => Subset.trans (erase_subset _ _) (erase_subset _ _)),rho]
  push_cast
  rw [←prod_pow,←prod_mul_distrib]
  refine prod_le_prod (fun r hr => mul_nonneg (pow_nonneg ?_ _) (by positivity)) ?_
  · have hr' := (h r hr).one_lt
    exact sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hr'.le : (1:ℝ) ≤ r))
  intro r hr
  have h0 := (h r hr).two_le
  by_cases h2 : r=2
  · subst r
    have ha : B 2 = (range 2).erase (v%2) := by ext k; simp [B,hpar]
    rw [ha,card_erase_of_mem (mem_range.mpr (Nat.mod_lt v (by decide : 0 < 2))),card_range]
    norm_num
  have h3 : 3 ≤ (r:ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
  calc
    _ ≤ (r:ℝ) - 2 := by
      have r0 : (0:ℝ) < r := by linarith
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) r0.le]
    _ ≤ _ := by
      have hc : r-2 ≤ (B r).card := by
        have f := card_erase_of_mem (mem_range.mpr (Nat.mod_lt u (h r hr).pos))
        simp only [card_range] at f
        dsimp [B]
        have hh := pred_card_le_card_erase (s:=(range r).erase (u%r)) (a:=v%r)
        omega
      have := (Nat.cast_le (α:=ℝ)).mpr hc
      rwa [Nat.cast_sub h0, Nat.cast_ofNat] at this

end
end Yellow

/- Harmonic mass -/
namespace Yellow.YC
open Finset Real

noncomputable def den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
noncomputable def wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
def smooth (D : Finset ℕ) (X : ℕ) := (Icc 1 X).filter (fun n => n.primeFactors ⊆ D)

variable {D : Finset ℕ} {r : ℕ}

theorem den_pos (h : ∀ r ∈ D, Nat.Prime r) : 0 < den D := by
  apply Finset.prod_pos
  intro r hr
  have h1 : 1 < (r:ℝ) := by exact_mod_cast (h r hr).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<r)).mpr h1)

theorem den_le (h : ∀ r ∈ D, Nat.Prime r) : den D ≤ 1 := by
  refine Finset.prod_le_one (fun r hr => ?_) (fun r hr => ?_)
  · have h1 : 1 < (r:ℝ) := by exact_mod_cast (h r hr).one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<r)).mpr h1.le)
  · exact sub_le_self _ (by positivity)

theorem wt_nonneg (h : ∀ r ∈ D, Nat.Prime r) : 0 ≤ wt D := by
  refine Finset.sum_nonneg fun r hr => div_nonneg (log_natCast_nonneg r) (sub_nonneg.mpr ?_)
  exact_mod_cast (h r hr).pos

theorem smooth_insert (hr : Nat.Prime r) (_hr' : r ∉ D) (X : ℕ) :
    smooth (insert r D) X = smooth D X ∪ (smooth (insert r D) (X/r)).image (r * ·) := by
  ext n
  simp only [smooth, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨hn,hx⟩,hd⟩
    by_cases hrn : r ∣ n
    · right
      obtain ⟨k,rfl⟩ := hrn
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
      refine ⟨k,⟨⟨hk,(Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [mul_comm])⟩,?_⟩,rfl⟩
      rw [Nat.primeFactors_mul hr.ne_zero hk.ne'] at hd
      exact (Finset.subset_union_right.trans hd)
    · left
      refine ⟨⟨hn,hx⟩,fun q hq => (mem_insert.mp (hd hq)).resolve_left ?_⟩
      exact fun he => hrn (he ▸ (Nat.mem_primeFactors.mp hq).2.1)
  · rintro (⟨hx,hd⟩ | ⟨k,⟨⟨hk,hx⟩,hd⟩,rfl⟩)
    · exact ⟨hx,hd.trans (subset_insert ..)⟩
    · refine ⟨⟨Nat.mul_pos hr.pos hk,?_⟩,?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hr.pos).mp hx
      · rw [Nat.primeFactors_mul hr.ne_zero (Nat.ne_of_gt hk),hr.primeFactors]
        exact Finset.union_subset (singleton_subset_iff.mpr (mem_insert_self ..)) hd

theorem smooth_disjoint (hr : Nat.Prime r) (hr' : r ∉ D) (X : ℕ) :
    Disjoint (smooth D X) ((smooth (insert r D) (X/r)).image (r * ·)) := by
  rw [Finset.disjoint_left]
  intro n h hn
  obtain ⟨k,_,rfl⟩ := mem_image.mp hn
  obtain ⟨hi,hd⟩ := mem_filter.mp h
  exact hr' (hd (Nat.mem_primeFactors.mpr
    ⟨hr,dvd_mul_right r k,Nat.ne_of_gt (mem_Icc.mp hi).1⟩))

theorem smooth_sum (hr : Nat.Prime r) (hr' : r ∉ D) (X : ℕ) :
    (∑ n ∈ smooth (insert r D) X, (n:ℝ)⁻¹) = (∑ n ∈ smooth D X, (n:ℝ)⁻¹) +
      1/(r:ℝ)*(∑ n ∈ smooth (insert r D) (X/r), (n:ℝ)⁻¹) := by
  rw [smooth_insert hr hr', sum_union (smooth_disjoint hr hr' X), sum_image, Finset.mul_sum]
  · simp [mul_comm]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h

theorem smooth_lower (h : ∀ r ∈ D, Nat.Prime r) (c : ℝ) (X : ℕ)
    (hc : log ((X:ℝ)+1) ≤ c) :
    log ((X:ℝ)+1) - wt D ≤ (∑ n ∈ smooth D X, (n:ℝ)⁻¹) * den D * c := by
  induction D using Finset.induction_on generalizing X with
  | empty =>
    by_cases hx : X = 0
    · simp [hx,wt,smooth]
    have h1 : 1 ∈ smooth ∅ X := by
      simp [smooth,Nat.one_le_iff_ne_zero.mpr hx]
    have ha : 1 ≤ ∑ n ∈ smooth ∅ X, (n:ℝ)⁻¹ := by
      simpa using (single_le_sum (f:=fun n : ℕ => (n:ℝ)⁻¹)
        (fun _ _ => by positivity) h1)
    have h0 : 0 ≤ c := (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X])).trans hc
    simp only [wt, den, sum_empty, prod_empty, sub_zero, mul_one]
    exact hc.trans (le_mul_of_one_le_left h0 ha)
  | @insert r D hD ih =>
    have hr := h r (mem_insert_self ..)
    have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    induction X using Nat.strong_induction_on with
    | h X hi =>
      by_cases hx : X = 0
      · simpa [hx,smooth] using wt_nonneg h
      have h1 : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
      have hp : 0 < (r:ℝ) := by linarith
      have hl : X/r < X := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hr.one_lt
      have hv : log ((X:ℝ)+1) ≤ log (↑(X/r) + 1) + log (r:ℝ) := by
        rw [← log_mul (by positivity) hp.ne']
        apply log_le_log (by positivity)
        exact_mod_cast (show X+1 ≤ (X/r+1)*r by
          rw [mul_comm]
          exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ X hr.pos))
      have a := ih hd X hc
      have b := hi (X/r) hl ((log_le_log (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hl.le) 1)).trans hc)
      rw [smooth_sum hr hD]
      have hw : wt (insert r D) = log r / ((r:ℝ)-1) + wt D := sum_insert hD
      have he : den (insert r D) = (1-1/(r:ℝ))*den D := prod_insert hD
      have hs : 0 ≤ 1 - 1/(r:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr h1.le)
      have adj : (1 - 1/(r:ℝ)) * (log r / ((r:ℝ)-1)) = (1/(r:ℝ))*log r := by
        have : (r:ℝ)-1 ≠ 0 := by linarith
        field_simp
      rw [hw,he] at b ⊢
      linarith only [mul_le_mul_of_nonneg_left a hs, mul_le_mul_of_nonneg_left b
        (show 0 ≤ 1/(r:ℝ) by positivity), mul_le_mul_of_nonneg_left hv
        (show 0 ≤ 1/(r:ℝ) by positivity),adj]

theorem den_bound (h : ∀ r ∈ D, Nat.Prime r) : 1 ≤ (4+4*wt D)*den D := by
  let a := 1 + 2 * wt D
  have hw := wt_nonneg h
  have ha : 0 ≤ a := by unfold a; positivity
  let X := ⌊exp a⌋₊
  have hlo : a ≤ log ((X:ℝ)+1) := by
    simpa only [log_exp] using log_le_log (exp_pos a) (Nat.lt_floor_add_one (exp a)).le
  have hhi : log ((X:ℝ)+1) ≤ 1+a := by
    have he : 1 ≤ exp a := one_le_exp ha
    calc
      _ ≤ log (2*exp a) := log_le_log (by positivity) (by
        unfold X
        linarith [Nat.floor_le (exp_pos a).le])
      _ ≤ 1+a := by
        rw [log_mul (by norm_num) (exp_pos a).ne',log_exp]
        linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hh : (∑ n ∈ smooth D X, (n:ℝ)⁻¹) ≤ 1 + a := by
    calc
      _ ≤ (harmonic X : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ ≤ 1+a := by
        simpa only [log_exp] using harmonic_floor_le_one_add_log (exp a) (one_le_exp ha)
  have hl := smooth_lower h (1+a) X hhi
  have hd := den_pos h
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd.le)
    (show 0 ≤ 1+a by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + wt D by positivity)
  unfold a at *
  linarith only [hlo,hl,hb]

end Yellow.YC

/- Bounds for prime products -/
namespace Yellow.YC
open Real Finset

variable {p w m X : ℕ} {D : Finset ℕ}

theorem logw1 (s : Scale p w) : 1 ≤ log w := by
  rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast s.wp)]
  linarith [s.wr,Real.exp_one_lt_three]

theorem llarge (s : Scale p w) : 1000000 ≤ log (log p) := by
  have h := s.log_gap
  have ha := logw1 s
  nlinarith only [h,ha]

theorem lpow (s : Scale p w) {j : ℕ} (hj : j ≤ 200) :
    log (log p) ^ j ≤ w :=
  (pow_le_pow_right₀ (by linarith [llarge s] : 1 ≤ log (log p)) hj).trans s.log_low

theorem lmul (s : Scale p w) {j : ℕ} (hj : j ≤ 199) :
    1000000 * log (log p)^j ≤ w := by
  have hl := llarge s
  have hx := lpow s (show j+1 ≤ 200 by omega)
  rw [pow_succ'] at hx
  exact le_trans (mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith) _)) hx

theorem wt_one {r : ℕ} (hr : r.Prime) :
    log r / ((r:ℝ)-1) ≤ 2 * log r * (r:ℝ)⁻¹ := by
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  have ha : 0 < (r:ℝ)-1 := by linarith
  have hb : 0 < (r:ℝ) := by linarith
  rw [← div_eq_mul_inv,div_le_div_iff₀ ha hb]
  nlinarith [log_natCast_nonneg r]

theorem wt_cap (h : ∀ r ∈ D, Nat.Prime r) (hu : ∀ r ∈ D, r ≤ X) :
    wt D ≤ 2 * log X * (1 + log X) := by
  calc
    wt D ≤ ∑ r ∈ D, 2 * log X * (r:ℝ)⁻¹ := by
      refine sum_le_sum fun r hr => (wt_one (h r hr)).trans ?_
      have : 0 < r := (h r hr).pos
      gcongr
      exact hu r hr
    _ = 2 * log X * (∑ r ∈ D, (r:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (log_natCast_nonneg X))
      refine le_trans ?_ (harmonic_le_one_add_log X)
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg
        (fun r hr => mem_Icc.mpr ⟨(h r hr).pos,hu r hr⟩) (fun _ _ _ => by positivity)

theorem log_rad (hm : 0 < m) : (∑ r ∈ m.primeFactors, log r) ≤ log m := by
  rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero),
    ← Nat.cast_prod]
  apply log_le_log
  · exact_mod_cast prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem wt_mask (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^2) :
    wt m.primeFactors ≤ 10 * log (log p)^2 := by
  let X := ⌊log p⌋₊
  have hl : 0 < log p := by linarith [s.lp]
  have hL := llarge s
  have hX : 0 < X := Nat.floor_pos.mpr s.lp.le
  have hs : log X ≤ log (log p) := log_le_log (by positivity) (Nat.floor_le hl.le)
  let a := m.primeFactors.filter (fun r => r ≤ X)
  let b := m.primeFactors.filter (fun r => ¬ r ≤ X)
  have h1 : wt a ≤ 2 * log (log p) * (1+log (log p)) := by
    refine (wt_cap (D:=a) (X:=X) (fun _ hr =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1) (fun _ hr => (mem_filter.mp hr).2)).trans ?_
    have ha := log_natCast_nonneg X
    gcongr
  have h2 : wt b ≤ 4 := by
    calc
      wt b ≤ ∑ r ∈ b, 2 * log r / log p := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hrm,hrx⟩ := mem_filter.mp hr
        have hy : log p < r := Nat.floor_lt (by positivity) |>.mp (not_le.mp hrx)
        refine (wt_one (Nat.prime_of_mem_primeFactors hrm)).trans ?_
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_natCast_nonneg r)) hl hy.le
      _ = 2 * (∑ r ∈ b, log r) / log p := by rw [← sum_div, mul_sum]
      _ ≤ 4 := by
        rw [div_le_iff₀ hl]
        have hsum : (∑ r ∈ b, log r) ≤ log m :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
            (fun r _ _ => log_natCast_nonneg r)).trans (log_rad hm)
        have hlog := log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < m) (by exact_mod_cast hu : (m:ℝ) ≤ p^2)
        rw [Real.log_pow] at hlog
        norm_num at hlog
        linarith
  have he : wt m.primeFactors = wt a + wt b := by
    unfold wt a b
    exact (sum_filter_add_sum_filter_not ..).symm
  rw [he]
  nlinarith only [h1,h2,hL]

theorem den_mask (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^2) :
    1 ≤ 50 * log (log p)^2 * den m.primeFactors := by
  have h : ∀ r ∈ m.primeFactors, Nat.Prime r := fun _ => Nat.prime_of_mem_primeFactors
  refine (den_bound h).trans (mul_le_mul_of_nonneg_right ?_ (den_pos h).le)
  nlinarith only [wt_mask s hm hu, llarge s]

theorem den_short (s : Scale p w) :
    1 ≤ 50 * log (log p)^2 * den (Nat.primesLE (w^300)) := by
  have h : ∀ r ∈ Nat.primesLE (w^300), Nat.Prime r := fun _ => Nat.prime_of_mem_primesLE
  have hw := wt_cap (X:=w^300) h (fun _ => Nat.le_of_mem_primesLE)
  rw [Nat.cast_pow,log_pow] at hw
  norm_num at hw
  refine (den_bound h).trans (mul_le_mul_of_nonneg_right ?_ (den_pos h).le)
  nlinarith only [hw, s.log_gap, logw1 s, llarge s]

end Yellow.YC

namespace Yellow
open Real Finset YC

theorem small_density {p w : ℕ} (s : Scale p w) :
    (1:ℝ) ≤ w * (∏ r ∈ Nat.primesLE (w^300), (1 - 1 / (r:ℝ)))^3 := by
  have ht := pow_le_pow_left₀ (by norm_num) (den_short s) 3
  rw [one_pow,mul_pow] at ht
  have hd := den_pos (D:=Nat.primesLE (w^300)) (fun _ => Nat.prime_of_mem_primesLE)
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd.le 3))
  rw [mul_pow, ← pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (50:ℝ)^3 ≤ 1000000)
    (pow_nonneg (by linarith [llarge s] : 0 ≤ log (log p)) (2*3))) (lmul s (by decide))

end Yellow

/- Finite sieve -/
namespace Yellow.YC
open Real Finset

variable {D : Finset ℕ} {m r X : ℕ}

def avoid (D : Finset ℕ) (X : ℕ) := (Icc 1 X).filter (fun n => ∀ r ∈ D, ¬r ∣ n)

theorem avoid_eq (hm : 0 < m) (X : ℕ) :
    avoid m.primeFactors X = (Icc 1 X).filter (fun k => Nat.Coprime k m) := by
  ext n
  simp only [avoid,mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h r hr hnr => ?_⟩
  · exact Nat.coprime_of_dvd fun q hq hqn hqm => h q (hq.mem_primeFactors hqm hm.ne') hqn
  · have hq : r ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd hnr (Nat.dvd_of_mem_primeFactors hr)
    exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one hq

theorem avoid_union (hD : ∀ r ∈ D, Nat.Prime r) (hr : r.Prime) (hr' : r ∉ D) (X : ℕ) :
    avoid D X = avoid (insert r D) X ∪ (avoid D (X/r)).image (r * ·) := by
  ext n
  simp only [avoid, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨hn,hx⟩,hd⟩
    by_cases hrn : r ∣ n
    · right
      obtain ⟨k,rfl⟩ := hrn
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
      refine ⟨k,⟨⟨hk,(Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [mul_comm])⟩,?_⟩,rfl⟩
      exact fun q hq hqk => hd q hq (dvd_mul_of_dvd_right hqk r)
    · left
      refine ⟨⟨hn,hx⟩,fun q hq => ?_⟩
      rcases mem_insert.mp hq with rfl|hh
      · exact hrn
      · exact hd q hh
  · rintro (⟨hx,hd⟩ | ⟨k,⟨⟨hk,hx⟩,hd⟩,rfl⟩)
    · exact ⟨hx,fun q hq => hd q (mem_insert_of_mem hq)⟩
    · refine ⟨⟨Nat.mul_pos hr.pos hk,?_⟩,fun q hq hdq => ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hr.pos).mp hx
      · rcases (hD q hq).dvd_mul.mp hdq with hqr | hqk
        · exact hr' (((Nat.prime_dvd_prime_iff_eq (hD q hq) hr).mp hqr) ▸ hq)
        · exact hd q hq hqk

theorem avoid_disjoint (D : Finset ℕ) (r X : ℕ) :
    Disjoint (avoid (insert r D) X) ((avoid D (X/r)).image (r * ·)) := by
  rw [Finset.disjoint_left]
  intro n h hn
  obtain ⟨k,_,rfl⟩ := mem_image.mp hn
  exact (mem_filter.mp h).2 r (mem_insert_self ..) (dvd_mul_right r k)

theorem avoid_harm (hD : ∀ r ∈ D, Nat.Prime r) (X : ℕ) :
    log ((X:ℝ)+1) * den D ≤ ∑ n ∈ avoid D X, (n:ℝ)⁻¹ := by
  induction D using Finset.induction_on with
  | empty =>
    have ht := log_add_one_le_harmonic X
    simpa [avoid,den,harmonic_eq_sum_Icc] using ht
  | @insert r D hr' ih =>
    have hr := hD r (mem_insert_self ..)
    have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => hD q (mem_insert_of_mem hq)
    have he : (∑ n ∈ avoid D X, (n:ℝ)⁻¹) =
        (∑ n ∈ avoid (insert r D) X, (n:ℝ)⁻¹) + 1/(r:ℝ)*(∑ n ∈ avoid D (X/r), (n:ℝ)⁻¹) := by
      rw [avoid_union hd hr hr',sum_union (avoid_disjoint D r X),sum_image]
      · simp [Finset.mul_sum,mul_comm]
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h
    have ha : (∑ n ∈ avoid D (X/r), (n:ℝ)⁻¹) ≤ ∑ n ∈ avoid D X, (n:ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_self X r))
    have hb : 0 ≤ 1 - 1/(r:ℝ) := by
      have hr1 : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<r)).mpr hr1.le)
    rw [show den (insert r D) = (1-1/(r:ℝ))*den D from prod_insert hr']
    linarith only [mul_le_mul_of_nonneg_left (ih hd) hb,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ 1/(r:ℝ) by positivity),he]

theorem avoid_error (hD : ∀ r ∈ D, Nat.Prime r) (X : ℕ) :
    |((avoid D X).card:ℝ) - X * den D| ≤ 2 ^ D.card - 1 := by
  induction D using Finset.induction_on generalizing X with
  | empty => simp [avoid,den,Nat.card_Icc]
  | @insert r D hr' ih =>
    have hr := hD r (mem_insert_self ..)
    have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => hD q (mem_insert_of_mem hq)
    have h1 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
    have he : ((avoid D X).card:ℝ) =
        (avoid (insert r D) X).card + ((avoid D (X/r)).card:ℝ) := by
      norm_cast
      rw [avoid_union hd hr hr',card_union_of_disjoint (avoid_disjoint D r X),
        card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
    have hlow : (↑(X/r):ℝ) ≤ X * (1/(r:ℝ)) := by
      rw [mul_one_div,le_div_iff₀ h1]
      exact_mod_cast Nat.div_mul_le_self X r
    have hhigh : (X:ℝ) * (1/(r:ℝ)) ≤ ↑(X/r) + 1 := by
      rw [mul_one_div,div_le_iff₀ h1,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ X hr.pos).le
    have ha := abs_le.mp (ih hd X)
    have hb := abs_le.mp (ih hd (X/r))
    rw [show den (insert r D) = (1-1/(r:ℝ))*den D from prod_insert hr',
      card_insert_of_notMem hr',pow_succ,abs_le]
    have hs := mul_le_mul_of_nonneg_right hlow (den_pos hd).le
    have ht := mul_le_mul_of_nonneg_right hhigh (den_pos hd).le
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,he,hs,ht,den_le hd]

theorem mask_card (hm : 0 < m) : (2 ^ m.primeFactors.card)^4 ≤ 16^16*m := by
  let a := m.primeFactors.filter (fun r => r < 16)
  let b := m.primeFactors.filter (fun r => ¬r < 16)
  have ha : a.card ≤ 16 := by
    simpa using card_le_card (show a ⊆ range 16 from
      fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
  have hc : a.card + b.card = m.primeFactors.card := card_filter_add_card_filter_not ..
  have hb : 16^b.card ≤ ∏ r ∈ m.primeFactors, r := by
    calc
      _ = ∏ _ ∈ b, (16:ℕ) := (prod_const _).symm
      _ ≤ ∏ r ∈ b, r := prod_le_prod' (fun r hr => le_of_not_gt (mem_filter.mp hr).2)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le' (filter_subset ..)
        (fun r hr _ => (Nat.prime_of_mem_primeFactors hr).pos)
  rw [← pow_mul, mul_comm, pow_mul,← hc,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 16) ha)
    (hb.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

theorem mask_tiny {p w : ℕ} (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^2) :
    2 ^ m.primeFactors.card * w^6 ≤ p := by
  have hw : 16 ≤ w := by have := s.big; omega
  have hx : 16^16 * w^24 ≤ p := by
    calc
      _ ≤ w^16 * w^24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 16)
      _ = w^40 := by rw [← pow_add]
      _ ≤ p := (Nat.pow_le_pow_right s.wp (by decide : 40 ≤ 5000)).trans s.w_small
  have hpow : (2 ^ m.primeFactors.card * w^6)^4 ≤ p^4 := by
    calc
      _ = (2 ^ m.primeFactors.card)^4 * w^24 := by rw [mul_pow,← pow_mul w]
      _ ≤ 16^16*m*w^24 := Nat.mul_le_mul_right _ (mask_card hm)
      _ = 16^16*w^24*m := by ac_rfl
      _ ≤ p*p^2 := Nat.mul_le_mul hx hu
      _ = p^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.pn (by decide)
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) hpow

theorem avoid_between {a b : ℕ} (hm : 0 < m) (ha : a ≤ b) :
    ((avoid m.primeFactors b).card:ℝ) = (avoid m.primeFactors a).card +
      (((Ioc a b).filter (fun k => Nat.Coprime k m)).card:ℝ) := by
  rw [avoid_eq hm,avoid_eq hm]
  norm_cast
  have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext n
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  rw [he, filter_union, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  exact fun _ hu hv => (mem_Ioc.mp (mem_filter.mp hv).1).1.not_ge
    (mem_Icc.mp (mem_filter.mp hu).1).2

end Yellow.YC

/- Primes for short intervals -/
namespace Yellow.YC
open Real Finset

variable {p w T m z : ℕ}

theorem theta_low {x : ℝ} (hx : 100000000 ≤ x) :
    x ≤ 4 * Chebyshev.theta x := by
  have hs : 1 ≤ x := by linarith
  have hr : 10000 ≤ √x := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
    linarith
  have hv : 100 ≤ √(√x) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have hg : log x ≤ √x / 16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < √(√x) by linarith)
    rw [Real.log_sqrt (by positivity),Real.log_sqrt (by linarith)] at h
    nlinarith only [h,hv,Real.sq_sqrt (Real.sqrt_nonneg x)]
  have ha : log (x+2) ≤ 1 + log x := by
    calc
      _ ≤ log (2*x) := log_le_log (by linarith) (by linarith)
      _ ≤ 1 + log x := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_two_lt_d9]
  have hb : 2 * √x * log x ≤ x/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg x),
      Real.sq_sqrt (show 0 ≤ x by linarith)]
  have hh : √x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hs)
  have hc := mul_le_mul_of_nonneg_left
    (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hs)
  linarith only [hx,hg,ha,hb,hc,hh,Chebyshev.theta_ge' hs]

def bigPrimes (T m z : ℕ) := (Nat.primesLE (T/z)).filter (fun q => T < q*q ∧ ¬q ∣ m)

theorem theta_cover (hm : 0 < m) (T z : ℕ) :
    Chebyshev.theta ((T:ℝ)/z) ≤ Chebyshev.theta (√T) + log m +
      ((bigPrimes T m z).card:ℝ) * log T := by
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,Nat.floor_div_eq_div]
  let a := Nat.primesLE ⌊√T⌋₊
  let b := m.primeFactors
  let c := bigPrimes T m z
  have hsub : Nat.primesLE (T/z) ⊆ a ∪ b ∪ c := by
    intro q hq
    by_cases h : T < q*q
    · by_cases h' : q ∣ m
      · exact mem_union_left _ (mem_union_right _
          ((Nat.prime_of_mem_primesLE hq).mem_primeFactors h' hm.ne'))
      exact mem_union_right _ (mem_filter.mpr ⟨hq,h,h'⟩)
    refine mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr
      ⟨Nat.le_floor ?_,Nat.prime_of_mem_primesLE hq⟩))
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast le_of_not_gt h
  have hc : (∑ q ∈ c, log q) ≤ c.card * log T := by
    calc
      _ ≤ ∑ _ ∈ c, log T := by
        apply sum_le_sum
        intro q hq
        have hm' := (mem_filter.mp hq).1
        exact log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hm').pos)
          (Nat.cast_le.mpr ((Nat.le_of_mem_primesLE hm').trans (Nat.div_le_self ..)))
      _ = _ := by simp
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => log q) hsub
    (fun q _ _ => log_natCast_nonneg q)
  have hu (D E : Finset ℕ) : (∑ q ∈ D ∪ E, log q) ≤
      (∑ q ∈ D, log q) + ∑ q ∈ E, log q := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => log_natCast_nonneg q)
  exact hs.trans ((hu _ _).trans (add_le_add ((hu _ _).trans (add_le_add le_rfl (log_rad hm))) hc))

theorem big_count (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^2)
    (h1 : 100 * log p ≤ (T:ℝ)/z) (h2 : 100 * √T ≤ (T:ℝ)/z) :
    (T:ℝ)/z ≤ ((bigPrimes T m z).card:ℝ) * (8 * log T) := by
  have hlog : 1000000 ≤ log p := by
    have h := llarge s
    linarith [log_le_sub_one_of_pos (show 0 < log p by linarith [s.lp])]
  have hl := theta_low (show 100000000 ≤ (T:ℝ)/z by linarith)
  have hr := Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg (T:ℝ))
  have hp : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have ht := log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < m) (by exact_mod_cast hu : (m:ℝ) ≤ p^2)
  rw [log_pow] at ht
  norm_num at ht
  linarith only [h1,h2,hl,hr,mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (T:ℝ)),
    ht, theta_cover hm T z, hlog]

theorem unique_prod {q q' z' : ℕ} (hz' : 0 < z')
    (hq : q ∈ bigPrimes T m z) (hq' : q' ∈ bigPrimes T m z')
    (he : z*q = z'*q') : q = q' := by
  obtain ⟨hp,hu,_⟩ := mem_filter.mp hq
  obtain ⟨hp',hu',_⟩ := mem_filter.mp hq'
  have h1 := Nat.prime_of_mem_primesLE hp
  have h2 := Nat.prime_of_mem_primesLE hp'
  have hdiv : q ∣ z'*q' := he ▸ dvd_mul_left q z
  rcases h1.dvd_mul.mp hdiv with h | h
  · have hbig : T < q*q' := by
      rcases le_total q q' with hle | hle
      · exact hu.trans_le (Nat.mul_le_mul_left _ hle)
      · exact hu'.trans_le (Nat.mul_le_mul_right _ hle)
    have hle := (Nat.le_div_iff_mul_le hz').mp (Nat.le_of_mem_primesLE hp')
    exact False.elim (hbig.not_ge ((Nat.mul_le_mul_right q' (Nat.le_of_dvd hz' h)).trans
      (by rwa [mul_comm])))
  exact (Nat.prime_dvd_prime_iff_eq h1 h2).mp h

theorem prod_bound {X : ℕ} (T m : ℕ) (hm : 0 < m) :
    (∑ z ∈ avoid m.primeFactors X, (bigPrimes T m z).card) ≤ (avoid m.primeFactors T).card := by
  rw [avoid_eq hm,avoid_eq hm,← Finset.card_sigma]
  apply card_le_card_of_injOn (fun v => v.1*v.2)
  · rintro ⟨z,q⟩ h
    obtain ⟨hz,hq⟩ := mem_sigma.mp h
    obtain ⟨hI,hc⟩ := mem_filter.mp hz
    obtain ⟨hp,_,hd⟩ := mem_filter.mp hq
    have h1 := Nat.prime_of_mem_primesLE hp
    have h2 := (mem_Icc.mp hI).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h2 h1.pos,?_⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hc,h1.coprime_iff_not_dvd.mpr hd⟩⟩
    change z*q ≤ T
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le h2).mp (Nat.le_of_mem_primesLE hp)
  · rintro ⟨z,q⟩ h ⟨z',q'⟩ h' he
    obtain ⟨_,hq⟩ := mem_sigma.mp h
    obtain ⟨hz',hq'⟩ := mem_sigma.mp h'
    have hz2 := (mem_Icc.mp (mem_filter.mp hz').1).1
    change z*q = z'*q' at he
    have hq1 := (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos
    obtain rfl := unique_prod hz2 hq hq' he
    obtain rfl := Nat.eq_of_mul_eq_mul_right hq1 he
    rfl

theorem weighted_count (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^2) {X : ℕ}
    (h1 : 100 * log p * X ≤ (T:ℝ)) (h2 : 100 * √T * X ≤ (T:ℝ)) :
    T * (log ((X:ℝ)+1) * den m.primeFactors) ≤
      ((avoid m.primeFactors T).card:ℝ) * (8 * log T) := by
  calc
    _ ≤ T * (∑ z ∈ avoid m.primeFactors X, (z:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (avoid_harm (fun _ => Nat.prime_of_mem_primeFactors) X)
        (by positivity)
    _ ≤ ∑ z ∈ avoid m.primeFactors X, ((bigPrimes T m z).card:ℝ) * (8*log T) := by
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hz0,hzX⟩ := mem_Icc.mp (mem_filter.mp hz).1
      have hp : 0 < (z:ℝ) := by exact_mod_cast hz0
      rw [← div_eq_mul_inv]
      apply big_count s hm hu
      · rw [le_div_iff₀ hp]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzX)
          (mul_nonneg (by norm_num) (log_natCast_nonneg p))).trans h1
      · rw [le_div_iff₀ hp]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzX) (by positivity)).trans h2
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prod_bound T m hm))
        (mul_nonneg (by norm_num) (log_natCast_nonneg T))

end Yellow.YC

/- Coprime coefficients -/
namespace Yellow.YC
open Real Finset

variable {p w T : ℕ}

theorem tlarge (s : Scale p w) (hT : (w:ℝ) * log p ≤ T) :
    (100000000:ℝ) ≤ T :=
  s.wr.trans ((le_mul_of_one_le_right (by positivity) s.lp.le).trans hT)

theorem window (s : Scale p w) (hT : (w:ℝ) * log p ≤ T) :
    ∃ X : ℕ, 100 * log p * X ≤ (T:ℝ) ∧ 100 * √T * X ≤ (T:ℝ) ∧
      log T ≤ 10 * log (log p) * log ((X:ℝ)+1) := by
  have ht := tlarge s hT
  have hs : 10000 ≤ √T := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have hL := llarge s
  by_cases h : (T:ℝ) ≤ log p ^ 4
  · refine ⟨1,?_,?_,?_⟩
    · rw [Nat.cast_one,mul_one]
      exact (mul_le_mul_of_nonneg_right (by linarith [s.wr] : (100:ℝ) ≤ w)
        (log_natCast_nonneg _)).trans hT
    · rw [Nat.cast_one,mul_one]
      nlinarith only [hs,Real.sq_sqrt (Nat.cast_nonneg T)]
    · have hl := log_le_log (by linarith : 0 < (T:ℝ)) h
      rw [log_pow] at hl
      norm_num at hl ⊢
      nlinarith only [hl,hL,Real.log_two_gt_d9]
  let y := √(√T)
  have hy : 100 ≤ y := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have hpow : y^4 = (T:ℝ) := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hy1 : log p ≤ y := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    ((le_of_not_ge h).trans hpow.ge)
  have hy2 : y ≤ √T := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hmain : 100 * √T * ⌊y⌋₊ ≤ (T:ℝ) := by
    have hxy : 100 * (⌊y⌋₊:ℝ) ≤ √T := by
      calc
        _ ≤ y*y := mul_le_mul hy (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = √T := Real.mul_self_sqrt (by positivity)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hxy (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  refine ⟨⌊y⌋₊,?_,hmain,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hy1.trans hy2) (by norm_num)) (by positivity)).trans hmain
  · have hh := log_le_log (by linarith : 0 < y) (Nat.lt_floor_add_one y).le
    unfold y at hh
    rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)] at hh
    have hlog : 0 ≤ log ((⌊y⌋₊:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) ⌊y⌋₊])
    linarith only [hh,hlog,mul_le_mul_of_nonneg_right hL hlog]

end Yellow.YC

namespace Yellow
open Real Finset YC

theorem dense_coprime {p w m T : ℕ} (s : Scale p w) (hm : 0 < m) (hm' : m ≤ p^2)
    (hT : (w:ℝ) * log p ≤ T) (_ht : T ≤ p^2) :
    (T:ℝ) ≤ w * (((Icc 1 T).filter (fun k => Nat.Coprime k m)).card : ℝ) := by
  obtain ⟨X,h1,h2,h3⟩ := window s hT
  have ht := weighted_count s hm hm' h1 h2
  rw [avoid_eq hm] at ht
  have hc := den_mask s hm hm'
  have hl := llarge s
  have hL : 0 < log (log p) := by linarith
  have hp : 0 < log T := log_pos (by linarith [tlarge s hT])
  have ha : 0 ≤ (T:ℝ) := by positivity
  have hd : 0 < den m.primeFactors := den_pos (fun _ => Nat.prime_of_mem_primeFactors)
  have he : 4000 * log (log p)^3 ≤ w :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4000:ℝ) ≤ 1000000)
      (pow_nonneg hL.le 3)).trans (lmul s (by decide))
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg ha hp.le),
    mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 50 * log (log p)^2 * T * den m.primeFactors by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 500 * log (log p)^3 by positivity),
    mul_le_mul_of_nonneg_right he
      (show 0 ≤ (((Icc 1 T).filter (fun k => Nat.Coprime k m)).card:ℝ) * log T by positivity)]

end Yellow

/- Small prime factors of the mask -/
namespace Yellow
open Finset Real

def smallPart (w m : ℕ) := ∏ r ∈ (Nat.primesLE (w^300)).filter (fun r => r ∣ m), r

namespace YS

theorem sum_mult {M r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) :
    ∑ m ∈ (Icc 1 M).filter (fun m => r ∣ m), f m =
    ∑ k ∈ Icc 1 (M/r), f (r*k) := by
  have eq : (Icc 1 M).filter (fun m => r ∣ m) = (Icc 1 (M/r)).image (r*·) := by
    ext m
    simp only [mem_filter, mem_image, mem_Icc, Nat.le_div_iff_mul_le hr]
    constructor
    · rintro ⟨⟨hm,hM⟩, ⟨k,rfl⟩⟩
      refine ⟨k, ⟨?_, by rwa [mul_comm]⟩, rfl⟩
      exact Nat.pos_of_mul_pos_left hm
    · rintro ⟨k, ⟨hk,hM⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hr hk, by rwa [mul_comm]⟩, dvd_mul_right r k⟩
  rw [eq, sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h

noncomputable def weight (D : Finset ℕ) (L : ℝ) (m : ℕ) :=
  exp ((∑ r ∈ D.filter (fun r => r ∣ m), log r) / L)

theorem sum_weight {D : Finset ℕ} {L : ℝ} (hl : 0 < L)
    (hd : ∀ r ∈ D, Nat.Prime r ∧ log r ≤ L) (M : ℕ) :
    ∑ m ∈ Icc 1 M, weight D L m ≤ M * ∏ r ∈ D, (1 + 3/(r:ℝ)) := by
  induction D using Finset.induction_on generalizing M with
  | empty => simp [weight, Nat.card_Icc]
  | @insert r D hr ih =>
    obtain ⟨hp,hL⟩ := hd r (mem_insert_self _ _)
    have hd' := fun t (ht : t ∈ D) => hd t (mem_insert_of_mem ht)
    have hmul (k : ℕ) : weight D L (r*k) = weight D L k := by
      have eq : D.filter (fun t => t ∣ r*k) = D.filter (fun t => t ∣ k) := by
        refine filter_congr fun t ht => ?_
        have htp := (hd' t ht).1
        rw [htp.dvd_mul, Nat.prime_dvd_prime_iff_eq htp hp, or_iff_right]
        exact fun h => hr (h ▸ ht)
      unfold weight
      rw [eq]
    have hw (m : ℕ) : weight (insert r D) L m ≤ weight D L m +
        (if r ∣ m then 3 * weight D L m else 0) := by
      unfold weight
      by_cases h : r ∣ m
      · rw [filter_insert, if_pos h, if_pos h, sum_insert (fun hm => hr (mem_filter.mp hm).1),
            add_div, exp_add]
        have h3 := (exp_le_exp.mpr ((div_le_one hl).mpr hL)).trans exp_one_lt_three.le
        exact (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans
          (le_add_of_nonneg_left (exp_pos _).le)
      · simp [filter_insert, h]
    let c := ∏ t ∈ D, (1 + 3/(t:ℝ))
    have hc : 0 ≤ c := prod_nonneg fun _ _ => by positivity
    calc
      _ ≤ ∑ m ∈ Icc 1 M, (weight D L m +
            if r ∣ m then 3 * weight D L m else 0) := sum_le_sum fun m _ => hw m
      _ = (∑ m ∈ Icc 1 M, weight D L m) +
            3 * ∑ k ∈ Icc 1 (M/r), weight D L k := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_mult hp.pos]
        simp_rw [hmul]
      _ ≤ M * c + 3 * (((M/r:ℕ):ℝ) * c) :=
        add_le_add (ih hd' _) (mul_le_mul_of_nonneg_left (ih hd' _) (by norm_num))
      _ ≤ M * c + 3 * (((M:ℝ)/r) * c) := by
        gcongr
        exact Nat.cast_div_le
      _ = _ := by rw [prod_insert hr]; unfold c; ring

theorem prod_weight (X : ℕ) (hx : 0 < X) :
    ∏ r ∈ Nat.primesLE X, (1 + 3/(r:ℝ)) ≤ (X:ℝ)^3 := by
  induction X, hx using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.primesLE_succ, Nat.cast_add, Nat.cast_one]
    split
    · rw [prod_insert (Nat.notMem_primesLE n), Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
      field_simp
      linarith only [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]
    · exact ih.trans (by gcongr; simp)

theorem heavy {p w m : ℕ} (s : Scale p w) (hm : √(log p) < (smallPart w m:ℝ)) :
    (w:ℝ)^1120 ≤ weight (Nat.primesLE (w^300)) (300 * log w) m := by
  have h0 : 0 < (w:ℝ) := zero_lt_one.trans s.w1
  have hp : 0 < log p := zero_lt_one.trans s.lp
  have hL := log_pos s.w1
  have hm' := log_le_log (sqrt_pos_of_pos hp) hm.le
  unfold smallPart at hm'
  rw [log_sqrt hp.le, Nat.cast_prod, log_prod] at hm'
  · unfold weight
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow, le_div_iff₀ (by positivity)]
    norm_num
    exact le_trans (by nlinarith only [s.log_gap, sq_nonneg (log w)]) hm'
  · intro r hr
    exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hr).1).2.ne_zero

end YS

theorem mask_bound {p w : ℕ} (s : Scale p w) :
    (((Icc 1 (w^120 * p)).filter (fun m => Real.sqrt (log p) < (smallPart w m:ℝ))).card:ℝ) *
      (w:ℝ)^100 ≤ p := by
  let S := (Icc 1 (w^120 * p)).filter (fun m => Real.sqrt (log p) < (smallPart w m:ℝ))
  let D := Nat.primesLE (w^300)
  let L := 300 * log w
  have h0 : 0 < (w:ℝ) := zero_lt_one.trans s.w1
  have hw := s.wp
  have hl : 0 < L := mul_pos (by norm_num) (log_pos s.w1)
  have hd : ∀ r ∈ D, Nat.Prime r ∧ log r ≤ L := by
    intro r hr
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hr
    refine ⟨hp, ?_⟩
    have h := log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle)
    rw [Nat.cast_pow, log_pow] at h
    simpa [L] using h
  apply le_of_mul_le_mul_right _ (show 0 < (w:ℝ)^1020 by positivity)
  calc
    _ = ∑ _ ∈ S, (w:ℝ)^1120 := by
      rw [sum_const, nsmul_eq_mul, mul_assoc, ← pow_add]
    _ ≤ ∑ m ∈ S, YS.weight D L m :=
      sum_le_sum fun _ hm => YS.heavy s (mem_filter.mp hm).2
    _ ≤ ∑ m ∈ Icc 1 (w^120*p), YS.weight D L m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ ((w^120*p:ℕ):ℝ) * ∏ r ∈ D, (1 + 3/(r:ℝ)) := YS.sum_weight hl hd _
    _ ≤ ((w^120*p:ℕ):ℝ) * ((w^300:ℕ):ℝ)^3 :=
      mul_le_mul_of_nonneg_left (YS.prod_weight _ (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

end Yellow

/- Disjoint large prime supports -/
namespace Yellow
open Finset Real YC
namespace YS
open ArithmeticFunction hiding log id

variable {D E : Finset ℕ} {X : ℕ}

theorem wt_bound (hD : D ⊆ Nat.primesLE X) (hX : 0 < X) : wt D ≤ 4 * log X := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hX)
  calc
    _ ≤ 4 * ∑ r ∈ D, ∑ m ∈ Icc 1 X, if r ∣ m then Λ r else 0 := by
      rw [wt, mul_sum, mul_sum]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (hD hr)
      rw [← sum_filter, sum_mult hp.pos, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, vonMangoldt_apply_prime hp]
      have hr2 : 2 ≤ (r:ℝ) := by exact_mod_cast hp.two_le
      have hq : 1 ≤ X/r := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
      have h1 : (X:ℝ) ≤ 2 * ((X/r:ℕ):ℝ) * r := by
        exact_mod_cast (Nat.lt_mul_div_succ X hp.pos).le.trans
          (show r * (X/r+1) ≤ 2*(X/r)*r by rw [mul_comm]; gcongr; omega)
      have h2 : (X:ℝ) ≤ 4 * ((X/r:ℕ):ℝ) * ((r:ℝ)-1) := by
        linarith only [h1, mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg (α:=ℝ) (X/r))]
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_right h2 (log_natCast_nonneg r)]
    _ ≤ 4 * ∑ m ∈ Icc 1 X, log X := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by norm_num)
      obtain ⟨hp,hle⟩ := mem_Icc.mp hm
      apply le_trans _ (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hle))
      rw [← sum_filter, ← vonMangoldt_sum]
      exact sum_le_sum_of_subset_of_nonneg
        (fun r hr => Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, Nat.ne_of_gt hp⟩)
        (fun _ _ _ => vonMangoldt_nonneg)
    _ = _ := by simp [Nat.card_Icc, mul_left_comm]

theorem density_bound (hD : D ⊆ Nat.primesLE X) (hX : 0 < X) :
    1 ≤ (4 + 16 * log X) * den D := by
  have hd := fun r (h : r ∈ D) => (Nat.mem_primesLE.mp (hD h)).2
  exact (den_bound hd).trans (mul_le_mul_of_nonneg_right
    (by linarith only [wt_bound hD hX]) (den_pos hd).le)

theorem smooth_upper (hd : ∀ r ∈ D, Nat.Prime r) (X : ℕ) :
    (∑ n ∈ smooth D X, (n:ℝ)⁻¹) * den D ≤ 1 := by
  induction D using Finset.induction_on with
  | empty =>
    have sub : smooth ∅ X ⊆ {1} := by
      intro n hn
      obtain ⟨hi,h⟩ := mem_filter.mp hn
      have h1 : n.primeFactors = ∅ := subset_empty.mp h
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp h1).resolve_left
        (Nat.ne_of_gt (mem_Icc.mp hi).1))
    simp only [den, prod_empty, mul_one]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (by simp)
  | @insert r D hD ih =>
    have hp := hd r (mem_insert_self ..)
    have hd' := fun t (ht : t ∈ D) => hd t (mem_insert_of_mem ht)
    have hle : (∑ n ∈ smooth (insert r D) (X/r), (n:ℝ)⁻¹) ≤
        (∑ n ∈ smooth (insert r D) X, (n:ℝ)⁻¹) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_self X r))
    have hi : (∑ n ∈ smooth (insert r D) X, (n:ℝ)⁻¹) * (1-1/(r:ℝ)) ≤
        (∑ n ∈ smooth D X, (n:ℝ)⁻¹) := by
      linarith only [smooth_sum hp hD X, mul_le_mul_of_nonneg_left hle
        (show 0 ≤ 1/(r:ℝ) by positivity)]
    have eq : den (insert r D) = (1-1/(r:ℝ)) * den D := prod_insert hD
    rw [eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hi (den_pos hd').le).trans (ih hd')

theorem log_mass (he : E ⊆ smooth D X) :
    ∑ e ∈ E, log e ≤ 7 * X * ∑ d ∈ smooth D X, (d:ℝ)⁻¹ := by
  calc
    _ ≤ ∑ e ∈ E, ∑ d ∈ smooth D X, if d ∣ e then Λ (e/d) else 0 := by
      refine sum_le_sum fun e h => ?_
      obtain ⟨hi,hs⟩ := mem_filter.mp (he h)
      obtain ⟨hp,hx⟩ := mem_Icc.mp hi
      rw [← vonMangoldt_sum, ← Nat.sum_div_divisors, ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro d hd
      have hv := Nat.dvd_of_mem_divisors hd
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hp hv).trans hx⟩,
        (Nat.primeFactors_mono hv (Nat.ne_of_gt hp)).trans hs⟩, hv⟩
    _ ≤ ∑ d ∈ smooth D X, 7 * X * (d:ℝ)⁻¹ := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      calc
        _ ≤ ∑ e ∈ Icc 1 X, if d ∣ e then Λ (e/d) else 0 := by
          refine sum_le_sum_of_subset_of_nonneg (he.trans (filter_subset ..)) ?_
          intro e _ _
          split <;> simp
        _ = Chebyshev.psi ((X/d:ℕ):ℝ) := by
          rw [← sum_filter, sum_mult hp, Chebyshev.psi, Nat.floor_natCast,
            show Icc 1 (X/d) = Ioc 0 (X/d) from Icc_succ_left_eq_Ioc _ _]
          simp [Nat.mul_div_cancel_left _ hp]
        _ ≤ (log 4 + 4) * ((X/d:ℕ):ℝ) := Chebyshev.psi_le_const_mul_self (by positivity)
        _ ≤ 7 * ((X:ℝ) / d) := mul_le_mul
          (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)])
          Nat.cast_div_le (by positivity) (by norm_num)
        _ = _ := by rw [div_eq_mul_inv, mul_assoc]
    _ = _ := (mul_sum ..).symm

theorem card_smooth (he : E ⊆ smooth D X) (hd : ∀ r ∈ D, Nat.Prime r) :
    (E.card:ℝ) * log X * den D ≤ 8 * X := by
  have hh : (E.card:ℝ) * log X ≤ 8 * X * ∑ d ∈ smooth D X, (d:ℝ)⁻¹ := by
    calc
      _ = ∑ _ ∈ E, log X := by simp
      _ ≤ ∑ e ∈ E, (log e + X * (e:ℝ)⁻¹) := by
        refine sum_le_sum fun e h => ?_
        obtain ⟨hp,hx⟩ := mem_Icc.mp (mem_filter.mp (he h)).1
        have hp' : 0 < (e:ℝ) := Nat.cast_pos.mpr hp
        have hx' : 0 < (X:ℝ) := hp'.trans_le (Nat.cast_le.mpr hx)
        have ht := log_le_sub_one_of_pos (div_pos hx' hp')
        rw [log_div hx'.ne' hp'.ne', div_eq_mul_inv] at ht
        linarith only [ht]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        have hs : (∑ e ∈ E, (e:ℝ)⁻¹) ≤ ∑ e ∈ smooth D X, (e:ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
        linarith only [log_mass he, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) X)]
  refine (mul_le_mul_of_nonneg_right hh (den_pos hd).le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (smooth_upper hd X)

theorem smooth_support (he : E ⊆ Icc 1 X) :
    E ⊆ smooth (E.biUnion Nat.primeFactors) X ∧
    E.biUnion Nat.primeFactors ⊆ Nat.primesLE X := by
  constructor
  · exact fun e h => mem_filter.mpr ⟨he h, fun r hr => mem_biUnion.mpr ⟨e,h,hr⟩⟩
  · intro r hr
    obtain ⟨e,h,hr⟩ := mem_biUnion.mp hr
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hr).trans (mem_Icc.mp (he h)).2,
       Nat.prime_of_mem_primeFactors hr⟩

theorem joint_density {G : Finset ℕ} {p w : ℕ} (s : Scale p w)
    (hx : 1 ≤ log X) (hu : D ∪ G ⊆ Nat.primesLE X)
    (hi : D ∩ G ⊆ Nat.primesLE (w^300)) :
    1 ≤ (20 * log X * (w:ℝ)^2) * (den D * den G) := by
  have h0 : 0 < (w:ℝ) := zero_lt_one.trans s.w1
  have hx' : 0 < X := Nat.pos_of_ne_zero (fun h => by norm_num [h] at hx)
  have hw := s.wp
  have hb : 4 + 16 * log ((w^300:ℕ):ℝ) ≤ (w:ℝ)^2 := by
    rw [Nat.cast_pow, log_pow]
    norm_num
    nlinarith only [s.wr, log_le_sub_one_of_pos h0]
  have hU : 1 ≤ 20 * log X * den (D ∪ G) :=
    (density_bound hu hx').trans (mul_le_mul_of_nonneg_right (by linarith only [hx])
      (den_pos fun _ h => (Nat.mem_primesLE.mp (hu h)).2).le)
  have hI : 1 ≤ (w:ℝ)^2 * den (D ∩ G) :=
    (density_bound hi (by positivity)).trans (mul_le_mul_of_nonneg_right hb
      (den_pos fun _ h => (Nat.mem_primesLE.mp (hi h)).2).le)
  have hden : den (D ∪ G) * den (D ∩ G) = den D * den G := prod_union_inter
  rw [← hden, mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hU hI

end YS

theorem product_bound {p w : ℕ} (s : Scale p w) (E F : Finset ℕ)
    (he : E ⊆ Icc 1 (w^120 * p)) (hf : F ⊆ Icc 1 (w^120 * p))
    (hd : ∀ r : ℕ, Nat.Prime r → w^300 < r → ∀ e ∈ E, r ∣ e → ∀ f ∈ F, ¬ r ∣ f) :
    (E.card:ℝ) * F.card * log p ≤ (w:ℝ)^600 * p^2 := by
  let X := w^120 * p
  let D := E.biUnion Nat.primeFactors
  let G := F.biUnion Nat.primeFactors
  obtain ⟨he',hD⟩ := YS.smooth_support he
  obtain ⟨hf',hG⟩ := YS.smooth_support hf
  have hi : D ∩ G ⊆ Nat.primesLE (w^300) := by
    intro r hr
    obtain ⟨hrD,hrG⟩ := mem_inter.mp hr
    obtain ⟨e,hem,her⟩ := mem_biUnion.mp hrD
    obtain ⟨f,hfm,hfr⟩ := mem_biUnion.mp hrG
    have hrp := Nat.prime_of_mem_primeFactors her
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun h =>
      hd r hrp h e hem (Nat.dvd_of_mem_primeFactors her) f hfm
        (Nat.dvd_of_mem_primeFactors hfr)), hrp⟩
  have hdp := fun r (h : r ∈ D) => (Nat.mem_primesLE.mp (hD h)).2
  have hgp := fun r (h : r ∈ G) => (Nat.mem_primesLE.mp (hG h)).2
  have hw := s.wp
  have hp := s.pn
  have hx : log p ≤ log X := log_le_log (Nat.cast_pos.mpr hp)
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
  have hl : 0 < log X := (zero_lt_one.trans s.lp).trans_le hx
  have hs := YS.joint_density s (s.lp.le.trans hx) (union_subset hD hG) hi
  have hfg : (E.card * log X * den D) * (F.card * log X * den G) ≤
      (8 * X:ℝ) * (8 * X) := mul_le_mul (YS.card_smooth he' hdp) (YS.card_smooth hf' hgp)
        (mul_nonneg (by positivity) (den_pos hgp).le) (by positivity)
  have hr : 1280 * (w:ℝ)^242 ≤ (w:ℝ)^600 := by
    calc
      _ ≤ (w:ℝ)^358 * (w:ℝ)^242 := mul_le_mul_of_nonneg_right
        ((show (1280:ℝ) ≤ w by linarith only [s.wr]).trans
          (le_self_pow₀ s.w1.le (by decide))) (by positivity)
      _ = _ := by rw [← pow_add]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ (E.card:ℝ) * F.card * log X * log X := by gcongr
    _ ≤ E.card * F.card * log X * log X *
          ((20 * log X * (w:ℝ)^2) * (den D * den G)) :=
      le_mul_of_one_le_right (by positivity) hs
    _ = ((E.card * log X * den D) * (F.card * log X * den G)) *
          (20 * log X * (w:ℝ)^2) := by ring
    _ ≤ ((8 * X:ℝ) * (8 * X)) * (20 * log X * (w:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hfg (by positivity)
    _ = 1280 * (w:ℝ)^242 * (p:ℝ)^2 * log X := by
      rw [show (X:ℝ) = (w:ℝ)^120 * p by simp [X]]
      ring
    _ ≤ _ := by gcongr

end Yellow

/- Large prime factors of the mask -/
namespace Yellow
open Finset Real

noncomputable def remWt (w m : ℕ) : ℝ :=
  ∑ r ∈ m.primeFactors.filter (fun r => w^300 < r), 1/(r:ℝ)

namespace YC
variable {M N w m r : ℕ}

theorem sq_tail (hN : 0 < N) (M : ℕ) :
    (∑ r ∈ Ioc N M, (1/(r:ℝ))^2) ≤ 1/(N:ℝ) := by
  by_cases h : N ≤ M
  · have hc : (∑ r ∈ Ioc N M, (1/(r:ℝ))^2) + 1/(M:ℝ) ≤ 1/(N:ℝ) := by
      induction M, h using Nat.le_induction with
      | base => simp
      | succ M h ih =>
        have hp : 0 < (M:ℝ) := by exact_mod_cast (hN.trans_le h)
        have hs : (1/((M:ℝ)+1))^2 + 1/((M:ℝ)+1) ≤ 1/(M:ℝ) := by
          field_simp
          linarith
        rw [sum_Ioc_succ_top h,Nat.cast_add,Nat.cast_one]
        linarith only [ih,hs]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(M:ℝ))).trans hc
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

theorem rem_mean (M : ℕ) (hw : 0 < w) :
    (∑ m ∈ Icc 1 M, remWt w m) ≤ (M:ℝ) * (1/((w^300:ℕ):ℝ)) := by
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ r ∈ Ioc (w^300) M, if r ∣ m then 1/(r:ℝ) else 0 := by
      refine sum_le_sum fun m hm => ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      obtain ⟨hp,hw⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hw,
        (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hm).2⟩,
        Nat.dvd_of_mem_primeFactors hp⟩
    _ ≤ (M:ℝ) * ∑ r ∈ Ioc (w^300) M, (1/(r:ℝ))^2 := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,card_dvd_Icc,sq,← mul_assoc,mul_one_div (M:ℝ)]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity : 0 ≤ 1/(r:ℝ))
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_tail (pow_pos hw 300) M) (by positivity)

theorem rem_filter (M : ℕ) (hw : 0 < w) :
    (((Icc 1 M).filter (fun m => 1 < (w:ℝ)^60 * remWt w m)).card:ℝ) ≤
      (w:ℝ)^60 * ((M:ℝ) * (1/((w^300:ℕ):ℝ))) := by
  let B := (Icc 1 M).filter (fun m => 1 < (w:ℝ)^60 * remWt w m)
  calc
    _ = ∑ _ ∈ B, (1:ℝ) := by simp [B]
    _ ≤ ∑ m ∈ B, (w:ℝ)^60 * remWt w m :=
      sum_le_sum fun m hm => (mem_filter.mp hm).2.le
    _ ≤ ∑ m ∈ Icc 1 M, (w:ℝ)^60 * remWt w m := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun m _ _ => ?_)
      exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rem_mean M hw) (by positivity)

end YC

variable {p w : ℕ}

theorem remWt_bound (s : Scale p w) :
    (((Icc 1 (w^120*p)).filter (fun m => 1 < (w:ℝ)^60 * remWt w m)).card:ℝ)
      * (w:ℝ)^100 ≤ p := by
  have hw := zero_lt_one.trans s.w1
  refine (mul_le_mul_of_nonneg_right (YC.rem_filter (w^120*p) s.wp)
    (show 0 ≤ (w:ℝ)^100 by positivity)).trans ?_
  push_cast
  rw [mul_one_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = p * (w:ℝ)^280 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.w1.le (by decide)) (by positivity)

end Yellow

/- Common holes force sparse anchors -/
namespace Yellow.YC
open Finset Real
variable {M w m r : ℕ}

theorem rem_cover {F : Finset ℕ} (hm : 0 < m) (hd : Nat.Coprime r m)
    (hf : F ⊆ Icc 1 M)
    (block : ∀ f ∈ F, r ∣ f → ∃ q : ℕ, Nat.Prime q ∧ w^300 < q ∧ q ∣ m ∧ q ∣ f) :
    ((F.filter (fun f => r ∣ f)).card:ℝ) ≤ (M:ℝ)/r * remWt w m := by
  let B := m.primeFactors.filter (fun q => w^300 < q)
  let V := fun q => (Icc 1 M).filter (fun f => r*q ∣ f)
  have hsub : (F.filter (fun f => r ∣ f)) ⊆ B.biUnion V := by
    intro f h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨q,hp,hb,hqm,hqf⟩ := block f h1 h2
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hp.mem_primeFactors hqm hm.ne',hb⟩,
      mem_filter.mpr ⟨hf h1,(hd.of_dvd_right hqm).mul_dvd_of_dvd_of_dvd h2 hqf⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,remWt,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [show (V q).card = M/(r*q) from card_dvd_Icc .., mul_one_div, div_div, ← Nat.cast_mul]
  exact Nat.cast_div_le

theorem inv_primes {p : ℕ} (s : Scale p w) {B : Finset ℕ}
    (hb : B ⊆ Nat.primesLE (5*p)) : (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w := by
  have hp : 0 < p := s.pn
  have hl : 0 < log p := zero_lt_one.trans s.lp
  have hpr : ∀ r ∈ B, Nat.Prime r := fun _ h => Nat.prime_of_mem_primesLE (hb h)
  have hd := den_pos hpr
  have hx : 0 < 4 + 16 * log ((5*p:ℕ):ℝ) := by
    have := log_natCast_nonneg (5*p)
    positivity
  have hlog := log_le_log (by norm_num) (YS.density_bound hb (by positivity))
  rw [log_one,log_mul hx.ne' hd.ne'] at hlog
  have hr : ∀ r ∈ B, 0 < 1 - 1/(r:ℝ) := by
    intro r h
    have h1 : 1 < (r:ℝ) := by exact_mod_cast (hpr r h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<r)).mpr h1)
  have hm : (∑ r ∈ B, 1/(r:ℝ)) ≤ -log (den B) := by
    rw [den,log_prod (fun r h => (hr r h).ne'),← sum_neg_distrib]
    exact sum_le_sum fun r h => by linarith only [log_le_sub_one_of_pos (hr r h)]
  have hcap : 4 + 16 * log ((5*p:ℕ):ℝ) ≤ 100 * log p := by
    rw [Nat.cast_mul, Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith only [s.lp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have h1 := log_le_log hx hcap
  rw [log_mul (by norm_num) hl.ne'] at h1
  have h2 : log (log p) ≤ w := by
    by_cases hu : 1 ≤ log (log p)
    · exact (le_self_pow₀ hu (by decide : (200:ℕ) ≠ 0)).trans s.log_low
    · exact (le_of_not_ge hu).trans s.w1.le
  linarith only [s.wr,h1,h2,hm,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

theorem keep {p : ℕ} (s : Scale p w) (B F : Finset ℕ)
    (hb : B ⊆ Nat.primesLE (5*p)) (hf : p ≤ w^31 * F.card)
    (hc : ∀ r ∈ B, ((F.filter (fun f => r ∣ f)).card:ℝ) * (w:ℝ)^60 ≤ (↑(5*p):ℝ)/r) :
    p ≤ w^32 * (F \ B.biUnion (fun r => F.filter (fun f => r ∣ f))).card := by
  let V := fun r : ℕ => F.filter (fun f => r ∣ f)
  let C := B.biUnion V
  have hz : C.card * w^60 ≤ (5*p) * (2*w) := by
    have h : (C.card:ℝ) * (w:ℝ)^60 ≤ ((5*p:ℕ):ℝ) * (2*w) := by
      calc
        _ ≤ (↑(∑ r ∈ B, (V r).card):ℝ) * (w:ℝ)^60 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
        _ ≤ ((5*p:ℕ):ℝ) * ∑ r ∈ B, 1/(r:ℝ) := by
          rw [Nat.cast_sum, sum_mul, mul_sum]
          refine sum_le_sum fun r hr => ?_
          rw [mul_one_div]
          exact hc r hr
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_primes s hb) (by positivity)
    exact_mod_cast h
  have hw : 20 ≤ w := by have := s.big; omega
  have hw2 : 20 * w^32 ≤ w^60 := by
    calc
      _ ≤ w * w^32 := Nat.mul_le_mul_right _ hw
      _ = w^33 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.wp (by decide)
  have hbig : 2*(w^31*C.card) ≤ p := by
    apply le_of_mul_le_mul_right _ (pow_pos s.wp 60)
    calc
      _ = 2*w^31*(C.card*w^60) := by ring
      _ ≤ 2*w^31*((5*p)*(2*w)) := Nat.mul_le_mul_left _ hz
      _ = p*(20*w^32) := by ring
      _ ≤ _ := Nat.mul_le_mul_left p hw2
  have hs : F ⊆ (F \ C) ∪ C := by
    intro f h
    by_cases h' : f ∈ C
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  have hle := hf.trans (Nat.mul_le_mul_left (w^31) ((card_le_card hs).trans (card_union_le ..)))
  rw [mul_add] at hle
  calc
    p ≤ 2 * (w^31 * (F \ C).card) := by omega
    _ ≤ w * (w^31 * (F \ C).card) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← mul_assoc, ← pow_succ']

end Yellow.YC

namespace Yellow
open Finset Real
variable {p w : ℕ}

/-- E are possible anchors, F a common set of missing smaller candidates. Every candidate sharing a large prime with an anchor must share a large factor with the corresponding mask. -/
theorem spread_bound (s : Scale p w) (E F : Finset ℕ)
    (he : E ⊆ Icc 1 (w^120*p)) (hf : F ⊆ Icc 1 (5*p))
    (hf' : p ≤ w^31 * F.card)
    (block : ∀ e ∈ E, ∃ m : ℕ, 0 < m ∧ Nat.Coprime e m ∧
      (w:ℝ)^60 * remWt w m ≤ 1 ∧
      ∀ r : ℕ, Nat.Prime r → w^300 < r → r ∣ e → ∀ f ∈ F, r ∣ f →
        ∃ q : ℕ, Nat.Prime q ∧ w^300 < q ∧ q ∣ m ∧ q ∣ f) :
    (E.card:ℝ) * Real.log p ≤ (w:ℝ)^650 * p := by
  let B := (Nat.primesLE (5*p)).filter (fun r => w^300 < r ∧ ∃ e ∈ E, r ∣ e)
  let G := F \ B.biUnion (fun r => F.filter (fun f => r ∣ f))
  have hg : p ≤ w^32 * G.card := by
    refine YC.keep s B F (filter_subset ..) hf' ?_
    intro r hr
    obtain ⟨h0,h1,e,hem,hre⟩ := mem_filter.mp hr
    obtain ⟨m,hmp,hme,hmw,hblock⟩ := block e hem
    have h := YC.rem_cover hmp (hme.of_dvd_left hre) hf
      (hblock r (Nat.prime_of_mem_primesLE h0) h1 hre)
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (w:ℝ)^60)).trans ?_
    rw [mul_assoc, mul_comm (remWt w m)]
    exact mul_le_of_le_one_right (by positivity) hmw
  have hl : 5 ≤ w^120 := by
    have hw : 5 ≤ w := by have := s.big; omega
    exact hw.trans (Nat.le_self_pow (by decide) w)
  have hsub : G ⊆ Icc 1 (w^120*p) :=
    sdiff_subset.trans (hf.trans (Icc_subset_Icc_right (Nat.mul_le_mul_right _ hl)))
  have hprod : (E.card:ℝ) * G.card * log p ≤ (w:ℝ)^600 * p^2 := by
    refine product_bound s E G he hsub ?_
    intro r hr h1 e hem hre f hfm hrf
    obtain ⟨hF,hout⟩ := mem_sdiff.mp hfm
    obtain ⟨hf1,hf2⟩ := mem_Icc.mp (hf hF)
    have hrB : r ∈ B := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hf1 hrf).trans hf2,hr⟩,h1,e,hem,hre⟩
    exact hout (mem_biUnion.mpr ⟨r,hrB,mem_filter.mpr ⟨hF,hrf⟩⟩)
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr s.pn
  have hx : (p:ℝ) ≤ (w:ℝ)^32 * G.card := by exact_mod_cast hg
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (E.card:ℝ) * log p * ((w:ℝ)^32 * G.card) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by positivity) (log_natCast_nonneg p))
    _ = (w:ℝ)^32 * (E.card * G.card * log p) := by ring
    _ ≤ (w:ℝ)^32 * ((w:ℝ)^600 * p^2) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (w:ℝ)^632 * p * p := by ring
    _ ≤ _ := by gcongr; exact s.w1.le; decide

end Yellow

/- Overlap of forced sets -/
namespace Yellow.YS.Big
open Finset Real
open scoped Classical
noncomputable section

variable {p w N r q T : ℕ} {D : Finset ℕ}

def mass (D : Finset ℕ) := ∑ r ∈ D, (r:ℝ)⁻¹

theorem mass_nonneg (D : Finset ℕ) : 0 ≤ mass D :=
  sum_nonneg fun _ _ => by positivity

def slots (N q T : ℕ) := (used N).filter fun x => q ∣ x ∧ x ≤ q*T

theorem slots_bound (N q T : ℕ) : (slots N q T).card ≤ N :=
  (card_le_card (filter_subset _ _)).trans_eq (used_card N)

theorem overlap (N T : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hne : q ≠ r) :
    ((slots N q T).filter fun x => r ∣ x).card ≤ T/r := by
  calc
    _ ≤ ((Icc 1 (q*T)).filter fun x => q*r ∣ x).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,hrx⟩ := mem_filter.mp hx
      obtain ⟨hu,hqx,hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨used_pos hu,hle⟩,
        ((Nat.coprime_primes hq hr).mpr hne).mul_dvd_of_dvd_of_dvd hqx hrx⟩
    _ = _ := by rw [card_dvd_Icc, Nat.mul_div_mul_left _ _ hq.pos]

theorem mass_slots (N : ℕ) (T : ℕ → ℕ) (hp : ∀ q ∈ D, Nat.Prime q) :
    (∑ q ∈ D, ((slots N q (T q)).card:ℝ)) ≤ N + mass D * ∑ q ∈ D, (T q:ℝ) := by
  let F (q : ℕ) := slots N q (T q)
  let G (q : ℕ) := (F q).filter fun x => ∀ r ∈ D.erase q, ¬r ∣ x
  have hdis : (D : Set ℕ).PairwiseDisjoint G := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxr := (mem_filter.mp (mem_filter.mp hy).1).2.1
    exact (mem_filter.mp hx).2 r (mem_erase.mpr ⟨hne.symm,hr⟩) hxr
  have hc : (∑ q ∈ D, (G q).card) ≤ N := by
    rw [← card_biUnion hdis, ← used_card N]
    apply card_le_card
    intro x hx
    obtain ⟨q,_,hg⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (mem_filter.mp hg).1).1
  calc
    _ ≤ ∑ q ∈ D, (((G q).card:ℝ) + mass D * T q) := by
      refine sum_le_sum fun q hq => ?_
      let V (r : ℕ) := (F q).filter fun x => r ∣ x
      have sub : F q ⊆ G q ∪ (D.erase q).biUnion V := by
        intro x hx
        by_cases h : ∀ r ∈ D.erase q, ¬r ∣ x
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
        push Not at h
        obtain ⟨r,hr,hrx⟩ := h
        exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,hrx⟩⟩)
      have h1 : (F q).card ≤ (G q).card + ∑ r ∈ D.erase q, (V r).card :=
        (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
      have h2 : (∑ r ∈ D.erase q, ((V r).card:ℝ)) ≤ mass D * T q := by
        calc
          _ ≤ ∑ r ∈ D.erase q, (r:ℝ)⁻¹ * T q := by
            refine sum_le_sum fun r hr => ?_
            obtain ⟨hne,hd⟩ := mem_erase.mp hr
            rw [mul_comm, ← div_eq_mul_inv]
            exact (Nat.cast_le.mpr (overlap N (T q) (hp q hq) (hp r hd) hne.symm)).trans
              Nat.cast_div_le
          _ ≤ _ := by
            rw [mass, sum_mul]
            exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
      have h3 := Nat.cast_le (α:=ℝ) |>.mpr h1
      rw [Nat.cast_add, Nat.cast_sum] at h3
      exact h3.trans (add_le_add le_rfl h2)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
      exact add_le_add (Nat.cast_le.mpr hc) le_rfl

theorem log_root (s : Scale p w) : (log p)^2 ≤ p :=
  (pow_le_pow_right₀ s.lp.le (by decide : 2 ≤ 10)).trans s.log_small

theorem prime_count (s : Scale p w) (hd : D ⊆ Nat.primesLE p) :
    (D.card:ℝ) * log p ≤ 7 * p := by
  have h0 := zero_lt_one.trans s.lp
  have hπ := Chebyshev.pi_le_log4_mul_div s.p1
  rw [Nat.floor_natCast, log_sqrt (by positivity)] at hπ
  have hs : √(p:ℝ) * log p ≤ p := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) p), log_root s,
      sq_nonneg (√(p:ℝ) - log p)]
  have h : (D.card:ℝ) ≤ Nat.primeCounting p := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast card_le_card hd
  calc
    _ ≤ (log 4 * p / (log p / 2) + √(p:ℝ)) * log p :=
      mul_le_mul_of_nonneg_right (h.trans hπ) h0.le
    _ = 2 * log 4 * p + √(p:ℝ) * log p := by field_simp
    _ ≤ _ := by
      have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
      linarith only [hs,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) p)]

def above (p t : ℕ) := (Nat.primesLE t).filter fun r => p < r^2

theorem log_above (s : Scale p w) (hr : r ∈ above p T) : log p ≤ 2 * log r := by
  have h := log_le_log (Nat.cast_pos.mpr s.pn) (Nat.cast_le.mpr (mem_filter.mp hr).2.le)
  rw [Nat.cast_pow, log_pow] at h
  norm_num at h
  exact h

theorem above_count (s : Scale p w) (t : ℕ) : ((above p t).card:ℝ) * log p ≤ 6 * t := by
  calc
    _ = ∑ _ ∈ above p t, log p := by simp
    _ ≤ ∑ r ∈ above p t, 2 * log r := sum_le_sum fun _ hr => log_above s hr
    _ ≤ 2 * ∑ r ∈ Nat.primesLE t, log r := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun r _ _ => mul_nonneg (by norm_num) (log_natCast_nonneg r))
    _ = 2 * Chebyshev.theta t := by rw [Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := by
      have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
      linarith only [Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) t),
        mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) t)]

theorem slots_above (s : Scale p w) (v : Window p N) (T : ℕ → ℕ) :
    (∑ q ∈ above p p, ((slots N q (T q)).card:ℝ)) ≤ 4 * N := by
  have hl := zero_lt_one.trans s.lp
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ ∑ q ∈ above p p, ∑ x ∈ used N, if q ∣ x then 2 * log q else 0 := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul (Nat.cast_le.mpr (card_le_card ?_)) (log_above s hq) hl.le (by positivity)
      intro x hx
      obtain ⟨hu,hqx,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hu,hqx⟩
    _ ≤ ∑ _x ∈ used N, 4 * log p := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_filter, ← mul_sum]
      have h := log_le_log (Nat.cast_pos.mpr (used_pos hx)) (Nat.cast_le.mpr (v.small hx).le)
      rw [Nat.cast_pow, log_pow] at h
      norm_num at h
      have hsum : (∑ q ∈ (above p p).filter fun q => q ∣ x, log q) ≤ log x := by
        refine le_trans ?_ (YC.log_rad (used_pos hx))
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => log_natCast_nonneg q)
        intro q hq
        obtain ⟨hq,hqx⟩ := mem_filter.mp hq
        exact (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).mem_primeFactors
          hqx (used_pos hx).ne'
      linarith only [hsum,h]
    _ = _ := by rw [sum_const, used_card, nsmul_eq_mul]; ring

theorem cofactor_count (s : Scale p w) (D : Finset ℕ) (ht : T ≤ p) :
    ((YC.smooth (D ∪ above p p) T).card:ℝ) ≤ 1 + (mass D + 6 / log p) * T := by
  let V (r : ℕ) := (Icc 1 T).filter fun k => r ∣ k
  have hs : YC.smooth (D ∪ above p p) T ⊆ {1} ∪ (D.biUnion V ∪ above p T) := by
    intro k hk
    obtain ⟨hi,hD⟩ := mem_filter.mp hk
    obtain ⟨h0,hk⟩ := mem_Icc.mp hi
    by_cases h1 : k = 1
    · exact mem_union_left _ (mem_singleton.mpr h1)
    apply mem_union_right
    have hr := Nat.minFac_prime h1
    have hd := Nat.minFac_dvd k
    rcases mem_union.mp (hD (hr.mem_primeFactors hd (Nat.ne_of_gt h0))) with hm|hm
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hm,mem_filter.mpr ⟨hi,hd⟩⟩)
    have hbig := (mem_filter.mp hm).2
    have hp : k.Prime := by
      by_contra h
      exact hbig.not_ge ((Nat.minFac_sq_le_self h0 h).trans (hk.trans ht))
    rw [hp.minFac_eq] at hbig
    exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hk,hp⟩,hbig⟩)
  have hsum : ((D.biUnion V).card:ℝ) ≤ mass D * T := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum,mass,sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [show (V r).card = T/r from card_dvd_Icc T r, mul_comm, ← div_eq_mul_inv]
    exact Nat.cast_div_le
  have hb : ((above p T).card:ℝ) ≤ (6 / log p) * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (zero_lt_one.trans s.lp)]
    exact above_count s T
  have h := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [card_singleton, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [add_mul]
  exact hc.trans (add_le_add le_rfl (add_le_add hsum hb))

end
end Yellow.YS.Big

/- Control of small prime divisors -/
namespace Yellow.YS.Big
open Finset Real
open scoped Classical
noncomputable section

variable {p w N q i T : ℕ} {D : Finset ℕ}

def roots (p w N : ℕ) := (Nat.primesLE p).filter fun q =>
  q^2 ≤ p ∧ ∃ i, 2 ≤ i ∧ i+2 ≤ N ∧ q ∣ a i ∧ w^120*p < a (i+2)

def cut (p w q : ℕ) : ℕ := (w^120*p)/q

theorem force_slots (s : Scale p w) (v : Window p N)
    (hi : 2 ≤ i) (hn : i+2 ≤ N) (hq : Nat.Prime q) (hd : q ∣ a i)
    (ht : (w:ℝ) * log p ≤ T) (htp : T ≤ p^2) (hcap : q*T ≤ a (i+2)) :
    (T:ℝ) ≤ w * ((slots N q T).card:ℝ) := by
  have hm := a_pos (i+1) (by omega)
  have hx := v.bounded (by omega : 1 ≤ i+1) (by omega)
  refine (dense_coprime s hm hx.le ht htp).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity))
  apply card_le_card_of_injOn (q*·)
  · intro k hk
    obtain ⟨hi',hc⟩ := mem_filter.mp hk
    obtain ⟨hk,hle⟩ := mem_Icc.mp hi'
    have hqk := Nat.mul_le_mul_left q hle
    refine mem_filter.mpr ⟨?_,dvd_mul_right ..,hqk⟩
    change q*k ∈ used N
    rcases (hqk.trans hcap).eq_or_lt with he|h
    · exact he.symm ▸ a_mem (by omega : 1 ≤ i+2) hn
    exact Window.force_all hi (by omega) hq hd hk hc h
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h

theorem cut_half (s : Scale p w) (hq : q ∈ Nat.primesLE p) :
    (w:ℝ)^120 * p * (q:ℝ)⁻¹ ≤ 2 * cut p w q := by
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
  have hw := s.wp
  have hc : 1 ≤ cut p w q := (Nat.le_div_iff_mul_le hp.pos).mpr
    (by rw [one_mul]; exact hle.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
  exact_mod_cast (Nat.lt_mul_div_succ (w^120*p) hp.pos).le.trans
    (show q * (cut p w q+1) ≤ 2 * cut p w q * q by rw [mul_comm]; gcongr; omega)

theorem cut_tall (s : Scale p w) (hq : q ∈ Nat.primesLE p) (hsq : q^2 ≤ p) :
    (w:ℝ) * log p ≤ cut p w q := by
  have h0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hq).pos
  have h1 : (q:ℝ)^2 ≤ p := by exact_mod_cast hsq
  have h2 : log p * q ≤ p := by
    nlinarith only [sq_nonneg (log p - q),log_root s,h1]
  have h3 : 2 * (w:ℝ) ≤ (w:ℝ)^120 :=
    (show 2 * (w:ℝ) ≤ (w:ℝ)^2 by nlinarith only [s.wr]).trans
      (pow_le_pow_right₀ s.w1.le (by decide))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (cut_half s hq)
  rw [← div_eq_mul_inv,le_div_iff₀ h0]
  calc
    _ = 2 * w * (log p * q) := by ring
    _ ≤ _ := mul_le_mul h3 h2 (mul_nonneg (log_natCast_nonneg p) h0.le) (by positivity)

theorem root_force (s : Scale p w) (v : Window p N) (h : q ∈ roots p w N) :
    (cut p w q:ℝ) ≤ w * ((slots N q (cut p w q)).card:ℝ) := by
  obtain ⟨hq,hsq,i,hi,hn,hd,hcap⟩ := mem_filter.mp h
  refine force_slots s v hi hn (Nat.prime_of_mem_primesLE hq) hd
    (cut_tall s hq hsq) ?_ ((Nat.mul_div_le _ _).trans hcap.le)
  have hw : w^120 ≤ p :=
    (Nat.pow_le_pow_right s.wp (by decide : 120 ≤ 5000)).trans s.w_small
  rw [sq]
  exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_right _ hw)

theorem small_mass (s : Scale p w) (h : (w:ℝ)^120 * mass D ≤ 24 * w) :
    2 * (w:ℝ) * mass D ≤ 1 := by
  have hw := s.wp
  apply le_of_mul_le_mul_right _ (show 0 < (w:ℝ)^120 by positivity)
  calc
    _ = 2 * w * ((w:ℝ)^120 * mass D) := by ring
    _ ≤ 2 * w * (24 * (w:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 48 * (w:ℝ)^2 := by ring
    _ ≤ (w:ℝ)^118 * (w:ℝ)^2 := mul_le_mul_of_nonneg_right
      ((show (48:ℝ) ≤ w by linarith only [s.wr]).trans (le_self_pow₀ s.w1.le (by decide)))
      (by positivity)
    _ = _ := by rw [←pow_add,one_mul]

theorem tighten (s : Scale p w) (v : Window p N) (hd : D ⊆ roots p w N)
    (h : (w:ℝ)^120 * mass D ≤ 24 * w) : (w:ℝ)^120 * mass D ≤ 16 * w := by
  have hN : (N:ℝ) ≤ 4 * p := by exact_mod_cast v.size
  have hQ := fun q (hq : q ∈ D) => (mem_filter.mp (hd hq)).1
  have hT : (∑ q ∈ D, (cut p w q:ℝ)) ≤ 8 * w * p := by
    have hl : (∑ q ∈ D, (cut p w q:ℝ)) ≤
        w * (N + mass D * ∑ q ∈ D, (cut p w q:ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mass_slots N (cut p w) (fun q hq => Nat.prime_of_mem_primesLE (hQ q hq)))
        (Nat.cast_nonneg (α:=ℝ) w))
      rw [mul_sum]
      exact sum_le_sum (fun _ hq => root_force s v (hd hq))
    have ht : 0 ≤ ∑ q ∈ D, (cut p w q:ℝ) := sum_nonneg fun _ _ => by positivity
    linarith only [hl, mul_le_mul_of_nonneg_right (small_mass s h) ht,
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) w)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr s.pn)
  calc
    _ = ∑ q ∈ D, (w:ℝ)^120 * p * (q:ℝ)⁻¹ := by rw [mass,←mul_sum]; ring
    _ ≤ ∑ q ∈ D, 2 * (cut p w q:ℝ) := sum_le_sum fun q hq => cut_half s (hQ q hq)
    _ ≤ _ := by rw [← mul_sum]; linarith only [hT]

theorem root_mass (s : Scale p w) (v : Window p N) (hd : D ⊆ roots p w N) :
    (w:ℝ)^120 * mass D ≤ 16 * w := by
  induction D using Finset.induction_on with
  | empty => simp [mass]
  | @insert q D hq ih =>
    have hr := hd (mem_insert_self ..)
    have hN := (slots_bound N q (cut p w q)).trans v.size
    have ht : ((slots N q (cut p w q)).card:ℝ) ≤ 4 * p := by exact_mod_cast hN
    have h1 : (w:ℝ)^120 * (q:ℝ)⁻¹ ≤ 8 * w := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr s.pn)
      linarith only [cut_half s (mem_filter.mp hr).1,root_force s v hr,
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) w)]
    have h2 := ih ((subset_insert q D).trans hd)
    apply tighten s v hd
    rw [mass,sum_insert hq]
    unfold mass at h2
    linarith only [h1,h2]

end
end Yellow.YS.Big

/- Few terms above the cutoff -/
namespace Yellow
open Finset Real
open scoped Classical
namespace YS.Big
noncomputable section

variable {p w N q k : ℕ}

def allowed (p w N : ℕ) := roots p w N ∪ above p p

theorem allowed_sub (p w N : ℕ) : allowed p w N ⊆ Nat.primesLE p :=
  union_subset (filter_subset ..) (filter_subset ..)

theorem allowed_slots (s : Scale p w) (v : Window p N) (T : ℕ → ℕ) :
    (∑ q ∈ allowed p w N, ((slots N q (T q)).card:ℝ)) ≤
      5 * N + mass (roots p w N) * ∑ q ∈ allowed p w N, (T q:ℝ) := by
  let B := roots p w N
  let F := fun q => ((slots N q (T q)).card:ℝ)
  have hs : (∑ q ∈ B, (T q:ℝ)) ≤ ∑ q ∈ allowed p w N, (T q:ℝ) :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => by positivity)
  have hp := fun q (h : q ∈ B) => Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  calc
    _ ≤ (∑ q ∈ B, F q) + ∑ q ∈ above p p, F q := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ ≤ (N + mass B * ∑ q ∈ B, (T q:ℝ)) + 4 * N :=
      add_le_add (mass_slots N T hp) (slots_above s v T)
    _ ≤ _ := by
      change _ ≤ 5 * N + mass B * _
      linarith only [mul_le_mul_of_nonneg_left hs (mass_nonneg B)]

def peaks (p N q : ℕ) := insert 0 ((Icc 1 p).filter fun k => Route N q k)

def peak (p N q : ℕ) := (peaks p N q).max' (insert_nonempty _ _)

theorem peak_cases (p N q : ℕ) : peak p N q = 0 ∨
    peak p N q ≤ p ∧ Route N q (peak p N q) := by
  have hm : peak p N q ∈ peaks p N q := max'_mem ..
  exact (mem_insert.mp hm).imp_right fun h =>
    ⟨(mem_Icc.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩

theorem peak_le (p N q : ℕ) : peak p N q ≤ p := by
  rcases peak_cases p N q with h|h
  · rw [h]; exact Nat.zero_le _
  exact h.1

theorem le_peak (v : Window p N) (r : Route N q k) : k ≤ peak p N q :=
  le_max' (peaks p N q) _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨r.pos,v.coeff r⟩,r⟩))

theorem peak_bound (s : Scale p w) (v : Window p N) (q : ℕ) :
    (peak p N q:ℝ) ≤ w * ((slots N q (peak p N q)).card:ℝ) + w * log p := by
  by_cases ht : (w:ℝ) * log p ≤ peak p N q
  · have hw := s.wp
    have hl := zero_lt_one.trans s.lp
    apply le_add_of_le_of_nonneg _ (by positivity)
    rcases peak_cases p N q with h|⟨h,hq,i,hi,hn,hd,he⟩
    · rw [h,Nat.cast_zero]; positivity
    exact force_slots s v hi hn hq hd ht (h.trans (Nat.le_self_pow (by decide) _)) he.ge
  exact le_add_of_nonneg_of_le (by positivity) (le_of_not_ge ht)

theorem sum_peak (s : Scale p w) (v : Window p N) :
    (∑ q ∈ allowed p w N, (peak p N q:ℝ)) ≤ 54 * w * p := by
  let D := allowed p w N
  have ht : 0 ≤ ∑ q ∈ D, (peak p N q:ℝ) := sum_nonneg fun _ _ => by positivity
  have hm := root_mass s v (Subset.refl (roots p w N))
  have hh := small_mass s (hm.trans (mul_le_mul_of_nonneg_right
    (show (16:ℝ) ≤ 24 by norm_num) (by positivity)))
  have hw : 0 ≤ (w:ℝ) := by positivity
  have hN : (N:ℝ) ≤ 4 * p := by exact_mod_cast v.size
  have h := sum_le_sum (s:=D) (fun q _ => peak_bound s v q)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_left (allowed_slots s v (peak p N)) hw
  have h2 := mul_le_mul_of_nonneg_left (prime_count s (allowed_sub p w N)) hw
  have h3 := mul_le_mul_of_nonneg_right hh ht
  have h4 := mul_le_mul_of_nonneg_left hN hw
  unfold D at h h3
  linarith only [h,h1,h2,h3,h4]

def carriers (N : ℕ) (D : Finset ℕ) := (used N).filter fun x => x.primeFactors ⊆ D

theorem high_carriers (s : Scale p w) (v : Window p N) :
    ((Icc 1 N).filter (fun i => w^120*p < a i)).card ≤
      (carriers N (allowed p w N)).card := by
  have hlo (i : ℕ) (hi : i ∈ (Icc 1 N).filter (fun j => w^120*p < a j)) : 4 ≤ i := by
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hp := s.pp
    have hw := s.wp
    have h1 := (mem_Icc.mp hi).1
    have h2 : p ≤ w^120*p := Nat.le_mul_of_pos_left _ (by positivity)
    by_contra! hlt
    interval_cases i <;> simp only [first_terms.1,first_terms.2.1,first_terms.2.2] at h <;> omega
  apply card_le_card_of_injOn (fun i => a (i-2))
  · intro i hi
    have h4 := hlo i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have hn := (mem_Icc.mp hi).2
    have he : i-2+2 = i := by omega
    refine mem_filter.mpr ⟨a_mem (by omega : 1 ≤ i-2) (by omega),?_⟩
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hm := Nat.mem_primesLE.mpr
      ⟨(v.factors (by omega : 1 ≤ i-2) (by omega) hp hd).le,hp⟩
    rcases le_or_gt (q^2) p with h|h
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hm,h,i-2,by omega,by omega,hd,by rwa [he]⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  · intro i hi j hj h
    have hi' := hlo i hi
    have hj' := hlo j hj
    have := a_inj (by omega : 1 ≤ i-2) (by omega : 1 ≤ j-2) h
    omega

theorem carriers_bound (v : Window p N) (D : Finset ℕ) :
    (carriers N D).card ≤ 3 + ∑ q ∈ D, (YC.smooth D (peak p N q)).card := by
  let V (q : ℕ) := (YC.smooth D (peak p N q)).image (q*·)
  have hs : carriers N D ⊆ Icc 1 3 ∪ D.biUnion V := by
    intro x hx
    obtain ⟨hu,hD⟩ := mem_filter.mp hx
    rcases le_or_gt x 3 with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨used_pos hu,h⟩)
    obtain ⟨q,k,hr,rfl⟩ := route_of_mem hu h
    have hq := hD (hr.1.mem_primeFactors (dvd_mul_right ..) (used_pos hu).ne')
    have hk := (Nat.primeFactors_mono (dvd_mul_left k q) (used_pos hu).ne').trans hD
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos,le_peak v hr⟩,hk⟩,rfl⟩⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · simp
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem high_count (s : Scale p w) (v : Window p N) :
    (((Icc 1 N).filter (fun i => w^120*p < a i)).card:ℝ) ≤
      3 + (allowed p w N).card + (mass (roots p w N) + 6 / log p) * (54 * w * p) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((high_carriers s v).trans (carriers_bound v _))
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at h
  refine h.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ q ∈ allowed p w N, (1 + (mass (roots p w N) + 6 / log p) * peak p N q) :=
      sum_le_sum fun q _ => cofactor_count s (roots p w N) (peak_le p N q)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul, mul_one]
      have hl := zero_lt_one.trans s.lp
      have hm := mass_nonneg (roots p w N)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_peak s v) (by positivity))

end
end YS.Big

open YS.Big in
theorem big_outputs {p w N : ℕ} (s : Scale p w) (v : Window p N) :
    (((Icc 1 N).filter (fun i => w^120 * p < a i)).card:ℝ) * (w:ℝ)^100 ≤ p := by
  have hw := s.wp
  have hp := s.pn
  have hl := zero_lt_one.trans s.lp
  have hL : (w:ℝ)^120 ≤ log p :=
    (pow_le_pow_right₀ s.w1.le (by decide : 120 ≤ 5000)).trans s.log_high
  have hu : (w:ℝ)^120 ≤ p := hL.trans (by
    linarith only [log_le_sub_one_of_pos (Nat.cast_pos (α:=ℝ) |>.mpr hp)])
  have hc : ((allowed p w N).card:ℝ) * (w:ℝ)^120 ≤ 7 * p :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans (prime_count s (allowed_sub p w N))
  have hb := root_mass s v (Subset.refl (roots p w N))
  have h6 : 6 / log p * (w:ℝ)^120 ≤ 6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  have hm : (mass (roots p w N) + 6 / log p) * (w:ℝ)^120 ≤ 22 * w := by
    linarith only [hb,h6,s.w1]
  have hs : (p:ℝ) ≤ (w:ℝ)^2 * p :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ s.w1.le)
  apply le_of_mul_le_mul_right _ (show 0 < (w:ℝ)^20 by positivity)
  calc
    _ ≤ 1200 * (w:ℝ)^2 * p := by
      rw [mul_assoc,←pow_add, show 100+20 = 120 by decide]
      linarith only [hu,hc,hs,Nat.cast_nonneg (α:=ℝ) p,
        mul_le_mul_of_nonneg_right (high_count s v) (show 0 ≤ (w:ℝ)^120 by positivity),
        mul_le_mul_of_nonneg_right hm (show 0 ≤ 54 * (w:ℝ) * p by positivity)]
    _ ≤ (w:ℝ)^18 * (w:ℝ)^2 * p := by
      gcongr
      exact (show (1200:ℝ) ≤ w by linarith only [s.wr]).trans (le_self_pow₀ s.w1.le (by decide))
    _ = _ := by rw [←pow_add,mul_comm]

end Yellow

/- Cyclic counts in intervals -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section

theorem cyclic (L : ℕ) (hL : 0 < L) (F : ℕ → Prop) [DecidablePred F]
    (h : ∀ j, F (L+j) ↔ F j) (d : ℝ)
    (e : (((range L).filter F).card:ℝ) = d * L) (t : ℕ) :
    |(((range t).filter F).card:ℝ) - d*t| ≤ L := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < L
    · have h₁ : (((range t).filter F).card:ℝ) ≤ L := by
        exact_mod_cast (card_filter_le _ _).trans ((card_range t).le.trans ht.le)
      have h₂ : d*t ≤ L := by
        have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (e ▸ Nat.cast_nonneg _)
          (by exact_mod_cast hL : (0:ℝ) < L)
        refine (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le : (t:ℝ) ≤ L) hd).trans ?_
        rw [←e]
        exact_mod_cast (card_filter_le _ _).trans (card_range L).le
      have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (e ▸ Nat.cast_nonneg _)
        (by exact_mod_cast hL : (0:ℝ) < L)
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) ((range t).filter F).card],
        (sub_le_self _ (mul_nonneg hd (by positivity))).trans h₁⟩
    let k := t-L
    have he : t = L+k := by omega
    have h' := ih k (by omega)
    have he' : (((range (L+k)).filter F).card:ℝ) =
        ((range L).filter F).card + (((range k).filter F).card:ℝ) := by
      rw [natCast_card_filter, sum_range_add, natCast_card_filter, natCast_card_filter]
      congr 1
      apply sum_congr rfl
      intro j _
      simp only [h j]
    rw [he,he',e,Nat.cast_add,mul_add,add_sub_add_left_eq_sub]
    exact h'

theorem cyclic_band (L : ℕ) (hL : 0 < L) (F : ℕ → Prop) [DecidablePred F]
    (h : ∀ j, F (L+j) ↔ F j) (d : ℝ)
    (e : (((range L).filter F).card:ℝ) = d * L) {a b : ℕ} (hab : a ≤ b) :
    |(((Ioc a b).filter F).card:ℝ) - d*((b:ℝ)-a)| ≤ 2*L := by
  have h1 := abs_le.mp (cyclic L hL F h d e (a+1))
  have h2 := abs_le.mp (cyclic L hL F h d e (b+1))
  have hh : (((Ioc a b).filter F).card:ℝ) + ((range (a+1)).filter F).card =
      ((range (b+1)).filter F).card := by
    rw [add_comm, natCast_card_filter, natCast_card_filter,natCast_card_filter]
    rw [show Ioc a b = Ico (a+1) (b+1) by ext x; simp]
    exact sum_range_add_sum_Ico _ (by omega)
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith

variable {p w : ℕ}

theorem row_count (w u t : ℕ) :
    |(((Icc 1 t).filter (fun j => sep w j u)).card:ℝ) - rho w*t| ≤ 2*period w := by
  have h := cyclic_band (period w) (period_pos w) (fun j => sep w j u)
    (fun j => sep_add w j u) (rho w) (crt_row w u) (Nat.zero_le t)
  rw [show Icc 1 t = Ioc 0 t by ext; simp;omega]
  simpa only [Nat.cast_zero,sub_zero] using h

theorem common_count (s : Scale p w) {u v a b : ℕ} (hpar : u%2=v%2) (hab : a ≤ b) :
    (b:ℝ)-a ≤ w * ((((Ioc a b).filter (fun j => sep w j u ∧ sep w j v)).card:ℝ) +
      2*period w) := by
  let F := fun j => sep w j u ∧ sep w j v
  let L := period w
  let d := (((range L).filter F).card:ℝ) / L
  have pL : (0:ℝ) < L := by exact_mod_cast period_pos w
  have hL : (((range L).filter F).card:ℝ) = d * L :=
    (div_mul_cancel₀ _ pL.ne').symm
  have hd : rho w ^ 3 ≤ d := (le_div_iff₀ pL).mpr (crt_common w u v hpar)
  have hr := (abs_le.mp (cyclic_band L (period_pos w) F
    (fun j => and_congr (sep_add w j u) (sep_add w j v)) d hL hab)).1
  calc
    _ ≤ w * d * ((b:ℝ)-a) := le_mul_of_one_le_left
      (sub_nonneg.mpr (by exact_mod_cast hab)) ((small_density s).trans
        (mul_le_mul_of_nonneg_left hd (by positivity)))
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change d * ((b:ℝ)-a) ≤ (((Ioc a b).filter F).card:ℝ) + 2*L
      linarith

theorem period_sq (s : Scale p w) : period w ^ 2 ≤ p := by
  have w1 := s.w1
  have pw1 : 1 ≤ w^300 := Nat.one_le_pow _ _ s.wp
  have h0 : 0 < period w := period_pos w
  have h1 : period w ≤ (w^300)^(w^300) := by
    have h2 : (Nat.primesLE (w^300)).card ≤ w^300 := by
      have h3 : Nat.primesLE (w^300) ⊆ Icc 1 (w^300) := by
        intro r hr
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hr).pos,Nat.le_of_mem_primesLE hr⟩
      exact (card_le_card h3).trans (by rw [Nat.card_Icc];omega)
    exact (prod_le_prod' (s:=Nat.primesLE (w^300)) (fun r hr => Nat.le_of_mem_primesLE hr)).trans
      (by rw [prod_const]; exact Nat.pow_le_pow_right pw1 h2)
  have h2 : Real.log (period w) ≤ (w:ℝ)^600 := by
    have h3 := Real.log_le_log (show 0 < (period w:ℝ) by positivity)
      (Nat.cast_le.mpr h1)
    rw [Nat.cast_pow, Real.log_pow] at h3
    have := Real.log_le_self (show 0 ≤ ((w^300:ℕ):ℝ) by positivity)
    have h4 := h3.trans (mul_le_mul_of_nonneg_left this (by positivity))
    rw [show 600 = 300+300 from rfl,pow_add]
    exact_mod_cast h4
  have hh : (2:ℝ) * (w:ℝ)^600 ≤ (w:ℝ)^5000 := by
    calc
      _ ≤ (w:ℝ) * (w:ℝ)^600 := mul_le_mul_of_nonneg_right (by linarith [s.wr]) (by positivity)
      _ = (w:ℝ)^601 := (pow_succ' _ 600).symm
      _ ≤ _ := pow_le_pow_right₀ w1.le (by decide)
  have hp := s.pn
  suffices (((period w)^2:ℕ):ℝ) ≤ p by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (hh.trans s.log_high)

end
end Yellow

/- Pair count by time and by value -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section

/-- The range to be compared with v. We only need to test values up to 5p. -/
def cutY (p v : ℕ) := min (5*p) (v-1)
def nbr (p w v m : ℕ) := (Icc 1 (cutY p v)).filter (fun u => sep w u m)

/-- Candidates below the term at j still unused after j−1 steps. -/
def skipped (p w j : ℕ) := nbr p w (a j) (a (j-1)) \ used (j-1)
def paid (p w j : ℕ) := nbr p w (a j) (a (j-1)) ∩ used (j-1)
def seen (p w N v : ℕ) := nbr p w v v ∩ used N
def incoming (p w N v : ℕ) := nbr p w v v \ used N
def invs (p w N : ℕ) := ∑ v ∈ used N, (incoming p w N v).card

variable {p w N v m j k u : ℕ}

theorem mem_nbr : u ∈ nbr p w v m ↔ 1 ≤ u ∧ u ≤ 5*p ∧ u < v ∧ sep w u m := by
  simp only [nbr, mem_filter, mem_Icc, cutY,le_min_iff]
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,hs⟩
    exact ⟨h1,h2,by omega,hs⟩
  · rintro ⟨h1,h2,h3,hs⟩
    exact ⟨⟨h1,h2,by omega⟩,hs⟩

theorem mem_skip : u ∈ skipped p w j ↔
    1 ≤ u ∧ u ≤ 5*p ∧ u < a j ∧ sep w u (a (j-1)) ∧ u ∉ used (j-1) := by
  simp only [skipped, mem_sdiff,mem_nbr,and_assoc]

theorem mem_incoming : u ∈ incoming p w N v ↔
    1 ≤ u ∧ u ≤ 5*p ∧ u < v ∧ sep w u v ∧ u ∉ used N := by
  simp only [incoming,mem_sdiff,mem_nbr,and_assoc]

theorem in_time (hj : 1 ≤ j) (h : a j ∈ used N) : j ≤ N := by
  obtain ⟨i,hi,hn,he⟩ := mem_used.mp h
  rwa [←a_inj hi hj he]

theorem pay_info (h : u ∈ paid p w j) :
    2 ≤ j ∧ u ∈ used (j-1) ∧ a (j-1) ∈ used (j-1) := by
  have hu := (mem_inter.mp h).2
  obtain ⟨k,hk,hn,_⟩ := mem_used.mp hu
  exact ⟨by omega,hu,a_mem (by omega) le_rfl⟩

theorem charge (s : Scale p w) (hj : j ≤ N) (hu : u ∈ paid p w j) :
    max (a (j-1)) u ∈ used N ∧
    min (a (j-1)) u ∈ seen p w N (max (a (j-1)) u) := by
  obtain ⟨hl,hm,_,hs⟩ := mem_nbr.mp (mem_inter.mp hu).1
  obtain ⟨hj',hf,hg⟩ := pay_info hu
  have h1 := used_mono (by omega : j-1 ≤ N) hf
  have h2 := used_mono (by omega : j-1 ≤ N) hg
  have h3 := used_pos hg
  have ne : u ≠ a (j-1) := fun e => sep_par s hs (congrArg (·%2) e)
  rcases ne.lt_or_gt with h|h
  · rw [max_eq_left h.le, min_eq_right h.le]
    exact ⟨h2,mem_inter.mpr ⟨mem_nbr.mpr ⟨hl,hm,h,hs⟩,h1⟩⟩
  · rw [max_eq_right h.le, min_eq_left h.le]
    exact ⟨h1,mem_inter.mpr ⟨mem_nbr.mpr ⟨h3,h.le.trans hm,h,sep_symm hs⟩,h2⟩⟩

theorem charge_inj (hu : u ∈ paid p w j) (hv : v ∈ paid p w k)
    (h1 : max (a (j-1)) u = max (a (k-1)) v)
    (h2 : min (a (j-1)) u = min (a (k-1)) v) : j=k ∧ u=v := by
  obtain ⟨hj,huj,hmj⟩ := pay_info hu
  obtain ⟨hk,hvk,hmk⟩ := pay_info hv
  have ha : a (j-1) = a (k-1) ∨ a (j-1) = v := by omega
  have hb : a (k-1) = a (j-1) ∨ a (k-1) = u := by omega
  have h3 : a (j-1) ∈ used (k-1) := ha.elim (fun h => h.symm ▸ hmk) (fun h => h.symm ▸ hvk)
  have h4 : a (k-1) ∈ used (j-1) := hb.elim (fun h => h.symm ▸ hmj) (fun h => h.symm ▸ huj)
  have h5 := in_time (by omega) h3
  have h6 := in_time (by omega) h4
  have e : j=k := by omega
  subst k
  exact ⟨rfl,by omega⟩

/-- Every charged pair is counted only once. Its later occurrence determines
the time, and it can be stored instead with its larger member first. -/
theorem paid_le (s : Scale p w) (N : ℕ) :
    (∑ j ∈ Icc 1 N, (paid p w j).card) ≤ ∑ v ∈ used N, (seen p w N v).card := by
  let f (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ :=
    ⟨max (a (x.1-1)) x.2, min (a (x.1-1)) x.2⟩
  change ((Icc 1 N).sum fun j => (paid p w j).card) ≤ _
  rw [←card_sigma (Icc 1 N) (paid p w),←card_sigma (used N) (seen p w N)]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hj,hu⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (charge s (mem_Icc.mp hj).2 hu)
  rintro ⟨j,u⟩ hu ⟨k,v⟩ hv h
  have h1 := congrArg Sigma.fst h
  have h2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
  obtain ⟨rfl,rfl⟩ := charge_inj (mem_sigma.mp hu).2 (mem_sigma.mp hv).2 h1 h2
  rfl

theorem rank_row (p w j : ℕ) :
    (nbr p w (a j) (a j)).card ≤
    (skipped p w j).card + (paid p w j).card + 4*period w := by
  rw [skipped, paid, card_sdiff_add_card_inter]
  have r1 := (abs_le.mp (row_count w (a j) (cutY p (a j)))).2
  have r2 := (abs_le.mp (row_count w (a (j-1)) (cutY p (a j)))).1
  unfold nbr
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith

theorem inversions_le (s : Scale p w) (N : ℕ) :
    invs p w N ≤ (∑ j ∈ Icc 1 N, (skipped p w j).card) + N * (4*period w) := by
  have hr : (∑ v ∈ used N, (nbr p w v v).card) =
      invs p w N + ∑ v ∈ used N, (seen p w N v).card := by
    rw [invs,←sum_add_distrib]
    exact sum_congr rfl (fun v _ => (card_sdiff_add_card_inter _ _).symm)
  have hl : (∑ v ∈ used N, (nbr p w v v).card) ≤
      (∑ j ∈ Icc 1 N, (skipped p w j).card) + (∑ j ∈ Icc 1 N, (paid p w j).card) +
      N * (4*period w) := by
    rw [used, sum_image (a_injOn N),←sum_add_distrib]
    have hh := sum_le_sum (s:=Icc 1 N) fun j _ => rank_row p w j
    rw [sum_add_distrib, sum_const, smul_eq_mul, show (Icc 1 N).card=N by rw [Nat.card_Icc];omega] at hh
    exact hh
  have hp := paid_le s N
  omega

end
end Yellow

/- A large gap forces many inversions -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section

def pool (p N : ℕ) := Icc 1 (5*p) \ used N
def outgoing (p w N u : ℕ) := (used N).filter (fun v => u ∈ incoming p w N v)
def badOut (p w N : ℕ) := (pool p N).filter fun u => p < w^10*(outgoing p w N u).card
def badIn (p w N : ℕ) := (used N).filter fun v => p < w^10*(incoming p w N v).card
def tight (p w N : ℕ) := w^20 * invs p w N ≤ p^2
def radius (p w : ℕ) := p / w^5

variable {p w N u v : ℕ}

theorem outgoing_count (p w N : ℕ) :
    ∑ u ∈ pool p N, (outgoing p w N u).card = invs p w N := by
  unfold outgoing invs
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  have hs : (pool p N).filter (fun u => u ∈ incoming p w N v) = incoming p w N v := by
    ext u
    rw [mem_filter,and_iff_right_iff_imp]
    intro hu
    have ⟨h₁,h₂,_,_,h₃⟩ := mem_incoming.mp hu
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,h₃⟩
  rw [←card_filter,hs]

theorem tail_degree (s : Scale p w) (S : Finset ℕ) (f : ℕ → ℕ)
    (h : w^20 * ∑ i ∈ S, f i ≤ p^2) :
    (S.filter (fun i => p < w^10*f i)).card ≤ p / w^10 := by
  let B := S.filter (fun i => p < w^10*f i)
  have hd : B.card * p ≤ w^10 * ∑ i ∈ S, f i := by
    calc
      _ = ∑ _ ∈ B, p := by simp
      _ ≤ ∑ i ∈ B, w^10*f i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ _ := by
        rw [←mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  apply (Nat.le_div_iff_mul_le (pow_pos s.wp _)).mpr
  apply Nat.le_of_mul_le_mul_right _ s.pn
  change B.card * w^10 * p ≤ p*p
  calc
    _ = w^10*(B.card*p) := by ring
    _ ≤ w^10*(w^10*∑ i ∈ S,f i) := Nat.mul_le_mul_left _ hd
    _ = w^20*∑ i ∈ S,f i := by ring
    _ ≤ _ := by rwa [←sq]

theorem tight.out_bound (h : tight p w N) (s : Scale p w) :
    (badOut p w N).card ≤ p / w^10 :=
  tail_degree s _ _ (by rwa [outgoing_count])

theorem tight.in_bound (h : tight p w N) (s : Scale p w) :
    (badIn p w N).card ≤ p / w^10 :=
  tail_degree s _ _ h

theorem period_limit (s : Scale p w) : period w ≤ p / w^10 := by
  apply (Nat.le_div_iff_mul_le (pow_pos s.wp _)).mpr
  have hs : w^20 ≤ p := (Nat.pow_le_pow_right s.wp (by decide : 20 ≤ 5000)).trans s.w_small
  have h := Nat.mul_le_mul (period_sq s) hs
  rw [show 20=10*2 by decide,pow_mul,←mul_pow,←sq] at h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le p) h

theorem radius_large (s : Scale p w) : 5*w*(p / w^10) < radius p w := by
  have hp : w^10 ≤ p := (Nat.pow_le_pow_right s.wp (by decide : 10 ≤ 5000)).trans s.w_small
  have hpos := Nat.div_pos hp (pow_pos s.wp 10)
  have hl : 5*w < w^5 := by
    have : 5 < w^4 := lt_of_lt_of_le (show 5 < w by have := s.big;omega)
      (Nat.le_self_pow (by decide) w)
    rw [show 5=4+1 from rfl, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right this s.wp
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl hpos) ?_
  rw [radius,Nat.le_div_iff_mul_le (pow_pos s.wp _)]
  rw [mul_right_comm,←pow_add, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem radius_small (s : Scale p w) : p / w^10 ≤ radius p w :=
  Nat.div_le_div_left (Nat.pow_le_pow_right s.wp (by decide)) (pow_pos s.wp _)

theorem radius_pos (s : Scale p w) : 0 < radius p w := Nat.zero_lt_of_lt (radius_large s)

theorem enough_neighbors (s : Scale p w) (hpar : u%2=v%2) (a : ℕ) :
    3*(p / w^10) <
      ((Ioc a (a+radius p w)).filter (fun j => sep w j u ∧ sep w j v)).card := by
  let C := (Ioc a (a+radius p w)).filter (fun j => sep w j u ∧ sep w j v)
  have h : radius p w ≤ w*(C.card+2*period w) := by
    have hr := common_count s hpar (Nat.le_add_right a (radius p w))
    rw [Nat.cast_add, add_sub_cancel_left] at hr
    exact_mod_cast hr
  by_contra! h'
  change C.card ≤ _ at h'
  have h0 := period_limit s
  have h1 : w*(C.card+2*period w) ≤ 5*w*(p/w^10) := by
    rw [mul_comm 5 w, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (radius_large s).not_ge (h.trans h1)

theorem outside_two {B C S : Finset ℕ} {d : ℕ}
    (hs : 3*d < S.card) (hb : B.card ≤ d) (hc : C.card ≤ d) :
    ∃ j ∈ S, j ∉ B ∧ j ∉ C := by
  by_contra! h
  have h' : S ⊆ B ∪ C := fun j hj => mem_union.mpr (or_iff_not_imp_left.mpr (h j hj))
  have := (card_le_card h').trans (card_union_le _ _)
  omega

theorem low_step (s : Scale p w) (hu : u ∈ pool p N) (hgu : u ∉ badOut p w N)
    (hw : u + radius p w ≤ 5*p) (hpar : u%2=v%2)
    (C : Finset ℕ) (hc : C.card ≤ p/w^10) :
    ∃ j ∈ pool p N, j ∉ C ∧ u < j ∧ j ≤ u+radius p w ∧ sep w j u ∧ sep w j v := by
  have h₁ := mem_Icc.mp (mem_sdiff.mp hu).1
  have hout : (outgoing p w N u).card ≤ p/w^10 := by
    rw [Nat.le_div_iff_mul_le (pow_pos s.wp _),mul_comm]
    exact le_of_not_gt fun h => hgu (mem_filter.mpr ⟨hu,h⟩)
  obtain ⟨j,hj,hout',hn⟩ := outside_two (enough_neighbors s hpar u) hout hc
  obtain ⟨hl,hs,hs'⟩ := mem_filter.mp hj
  obtain ⟨h₂,h₃⟩ := mem_Ioc.mp hl
  refine ⟨j,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,hn,h₂,h₃,hs,hs'⟩
  intro hj'
  exact hout' (mem_filter.mpr ⟨hj',mem_incoming.mpr
    ⟨h₁.1,h₁.2,h₂,sep_symm hs,(mem_sdiff.mp hu).2⟩⟩)

theorem same_no_gap (s : Scale p w) (hu : u ∈ pool p N) (hgu : u ∉ badOut p w N)
    (hv : v ∈ used N) (hgv : v ∉ badIn p w N) (hpar : u%2=v%2)
    (hw : u + radius p w ≤ 5*p) (hg : u + radius p w < v) : False := by
  have hin : (incoming p w N v).card ≤ p/w^10 := by
    rw [Nat.le_div_iff_mul_le (pow_pos s.wp _),mul_comm]
    exact le_of_not_gt fun h => hgv (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨j,hj,hn,_,hj',_,hs⟩ := low_step s hu hgu hw hpar _ hin
  obtain ⟨h0,h1⟩ := mem_sdiff.mp hj
  exact hn (mem_incoming.mpr ⟨(mem_Icc.mp h0).1,(mem_Icc.mp h0).2,hj'.trans_lt hg,hs,h1⟩)

theorem no_gap (s : Scale p w) (t : tight p w N) (hu : u ∈ pool p N) (hgu : u ∉ badOut p w N)
    (hv : v ∈ used N) (hgv : v ∉ badIn p w N)
    (hw : u + 2*radius p w ≤ 5*p) (hg : u + 2*radius p w < v) : False := by
  by_cases he : u%2=v%2
  · exact same_no_gap s hu hgu hv hgv he (by omega) (by omega)
  obtain ⟨j,hj,hn,_,hj',hs,_⟩ := low_step s hu hgu (by omega) rfl _ (t.out_bound s)
  have h' := sep_par s hs
  exact same_no_gap s hj hn hv hgv (by omega) (by omega) (by omega)

end
end Yellow

/- Discrepancy from few inversions -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section
variable {p w N t : ℕ}

def holes (n : ℕ) := Icc 1 n \ used n
def above (n : ℕ) := used n \ Icc 1 n

theorem card_above (n : ℕ) : (above n).card = (holes n).card := by
  have h1 := card_sdiff_add_card_inter (Icc 1 n) (used n)
  have h2 := card_sdiff_add_card_inter (used n) (Icc 1 n)
  rw [inter_comm,used_card] at h2
  rw [Nat.card_Icc] at h1
  unfold above holes
  omega

theorem mem_above {z : ℕ} : z ∈ above N ↔ z ∈ used N ∧ N < z := by
  rw [above,mem_sdiff,mem_Icc]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,lt_of_not_ge fun h => h2 ⟨used_pos h1,h⟩⟩
  rintro ⟨h1,h2⟩
  exact ⟨h1,fun h => h2.not_ge h.2⟩

/-- Quantitative initial segment filling, conditional only on the inversion bound. -/
theorem tight.close (h : tight p w N) (s : Scale p w) (hn : N ≤ 4*p) :
    (holes N).card ≤ 3*radius p w := by
  let D := radius p w
  by_contra! hl
  have h1 : (badIn p w N).card ≤ D := (h.in_bound s).trans (radius_small s)
  have h2 : (badOut p w N).card ≤ D := (h.out_bound s).trans (radius_small s)
  have h3 : (Ioc (N - 2*D) N).card ≤ 2*D := by rw [Nat.card_Ioc]; omega
  obtain ⟨u,hu,hgu,hul⟩ : ∃ u ∈ holes N, u ∉ badOut p w N ∧ u ∉ Ioc (N - 2*D) N := by
    by_contra! hc
    have hsub : holes N ⊆ badOut p w N ∪ Ioc (N - 2*D) N :=
      fun z hz => mem_union.mpr (or_iff_not_imp_left.mpr (hc z hz))
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  obtain ⟨v,hv,hgv⟩ : ∃ v ∈ above N, v ∉ badIn p w N := by
    by_contra! hc
    have hg : (above N).card ≤ (badIn p w N).card := card_le_card (fun z hz => hc z hz)
    rw [card_above] at hg
    omega
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hu
  have hb := mem_Icc.mp hx
  rw [mem_Ioc] at hul
  have hu' : u ∈ pool p N := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hb.1,by omega⟩,hy⟩
  obtain ⟨hv',hv0⟩ := mem_above.mp hv
  exact no_gap s h hu' hgu hv' hgv (by omega) (by omega)

theorem holes_compare (h : tight p w N) (s : Scale p w) (hn : N ≤ 4*p) (m : ℕ) :
    (Icc 1 m \ used N).card ≤ 3*radius p w + (m-N) := by
  have hsub : Icc 1 m \ used N ⊆ holes N ∪ Ioc N m := by
    intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    have ⟨h1,h2⟩ := mem_Icc.mp hz
    rw [mem_union]
    rcases le_or_gt z N with h3|h3
    · exact Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1,h3⟩,hu⟩)
    · exact Or.inr (mem_Ioc.mpr ⟨h3,h2⟩)
  have hl := h.close s hn
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hl (Nat.card_Ioc ..).le))

theorem used_interval (h : tight p w N) (s : Scale p w) (hn : N ≤ 4*p)
    (A : Finset ℕ) (ha : A ⊆ used N) (ht : ∀ i ∈ A, t < i) :
    A.card ≤ 3*radius p w + (N-t) := by
  have hsub : A ⊆ above N ∪ Ioc t N := by
    intro z hz
    rw [mem_union]
    rcases lt_or_ge N z with h1|h1
    · exact Or.inl (mem_above.mpr ⟨ha hz,h1⟩)
    · exact Or.inr (mem_Ioc.mpr ⟨ht _ hz,h1⟩)
  have hl := h.close s hn
  rw [←card_above] at hl
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hl (Nat.card_Ioc ..).le))

end
end Yellow

/- Rounding time and value -/
namespace Yellow
open Finset Real
open scoped Classical
noncomputable section
variable {p w j r u m N : ℕ}

/-- Round the time up and the range down. -/
def cell (p w : ℕ) := p / w^35

def tile (p w j : ℕ) : ℕ × ℕ × ℕ :=
  ((j-1) / cell p w, cutY p (a j) / cell p w, smallPart w (a (j-1)))

def common (p w : ℕ) (t : ℕ × ℕ × ℕ) :=
  ((Icc 1 (min (5*p) (t.2.1 * cell p w))) \ used ((t.1+1) * cell p w)).filter
    (fun u => Nat.Coprime u t.2.2)

theorem cell_pos (s : Scale p w) : 0 < cell p w :=
  Nat.div_pos ((Nat.pow_le_pow_right s.wp (by decide : 35 ≤ 5000)).trans s.w_small)
    (pow_pos s.wp _)

theorem slot_limit (s : Scale p w) (hn : j ≤ 5*p) : j / cell p w < w^36 := by
  have hw := s.big
  have hc := cell_pos s
  have ht : p < (cell p w + 1) * w^35 := by rw [add_mul,one_mul]; exact Nat.lt_div_mul_add (pow_pos s.wp _)
  rw [Nat.div_lt_iff_lt_mul (cell_pos s)]
  calc
    j ≤ 5*p := hn
    _ < 5 * ((cell p w+1)*w^35) := Nat.mul_lt_mul_of_pos_left ht (by decide)
    _ = (5*(cell p w+1))*w^35 := by ring
    _ ≤ (w*cell p w)*w^35 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = w^36 * cell p w := by ring

theorem common_range (p w : ℕ) (t : ℕ × ℕ × ℕ) :
    common p w t ⊆ Icc 1 (5*p) := by
  intro v h
  have hp := mem_Icc.mp (mem_sdiff.mp (mem_filter.mp h).1).1
  exact mem_Icc.mpr ⟨hp.1,hp.2.trans (min_le_left _ _)⟩

theorem sep_small (h : sep w u m) : Nat.Coprime u (smallPart w m) := by
  rw [smallPart,Nat.coprime_prod_right_iff]
  intro r hr
  obtain ⟨hp,hd⟩ := mem_filter.mp hr
  exact ((Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd.mpr fun h' =>
    h r hp ((Nat.mod_eq_zero_of_dvd h').trans (Nat.mod_eq_zero_of_dvd hd).symm)).symm

theorem skip_compare (s : Scale p w) (j : ℕ) :
    (skipped p w j).card ≤ (common p w (tile p w j)).card + 2*cell p w := by
  let d := cell p w
  let X := cutY p (a j)
  let T := ((j-1)/d+1)*d
  have hd : 0 < d := cell_pos s
  have h₁ : X < X/d*d+d := Nat.lt_div_mul_add hd
  have h₂ : j-1 < T := by rw [show T = (j-1)/d*d+d by dsimp [T];ring];exact Nat.lt_div_mul_add hd
  have h₃ : T ≤ j-1+d := by
    unfold T
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  let B := Ioc (X/d*d) X
  let C := used T \ used (j-1)
  have hb : B.card ≤ d := by rw [show B = _ from rfl,Nat.card_Ioc];omega
  have hc : C.card ≤ d := by
    rw [show C = _ from rfl,card_sdiff_of_subset (used_mono h₂.le),used_card,used_card]
    omega
  have hsub : skipped p w j ⊆ common p w (tile p w j) ∪ (B ∪ C) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    have hz' : 1 ≤ z ∧ z ≤ X := mem_Icc.mp hz
    rw [mem_union,mem_union]
    by_cases hzt : z ∈ used T
    · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hzt,hn⟩))
    by_cases hv : X/d*d < z
    · exact Or.inr (Or.inl (mem_Ioc.mpr ⟨hv,hz'.2⟩))
    left
    have hp : z ≤ 5*p := hz'.2.trans (min_le_left _ _)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr
      ⟨hz'.1, le_min hp (le_of_not_gt hv)⟩,hzt⟩,sep_small hs⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le B C
  omega

theorem skip_large (s : Scale p w) (h : p < w^30 * (skipped p w j).card) :
    p ≤ w^31 * (common p w (tile p w j)).card := by
  let M := (common p w (tile p w j)).card
  have hl : w^30 * 2 ≤ w^31 := by
    rw [show 31 = 30+1 by decide,pow_succ]
    exact Nat.mul_le_mul_left _ (by have := s.big;omega)
  have ht : w^30 * 4 ≤ w^35 := by
    rw [show 35 = 30+5 by decide,pow_add]
    exact Nat.mul_le_mul_left _ ((show 4 ≤ w by have := s.big;omega).trans (Nat.le_self_pow (by decide) _))
  have h₁ : p < w^30 * (M + 2*cell p w) :=
    h.trans_le (Nat.mul_le_mul_left _ (skip_compare s j))
  have h₂ : w^30 * 4 * cell p w ≤ p :=
    (Nat.mul_le_mul_right _ ht).trans (Nat.mul_div_le p (w^35))
  have h₃ := Nat.mul_le_mul_right M hl
  change p ≤ w^31*M
  nlinarith only [h₁,h₂,h₃]

theorem blocked (s : Scale p w) (hj : 4 ≤ j)
    (hr : r.Prime) (hrd : r ∣ a (j-2))
    (hu : u ∈ common p w (tile p w j)) (hdu : r ∣ u) :
    ∃ q : ℕ, q.Prime ∧ w^300 < q ∧ q ∣ a (j-1) ∧ q ∣ u := by
  obtain ⟨h,hs⟩ := mem_filter.mp hu
  obtain ⟨h,hn⟩ := mem_sdiff.mp h
  obtain ⟨hu1,h₂⟩ := mem_Icc.mp h
  let t := cutY p (a j)
  have h3 : u ≤ t := (le_min_iff.mp h₂).2.trans (Nat.div_mul_le_self _ _)
  have h4 : u < a j := by
    have h5 : u ≤ a j - 1 := h3.trans (min_le_right _ _)
    omega
  have hc : ¬ Nat.Coprime u (a (j-1)) := by
    intro hcu
    have he : j-2+1=j-1 := by omega
    have h' := force (by omega : 2 ≤ j-2) hu1 (by rwa [show j-2+2=j by omega])
      (by rwa [he]) (Nat.not_coprime_of_dvd_of_dvd hr.one_lt hdu hrd)
    rw [he] at h'
    have htime : j-1 ≤ ((j-1)/cell p w+1)*cell p w := by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add (cell_pos s)).le
    exact hn (used_mono htime h')
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd u (a (j-1)) ≠ 1 from hc)
  have hd1 := hd.trans (Nat.gcd_dvd_left ..)
  have hd2 := hd.trans (Nat.gcd_dvd_right ..)
  refine ⟨q,hq,?_,hd2,hd1⟩
  by_contra! hsmall
  have hq' : q ∣ smallPart w (a (j-1)) :=
    dvd_prod_of_mem (fun x => x) (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsmall,hq⟩,hd2⟩)
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hd1 hq' hs

end
end Yellow

/- Exceptional steps -/
namespace Yellow
open Finset Real
open scoped Classical
noncomputable section

/-- Regular conditions independent of how many values were skipped. -/
structure Regular (p w j : ℕ) : Prop where
  step : 4 ≤ j
  boundA : a (j-2) ≤ w^120*p
  boundM : a (j-1) ≤ w^120*p
  smooth : (smallPart w (a (j-1)):ℝ) ≤ √(log p)
  sparse : (w:ℝ)^60 * remWt w (a (j-1)) ≤ 1

def trouble (p w N : ℕ) :=
  (Icc 1 N).filter (fun j => Regular p w j ∧ p < w^30*(skipped p w j).card)
def grid (p w : ℕ) := range (w^36) ×ˢ (range (w^36) ×ˢ Icc 1 ⌊√(log p)⌋₊)
def group (p w N : ℕ) (t : ℕ × ℕ × ℕ) := (trouble p w N).filter (fun j => tile p w j = t)
def anchors (p w N : ℕ) (t : ℕ × ℕ × ℕ) := (group p w N t).image (fun j => a (j-2))

variable {p w N k j : ℕ} {t : ℕ × ℕ × ℕ}
theorem grid_spec (s : Scale p w) (v : Window p N) (hj : j ∈ trouble p w N) :
    tile p w j ∈ grid p w := by
  obtain ⟨hn,hr,_⟩ := mem_filter.mp hj
  have h1 : j ≤ 4*p := (mem_Icc.mp hn).2.trans v.size
  have h2 : 1 ≤ smallPart w (a (j-1)) := by
    apply Nat.succ_le_of_lt
    exact prod_pos fun r h => (Nat.prime_of_mem_primesLE (mem_filter.mp h).1).pos
  exact mem_product.mpr ⟨mem_range.mpr (slot_limit s (by omega)),
    mem_product.mpr ⟨mem_range.mpr (slot_limit s (min_le_left _ _)),
      mem_Icc.mpr ⟨h2,Nat.le_floor hr.smooth⟩⟩⟩

theorem grid_size (p w : ℕ) : ((grid p w).card:ℝ) ≤ (w:ℝ)^72 * √(log p) := by
  rw [grid,card_product,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  push_cast
  rw [←mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (sqrt_nonneg _)) (by positivity)

theorem member (h : j ∈ group p w N t) :
    j ≤ N ∧ Regular p w j ∧ p < w^30*(skipped p w j).card ∧ tile p w j = t := by
  obtain ⟨hh,ht⟩ := mem_filter.mp h
  obtain ⟨hn,hr,hs⟩ := mem_filter.mp hh
  exact ⟨(mem_Icc.mp hn).2,hr,hs,ht⟩

theorem anchor_count : (anchors p w N t).card = (group p w N t).card := by
  refine card_image_of_injOn ?_
  intro j hj k hk he
  have h1 := (member hj).2.1.step
  have h2 := (member hk).2.1.step
  have h3 := a_inj (by omega : 1 ≤ j-2) (by omega : 1 ≤ k-2) he
  omega

theorem anchor_le : anchors p w N t ⊆ Icc 1 (w^120*p) := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have h := (member hj).2.1
  exact mem_Icc.mpr ⟨a_pos _ (by have := h.step;omega),h.boundA⟩

theorem anchor_mask (s : Scale p w) (e : ℕ) (he : e ∈ anchors p w N t) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime e m ∧ (w:ℝ)^60 * remWt w m ≤ 1 ∧
      ∀ r : ℕ, Nat.Prime r → w^300 < r → r ∣ e → ∀ f ∈ common p w t, r ∣ f →
        ∃ q : ℕ, Nat.Prime q ∧ w^300 < q ∧ q ∣ m ∧ q ∣ f := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  obtain ⟨_,hr,_,rfl⟩ := member hj
  have h := hr.step
  exact ⟨a (j-1),a_pos _ (by omega),
    (show Nat.Coprime (a (j-2)) (a (j-1)) by
      simpa only [show j-2+1 = j-1 by omega] using adj (by omega : 2 ≤ j-2)),
    hr.sparse,fun _ hp _ hd _ hu hf => blocked s h hp hd hu hf⟩

def hotSteps (p w N : ℕ) := (Icc 1 N).filter fun j => w^120 * p < a j
def hotSmooth (p w : ℕ) :=
  (Icc 1 (w^120*p)).filter fun m => √(log p) < (smallPart w m:ℝ)
def hotMask (p w : ℕ) :=
  (Icc 1 (w^120*p)).filter fun m => 1 < (w:ℝ)^60 * remWt w m
def indexOf (N : ℕ) (V : Finset ℕ) := (Icc 1 N).filter (fun j => a j ∈ V)

theorem indexOf_le (N : ℕ) (V : Finset ℕ) : (indexOf N V).card ≤ V.card := by
  apply card_le_card_of_injOn a
  · exact fun _ h => (mem_filter.mp h).2
  · exact (a_injOn N).mono (filter_subset _ _)

def shifted (V : Finset ℕ) (k : ℕ) := V.image (fun j => j+k)
def excluded (p w N : ℕ) := Icc 1 3 ∪ (shifted (hotSteps p w N) 1 ∪
  (shifted (hotSteps p w N) 2 ∪ (shifted (indexOf N (hotSmooth p w)) 1 ∪
    shifted (indexOf N (hotMask p w)) 1)))

theorem regular_of (hj : j ∈ Icc 1 N) (h : j ∉ excluded p w N) : Regular p w j := by
  simp only [excluded,mem_union,not_or] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  rw [mem_Icc] at hj h0
  have hj' : 4 ≤ j := by omega
  have hx : j-1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
  have hy : j-2 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
  have hm : a (j-1) ≤ w^120*p := by
    by_contra! h'
    exact h1 (mem_image.mpr ⟨j-1,mem_filter.mpr ⟨hx,h'⟩,by omega⟩)
  have hm' : a (j-1) ∈ Icc 1 (w^120*p) := mem_Icc.mpr ⟨a_pos _ (by omega),hm⟩
  refine ⟨hj',?_,hm,?_,?_⟩
  · by_contra! h'
    exact h2 (mem_image.mpr ⟨j-2,mem_filter.mpr ⟨hy,h'⟩,by omega⟩)
  · by_contra! h'
    exact h3 (mem_image.mpr ⟨j-1,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hm',h'⟩⟩,by omega⟩)
  · by_contra! h'
    exact h4 (mem_image.mpr ⟨j-1,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hm',h'⟩⟩,by omega⟩)

theorem excluded_count (s : Scale p w) (v : Window p N) :
    (excluded p w N).card * w^100 ≤ 7*p := by
  have h1 : (hotSteps p w N).card * w^100 ≤ p := by exact_mod_cast big_outputs s v
  have h2 : (hotSmooth p w).card * w^100 ≤ p := by exact_mod_cast mask_bound s
  have h3 : (hotMask p w).card * w^100 ≤ p := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow]
    exact remWt_bound s
  have h4 : w^100 ≤ p := (Nat.pow_le_pow_right s.wp (by decide : 100 ≤ 5000)).trans s.w_small
  have hd (V : Finset ℕ) (i : ℕ) : (shifted V i).card ≤ V.card := card_image_le
  have hc : (excluded p w N).card ≤
      3+((hotSteps p w N).card+((hotSteps p w N).card+((hotSmooth p w).card+(hotMask p w).card))) := by
    exact (card_union_le _ _).trans (Nat.add_le_add (by rw [Nat.card_Icc])
      ((card_union_le _ _).trans (Nat.add_le_add (hd _ _)
      ((card_union_le _ _).trans (Nat.add_le_add (hd _ _)
      ((card_union_le _ _).trans (Nat.add_le_add ((hd _ _).trans (indexOf_le _ _))
        ((hd _ _).trans (indexOf_le _ _)))))))))
  exact (Nat.mul_le_mul_right _ hc).trans (by simp only [add_mul];omega)

end
end Yellow

/- Concentration of a prefix -/
namespace Yellow
open Finset Real
open scoped Classical
noncomputable section
variable {p w N : ℕ}

theorem group_count (s : Scale p w) (N : ℕ) (t : ℕ × ℕ × ℕ) :
    ((group p w N t).card:ℝ) * log p ≤ (w:ℝ)^650 * p := by
  by_cases h : (group p w N t).Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨_,_,hk,rfl⟩ := member hj
    rw [←anchor_count]
    exact spread_bound s _ _ anchor_le (common_range _ _ _) (skip_large s hk) (anchor_mask s)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
  positivity

theorem trouble_count (s : Scale p w) (v : Window p N) :
    (trouble p w N).card * w^100 ≤ p := by
  have hsub : trouble p w N ⊆ (grid p w).biUnion (group p w N) :=
    fun j hj => mem_biUnion.mpr ⟨_,grid_spec s v hj,mem_filter.mpr ⟨hj,rfl⟩⟩
  have hnum : ((trouble p w N).card:ℝ) ≤
      ∑ t ∈ grid p w, ((group p w N t).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h0 : 0 < log p := zero_lt_one.trans s.lp
  have hw := s.w1
  have hh : (w:ℝ)^822 ≤ √(log p) := by
    apply le_sqrt_of_sq_le
    rw [←pow_mul]
    exact (pow_le_pow_right₀ hw.le (by decide : 822*2 ≤ 5000)).trans s.log_high
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = (trouble p w N).card * log p * (w:ℝ)^100 := by ring
    _ ≤ (∑ t ∈ grid p w, ((group p w N t).card:ℝ)) * log p * (w:ℝ)^100 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum h0.le) (by positivity)
    _ ≤ (∑ _ ∈ grid p w, (w:ℝ)^650 * p) * (w:ℝ)^100 := by
      rw [sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum fun t _ => group_count s N t) (by positivity)
    _ ≤ ((w:ℝ)^72 * √(log p)) * ((w:ℝ)^650 * p) * (w:ℝ)^100 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_size p w)
        (by positivity)) (by positivity)
    _ = (p:ℝ) * ((w:ℝ)^822 * √(log p)) := by ring
    _ ≤ (p:ℝ) * (√(log p) * √(log p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [Real.mul_self_sqrt h0.le]

theorem skip_total (s : Scale p w) (v : Window p N) :
    (∑ j ∈ Icc 1 N, (skipped p w j).card) * w^30 ≤ 44*p^2 := by
  let B := excluded p w N ∪ trouble p w N
  have hb : B.card*w^30 ≤ 8*p := by
    have h := (Nat.mul_le_mul_right (w^100) (card_union_le (excluded p w N) (trouble p w N)))
    rw [add_mul] at h
    refine (Nat.mul_le_mul_left B.card (Nat.pow_le_pow_right s.wp (by decide : 30 ≤ 100))).trans ?_
    have h1 := excluded_count s v
    have h2 := trouble_count s v
    unfold B
    omega
  have hs : ∀ j ∈ Icc 1 N, (skipped p w j).card*w^30 ≤ p +
      if j ∈ B then 5*p*w^30 else 0 := by
    intro j hj
    by_cases hh : j ∈ B
    · rw [if_pos hh]
      have hsub : skipped p w j ⊆ Icc 1 (5*p) :=
        fun _ h => mem_Icc.mpr ⟨(mem_skip.mp h).1,(mem_skip.mp h).2.1⟩
      have h := card_le_card hsub
      rw [Nat.card_Icc,Nat.add_sub_cancel] at h
      exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
    rw [if_neg hh,add_zero,mul_comm]
    have hr := regular_of (p:=p) (w:=w) hj (fun h => hh (mem_union_left _ h))
    exact le_of_not_gt fun h => hh (mem_union_right _ (mem_filter.mpr ⟨hj,hr,h⟩))
  rw [sum_mul]
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    ←sum_filter,sum_const,smul_eq_mul]
  have hc : ((Icc 1 N).filter (fun j => j ∈ B)).card ≤ B.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  refine (Nat.add_le_add (Nat.mul_le_mul_right p v.size) (Nat.mul_le_mul_right _ hc)).trans ?_
  calc
    _ = 4*p*p + B.card*w^30*(5*p) := by ring
    _ ≤ 4*p*p + 8*p*(5*p) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    _ = _ := by ring

/-- Quantitative inversion estimate for every prefix under consideration. -/
theorem window_tight (s : Scale p w) (v : Window p N) : tight p w N := by
  have h1 : period w * w^30 ≤ p := by
    have hl := (Nat.pow_le_pow_right s.wp (by decide : 60 ≤ 5000)).trans s.w_small
    have hh := Nat.mul_le_mul (period_sq s) hl
    rw [show 60=30*2 by decide,pow_mul,←mul_pow,←sq] at hh
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hh
  have hb : invs p w N * w^30 ≤ 60*p^2 := by
    refine (Nat.mul_le_mul_right _ (inversions_le s N)).trans ?_
    rw [add_mul,show N * (4*period w) * w^30 = 4*N*(period w *w^30) by ring]
    refine (Nat.add_le_add (skip_total s v) (Nat.mul_le_mul (Nat.mul_le_mul_left 4 v.size) h1)).trans ?_
    exact le_of_eq (by ring)
  have hw : 60 ≤ w^10 := (show 60 ≤ w by have := s.big;omega).trans (Nat.le_self_pow (by decide) w)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 60)
  calc
    _ ≤ w^10 * (w^20 * invs p w N) := Nat.mul_le_mul_right _ hw
    _ = invs p w N * w^30 := by ring
    _ ≤ _ := hb

theorem concentration (s : Scale p w) (v : Window p N) : (holes N).card ≤ 3*radius p w :=
  (window_tight s v).close s v.size

end
end Yellow

/- The entry cannot be too late -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section
variable {p w N i j : ℕ}

/-- Last time immediately before a multiple of p appears. -/
def before (p : ℕ) : ℕ := sInf {i | 1 ≤ i ∧ p ∣ a i} - 1

theorem before_spec (hp : 0 < p) :
    p ∣ a (before p + 1) ∧ ∀ z ∈ used (before p), ¬p ∣ z := by
  let S := {i | 1 ≤ i ∧ p ∣ a i}
  obtain ⟨j,hj,hp'⟩ := occurs p hp
  have h : S.Nonempty := ⟨j,hj,hp' ▸ dvd_refl p⟩
  have hs : 1 ≤ sInf S ∧ p ∣ a (sInf S) := Nat.sInf_mem h
  have h1 : before p + 1 = sInf S := Nat.sub_add_cancel hs.1
  refine ⟨by rw [h1];exact hs.2,?_⟩
  intro z hz hd
  obtain ⟨i,hi,hN,rfl⟩ := mem_used.mp hz
  have h₂ := Nat.sInf_le (s:=S) (show i ∈ S from ⟨hi,hd⟩)
  omega

theorem before_lt (hp : 0 < p) (hi : 1 ≤ i) (hd : p ∣ a i) :
    before p < i := by
  by_contra! h
  exact (before_spec hp).2 _ (a_mem hi h) hd

theorem before_three (s : Scale p w) : 3 ≤ before p := by
  by_contra! h
  have hl := Nat.le_of_dvd (a_pos (before p+1) (by omega)) (before_spec s.pn).1
  have hp := s.pp
  generalize before p = k at h hl
  interval_cases k <;> norm_num [first_terms.1,first_terms.2.1,first_terms.2.2] at hl <;> omega

theorem pre_window (s : Scale p w) (hp : p.Prime) (hn : N ≤ before p) (hl : N ≤ 4*p) :
    Window p N := ⟨hp,s.pp,hl,fun _ hz => (before_spec s.pn).2 _ (used_mono hn hz)⟩

theorem Window.shrink (v : Window p N) (h : i ≤ N) : Window p i :=
  ⟨v.hp,v.pp,le_trans h v.size,fun _ hz => v.free _ (used_mono h hz)⟩

theorem new_value {u : ℕ} (hj : u < j) : a j ∉ used u :=
  fun h => hj.not_ge (in_time (by omega) h)

/-- An even anchor after time 2p forces an unfilled value below 2p. -/
theorem late_even (v : Window p N) (hj : 2*p < j) (hn : j+2 ≤ N)
    (he : 2 ∣ a j) : a (j+2) ∈ holes (2*p) := by
  have hp := v.pp
  have h := v.cap (by omega) (by omega) Nat.prime_two he
  exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨a_pos _ (by omega),h⟩,new_value (by omega)⟩

/-- Enough high even values must be present well before 4p. -/
theorem short_window (s : Scale p w) (v : Window p N) :
    N ≤ 2*p + 18*radius p w + 5 := by
  by_cases h : N ≤ 2*p
  · omega
  let D := radius p w
  have ha := concentration s v
  have hb := concentration s (v.shrink (le_of_not_ge h))
  let S := (Ioc (2*p) (N-2)).filter (fun j => 2 ∣ a j)
  have hs : S.card ≤ (holes (2*p)).card := by
    apply card_le_card_of_injOn (fun j => a (j+2))
    · intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
      exact late_even v h₁ (by omega) he
    · intro i _ j _ he
      exact Nat.add_right_cancel (a_inj (by omega : 1 ≤ i+2) (by omega : 1 ≤ j+2) he)
  let E := (Ioc p (N/2)).image (fun k => 2*k)
  have hE : E.card = N/2-p := by
    rw [show E = _ from rfl,card_image_of_injective _ (fun i j hij =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hij), Nat.card_Ioc]
  have hsub : E ⊆ holes N ∪ (above (2*p) ∪ (S.image a ∪ (Ioc (N-2) N).image a)) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hk1,hk2⟩ := mem_Ioc.mp hk
    simp only [mem_union]
    by_cases he : 2*k ∈ used N
    · right
      obtain ⟨i,hi,hN,he⟩ := mem_used.mp he
      by_cases e : i ≤ 2*p
      · left; exact mem_above.mpr ⟨he ▸ a_mem hi e,by omega⟩
      right
      by_cases e' : i ≤ N-2
      · left
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,e'⟩,⟨k,he⟩⟩,he⟩
      right; exact mem_image.mpr ⟨i,mem_Ioc.mpr ⟨by omega,hN⟩,he⟩
    left
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
  have hh : E.card ≤ (holes N).card + ((above (2*p)).card + (S.card + (Ioc (N-2) N).card)) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)) _))
  rw [Nat.card_Ioc,card_above] at hh
  omega

theorem width (_s : Scale p w) : w^5 * radius p w ≤ p := Nat.mul_div_le _ _

theorem long_scale (s : Scale p w) : 100*radius p w ≤ p :=
  (Nat.mul_le_mul_right _ ((show 100 ≤ w by have := s.big; omega).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) w))).trans (width s)

theorem whole_window (s : Scale p w) (hp : p.Prime) : Window p (before p) := by
  apply pre_window s hp le_rfl
  by_contra! hn
  have hs := short_window s (pre_window s hp hn.le le_rfl)
  have := long_scale s
  have := s.pp
  omega

end
end Yellow

/- The entry cannot be too early -/
namespace Yellow
open Real Finset YC

theorem wide_coprime {p w m : ℕ} (s : Scale p w) (hm : 0 < m) (hm' : m ≤ p^2)
    {a b : ℕ} (ha : a ≤ b) (hl : p ≤ w^4 * (b-a)) :
    ((b:ℝ) - a) ≤ w * (((Ioc a b).filter (fun k => Nat.Coprime k m)).card : ℝ) := by
  have hp : ∀ r ∈ m.primeFactors, Nat.Prime r := fun _ => Nat.prime_of_mem_primeFactors
  have hw : 0 ≤ (w:ℝ) := by positivity
  have hc : 2 * 2^(m.primeFactors.card) * (w:ℝ) ≤ (b:ℝ)-a := by
    have ht := (mask_tiny s hm hm').trans hl
    have h : 2 * 2^m.primeFactors.card * w ≤ b-a := by
      apply le_of_mul_le_mul_left _ (pow_pos s.wp 4)
      calc
        _ ≤ w^4*(w * 2^m.primeFactors.card * w) := by
          have hw2 : 2 ≤ w := by have := s.big; omega
          gcongr
        _ = 2^m.primeFactors.card * w^6 := by ring
        _ ≤ _ := ht
    exact_mod_cast (show (2:ℝ) * 2^m.primeFactors.card * w ≤ ↑(b-a) by exact_mod_cast h) |>.trans
      (le_of_eq (Nat.cast_sub ha))
  have hd : 2 ≤ w * den m.primeFactors := by
    have hs := den_mask s hm hm'
    have h2 : 100 * log (log p)^2 ≤ w :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num : (100:ℝ) ≤ 1000000)
        (sq_nonneg _)) (lmul s (by decide))
    linarith only [hs, mul_le_mul_of_nonneg_right h2 (den_pos hp).le]
  have hh := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (Nat.cast_le.mpr ha : (a:ℝ) ≤ b))
  have h1 := (abs_le.mp (avoid_error hp b)).1
  have h2 := (abs_le.mp (avoid_error hp a)).2
  rw [avoid_between hm ha] at h1
  linarith only [hh,hc,hw,mul_le_mul_of_nonneg_left h1 hw,mul_le_mul_of_nonneg_left h2 hw]

end Yellow

namespace Yellow
open Finset
open scoped Classical
noncomputable section
variable {p w q m N b : ℕ}

/-- A scale much larger than all the discrepancies used below. -/
def spanY (p w : ℕ) := w^2 * radius p w

theorem span_low (s : Scale p w) : 100*radius p w ≤ spanY p w :=
  Nat.mul_le_mul_right _ ((show 100 ≤ w by have := s.big;omega).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) w))

theorem span_width (s : Scale p w) : w^3*spanY p w ≤ p := by
  rw [spanY,←mul_assoc,←pow_add]
  exact width s

theorem span_short (s : Scale p w) : 100*spanY p w ≤ p :=
  (Nat.mul_le_mul_right _ ((show 100 ≤ w by have := s.big;omega).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) w))).trans (span_width s)

theorem span_long (s : Scale p w) : p ≤ w^4*spanY p w := by
  have h : p < (radius p w+1)*w^5 := by
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add (pow_pos s.wp _)
  have h' : radius p w+1 ≤ w*radius p w := by
    have hw := s.big
    have hp := radius_pos s
    nlinarith
  exact h.le.trans ((Nat.mul_le_mul_right _ h').trans (by rw [spanY];ring_nf;exact le_rfl))

theorem many_in_band (s : Scale p w) (hm : 0 < m) (hmp : m ≤ p^2) (b : ℕ) :
    90*radius p w ≤ ((Ioc b (b+spanY p w)).filter (fun k => k.Coprime m)).card := by
  have hL : p ≤ w^4 * (b+spanY p w-b) := by rw [Nat.add_sub_cancel_left];exact span_long s
  have h := wide_coprime s hm hmp (Nat.le_add_right b _) hL
  rw [Nat.cast_add,add_sub_cancel_left] at h
  have hx : spanY p w ≤ w * ((Ioc b (b+spanY p w)).filter (fun k => k.Coprime m)).card :=
    by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ s.wp
  exact le_trans (by
    rw [spanY, mul_comm 90, sq]
    have := s.big
    have hl : 90 ≤ w := by omega
    calc
      _ = w * (90 * radius p w) := by ring
      _ ≤ w * (w * radius p w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
      _ = _ := by ring) hx

theorem prime_band (s : Scale p w) (v : Window p N) (hn : 3 ≤ N)
    (hq : q.Prime) (hforce : ∀ k, 1 ≤ k → k < p → Nat.Coprime k (a N) → q*k ∈ used N) :
    q * (p-spanY p w) ≤ N := by
  let b := p-1-spanY p w
  let A := (Ioc b (b+spanY p w)).filter (fun k => k.Coprime (a N))
  have h1 := span_short s
  have h2 := radius_pos s
  have h3 := span_low s
  have h4 : b+spanY p w = p-1 := by dsimp [b];omega
  have h5 : p-spanY p w = b+1 := by dsimp [b];omega
  have ha : 90*radius p w ≤ A.card := many_in_band s
    (a_pos N (by omega)) (v.bounded (by omega : 1 ≤ N) le_rfl).le _
  by_contra! hc
  have hsub : A.card ≤ (above N).card := by
    apply card_le_card_of_injOn (fun k => q*k)
    · intro k hk
      obtain ⟨hk,hm⟩ := mem_filter.mp hk
      obtain ⟨hk1,hk2⟩ := mem_Ioc.mp hk
      exact mem_above.mpr ⟨hforce k (by omega) (by omega) hm,
        hc.trans_le (Nat.mul_le_mul_left _ (by omega))⟩
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq.pos he
  rw [card_above] at hsub
  have h6 := concentration s v
  omega

/-- Every sufficiently large prime enters through the even anchor. -/
theorem prime_entry (s : Scale p w) (hp : p.Prime) :
    a (before p+1) = 2*p ∧ 2*p ≤ before p + 2*spanY p w ∧
      before p ≤ 2*p + 18*radius p w + 5 := by
  have v := whole_window s hp
  have hn := before_three s
  obtain ⟨q,hq,he,hforce⟩ := v.at_entry hn (before_spec s.pn).1
  have hhi := short_window s v
  have hlow := prime_band s v hn hq hforce
  have h1 := span_short s
  have h2 := span_low s
  have h3 := radius_pos s
  have hq2 : q = 2 := by
    by_contra h
    have hq3 : 3 ≤ q := by have := hq.two_le;omega
    have := (Nat.mul_le_mul_right (p-spanY p w) hq3).trans hlow
    omega
  subst q
  exact ⟨he,by omega,hhi⟩

theorem deficit (s : Scale p w) (hp : p.Prime) :
    (Icc 1 (2*p) \ used (before p)).card * w^2 ≤ p := by
  have v := whole_window s hp
  have h := holes_compare (window_tight s v) s v.size (2*p)
  have he := (prime_entry s hp).2.1
  have h1 := span_low s
  have h2 := span_width s
  have h3 : (Icc 1 (2*p) \ used (before p)).card ≤ 3*spanY p w := by omega
  calc
    _ ≤ 3*spanY p w * w^2 := Nat.mul_le_mul_right _ h3
    _ ≤ w*spanY p w * w^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := s.big;omega))
    _ = w^3*spanY p w := by ring
    _ ≤ _ := h2

end
end Yellow

/- Lower even terms are filled -/
namespace Yellow
open Finset
open scoped Classical
noncomputable section

def evens (N : ℕ) := (Icc 1 N).filter (fun i => 2 ∣ a i)
def masks (N : ℕ) := (evens (N-2)).image fun i => a (i+1)

variable {p w N u b i m : ℕ}

theorem a_one_odd : ¬2 ∣ a 1 := by rw [first_terms.1]; decide

theorem even_early (hi : i ∈ evens N) : 2 ≤ i ∧ i ≤ N ∧ 2 ∣ a i := by
  obtain ⟨h,hd⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact ⟨by by_contra! hc;rw [show i=1 by omega] at hd;exact a_one_odd hd,h2,hd⟩

theorem masks_card (N : ℕ) : (masks N).card = (evens (N-2)).card :=
  card_image_of_injective _ (fun i j h =>
    Nat.add_right_cancel (a_inj (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) h))

theorem masks_mem (h : m ∈ masks N) : m ∈ used N ∧ ¬2 ∣ m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2,hd⟩ := even_early hi
  exact ⟨a_mem (by omega) (by omega),fun he =>
    Nat.not_coprime_of_dvd_of_dvd (by decide) hd he (adj h1)⟩

theorem evens_lb (N : ℕ) :
    N/2 ≤ (holes N).card + (evens (N-2)).card + 2 := by
  let E := (Icc 1 (N/2)).image (fun k => 2*k)
  have he : E.card = N/2 := by
    rw [show E = _ from rfl,card_image_of_injective _ (fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),Nat.card_Icc,Nat.add_sub_cancel]
  have hsub : E ⊆ (holes N ∪ (evens (N-2)).image a) ∪ (Ioc (N-2) N).image a := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    simp only [mem_union]
    by_cases h : 2*k ∈ used N
    · obtain ⟨i,hi,hn,he⟩ := mem_used.mp h
      by_cases hi' : i ≤ N-2
      · exact Or.inl (Or.inr (mem_image.mpr
          ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩,⟨k,he⟩⟩,he⟩))
      exact Or.inr (mem_image.mpr ⟨i,mem_Ioc.mpr ⟨by omega,hn⟩,he⟩)
    exact Or.inl (Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩))
  rw [←he]
  have hl : (Ioc (N-2) N).card ≤ 2 := by rw [Nat.card_Ioc];omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      (card_image_le.trans hl)))

theorem odd_uncovered (N : ℕ) :
    (((Icc 1 N).filter (fun m => ¬2 ∣ m)) \ masks N).card ≤ 2*(holes N).card + 3 := by
  let O := (Icc 1 N).filter (fun m => ¬2 ∣ m)
  have ho : O.card + N/2 = N := by
    have he : ((Icc 1 N).filter (fun m => 2 ∣ m)) =
        (Icc 1 (N/2)).image (fun k => 2*k) := by
      ext m
      simp only [mem_filter,mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hl,hu⟩,k,rfl⟩
        exact ⟨k,⟨by omega,by omega⟩,rfl⟩
      rintro ⟨k,⟨hl,hu⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,dvd_mul_right _ _⟩
    have hc := card_filter_add_card_filter_not (s:=Icc 1 N) (fun m => 2 ∣ m)
    rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) h), Nat.card_Icc, Nat.card_Icc] at hc
    unfold O
    omega
  have h1 : masks N \ O ⊆ above N := by
    intro m h
    obtain ⟨hm,ho'⟩ := mem_sdiff.mp h
    obtain ⟨hu,hd⟩ := masks_mem hm
    exact mem_sdiff.mpr ⟨hu,fun h' => ho' (mem_filter.mpr ⟨h',hd⟩)⟩
  have h2 := card_le_card h1
  rw [card_above] at h2
  have h3 := card_sdiff_add_card_inter O (masks N)
  have h4 := card_sdiff_add_card_inter (masks N) O
  rw [inter_comm, masks_card] at h4
  have h5 := evens_lb N
  change (O \ masks N).card ≤ _
  omega

theorem masked_early (h : m ∈ masks N) (hu : 1 ≤ u) (heu : 2 ∣ u) (hc : m.Coprime u)
    (hn : u ∉ used N) (hl : u ≤ b) (hm : m ∉ above b) (hb : b < m) :
    ∃ j, j+2 ≤ N ∧ a (j+1) = m ∧ a (j+2) ∈ holes b := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2,hd⟩ := even_early hi
  have ht : b < i+1 := by
    by_contra! hle
    exact hm (mem_above.mpr ⟨a_mem (by omega) hle,hb⟩)
  have ht' : a (i+2) ≤ u :=
    greedy_at h1 hu (fun h0 => hn (used_mono (by omega : i+1 ≤ N) (used_build.mpr h0)))
      hc.symm (Nat.not_coprime_of_dvd_of_dvd (by decide) heu hd)
  exact ⟨i,by omega,rfl,mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨a_pos _ (by omega),ht'.trans hl⟩,new_value (by omega)⟩⟩

/-- Every even value with a sufficiently long interval above it has been filled. -/
theorem filled_even (s : Scale p w) (v : Window p N) (hu : 1 ≤ u)
    (heu : 2 ∣ u) (hl : u + spanY p w ≤ N) : u ∈ used N := by
  by_contra hn
  let A := (Ioc u (u+spanY p w)).filter (fun m => m.Coprime u)
  let O := (Icc 1 N).filter (fun m => ¬ 2 ∣ m)
  let B := (A ∩ masks N) \ above u
  have hp := v.size
  have hpu : u ≤ p^2 := by nlinarith [s.pp]
  have ha : 90*radius p w ≤ A.card := many_in_band s hu hpu u
  have ht (m : ℕ) (hm : m ∈ B) :
      ∃ j, j+2 ≤ N ∧ a (j+1) = m ∧ a (j+2) ∈ holes u := by
    obtain ⟨hm,hm'⟩ := mem_sdiff.mp hm
    obtain ⟨hm,hm''⟩ := mem_inter.mp hm
    exact masked_early hm'' hu heu (mem_filter.mp hm).2 hn le_rfl hm'
      (mem_Ioc.mp (mem_filter.mp hm).1).1
  have hB : B.card ≤ (holes u).card := by
    choose! f hf using ht
    apply card_le_card_of_injOn (fun m => a (f m+2))
    · exact fun m h => (hf m h).2.2
    intro m hm k hk he
    have hmk : f m = f k := Nat.add_right_cancel
      (a_inj (by omega : 1 ≤ f m + 2) (by omega : 1 ≤ f k + 2) he)
    exact (hf m hm).2.1.symm.trans (hmk.symm ▸ (hf k hk).2.1)
  have hs : A ⊆ (O \ masks N) ∪ (above u ∪ B) := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp h1
    have ho : m ∈ O := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      fun h => Nat.not_coprime_of_dvd_of_dvd (by decide) h heu h2⟩
    by_cases hm' : m ∈ masks N
    · refine mem_union_right _ (mem_union.mpr ?_)
      exact or_iff_not_imp_left.mpr fun h =>
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨hm,hm'⟩,h⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨ho,hm'⟩)
  have h1 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (odd_uncovered N) (card_union_le _ _)))
  rw [card_above] at h1
  have h2 := concentration s v
  have h3 := concentration s (v.shrink (by omega : u ≤ N))
  have h4 := radius_pos s
  omega
end
end Yellow

/- Choice of parameters -/
namespace Yellow
open Filter Real

noncomputable def level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊

theorem level_top : Tendsto level atTop atTop := by
  have h : Tendsto (fun p : ℕ => log (log p)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : (201:ℕ) ≠ 0)).comp h)

theorem log_power (n : ℕ) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c*(log x)^n ≤ x := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    ((tendsto_exp_div_pow_atTop n).comp tendsto_log_atTop).eventually
      (eventually_ge_atTop c)] with x hx he
  change c ≤ exp (log x) / (log x)^n at he
  rw [exp_log (zero_lt_one.trans hx)] at he
  exact (le_div_iff₀ (pow_pos (log_pos hx) _)).mp he

theorem scale_eventually : ∀ᶠ p : ℕ in atTop, Scale p (level p) := by
  have hl : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun p : ℕ => log (log p)) atTop atTop := tendsto_log_atTop.comp hl
  filter_upwards [level_top.eventually (eventually_ge_atTop 100000000),eventually_ge_atTop 10,
    ht.eventually (eventually_ge_atTop 2),ht.eventually (log_power 2 (10^16 * 201^2)),
    hl.eventually (log_power (201*5000) 1),tendsto_natCast_atTop_atTop.eventually
      (log_power 10 1)] with p hw hp h2 hg hq hz
  let t := log (log p)
  let w := level p
  have htp : 2 ≤ t := h2
  have ht1 : 1 ≤ t := by linarith
  have wt : (w:ℝ) ≤ t^201 := Nat.floor_le (pow_nonneg (by linarith : 0 ≤ t) _)
  have hhi : (w:ℝ)^5000 ≤ log p := by
    have hh : 1 * t^(201*5000) ≤ log p := hq
    rw [one_mul, pow_mul] at hh
    exact (pow_le_pow_left₀ (by positivity) wt 5000).trans hh
  have hlo : t^200 ≤ w := by
    have hnear : t^201 < (w:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [show (201:ℕ)=200+1 from rfl,pow_succ] at hnear
    have hge : 1 ≤ t^200 := one_le_pow₀ ht1
    exact le_of_not_gt fun h => by nlinarith only [h,hnear,hge,htp]
  have hgap : 10^16 * (log w)^2 ≤ t := by
    have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ level p by omega)
    have hlog := log_le_log (zero_lt_one.trans_le hw') wt
    rw [log_pow,Nat.cast_ofNat] at hlog
    calc
      _ ≤ 10^16 * (201*log t)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_nonneg hw') hlog 2) (by positivity)
      _ = (10^16 * 201^2) * (log t)^2 := by ring
      _ ≤ _ := hg
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have small : (log p)^10 ≤ (p:ℝ) := by simpa using hz
  exact ⟨hw,hp,hhi,hlo,hgap,small,by exact_mod_cast (hhi.trans (Real.log_le_self hp0.le))⟩

end Yellow

/- Eventual normality -/
namespace Yellow
open Finset Filter
open OMA.S_oeis_a254669 (Y)
open scoped Classical Topology
noncomputable section
variable {p w : ℕ}

/-- A large enough prime appears itself two steps after its first multiple. -/
theorem normal (s : Scale p w) (hp : p.Prime) :
    a (before p+1) = 2*p ∧ a (before p+3) = p := by
  obtain ⟨he,hl,_⟩ := prime_entry s hp
  have ht := before_three s
  have v := whole_window s hp
  have hu := span_short s
  have hpn : p ∣ a (before p+1) := he.symm ▸ dvd_mul_left _ _
  have hpc := (adj (by omega : 2 ≤ before p+1)).of_dvd_left hpn
  have hu' : p ∉ build (before p+2) := by
    intro hm
    obtain ⟨i,hi,h2,h3⟩ := mem_build.mp hm
    have hd : p ∣ a i := h3.symm ▸ dvd_refl p
    have h4 := before_lt hp.pos hi hd
    rcases show i=before p+1 ∨ i=before p+2 by omega with h5|h5
    · rw [h5,he] at h3
      have := hp.pos
      omega
    rw [h5] at hd
    exact hp.coprime_iff_not_dvd.mp hpc hd
  have hlim : a (before p+3) ≤ p :=
    greedy_at (by omega : 2 ≤ before p+1) hp.pos hu' hpc
      (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_refl _) hpn)
  refine ⟨he,hlim.eq_or_lt.resolve_right ?_⟩
  intro hlt
  have hz := a_pos (before p+3) (by omega)
  have hs := joins (by omega : 2 ≤ before p+1)
  rw [he] at hs
  have hd : 2 ∣ a (before p+3) := by
    by_contra! h
    exact hs (Nat.Coprime.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
      (Nat.coprime_of_lt_prime hz.ne' hlt hp).symm)
  exact new_value (by omega : before p < before p + 3)
    (filled_even s v hz hd (by omega))

/-- Unconditional eventual normality for the original, one-indexed sequence.
For every sufficiently large prime, the first multiple is its double and the
prime itself occurs two positions later. -/
theorem eventual_normality :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ j : ℕ, 1 ≤ j ∧
      (∀ i, 1 ≤ i → i < j → ¬ p ∣ Y i) ∧ Y j = 2*p ∧ Y (j+2) = p := by
  filter_upwards [scale_eventually] with p s hp
  obtain ⟨h₁,h₂⟩ := normal s hp
  refine ⟨before p+1,by omega,?_,(Y_eq _ (by omega)).trans h₁,(Y_eq _ (by omega)).trans h₂⟩
  intro i hi hj
  rw [Y_eq _ hi]
  exact (before_spec hp.pos).2 _ (a_mem hi (by omega))

end
end Yellow

/- Count and limit -/
namespace Yellow
open OMA.S_oeis_a254669 (Y prime x)
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {p w n : ℕ}

theorem pprime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem prime_top : Tendsto prime atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)

theorem x_eq (s : Scale (prime n) w) : x n = before (prime n)+1 := by
  have h := (prime_entry s (pprime n)).1
  let S := {i | 1 ≤ i ∧ Y i = 2*prime n}
  have h₁ : before (prime n)+1 ∈ S :=
    ⟨by omega,(Y_eq _ (by omega)).trans h⟩
  have h₂ : 1 ≤ x n ∧ Y (x n) = 2*prime n := Nat.sInf_mem (show S.Nonempty from ⟨_,h₁⟩)
  exact a_inj h₂.1 (by omega) ((Y_eq _ h₂.1).symm.trans (h₂.2.trans h.symm))

theorem evens_card (p : ℕ) : ((Icc 1 (2*p)).filter Even).card = p := by
  have he : (Icc 1 (2*p)).filter Even = (Icc 1 p).image (fun j => 2*j) := by
    ext z
    simp only [mem_filter,mem_image,mem_Icc,even_iff_two_dvd]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,k,rfl⟩
      exact ⟨k,⟨by omega,by omega⟩,rfl⟩
    rintro ⟨k,⟨h₁,h₂⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left
    (by decide : 0 < 2) h), Nat.card_Icc,Nat.add_sub_cancel]

theorem count_eq (n : ℕ) :
    OMA.S_oeis_a254669.a n =
      ((Icc 1 (2*prime n)).filter Even ∩ used (x n)).card := by
  let T := (Icc 1 (x n)).filter (fun i => Even (Y i) ∧ Y i ≤ 2*prime n)
  have e : T.image a = (Icc 1 (2*prime n)).filter Even ∩ used (x n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      rw [Y_eq _ h1] at hv
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨a_pos _ h1,hv.2⟩,hv.1⟩,a_mem h1 h2⟩
    intro hz
    obtain ⟨hs,hu⟩ := mem_inter.mp hz
    obtain ⟨i,h1,h2,rfl⟩ := mem_used.mp hu
    obtain ⟨hm,he⟩ := mem_filter.mp hs
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,?_⟩,rfl⟩
    rw [Y_eq i h1]
    exact ⟨he,(mem_Icc.mp hm).2⟩
  rw [←e,card_image_of_injOn ((a_injOn _).mono (filter_subset _ _))]
  rfl

theorem count_bound (s : Scale (prime n) w) :
    OMA.S_oeis_a254669.a n ≤ prime n ∧
    (prime n - OMA.S_oeis_a254669.a n) * w^2 ≤ prime n := by
  let p := prime n
  let E := (Icc 1 (2*p)).filter Even
  have h : (E \ used (x n)).card + OMA.S_oeis_a254669.a n = p := by
    rw [count_eq]
    exact (card_sdiff_add_card_inter E _).trans (evens_card p)
  have hsub : E \ used (x n) ⊆ Icc 1 (2*p) \ used (before p) :=
    sdiff_subset_sdiff (filter_subset _ _) (used_mono (by rw [x_eq s]; exact Nat.le_succ _))
  refine ⟨by omega,?_⟩
  rw [show prime n - OMA.S_oeis_a254669.a n = (E \ used (x n)).card by omega]
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (deficit s (pprime n))

theorem ratio_bound (s : Scale (prime n) w) :
    1 - 1 / (w:ℝ)^2 ≤ (OMA.S_oeis_a254669.a n:ℝ) / prime n ∧
    (OMA.S_oeis_a254669.a n:ℝ) / prime n ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := count_bound s
  have hp : 0 < (prime n:ℝ) := by exact_mod_cast s.pn
  have hw : 0 < (w:ℝ) := by exact_mod_cast s.wp
  have h : ((prime n:ℝ) - (OMA.S_oeis_a254669.a n:ℝ)) * (w:ℝ)^2 ≤ prime n := by
    rw [← Nat.cast_sub h₁]
    exact_mod_cast h₂
  constructor
  · field_simp
    linarith
  exact (div_le_one hp).mpr (by exact_mod_cast h₁)

theorem result :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a254669.a n:ℝ) / prime n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => (level (prime n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (level_top.comp prime_top)
  have hh : Tendsto (fun n => 1 - 1 / (level (prime n):ℝ)^2) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => 1 / (level (prime n):ℝ)^2) atTop (𝓝 0) :=
      Tendsto.const_div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl) 1
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · exact (prime_top.eventually scale_eventually).mono fun _ h => (ratio_bound h).1
  · exact (prime_top.eventually scale_eventually).mono fun _ h => (ratio_bound h).2

end
end Yellow

/- Asymptotic position of a doubled prime -/
namespace Yellow
open OMA.S_oeis_a254669 (Y prime x)
open Finset Filter
open scoped Topology

theorem entry_bound {n w : ℕ} (s : Scale (prime n) w) :
    2 - 1 / (w:ℝ)^2 ≤ (x n:ℝ) / prime n ∧
    (x n:ℝ) / prime n ≤ 2 + 1 / (w:ℝ)^2 := by
  have hp : 0 < (prime n:ℝ) := by exact_mod_cast s.pn
  have hw : 0 < (w:ℝ) := by exact_mod_cast s.wp
  have hl : 2*prime n ≤ x n + 2*spanY (prime n) w := by
    rw [x_eq s]
    have := (prime_entry s (pprime n)).2.1
    omega
  have hu : x n ≤ 2*prime n + 2*spanY (prime n) w := by
    rw [x_eq s]
    have := span_low s
    have := (prime_entry s (pprime n)).2.2
    have := radius_pos s
    omega
  have ht : 2*spanY (prime n) w * w^2 ≤ prime n := by
    have h : 2 ≤ w := by have := s.big;omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans
      (by rw [mul_right_comm,←pow_succ'];exact span_width s)
  have ht' : 2*(spanY (prime n) w:ℝ) * (w:ℝ)^2 ≤ prime n := by exact_mod_cast ht
  have hl' : 2*(prime n:ℝ) ≤ (x n:ℝ) + 2*(spanY (prime n) w:ℝ) := by exact_mod_cast hl
  have hu' : (x n:ℝ) ≤ 2*(prime n:ℝ) + 2*(spanY (prime n) w:ℝ) := by exact_mod_cast hu
  constructor
  · field_simp
    linarith only [ht',mul_le_mul_of_nonneg_right hl' (sq_nonneg (w:ℝ))]
  · field_simp
    linarith only [ht',mul_le_mul_of_nonneg_right hu' (sq_nonneg (w:ℝ))]

/-- The position of twice the nth prime is asymptotic to twice that prime. -/
theorem entry_limit :
    Tendsto (fun n : ℕ => (x n:ℝ) / prime n) atTop (𝓝 2) := by
  have hl : Tendsto (fun n => (level (prime n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (level_top.comp prime_top)
  have ht : Tendsto (fun n => 1 / (level (prime n):ℝ)^2) atTop (𝓝 0) :=
    Tendsto.const_div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl) 1
  have hh := tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop (α:=ℕ))
  have h1 : Tendsto (fun n => 2 - 1 / (level (prime n):ℝ)^2) atTop (𝓝 2) := by
    simpa only [sub_zero] using hh.sub ht
  have h2 : Tendsto (fun n => 2 + 1 / (level (prime n):ℝ)^2) atTop (𝓝 2) := by
    simpa only [add_zero] using hh.add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · exact (prime_top.eventually scale_eventually).mono fun _ h => (entry_bound h).1
  · exact (prime_top.eventually scale_eventually).mono fun _ h => (entry_bound h).2

end Yellow

theorem OMA.solution : type_of% @OMA.S_oeis_a254669.main := Yellow.result
