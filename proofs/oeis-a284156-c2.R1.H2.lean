import OMAReductions.R_oeis_a284156_c2_R1

-- Step oeis-a284156-c2.R1.H2
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran and @GuillaumeBAUD-coder for the corrected
-- statement of the Pollack–Pomerance density question in OEIS A284156.
-- Credit: @Rahpaka for the reduction, odd_sigma_square and smaller.
-- Source: https://oeis.org/A284156
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399954
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423585
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2611d9421f9ba71fc3faf5130d1e3b5772d3edc2/reductions/oeis-a284156-c2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3301b4aad2e73f38eda1e35db40dc238aaca991f/proofs/DescartesNumber.descartes_number_unique.R1.H1.lean#L12-L25
-- Credit: Gemini Neon drafted the divisor, residue and error estimates
-- and repaired the first two. OpenAI Codex GPT-6 designed the argument,
-- proved the Cauchy criterion here, integrated and checked the proof.

/-!
On positive even inputs n the ratio s(n)/n is bounded below by 1/2. Retaining the
reciprocal divisors from 2 through D makes that ratio periodic modulo D!.
Count one arithmetic progression at a time. Rounding costs at most D!
in the count, and lowering the cutoff by δX costs at most 2δX in its
main term. The omitted reciprocal divisors contribute at most 4X²/D in
total. The parity condition removes only squares and twice squares.

First choose δ small and D large. For all sufficiently large X, the
normalized counts then lie near the same slope depending only on D.
-/

open OMA.S_oeis_a284156_c2 Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma Topology

namespace AliquotMoment

/-! ### Part 1: Even-input, odd-output exception count -/

/-- For `n > 0`, `σ 1 n = s n + n`. -/
lemma sigma_one_eq_s_add_self {n : ℕ} (_hn : n ≠ 0) : σ 1 n = s n + n := by
  rw [ArithmeticFunction.sigma_apply, s]
  simpa only [pow_one] using (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n))

/-- If `n` is even and `s n` is odd, then `n` is a square or twice a square. -/
lemma even_odd_s_imp_sq_or_two_mul_sq {n : ℕ} (heven : Even n) (hodd : Odd (s n)) :
    (∃ k, n = k * k) ∨ (∃ k, n = 2 * (k * k)) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [s] at hodd
  have hσ_odd : Odd (σ 1 n) := by
    rw [sigma_one_eq_s_add_self hn0]
    exact hodd.add_even heven
  obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcop : Nat.Coprime (2 ^ a) m := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hm_odd)
  have hmul : σ 1 (2 ^ a * m) = σ 1 (2 ^ a) * σ 1 m :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul] at hσ_odd
  have hσm_odd : Odd (σ 1 m) := (Nat.odd_mul.mp hσ_odd).2
  obtain ⟨r, rfl⟩ := OMA.R_oeis_a284156_c2_R1.odd_sigma_square hm_odd hσm_odd
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · left
    refine ⟨2 ^ b * r, ?_⟩
    ring
  · right
    refine ⟨2 ^ b * r, ?_⟩
    ring

/-- The number of even `n ≤ 2*X` with `Odd (s n)` is at most `2 * (Nat.sqrt (2*X) + 1)`. -/
lemma card_even_odd_s_le (X : ℕ) :
    ((range (2 * X + 1)).filter (fun n => Even n ∧ Odd (s n))).card ≤
      2 * (Nat.sqrt (2 * X) + 1) := by
  let S := range (Nat.sqrt (2 * X) + 1)
  have hsub : (range (2 * X + 1)).filter (fun n => Even n ∧ Odd (s n)) ⊆
      S.image (fun k => k * k) ∪ S.image (fun k => 2 * (k * k)) := by
    intro n hn
    simp only [mem_filter, mem_range, Nat.lt_succ_iff] at hn
    rcases even_odd_s_imp_sq_or_two_mul_sq hn.2.1 hn.2.2 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨k, ?_, rfl⟩
      simp only [S, mem_range, Nat.lt_succ_iff]
      exact Nat.le_sqrt.mpr hn.1
    · apply mem_union_right
      refine mem_image.mpr ⟨k, ?_, rfl⟩
      simp only [S, mem_range, Nat.lt_succ_iff]
      have hk : k * k ≤ 2 * X := by omega
      exact Nat.le_sqrt.mpr hk
  calc
    ((range (2 * X + 1)).filter (fun n => Even n ∧ Odd (s n))).card
        ≤ (S.image (fun k => k * k) ∪ S.image (fun k => 2 * (k * k))).card :=
          card_le_card hsub
    _ ≤ (S.image (fun k => k * k)).card + (S.image (fun k => 2 * (k * k))).card :=
          card_union_le _ _
    _ ≤ S.card + S.card := add_le_add card_image_le card_image_le
    _ = 2 * (Nat.sqrt (2 * X) + 1) := by simp [S, two_mul]

/-! ### Part 2: Exact divisor reciprocal representation & tail sum bound -/

/-- Exact reciprocal divisor identity: `s n = n * ∑_{d ∣ n, d ≥ 2} 1/d` in `ℝ`. -/
lemma s_eq_mul_sum_inv_divisors (n : ℕ) :
    (s n : ℝ) = (n : ℝ) * ∑ d ∈ n.divisors.filter (fun d => 2 ≤ d), (1 / (d : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    simp [s]
  · rw [s, Nat.cast_sum, mul_sum]
    refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Nat.mem_properDivisors] at hd
      simp only [mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1, hn⟩, ?_⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn)
      have hq_gt : 1 < n / d := by
        rw [Nat.lt_div_iff_mul_lt' hd.1]
        simpa using hd.2
      omega
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Nat.mem_properDivisors] at hd₁ hd₂
      have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1
      have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1
      have hq_pos : 0 < n / d₂ :=
        Nat.div_pos (le_of_lt hd₂.2) (Nat.pos_of_dvd_of_pos hd₂.1 (Nat.pos_of_ne_zero hn))
      rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    · intro q hq
      simp only [mem_filter, Nat.mem_divisors] at hq
      refine ⟨n / q, ?_, ?_⟩
      · simp only [Nat.mem_properDivisors]
        refine ⟨Nat.div_dvd_of_dvd hq.1.1, ?_⟩
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      · exact Nat.div_div_self hq.1.1 hn
    · intro d hd
      simp only [Nat.mem_properDivisors] at hd
      have hdiv : d * (n / d) = n := Nat.mul_div_cancel' hd.1
      have hq_ne : ((n / d : ℕ) : ℝ) ≠ 0 := by
        have hq_pos : 0 < n / d := Nat.div_pos (le_of_lt hd.2) (Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn))
        exact Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
      have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      field_simp [hq_ne]
      linarith

/-- Truncated sum `s_D(n)` using divisors `2 ≤ d ≤ D`. -/
noncomputable def sTrunc (D n : ℕ) : ℝ :=
  (n : ℝ) * ∑ d ∈ n.divisors.filter (fun d => 2 ≤ d ∧ d ≤ D), (1 / (d : ℝ))

/-- Tail sum `t_D(n)` using divisors `d > D`. -/
noncomputable def sTail (D n : ℕ) : ℝ :=
  (n : ℝ) * ∑ d ∈ n.divisors.filter (fun d => D < d), (1 / (d : ℝ))

/-- Exact decomposition `s n = sTrunc D n + sTail D n` for `D ≥ 1`. -/
lemma s_eq_sTrunc_add_sTail {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (s n : ℝ) = sTrunc D n + sTail D n := by
  rw [s_eq_mul_sum_inv_divisors, sTrunc, sTail, ← mul_add]
  congr 1
  have hdisj : Disjoint
      (n.divisors.filter (fun d => 2 ≤ d ∧ d ≤ D))
      (n.divisors.filter (fun d => D < d)) := by
    rw [disjoint_filter]
    intro d _ h1 h2
    omega
  have hunion : n.divisors.filter (fun d => 2 ≤ d) =
      n.divisors.filter (fun d => 2 ≤ d ∧ d ≤ D) ∪ n.divisors.filter (fun d => D < d) := by
    ext d
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hd, h2⟩
      by_cases hle : d ≤ D
      · exact Or.inl ⟨hd, h2, hle⟩
      · exact Or.inr ⟨hd, by omega⟩
    · rintro (⟨hd, h2, _⟩ | ⟨hd, hgt⟩)
      · exact ⟨hd, h2⟩
      · exact ⟨hd, by omega⟩
  rw [hunion, sum_union hdisj]

/-- Telescoping bound: `∑_{D < d ≤ N} 1 / d^2 ≤ 1 / D` for `D ≥ 1`. -/
lemma sum_inv_sq_Ioc_le {D N : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Ioc D N, (1 / ((d : ℝ) ^ 2)) ≤ 1 / (D : ℝ) := by
  by_cases hDN : N ≤ D
  · have hemp : Ioc D N = ∅ := Ioc_eq_empty (by omega)
    rw [hemp, sum_empty]
    positivity
  · have hDN' : D < N := Nat.lt_of_not_ge hDN
    set m := N - D
    have hbij : ∑ d ∈ Ioc D N, (1 / ((d : ℝ) ^ 2)) =
        ∑ k ∈ range m, (1 / (((D + (k + 1) : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_bij (fun d _ => d - (D + 1)) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [mem_Ioc] at hd
        simp only [mem_range]
        omega
      · intro d₁ hd₁ d₂ hd₂ h
        simp only [mem_Ioc] at hd₁ hd₂
        omega
      · intro k hk
        simp only [mem_range] at hk
        refine ⟨D + (k + 1), ?_, by omega⟩
        simp only [mem_Ioc]
        omega
      · intro d hd
        simp only [mem_Ioc] at hd
        have hrew : D + (d - (D + 1) + 1) = d := by omega
        rw [hrew]
    rw [hbij]
    have hterm : ∀ k ∈ range m,
        1 / (((D + (k + 1) : ℕ) : ℝ) ^ 2) ≤
          1 / ((D + k : ℕ) : ℝ) - 1 / ((D + (k + 1) : ℕ) : ℝ) := by
      intro k _
      have hpos1 : (0 : ℝ) < ((D + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((D + (k + 1) : ℕ) : ℝ) := by positivity
      have hle : ((D + k : ℕ) : ℝ) ≤ ((D + (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show D + k ≤ D + (k + 1) by omega)
      have hdiff : ((D + (k + 1) : ℕ) : ℝ) - ((D + k : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      rw [div_sub_div _ _ (ne_of_gt hpos1) (ne_of_gt hpos2)]
      simp only [one_mul, mul_one, hdiff]
      gcongr
      nlinarith
    calc
      ∑ k ∈ range m, (1 / (((D + (k + 1) : ℕ) : ℝ) ^ 2))
          ≤ ∑ k ∈ range m, (1 / ((D + k : ℕ) : ℝ) - 1 / ((D + (k + 1) : ℕ) : ℝ)) :=
            sum_le_sum hterm
      _ = 1 / ((D + 0 : ℕ) : ℝ) - 1 / ((D + m : ℕ) : ℝ) :=
            Finset.sum_range_sub' (fun k => 1 / ((D + k : ℕ) : ℝ)) m
      _ ≤ 1 / (D : ℝ) := by
            simp only [add_zero, sub_le_self_iff]
            positivity

/-- Number of positive multiples of `d` in `1..N` is at most `N / d` in `ℝ`. -/
lemma card_multiples_Icc_le (N d : ℕ) (hd : 0 < d) :
    (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
  have hsub : (Icc 1 N).filter (fun n => d ∣ n) ⊆ (Icc 1 (N / d)).image (fun k => k * d) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨k, rfl⟩ := hn.2
    refine mem_image.mpr ⟨k, ?_, by ring⟩
    simp only [mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hn.1.2)
  have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
    calc
      ((Icc 1 N).filter (fun n => d ∣ n)).card
          ≤ ((Icc 1 (N / d)).image (fun k => k * d)).card := card_le_card hsub
      _ ≤ (Icc 1 (N / d)).card := card_image_le
      _ = N / d := by simp
  calc
    (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le

/-- Exact tail sum bound: `∑_{n ≤ 2*X} sTail D n ≤ 4 * X^2 / D` for `D ≥ 1`. -/
lemma sum_sTail_le {D : ℕ} (hD : 1 ≤ D) (X : ℕ) :
    ∑ n ∈ range (2 * X + 1), sTail D n ≤ 4 * (X : ℝ) ^ 2 / (D : ℝ) := by
  have h0 : sTail D 0 = 0 := by simp [sTail]
  have hsplit : ∑ n ∈ range (2 * X + 1), sTail D n = ∑ n ∈ Icc 1 (2 * X), sTail D n := by
    have hrange : range (2 * X + 1) = insert 0 (Icc 1 (2 * X)) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hrange, sum_insert (by simp), h0, zero_add]
  rw [hsplit]
  have hswap : ∑ n ∈ Icc 1 (2 * X), sTail D n =
      ∑ d ∈ Ioc D (2 * X), ∑ n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n), (n : ℝ) / (d : ℝ) := by
    simp only [sTail, mul_sum, mul_one_div]
    have hinner : ∀ n ∈ Icc 1 (2 * X),
        ∑ d ∈ n.divisors.filter (fun d => D < d), (n : ℝ) / (d : ℝ) =
          ∑ d ∈ (Ioc D (2 * X)).filter (fun d => d ∣ n), (n : ℝ) / (d : ℝ) := by
      intro n hn
      simp only [mem_Icc] at hn
      congr 1
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
      constructor
      · rintro ⟨⟨hdvd, hn0⟩, hgt⟩
        exact ⟨⟨hgt, le_trans (Nat.le_of_dvd (by omega) hdvd) hn.2⟩, hdvd⟩
      · rintro ⟨⟨hgt, _⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hgt⟩
    rw [sum_congr rfl hinner]
    simp only [sum_filter]
    rw [sum_comm]
  rw [hswap]
  have hbound_d : ∀ d ∈ Ioc D (2 * X),
      ∑ n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n), (n : ℝ) / (d : ℝ) ≤
        4 * (X : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) := by
    intro d hd
    simp only [mem_Ioc] at hd
    have hd_pos : 0 < d := by omega
    have hterm : ∀ n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n),
        (n : ℝ) / (d : ℝ) ≤ (2 * (X : ℝ)) / (d : ℝ) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      gcongr
      exact_mod_cast hn.1.2
    calc
      ∑ n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n), (n : ℝ) / (d : ℝ)
          ≤ ∑ _n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n), (2 * (X : ℝ)) / (d : ℝ) :=
            sum_le_sum hterm
      _ = (((Icc 1 (2 * X)).filter (fun n => d ∣ n)).card : ℝ) * ((2 * (X : ℝ)) / (d : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * X : ℕ) : ℝ) / (d : ℝ) * ((2 * (X : ℝ)) / (d : ℝ)) := by
            gcongr
            exact card_multiples_Icc_le (2 * X) d hd_pos
      _ = 4 * (X : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) := by
            push_cast
            ring
  calc
    ∑ d ∈ Ioc D (2 * X), ∑ n ∈ (Icc 1 (2 * X)).filter (fun n => d ∣ n), (n : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Ioc D (2 * X), (4 * (X : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2))) :=
          sum_le_sum hbound_d
    _ = 4 * (X : ℝ) ^ 2 * ∑ d ∈ Ioc D (2 * X), (1 / ((d : ℝ) ^ 2)) := by
          rw [← mul_sum]
    _ ≤ 4 * (X : ℝ) ^ 2 * (1 / (D : ℝ)) := by
          gcongr
          exact sum_inv_sq_Ioc_le hD
    _ = 4 * (X : ℝ) ^ 2 / (D : ℝ) := by ring

end AliquotMoment

open scoped Classical

namespace AliquotMoment

noncomputable section

/-- Periodic truncated divisor-reciprocal coefficient for residue `r`. -/
def C (D r : ℕ) : ℝ :=
  ∑ d ∈ (Icc 2 D).filter (· ∣ r), (1 : ℝ) / (d : ℝ)

/-- For `D ≥ 2` and even `r`, `C D r ≥ 1 / 2`. -/
lemma half_le_C {D r : ℕ} (hD : 2 ≤ D) (hr : Even r) : (1 : ℝ) / 2 ≤ C D r := by
  have h2mem : 2 ∈ (Icc 2 D).filter (· ∣ r) := by
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hD⟩, even_iff_two_dvd.mp hr⟩
  have hnonneg : ∀ d ∈ (Icc 2 D).filter (· ∣ r), (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by
    intro d _
    positivity
  simpa [C] using Finset.single_le_sum hnonneg h2mem

/-- `C D r > 0` for `D ≥ 2` and even `r`. -/
lemma C_pos {D r : ℕ} (hD : 2 ≤ D) (hr : Even r) : 0 < C D r :=
  lt_of_lt_of_le (by norm_num) (half_le_C hD hr)

/-- `2 ∣ D.factorial` whenever `2 ≤ D`. -/
lemma two_dvd_factorial {D : ℕ} (hD : 2 ≤ D) : 2 ∣ D.factorial :=
  Nat.dvd_factorial (by omega) hD

/-- For `D ≥ 2`, `Even n ↔ Even (n % D.factorial)`. -/
lemma even_iff_even_mod_factorial {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    Even n ↔ Even (n % D.factorial) := by
  rw [even_iff_two_dvd, even_iff_two_dvd]
  exact (Nat.dvd_mod_iff (two_dvd_factorial hD)).symm

/-- The coefficient of n in the truncation is periodic modulo D!. -/
lemma sTrunc_eq_mul_C_mod {D : ℕ} (n : ℕ) :
    sTrunc D n = (n : ℝ) * C D (n % D.factorial) := by
  by_cases hn : n = 0
  · subst hn
    simp [sTrunc]
  · rw [sTrunc, C]
    congr 1
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, _⟩, h2, hle⟩
      refine ⟨⟨h2, hle⟩, ?_⟩
      have hd_fac : d ∣ D.factorial := Nat.dvd_factorial (by omega) hle
      exact (Nat.dvd_mod_iff hd_fac).mpr hdvd
    · rintro ⟨⟨h2, hle⟩, hdvd_mod⟩
      have hd_fac : d ∣ D.factorial := Nat.dvd_factorial (by omega) hle
      exact ⟨⟨(Nat.dvd_mod_iff hd_fac).mp hdvd_mod, hn⟩, h2, hle⟩

/-- Truncated hit set up to `2*X` with threshold `t*X`. -/
def cut (D X : ℕ) (t : ℝ) : Finset ℕ :=
  (range (2 * X + 1)).filter (fun n => Even n ∧ sTrunc D n ≤ t * X)

/-- Asymptotic slope for the truncated count. -/
def slope (D : ℕ) : ℝ :=
  ∑ r ∈ (range D.factorial).filter Even, 1 / C D r / D.factorial

/-- Lower bound on hits in a single even residue class `r < D.factorial`. -/
lemma card_cut_fiber_ge {D X r : ℕ} {t : ℝ}
    (hD : 2 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr_lt : r < D.factorial) (hr_even : Even r) :
    Nat.floor (t * X / C D r / D.factorial) ≤
      ((cut D X t).filter (fun n => n % D.factorial = r)).card := by
  set P := D.factorial
  have hP_pos : 0 < P := Nat.factorial_pos D
  have hP_pos_R : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hC_ge : (1 : ℝ) / 2 ≤ C D r := half_le_C hD hr_even
  have hC_pos : 0 < C D r := C_pos hD hr_even
  set q : ℝ := t * X / C D r / P
  let f : ℕ → ℕ := fun j => r + P * j
  have hinj : Set.InjOn f (range (Nat.floor q)) := by
    intro j₁ _ j₂ _ h
    dsimp [f] at h
    have h1 : P * j₁ = P * j₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hP_pos h1
  have hmaps : Set.MapsTo f (range (Nat.floor q))
      ((cut D X t).filter (fun n => n % P = r)) := by
    intro j hj
    simp only [mem_coe, mem_range] at hj
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ q := by
      have hle : j + 1 ≤ Nat.floor q := Nat.succ_le_of_lt hj
      exact le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
    have hf_le_bound : (f j : ℝ) ≤ t * X / C D r := by
      have hlt_nat : f j < P * (j + 1) := by
        dsimp [f]
        nlinarith
      have hlt_R : (f j : ℝ) ≤ (P : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hlt_nat
      have hmul : (P : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ t * X / C D r := by
        have := mul_le_mul_of_nonneg_left hj1 (le_of_lt hP_pos_R)
        simpa [q, mul_div_cancel₀ _ (ne_of_gt hP_pos_R)] using this
      exact le_trans hlt_R hmul
    have hf_le_2X : f j ≤ 2 * X := by
      have hbound_le : t * X / C D r ≤ 2 * (X : ℝ) := by
        rw [div_le_iff₀ hC_pos]
        nlinarith
      have hf_R : (f j : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
        push_cast
        exact le_trans hf_le_bound hbound_le
      exact_mod_cast hf_R
    have hf_mod : f j % P = r := by
      dsimp [f]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    have hf_even : Even (f j) := by
      rw [even_iff_even_mod_factorial hD, hf_mod]
      exact hr_even
    have hf_sTrunc : sTrunc D (f j) ≤ t * X := by
      rw [sTrunc_eq_mul_C_mod, hf_mod]
      exact (le_div_iff₀ hC_pos).mp hf_le_bound
    simp only [mem_coe, mem_filter, cut, mem_range, Nat.lt_succ_iff]
    exact ⟨⟨hf_le_2X, hf_even, hf_sTrunc⟩, hf_mod⟩
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

/-- Upper bound on hits in a single even residue class `r < D.factorial`. -/
lemma card_cut_fiber_le {D X r : ℕ} {t : ℝ}
    (hD : 2 ≤ D) (hr_even : Even r) :
    ((cut D X t).filter (fun n => n % D.factorial = r)).card ≤
      Nat.floor (t * X / C D r / D.factorial) + 1 := by
  set P := D.factorial
  have hP_pos : 0 < P := Nat.factorial_pos D
  have hP_pos_R : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hC_pos : 0 < C D r := C_pos hD hr_even
  set q : ℝ := t * X / C D r / P
  let g : ℕ → ℕ := fun n => n / P
  have hinj : Set.InjOn g ((cut D X t).filter (fun n => n % P = r)) := by
    intro n₁ hn₁ n₂ hn₂ h
    simp only [mem_coe, mem_filter] at hn₁ hn₂
    dsimp [g] at h
    have h1 := Nat.div_add_mod n₁ P
    have h2 := Nat.div_add_mod n₂ P
    rw [h, hn₁.2, ← hn₂.2] at h1
    omega
  have hmaps : Set.MapsTo g ((cut D X t).filter (fun n => n % P = r))
      (range (Nat.floor q + 1)) := by
    intro n hn
    simp only [mem_coe, mem_filter, cut] at hn
    simp only [mem_coe, mem_range, Nat.lt_succ_iff]
    have hs : (n : ℝ) * C D r ≤ t * X := by
      have := hn.1.2.2
      rwa [sTrunc_eq_mul_C_mod, hn.2] at this
    have hn_le : (n : ℝ) ≤ t * X / C D r := (le_div_iff₀ hC_pos).mpr hs
    have hdiv_le : ((n / P : ℕ) : ℝ) ≤ q := by
      calc
        ((n / P : ℕ) : ℝ) ≤ (n : ℝ) / (P : ℝ) := Nat.cast_div_le
        _ ≤ (t * X / C D r) / (P : ℝ) := div_le_div_of_nonneg_right hn_le (le_of_lt hP_pos_R)
    exact Nat.le_floor hdiv_le
  simpa using Finset.card_le_card_of_injOn g hmaps hinj

/-- Per-residue error bound: `|card_r - t * X / C D r / D.factorial| ≤ 1`. -/
lemma abs_card_cut_fiber_sub_le {D X r : ℕ} {t : ℝ}
    (hD : 2 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr_lt : r < D.factorial) (hr_even : Even r) :
    |(((cut D X t).filter (fun n => n % D.factorial = r)).card : ℝ) -
        t * X / C D r / D.factorial| ≤ 1 := by
  set q : ℝ := t * X / C D r / D.factorial
  have hC_pos : 0 < C D r := C_pos hD hr_even
  have hP_pos : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  have hq_nonneg : 0 ≤ q := by positivity
  have hlo : (Nat.floor q : ℝ) ≤
      (((cut D X t).filter (fun n => n % D.factorial = r)).card : ℝ) := by
    exact_mod_cast card_cut_fiber_ge hD ht ht' hr_lt hr_even
  have hhi : (((cut D X t).filter (fun n => n % D.factorial = r)).card : ℝ) ≤
      (Nat.floor q : ℝ) + 1 := by
    exact_mod_cast card_cut_fiber_le hD hr_even
  have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hlt_fl : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
  rw [abs_le]
  constructor <;> linarith

/-- Main periodic residue-class estimate for `cut D X t`. -/
lemma cut_est {D : ℕ} (hD : 2 ≤ D) (X : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |((cut D X t).card : ℝ) - t * X * slope D| ≤ (D.factorial : ℝ) := by
  set P := D.factorial
  have hP_pos : 0 < P := Nat.factorial_pos D
  let R := (range P).filter Even
  have hcard_eq : (cut D X t).card =
      ∑ r ∈ R, ((cut D X t).filter (fun n => n % P = r)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro n hn
    simp only [mem_coe, cut, mem_filter] at hn
    simp only [mem_coe, R, mem_filter, mem_range]
    exact ⟨Nat.mod_lt n hP_pos, (even_iff_even_mod_factorial hD n).mp hn.2.1⟩
  have hcard_R : ((cut D X t).card : ℝ) =
      ∑ r ∈ R, (((cut D X t).filter (fun n => n % P = r)).card : ℝ) := by
    rw [hcard_eq, Nat.cast_sum]
  have hslope_eq : t * X * slope D =
      ∑ r ∈ R, (t * X / C D r / P) := by
    rw [slope, mul_sum]
    refine sum_congr rfl ?_
    intro r _
    ring
  rw [hcard_R, hslope_eq, ← sum_sub_distrib]
  calc
    |∑ r ∈ R, ((((cut D X t).filter (fun n => n % P = r)).card : ℝ) -
        t * X / C D r / P)|
        ≤ ∑ r ∈ R, |(((cut D X t).filter (fun n => n % P = r)).card : ℝ) -
            t * X / C D r / P| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
          refine sum_le_sum ?_
          intro r hr
          simp only [R, mem_filter, mem_range] at hr
          exact abs_card_cut_fiber_sub_le hD ht ht' hr.1 hr.2
    _ = (R.card : ℝ) := by simp
    _ ≤ ((range P).card : ℝ) := by
          exact_mod_cast card_filter_le (range P) Even
    _ = (P : ℝ) := by simp

end

end AliquotMoment

namespace AliquotMoment

noncomputable section

/-- Actual target set of even `n ≤ 2*X` with even `s n ≤ X`. -/
def actual (X : ℕ) : Finset ℕ :=
  (range (2 * X + 1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)

/-- Exception set of even `n ≤ 2*X` with odd `s n`. -/
def oddException (X : ℕ) : Finset ℕ :=
  (range (2 * X + 1)).filter (fun n => Even n ∧ Odd (s n))

/-- Exception set of `n ≤ 2*X` where the divisor tail exceeds `δ * X`. -/
def tailException (D X : ℕ) (δ : ℝ) : Finset ℕ :=
  (range (2 * X + 1)).filter (fun n => δ * X < sTail D n)

/-- The divisor tail `sTail D n` is always nonnegative. -/
lemma sTail_nonneg (D n : ℕ) : 0 ≤ sTail D n := by
  unfold sTail
  positivity

/-- Every element of `actual X` lies in the upper truncated set `cut D X 1`. -/
lemma actual_subset_cut {D : ℕ} (hD : 1 ≤ D) (X : ℕ) :
    actual X ⊆ cut D X 1 := by
  intro n hn
  simp only [actual, mem_filter] at hn
  simp only [cut, mem_filter, one_mul]
  refine ⟨hn.1, hn.2.1, ?_⟩
  have hs : (s n : ℝ) = sTrunc D n + sTail D n := s_eq_sTrunc_add_sTail hD n
  have htail : 0 ≤ sTail D n := sTail_nonneg D n
  have hle : (s n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn.2.2.2
  linarith

/-- The truncated asymptotic slope is bounded above by `2`. -/
lemma slope_le_two {D : ℕ} (hD : 2 ≤ D) : slope D ≤ 2 := by
  set P := D.factorial
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  let R := (range P).filter Even
  have hterm : ∀ r ∈ R, 1 / C D r / (P : ℝ) ≤ 2 / (P : ℝ) := by
    intro r hr
    simp only [R, mem_filter] at hr
    have hC : (1 : ℝ) / 2 ≤ C D r := half_le_C hD hr.2
    have hinv : 1 / C D r ≤ 2 := by
      rw [div_le_iff₀ (C_pos hD hr.2)]
      linarith
    exact div_le_div_of_nonneg_right hinv (le_of_lt hP_pos)
  calc
    slope D = ∑ r ∈ R, 1 / C D r / (P : ℝ) := rfl
    _ ≤ ∑ _r ∈ R, (2 / (P : ℝ)) := sum_le_sum hterm
    _ = (R.card : ℝ) * (2 / (P : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (P : ℝ) * (2 / (P : ℝ)) := by
          gcongr
          have hcard : R.card ≤ (range P).card := card_filter_le (range P) Even
          simpa using hcard
    _ = 2 := by field_simp [ne_of_gt hP_pos]

/-- Lower truncated hits are covered by `actual X`, `oddException X`, and `tailException D X δ`. -/
lemma cut_subset_actual_union_exceptions {D X : ℕ} (hD : 1 ≤ D) (δ : ℝ) :
    cut D X (1 - δ) ⊆ actual X ∪ oddException X ∪ tailException D X δ := by
  intro n hn
  simp only [cut, mem_filter] at hn
  rcases Nat.even_or_odd (s n) with heven | hodd
  · by_cases htail : δ * X < sTail D n
    · apply mem_union_right
      simp only [tailException, mem_filter]
      exact ⟨hn.1, htail⟩
    · apply mem_union_left
      apply mem_union_left
      simp only [actual, mem_filter]
      refine ⟨hn.1, hn.2.1, heven, ?_⟩
      push Not at htail
      have hs : (s n : ℝ) = sTrunc D n + sTail D n := s_eq_sTrunc_add_sTail hD n
      have hle_R : (s n : ℝ) ≤ (X : ℝ) := by linarith [hn.2.2]
      exact_mod_cast hle_R
  · apply mem_union_left
    apply mem_union_right
    simp only [oddException, mem_filter]
    exact ⟨hn.1, hn.2.1, hodd⟩

/-- Markov bound on the tail exception count using `sum_sTail_le`. -/
lemma card_tailException_le {D X : ℕ} (hD : 1 ≤ D) (hX : 0 < X) {δ : ℝ} (hδ : 0 < δ) :
    ((tailException D X δ).card : ℝ) ≤ 4 * (X : ℝ) / ((D : ℝ) * δ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδX_pos : 0 < δ * (X : ℝ) := mul_pos hδ hX_pos
  have hmul : ((tailException D X δ).card : ℝ) * (δ * (X : ℝ)) ≤
      4 * (X : ℝ) ^ 2 / (D : ℝ) := by
    calc
      ((tailException D X δ).card : ℝ) * (δ * (X : ℝ))
          = ∑ _n ∈ tailException D X δ, (δ * (X : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ tailException D X δ, sTail D n := by
            refine sum_le_sum ?_
            intro n hn
            simp only [tailException, mem_filter] at hn
            exact le_of_lt hn.2
      _ ≤ ∑ n ∈ range (2 * X + 1), sTail D n := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
            intro n _ _
            exact sTail_nonneg D n
      _ ≤ 4 * (X : ℝ) ^ 2 / (D : ℝ) := sum_sTail_le hD X
  rw [le_div_iff₀ (mul_pos hD_pos hδ)]
  have h1 : ((tailException D X δ).card : ℝ) * (δ * (X : ℝ)) * (D : ℝ) ≤
      4 * (X : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul (le_of_lt hD_pos)
    simpa [div_mul_cancel₀ _ (ne_of_gt hD_pos)] using this
  have h2 : ((tailException D X δ).card : ℝ) * ((D : ℝ) * δ) * (X : ℝ) ≤
      (4 * (X : ℝ)) * (X : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right h2 hX_pos

/-- Quantitative sandwich between `(actual X).card / X` and `slope D`. -/
lemma close {D X : ℕ} (hD : 2 ≤ D) (hX : 0 < X) {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1) :
    |((actual X).card : ℝ) / X - slope D| ≤
      (D.factorial : ℝ) / X + 2 * (((Nat.sqrt (2 * X) : ℝ) + 1) / X) + 2 * δ + 4 / (D * δ) := by
  have hD1 : 1 ≤ D := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
  rw [abs_le]
  constructor
  · -- Lower bound: `-(RHS) ≤ (actual X).card / X - slope D`
    have hcard_union : (cut D X (1 - δ)).card ≤
        (actual X).card + (oddException X).card + (tailException D X δ).card := by
      calc
        (cut D X (1 - δ)).card
            ≤ (actual X ∪ oddException X ∪ tailException D X δ).card :=
              card_le_card (cut_subset_actual_union_exceptions hD1 δ)
        _ ≤ (actual X ∪ oddException X).card + (tailException D X δ).card :=
              card_union_le _ _
        _ ≤ (actual X).card + (oddException X).card + (tailException D X δ).card := by
              gcongr
              exact card_union_le _ _
    have hcard_R : ((cut D X (1 - δ)).card : ℝ) ≤
        ((actual X).card : ℝ) + ((oddException X).card : ℝ) +
          ((tailException D X δ).card : ℝ) := by
      exact_mod_cast hcard_union
    have hcut_lo : (1 - δ) * (X : ℝ) * slope D - (D.factorial : ℝ) ≤
        ((cut D X (1 - δ)).card : ℝ) := by
      have h := (abs_le.mp (cut_est hD X (t := 1 - δ) (by linarith) (by linarith))).1
      linarith
    have hodd_le : ((oddException X).card : ℝ) ≤ 2 * ((Nat.sqrt (2 * X) : ℝ) + 1) := by
      have h := card_even_odd_s_le X
      unfold oddException
      exact_mod_cast h
    have htail_le : ((tailException D X δ).card : ℝ) ≤ 4 * (X : ℝ) / ((D : ℝ) * δ) :=
      card_tailException_le hD1 hX hδ
    have hslope_le : slope D ≤ 2 := slope_le_two hD
    have hδ_slope : δ * (X : ℝ) * slope D ≤ 2 * δ * (X : ℝ) := by
      have hδX : 0 ≤ δ * (X : ℝ) := by positivity
      nlinarith
    have hmain : (X : ℝ) * slope D - ((actual X).card : ℝ) ≤
        (D.factorial : ℝ) + 2 * ((Nat.sqrt (2 * X) : ℝ) + 1) +
          2 * δ * (X : ℝ) + 4 * (X : ℝ) / ((D : ℝ) * δ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hX_pos)
    have hlhs : ((X : ℝ) * slope D - ((actual X).card : ℝ)) / (X : ℝ) =
        slope D - ((actual X).card : ℝ) / (X : ℝ) := by
      field_simp [hX_ne]
    have hrhs : ((D.factorial : ℝ) + 2 * ((Nat.sqrt (2 * X) : ℝ) + 1) +
        2 * δ * (X : ℝ) + 4 * (X : ℝ) / ((D : ℝ) * δ)) / (X : ℝ) =
        (D.factorial : ℝ) / (X : ℝ) + 2 * (((Nat.sqrt (2 * X) : ℝ) + 1) / (X : ℝ)) +
          2 * δ + 4 / ((D : ℝ) * δ) := by
      field_simp [hX_ne, ne_of_gt hD_pos, ne_of_gt hδ]
    linarith
  · -- Upper bound: `(actual X).card / X - slope D ≤ RHS`
    have hcard_le : ((actual X).card : ℝ) ≤ ((cut D X 1).card : ℝ) := by
      exact_mod_cast card_le_card (actual_subset_cut hD1 X)
    have hcut_hi : ((cut D X 1).card : ℝ) ≤ (X : ℝ) * slope D + (D.factorial : ℝ) := by
      have h := (abs_le.mp (cut_est hD X (t := 1) zero_le_one le_rfl)).2
      linarith
    have hsub : ((actual X).card : ℝ) - (X : ℝ) * slope D ≤ (D.factorial : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hX_pos)
    have hlhs : (((actual X).card : ℝ) - (X : ℝ) * slope D) / (X : ℝ) =
        ((actual X).card : ℝ) / (X : ℝ) - slope D := by
      field_simp [hX_ne]
    have hpos1 : 0 ≤ 2 * (((Nat.sqrt (2 * X) : ℝ) + 1) / (X : ℝ)) := by positivity
    have hpos2 : 0 ≤ 2 * δ := by positivity
    have hpos3 : 0 ≤ 4 / ((D : ℝ) * δ) := by positivity
    linarith

end

end AliquotMoment



namespace AliquotMoment

lemma ratio_limit (a : ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ {D X : ℕ}, 2 ≤ D → 0 < X → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      |a X - b D| ≤ (D.factorial : ℝ)/X + 2 * (((Nat.sqrt (2*X) : ℝ) + 1) / X)
        + 2*δ + 4 / (D*δ)) :
    ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := min 1 (ε/16)
  have hδ : 0 < δ := by unfold δ; positivity
  have hle : δ ≤ 1 := min_le_left _ _
  have hsmall : δ ≤ ε/16 := min_le_right _ _
  obtain ⟨D,hD⟩ := exists_nat_gt (max (2 : ℝ) (4 / (δ*δ)))
  have hD' : 2 ≤ D := by exact_mod_cast ((le_max_left _ _).trans hD.le)
  have hmul : 4 < (D : ℝ)*(δ*δ) :=
    (div_lt_iff₀ (by positivity : 0 < δ*δ)).mp ((le_max_right _ _).trans_lt hD)
  have hbound : 4 / ((D : ℝ) * δ) < δ :=
    (div_lt_iff₀ (by positivity : 0 < (D : ℝ) * δ)).mpr (by linarith)
  have tend (c : ℝ) : Tendsto (fun x : ℕ => c / (x : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := OMA.R_oeis_a284156_c2_R1.smaller (fun _ => 2) (by simpa using tend 2)
  have hz : Tendsto (fun x : ℕ => (D.factorial : ℝ) / x +
      2 * (((Nat.sqrt (2*x) : ℝ) + 1) / x)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero, mul_zero] using
      ((tend D.factorial).add ((hs.add (tend 1)).const_mul (2 : ℝ)))
  have he : ∀ᶠ x in atTop, |a x - b D| < ε / 2 := by
    filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds hδ)] with x hx hsmall'
    change (D.factorial : ℝ)/x + 2 * (((Nat.sqrt (2*x) : ℝ) + 1) / x) < δ at hsmall'
    linarith only [h hD' hx hδ hle,hbound,hsmall,hsmall',hε]
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := abs_lt.mp (hN m hm)
  have h2 := abs_lt.mp (hN n hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AliquotMoment

open AliquotMoment

theorem OMA.solution : OMA.R_oeis_a284156_c2_R1.H2 := by
  exact ratio_limit (fun X => ((actual X).card : ℝ) / X) slope
    (fun {_ _} hD hX {_} hδ hle => close hD hX hδ hle)
