import OMAStatements.S_oeis_a381044_c2

-- Reduction oeis-a381044-c2.R1 of A381044: Primes prime(k) followed by a gap, prime(k+1)-prime(k), smaller than the local geometric average gap between consecutive primes: l
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381044_c2_R1

open OMA.S_oeis_a381044_c2 Finset Filter Real
open scoped Topology

/-- The quadratic slack disappears in the slope at zero. -/
lemma gamma_slope :
    Tendsto (fun t : ℝ => (Gamma (1+t) + t^2 - 1) / t)
      (𝓝[≠] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp Real.hasDerivAt_Gamma_one
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc := h.add ht
  rw [add_zero] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with t hn
  change t ≠ 0 at hn
  rw [Real.Gamma_one, smul_eq_mul]
  field_simp
  ring

/-- A finite inequality, valid for either sign of t and arbitrary positive data. -/
lemma tangent (k : ℕ) (hk : 0 < k) (t b : ℝ) (hb : 0 < b)
    (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) :
    ((∑ i ∈ range k, log (g i)) / (k : ℝ) - log b) * t + 1 ≤
      (∑ i ∈ range k, (g i / b)^t) / (k : ℝ) := by
  have h : (∑ i ∈ range k, ((log (g i) - log b)*t + 1)) ≤
      ∑ i ∈ range k, (g i / b)^t := by
    refine sum_le_sum fun i _ => ?_
    rw [Real.rpow_def_of_pos (div_pos (hg i) hb), Real.log_div (hg i).ne' hb.ne']
    exact Real.add_one_le_exp _
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, sum_const, card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  linarith

lemma prime_tangent (k : ℕ) (hk : 0 < k) (t : ℝ) :
    ((∑ i ∈ range k, log ((primeAt (i+1) : ℝ) - primeAt i)) / (k : ℝ) -
        log (log (primeAt (k-1) : ℝ))) * t + 1 ≤
      (∑ i ∈ range k, (((primeAt (i+1) : ℝ) - primeAt i) /
      Real.log (primeAt (k-1) : ℝ)) ^ t) / (k : ℝ) := by
  apply tangent k hk t (log (primeAt (k-1) : ℝ)) _
    (fun i => (primeAt (i+1) : ℝ) - primeAt i)
  · intro i
    apply sub_pos.mpr
    exact_mod_cast Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  · apply Real.log_pos
    exact_mod_cast (Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime (k-1)).one_lt

/-- An eventual upper estimate at arbitrarily small positive exponents. -/
def H1 : Prop :=
  ∃ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop,
    (∑ i ∈ range k, (((primeAt (i+1) : ℝ) - primeAt i) /
      Real.log (primeAt (k-1) : ℝ)) ^ t) / (k : ℝ) ≤ Gamma (1+t) + t^2

/-- An eventual upper estimate at negative exponents arbitrarily close to zero. -/
def H2 : Prop :=
  ∃ᶠ t : ℝ in 𝓝[<] 0, ∀ᶠ k : ℕ in atTop,
    (∑ i ∈ range k, (((primeAt (i+1) : ℝ) - primeAt i) /
      Real.log (primeAt (k-1) : ℝ)) ^ t) / (k : ℝ) ≤ Gamma (1+t) + t^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381044_c2.main := by
  intro hpos hneg
  unfold H1 at hpos
  unfold H2 at hneg
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hg := (gamma_slope.mono_left (nhdsLT_le_nhdsNE 0)).eventually_const_lt ha
    have hs : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hg',ht'⟩ := (hneg.and_eventually (hg.and hs)).exists
    have hu := (lt_div_iff_of_neg ht').mp hg'
    filter_upwards [ht,eventually_gt_atTop 0] with k hk hk'
    by_contra! hb
    have hh := mul_le_mul_of_nonpos_right hb ht'.le
    linarith [prime_tangent k hk' t]
  · intro a ha
    have hg := (gamma_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const ha
    have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hg',ht'⟩ := (hpos.and_eventually (hg.and hs)).exists
    have hu := (div_lt_iff₀ ht').mp hg'
    filter_upwards [ht,eventually_gt_atTop 0] with k hk hk'
    by_contra! hb
    have hh := mul_le_mul_of_nonneg_right hb ht'.le
    linarith [prime_tangent k hk' t]

end OMA.R_oeis_a381044_c2_R1
