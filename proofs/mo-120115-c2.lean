import OMAStatements.S_mo_120115_c2

open MeasureTheory Set Filter Topology
open scoped BigOperators ArithmeticFunction.Moebius

namespace OMA.P_mo_120115_c2

open OMA.S_mo_120115_c2

/-! ### 1. Weight integrals -/

lemma integral_weight_pieces :
    (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 ∧
    (∫ t : ℝ in Ioi (1 : ℝ), 1 / t ^ 2) = 1 := by
  constructor
  · simp
  · have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num)
    have hcongr : ∫ t : ℝ in Ioi (1 : ℝ), 1 / t ^ 2 = ∫ t : ℝ in Ioi (1 : ℝ), t ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := lt_trans (by norm_num) ht
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
        one_div]
    rw [hcongr, h]
    norm_num

lemma integral_weight_Ioi : (∫ t : ℝ in Ioi (0 : ℝ), weight t) = 2 := by
  have h1 := integral_weight_pieces.1
  have h2 := integral_weight_pieces.2
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2
  have hi1 : IntegrableOn weight (Ioc (0 : ℝ) 1) := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
      exact integrable_const 1
    exact IntegrableOn.congr_fun hc (fun t ht => by simp [weight, ht.2]) measurableSet_Ioc
  have hi2 : IntegrableOn weight (Ioi (1 : ℝ)) := by
    have hp : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun hp (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    simp only [weight, if_neg (not_le_of_gt ht1)]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
      one_div]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
  have he1 : ∫ t : ℝ in Ioc (0 : ℝ) 1, weight t = ∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [weight, ht.2]
  have he2 : ∫ t : ℝ in Ioi (1 : ℝ), weight t = ∫ t : ℝ in Ioi (1 : ℝ), 1 / t ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp [weight, not_le_of_gt (show 1 < t from ht)]
  rw [he1, he2, h1, h2]
  norm_num

/-! ### 2. Telescoping tail bounds for `∑ 1 / m²` -/

lemma hasSum_telescope {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ => 1 / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ)) (1 / (N : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have ht : Tendsto (fun K : ℕ => 1 / ((N + K : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K N) tendsto_id)
      exact tendsto_const_nhds.div_atTop h1
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (N : ℝ))).sub ht
  · intro k
    have h1 : 0 < ((N + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + k by omega)
    have h2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + k ≤ N + k + 1)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)

lemma tsum_fiberwise_real {α β : Type*} {f : α → ℝ} (hf : Summable f) (g : α → β) :
    (∑' b : β, ∑' p : g ⁻¹' {b}, f p.1) = ∑' a : α, f a := by
  have hsig : HasSum (fun s : Σ b : β, g ⁻¹' {b} => f s.2.1) (∑' a : α, f a) :=
    (Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hf.hasSum
  have hfib : ∀ b : β, HasSum (fun p : g ⁻¹' {b} => f p.1) (∑' p : g ⁻¹' {b}, f p.1) :=
    fun b => (hf.comp_injective Subtype.val_injective).hasSum
  exact (hsig.sigma hfib).tsum_eq

lemma summable_inv_sq_shift (N : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2) :=
  ((summable_nat_add_iff N).mpr hasSum_zeta_two.summable).congr fun k => by rw [add_comm]

lemma tsum_inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have ht := hasSum_telescope hN
  have hle : ∀ k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ) := by
    intro k
    have ha : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + k by omega)
    have hb : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + k + 1 by omega)
    have heq : 1 / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ) =
        1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) := by
      field_simp [ha.ne', hb.ne']
      push_cast
      ring
    rw [heq, show (N + 1 + k : ℕ) = N + k + 1 by omega]
    exact one_div_le_one_div_of_le (mul_pos ha hb) (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + k ≤ N + k + 1)) hb.le)
  exact (summable_inv_sq_shift (N + 1)).tsum_le_tsum hle ht.summable |>.trans_eq ht.tsum_eq

lemma le_tsum_inv_sq_tail (N : ℕ) :
    1 / ((N + 1 : ℕ) : ℝ) ≤ ∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
  have ht := hasSum_telescope (N := N + 1) (by omega)
  have hle : ∀ k : ℕ,
      1 / ((N + 1 + k : ℕ) : ℝ) - 1 / ((N + 1 + k + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
    intro k
    have ha : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + 1 + k by omega)
    have hb : (0 : ℝ) < ((N + 1 + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N + 1 + k + 1 by omega)
    have heq : 1 / ((N + 1 + k : ℕ) : ℝ) - 1 / ((N + 1 + k + 1 : ℕ) : ℝ) =
        1 / (((N + 1 + k : ℕ) : ℝ) * ((N + 1 + k + 1 : ℕ) : ℝ)) := by
      field_simp [ha.ne', hb.ne']
      push_cast
      ring
    rw [heq]
    exact one_div_le_one_div_of_le (pow_pos ha 2) (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N + 1 + k ≤ N + 1 + k + 1)) ha.le)
  exact ht.tsum_eq.symm.le.trans (ht.summable.tsum_le_tsum hle (summable_inv_sq_shift (N + 1)))

lemma zeta_two_le_two : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rw [hasSum_zeta_two.tsum_eq]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ### 3. Exact Möbius constant `∑ μ(d) / d² = 6 / π²` -/

lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have h : ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℤ) * ((ArithmeticFunction.zeta x.2 : ℕ) : ℤ) =
      (1 : ArithmeticFunction ℤ) m := by
    have h0 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.mul_apply] at h0
  have hz : ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℤ) * ((ArithmeticFunction.zeta x.2 : ℕ) : ℤ) =
      ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℤ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (by
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
      exact (Nat.mem_divisorsAntidiagonal.mp hx).2)
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [hz, Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℤ)), ArithmeticFunction.one_apply] at h
  exact h

lemma abs_moebius_le_one_real (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma summable_moebius_div_sq :
    Summable (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) := by
  refine hasSum_zeta_two.summable.of_norm_bounded fun d => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right (abs_moebius_le_one_real d) (sq_nonneg (d : ℝ))

lemma moebius_zeta_two_consts :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 ∧
    1 / (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hz : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv : 1 / (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
    rw [hz]; field_simp [hpi]
  have hprod_sum : Summable (fun p : ℕ × ℕ => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
    refine (hasSum_zeta_two.summable.mul_of_nonneg hasSum_zeta_two.summable
      (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (p.1 : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p.2 : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_moebius_le_one_real p.1) (sq_nonneg (p.1 : ℝ)))
      (by positivity)
  have hmul : (∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2) * (∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2) = 1 := by
    rw [tsum_mul_tsum_of_summable_norm summable_moebius_div_sq.norm hasSum_zeta_two.summable.norm]
    rw [← tsum_fiberwise_real hprod_sum (fun p : ℕ × ℕ => p.1 * p.2)]
    have hfib : ∀ n : ℕ,
        ∑' p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n},
          ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) =
        if n = 1 then (1 : ℝ) else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have hzero : ∀ p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {0},
            ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) = 0 := by
          intro ⟨⟨a, b⟩, hab⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hab
          rcases Nat.mul_eq_zero.mp hab with rfl | rfl <;> simp
        rw [tsum_congr hzero, tsum_zero]; simp
      · have hfin : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n} = (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
          ext ⟨a, b⟩
          simp [Nat.mem_divisorsAntidiagonal, hn]
        have hsum_eq :
            ∑' p : (fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n},
              ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * (1 / (p.1.2 : ℝ) ^ 2) =
            ∑ p ∈ n.divisorsAntidiagonal,
              ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) := by
          rw [tsum_subtype ((fun q : ℕ × ℕ => q.1 * q.2) ⁻¹' {n})
            (fun p : ℕ × ℕ => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)), hfin]
          rw [tsum_eq_sum (s := n.divisorsAntidiagonal) (fun p hp => by simp [hp])]
          exact Finset.sum_congr rfl fun p hp => by simp [hp]
        rw [hsum_eq]
        have hterm : ∀ p ∈ n.divisorsAntidiagonal,
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) =
            (μ p.1 : ℝ) / (n : ℝ) ^ 2 := by
          intro p hp
          have hmul_p : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hcast : ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hmul_p
          rw [mul_pow] at hcast
          rw [div_mul_div_comm, mul_one, hcast]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        have hmoeb : ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℤ) = if n = 1 then 1 else 0 := by
          rw [Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℤ))]
          exact sum_moebius_divisors n
        have hmoeb_r : ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) = if n = 1 then 1 else 0 := by
          exact_mod_cast hmoeb
        rw [hmoeb_r]
        split_ifs with h1
        · subst h1; norm_num
        · simp
    simp_rw [hfib]
    simp
  refine ⟨?_, hinv⟩
  rw [hz] at hmul
  have hpi2 : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2
      = ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) / (Real.pi ^ 2 / 6) := by
          field_simp [hpi2]
    _ = 1 / (Real.pi ^ 2 / 6) := by rw [hmul]
    _ = 6 / Real.pi ^ 2 := by field_simp [hpi]

/-! ### 4. Möbius squarefree indicator `∑_{d² ∣ n} μ(d) = 1_{Squarefree n}` -/

def maxSqRoot (n : ℕ) : ℕ :=
  n.factorization.prod fun p k => p ^ (k / 2)

lemma maxSqRoot_pos {n : ℕ} (_hn : n ≠ 0) : maxSqRoot n ≠ 0 := by
  unfold maxSqRoot Finsupp.prod
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  exact pow_ne_zero _ hp_prime.ne_zero

lemma factorization_maxSqRoot (n p : ℕ) :
    (maxSqRoot n).factorization p = n.factorization p / 2 := by
  unfold maxSqRoot Finsupp.prod
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ n.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [Nat.Prime.factorization_pow hpr]
      · intro q hq hqp
        have hqr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        simp [Nat.Prime.factorization_pow hqr, hqp]
      · intro h; exact absurd hp h
    · rw [Finsupp.notMem_support_iff.mp hp, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp [Nat.Prime.factorization_pow hqr, hqp]
  · intro q hq
    have hqr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
    exact pow_ne_zero _ hqr.ne_zero

lemma sq_dvd_iff_dvd_maxSqRoot {n d : ℕ} (hn : n ≠ 0) :
    d ^ 2 ∣ n ↔ d ∣ maxSqRoot n := by
  by_cases hd : d = 0
  · subst hd
    simp [hn, maxSqRoot_pos hn]
  · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn,
      ← Nat.factorization_le_iff_dvd hd (maxSqRoot_pos hn)]
    constructor <;> intro h p
    · have hp := h p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
      rw [factorization_maxSqRoot]
      omega
    · have hp := h p
      rw [factorization_maxSqRoot] at hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega

lemma maxSqRoot_eq_one_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    maxSqRoot n = 1 ↔ Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  constructor
  · intro h p
    have hp := congrArg (fun m : ℕ => m.factorization p) h
    rw [factorization_maxSqRoot, Nat.factorization_one, Finsupp.zero_apply] at hp
    omega
  · intro h
    refine Nat.eq_of_factorization_eq (maxSqRoot_pos hn) one_ne_zero fun p => ?_
    rw [factorization_maxSqRoot, Nat.factorization_one, Finsupp.zero_apply]
    have hp := h p
    omega

lemma sum_moebius_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) = if Squarefree n then 1 else 0 := by
  have hfilt : n.divisors.filter (fun d => d ^ 2 ∣ n) = (maxSqRoot n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hsq⟩
      exact ⟨(sq_dvd_iff_dvd_maxSqRoot hn).mp hsq, maxSqRoot_pos hn⟩
    · rintro ⟨hd, _⟩
      have hsq : d ^ 2 ∣ n := (sq_dvd_iff_dvd_maxSqRoot hn).mpr hd
      exact ⟨⟨dvd_trans (dvd_pow_self d (by norm_num)) hsq, hn⟩, hsq⟩
  rw [hfilt]
  have hmoeb : ∑ d ∈ (maxSqRoot n).divisors, (μ d : ℤ) = if maxSqRoot n = 1 then 1 else 0 :=
    sum_moebius_divisors (maxSqRoot n)
  have hmoeb_r : ∑ d ∈ (maxSqRoot n).divisors, (μ d : ℝ) = if maxSqRoot n = 1 then 1 else 0 := by
    exact_mod_cast hmoeb
  rw [hmoeb_r]
  by_cases hsf : Squarefree n
  · simp [hsf, (maxSqRoot_eq_one_iff_squarefree hn).mpr hsf]
  · simp [hsf, mt (maxSqRoot_eq_one_iff_squarefree hn).mp hsf]

/-! ### 5. Unweighted squarefree count asymptotic -/

lemma sqfreeCount_bound {x : ℝ} (hx : 1 ≤ x) :
    |(sqfreeCount x : ℝ) - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsx_ge : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hx
  have hsx_pos : 0 < Real.sqrt x := by linarith
  set N := ⌊x⌋₊ with hN_def
  set D := ⌊Real.sqrt x⌋₊ with hD_def
  have hD_pos : 1 ≤ D := Nat.le_floor (by simpa using hsx_ge)
  have hD_le : (D : ℝ) ≤ Real.sqrt x := Nat.floor_le hsx_pos.le
  have hsx_lt : Real.sqrt x < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2D : Real.sqrt x ≤ 2 * (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    linarith
  have hcount_eq : (sqfreeCount x : ℝ) =
      ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    have h1 : (sqfreeCount x : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, if Squarefree n then (1 : ℝ) else 0 := by
      unfold sqfreeCount
      rw [Finset.card_filter, hN_def]
      simp
    rw [h1]
    have h2 : ∀ n ∈ Finset.Icc 1 N,
        (if Squarefree n then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 D, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      rw [← sum_moebius_sq_dvd hn0, Finset.sum_filter]
      have hsub : n.divisors.filter (fun d => d ^ 2 ∣ n) ⊆ Finset.Icc 1 D := by
        intro d hd
        have hsq : d ^ 2 ∣ n := (Finset.mem_filter.mp hd).2
        have hd_pos : 1 ≤ d := by
          by_contra hc; push Not at hc
          have : d = 0 := by omega
          subst this; simp [hn0] at hsq
        have hle_n : d ^ 2 ≤ n := Nat.le_of_dvd (by omega) hsq
        have hle_x : (d : ℝ) ^ 2 ≤ x := by
          have : (d ^ 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_n.trans hnN
          exact this.trans (Nat.floor_le hx_pos.le)
        have hle_sx : (d : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ d)]
          exact Real.sqrt_le_sqrt hle_x
        exact Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_floor hle_sx⟩
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hsq⟩
        exact ⟨hsub (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self d (by norm_num)) hsq, hn0⟩, hsq⟩), hsq⟩
      · rintro ⟨_, hsq⟩
        exact ⟨⟨dvd_trans (dvd_pow_self d (by norm_num)) hsq, hn0⟩, hsq⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card = N / d ^ 2 := by
      have hbij : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card =
          (Finset.Icc 1 (N / d ^ 2)).card := by
        refine Finset.card_bij (fun n _ => n / d ^ 2) ?_ ?_ ?_
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
          rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity),
            Nat.div_le_div_right hnN⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmU⟩
          refine ⟨d ^ 2 * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, dvd_mul_right _ _⟩,
            Nat.mul_div_cancel_left m (by positivity)⟩
          have hmul_le : m * d ^ 2 ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mp hmU
          exact ⟨Nat.mul_pos (by positivity) (by omega), by rwa [mul_comm]⟩
      rw [hbij, Nat.card_Icc]
      simp
    exact_mod_cast hcard
  have hmain_split : 6 / Real.pi ^ 2 * x =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (x / (d : ℝ) ^ 2)) +
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)) := by
    rw [← moebius_zeta_two_consts.1, ← tsum_mul_right]
    have hsum := summable_moebius_div_sq.mul_right x
    have hsp := hsum.sum_add_tsum_nat_add (D + 1)
    have hfin : ∑ d ∈ Finset.range (D + 1), (μ d : ℝ) / (d : ℝ) ^ 2 * x =
        ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (x / (d : ℝ) ^ 2) := by
      rw [Finset.sum_range_succ']
      simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro d hd
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
        exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; ring
    rw [← hsp, hfin]
    congr 1
    refine tsum_congr fun k => ?_
    rw [show k + (D + 1) = D + 1 + k by omega]
    ring
  rw [hcount_eq, hmain_split]
  have hdiff :
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) -
      ((∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (x / (d : ℝ) ^ 2)) +
       (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))) =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)) -
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)) := by
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdiff]
  have hb1 : |∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| ≤
      Real.sqrt x := by
    calc |∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 D, |(μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 0 < (d : ℝ) ^ 2 := by
              have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              positivity
            rw [abs_mul]
            have hfl : N / d ^ 2 = ⌊x / (d : ℝ) ^ 2⌋₊ := by
              rw [hN_def]
              have h := Nat.floor_div_natCast x (d ^ 2)
              simpa [Nat.cast_pow] using h.symm
            have habs_fl : |((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 := by
              rw [hfl, abs_le]
              constructor
              · linarith [Nat.lt_floor_add_one (x / (d : ℝ) ^ 2)]
              · linarith [Nat.floor_le (div_nonneg hx_pos.le hd_pos.le)]
            nlinarith [abs_moebius_le_one_real d, abs_nonneg (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)]
      _ = (D : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt x := hD_le
  have hb2 : |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)| ≤
      2 * Real.sqrt x := by
    have hdom : Summable (fun k : ℕ => x / ((D + 1 + k : ℕ) : ℝ) ^ 2) :=
      ((summable_inv_sq_shift (D + 1)).mul_left x).congr fun k => by ring
    have hle_pt : ∀ k : ℕ,
        ‖(μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)‖ ≤
        x / ((D + 1 + k : ℕ) : ℝ) ^ 2 := by
      intro k
      have hnn : 0 ≤ x / ((D + 1 + k : ℕ) : ℝ) ^ 2 := div_nonneg hx_pos.le (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn (abs_moebius_le_one_real _)
    calc |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)|
        ≤ ∑' k : ℕ, ‖(μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hdom.of_norm_bounded hle_pt).norm
      _ ≤ ∑' k : ℕ, x / ((D + 1 + k : ℕ) : ℝ) ^ 2 :=
            (hdom.of_norm_bounded hle_pt).norm.tsum_le_tsum hle_pt hdom
      _ = x * ∑' k : ℕ, (1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2 := by
            rw [← tsum_mul_left]; refine tsum_congr fun k => by ring
      _ ≤ x * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hD_pos) hx_pos.le
      _ = x / (D : ℝ) := by ring
      _ ≤ 2 * Real.sqrt x := by
            have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
            rw [div_le_iff₀ hD_rpos]
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            nlinarith
  calc |(∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)) -
          (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))|
      ≤ |∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| +
          |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)| := abs_sub _ _
    _ ≤ Real.sqrt x + 2 * Real.sqrt x := add_le_add hb1 hb2
    _ = 3 * Real.sqrt x := by ring

/-! ### 6. Smoothed squarefree sum asymptotic `12x/π² + O(√x)` -/

lemma weight_nonneg (t : ℝ) : 0 ≤ weight t := by
  unfold weight; split_ifs <;> positivity

lemma weight_le_inv_sq {t : ℝ} (ht : 0 < t) : weight t ≤ 1 / t ^ 2 := by
  unfold weight
  split_ifs with h
  · rw [one_le_div (pow_pos ht 2)]
    nlinarith
  · exact le_rfl

lemma summable_weight_scale {x : ℝ} (hx : 0 < x) (d : ℕ) (hd : 1 ≤ d) :
    Summable (fun m : ℕ => if 1 ≤ m then weight (((d ^ 2 * m : ℕ) : ℝ) / x) else 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdom : Summable (fun m : ℕ => (x / (d : ℝ) ^ 2) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.mul_left _
  refine hdom.of_nonneg_of_le (fun m => by split_ifs <;> [exact weight_nonneg _; exact le_rfl])
    fun m => ?_
  split_ifs with hm
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have ht : 0 < ((d ^ 2 * m : ℕ) : ℝ) / x := by
      push_cast; positivity
    calc weight (((d ^ 2 * m : ℕ) : ℝ) / x)
        ≤ 1 / (((d ^ 2 * m : ℕ) : ℝ) / x) ^ 2 := weight_le_inv_sq ht
      _ = (x / (d : ℝ) ^ 2) ^ 2 * (1 / (m : ℝ) ^ 2) := by
            push_cast
            field_simp [hx.ne', hd_pos.ne', hm_pos.ne']
  · positivity

noncomputable def W (x : ℝ) (d : ℕ) : ℝ :=
  ∑' m : ℕ, if 1 ≤ m then weight (((d ^ 2 * m : ℕ) : ℝ) / x) else 0

lemma W_nonneg (x : ℝ) (d : ℕ) : 0 ≤ W x d :=
  tsum_nonneg fun m => by split_ifs <;> [exact weight_nonneg _; exact le_rfl]

lemma W_le_tail {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (hgt : x < (d : ℝ) ^ 2) :
    W x d ≤ 2 * x ^ 2 / (d : ℝ) ^ 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hterm : ∀ m : ℕ,
      (if 1 ≤ m then weight (((d ^ 2 * m : ℕ) : ℝ) / x) else 0) =
        (x / (d : ℝ) ^ 2) ^ 2 * (1 / (m : ℝ) ^ 2) := by
    intro m
    split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hgt1 : 1 < ((d ^ 2 * m : ℕ) : ℝ) / x := by
        rw [one_lt_div hx]
        push_cast
        nlinarith
      simp only [weight, if_neg (not_le_of_gt hgt1)]
      push_cast
      field_simp [hx.ne', hd_pos.ne', (show (m : ℝ) ≠ 0 by linarith)]
    · have : m = 0 := by omega
      subst this; simp
  unfold W
  simp_rw [hterm, tsum_mul_left]
  have hle := mul_le_mul_of_nonneg_left zeta_two_le_two (sq_nonneg (x / (d : ℝ) ^ 2))
  calc (x / (d : ℝ) ^ 2) ^ 2 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ (x / (d : ℝ) ^ 2) ^ 2 * 2 := hle
    _ = 2 * x ^ 2 / (d : ℝ) ^ 4 := by ring

lemma W_approx_main {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (hle : (d : ℝ) ^ 2 ≤ x) :
    |W x d - 2 * (x / (d : ℝ) ^ 2)| ≤ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set y := x / (d : ℝ) ^ 2 with hy_def
  have hy_ge : 1 ≤ y := (one_le_div (pow_pos hd_pos 2)).mpr hle
  have hy_pos : 0 < y := by linarith
  set M := ⌊y⌋₊ with hM_def
  have hM_pos : 1 ≤ M := Nat.le_floor (by simpa using hy_ge)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_le : (M : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hsum := summable_weight_scale hx d hd
  have hsp := hsum.sum_add_tsum_nat_add (M + 1)
  have hfin : ∑ m ∈ Finset.range (M + 1),
      (if 1 ≤ m then weight (((d ^ 2 * m : ℕ) : ℝ) / x) else 0) = (M : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
    have ht : ∀ k ∈ Finset.range M,
        (if 1 ≤ k + 1 then weight (((d ^ 2 * (k + 1) : ℕ) : ℝ) / x) else 0) = 1 := by
      intro k hk
      have hkM : k + 1 ≤ M := by have := Finset.mem_range.mp hk; omega
      have hdiv : ((d ^ 2 * (k + 1) : ℕ) : ℝ) / x ≤ 1 := by
        rw [div_le_one hx]
        have hk_le_y : ((k + 1 : ℕ) : ℝ) ≤ y := (by exact_mod_cast hkM : ((k + 1 : ℕ) : ℝ) ≤ M).trans hM_le
        have : (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 * y :=
          mul_le_mul_of_nonneg_left hk_le_y (sq_nonneg _)
        rw [hy_def, mul_div_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')] at this
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have h1 : 1 ≤ k + 1 := by omega
      simp only [h1, ↓reduceIte, weight, if_pos hdiv]
    rw [Finset.sum_congr rfl ht]
    simp
  have htail_eq :
      ∑' k : ℕ, (if 1 ≤ k + (M + 1) then weight (((d ^ 2 * (k + (M + 1)) : ℕ) : ℝ) / x) else 0) =
      y ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hk1 : 1 ≤ k + (M + 1) := by omega
    have hk_gt : y < ((k + (M + 1) : ℕ) : ℝ) :=
      hy_lt.trans_le (by exact_mod_cast (by omega : M + 1 ≤ k + (M + 1)))
    have hgt1 : 1 < ((d ^ 2 * (k + (M + 1)) : ℕ) : ℝ) / x := by
      rw [one_lt_div hx]
      have : (d : ℝ) ^ 2 * y < (d : ℝ) ^ 2 * ((k + (M + 1) : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hk_gt (pow_pos hd_pos 2)
      rw [hy_def, mul_div_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')] at this
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    simp only [hk1, ↓reduceIte, weight, if_neg (not_le_of_gt hgt1)]
    rw [show k + (M + 1) = M + 1 + k by omega]
    have hpos_m : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + 1 + k by omega)
    push_cast
    rw [hy_def]
    field_simp [hx.ne', hd_pos.ne', hpos_m.ne']
  have hW : W x d = (M : ℝ) + y ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 := by
    unfold W; rw [← hsp, hfin, htail_eq]
  have htail_hi : y ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 ≤ y ^ 2 / (M : ℝ) := by
    calc y ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2
        ≤ y ^ 2 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hM_pos) (sq_nonneg y)
      _ = y ^ 2 / (M : ℝ) := by ring
  have htail_lo : y ^ 2 / ((M : ℝ) + 1) ≤ y ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (le_tsum_inv_sq_tail M) (sq_nonneg y)
    have heq : y ^ 2 * (1 / ((M + 1 : ℕ) : ℝ)) = y ^ 2 / ((M : ℝ) + 1) := by push_cast; ring
    linarith
  have hhi_err : (M : ℝ) + y ^ 2 / (M : ℝ) - 2 * y ≤ 1 := by
    have h1 : (M : ℝ) + y ^ 2 / (M : ℝ) - 2 * y = (y - (M : ℝ)) ^ 2 / (M : ℝ) := by
      field_simp [hM_rpos.ne']; ring
    rw [h1, div_le_one hM_rpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    nlinarith
  have hlo_err : -2 ≤ (M : ℝ) + y ^ 2 / ((M : ℝ) + 1) - 2 * y := by
    have hpos1 : 0 < (M : ℝ) + 1 := by linarith
    have h1 : y ^ 2 / ((M : ℝ) + 1) - y ≥ -1 := by
      rw [ge_iff_le]
      have : -1 ≤ (y * (y - ((M : ℝ) + 1))) / ((M : ℝ) + 1) := by
        rw [le_div_iff₀ hpos1]
        nlinarith
      have heq : y ^ 2 / ((M : ℝ) + 1) - y = y * (y - ((M : ℝ) + 1)) / ((M : ℝ) + 1) := by
        field_simp [hpos1.ne']
      linarith
    linarith
  rw [hW, abs_le]
  constructor <;> linarith

lemma summable_smoothed {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => if Squarefree n then weight ((n : ℝ) / x) else 0) := by
  have hdom : Summable (fun n : ℕ => if 1 ≤ n then x ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 2) else 0) :=
    (hasSum_zeta_two.summable.mul_left (x ^ 2)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  refine hdom.of_nonneg_of_le (fun n => by split_ifs <;> [exact weight_nonneg _; exact le_rfl])
    fun n => ?_
  by_cases hsf : Squarefree n
  · have hn1 : 1 ≤ n := by
      by_contra hc; push Not at hc
      have : n = 0 := by omega
      subst this; exact not_squarefree_zero hsf
    simp only [hsf, hn1, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    calc weight ((n : ℝ) / x)
        ≤ 1 / ((n : ℝ) / x) ^ 2 := weight_le_inv_sq (div_pos hn_pos hx)
      _ = x ^ 2 * (1 / (n : ℝ) ^ 2) := by field_simp [hx.ne', hn_pos.ne']
  · simp only [hsf, ↓reduceIte]; split_ifs <;> positivity

lemma summable_W {x : ℝ} (hx : 0 < x) :
    Summable (fun d : ℕ => if 1 ≤ d then W x d else 0) := by
  set D := ⌊Real.sqrt x⌋₊
  rw [← summable_nat_add_iff (D + 1)]
  have hdom : Summable (fun k : ℕ => 2 * x ^ 2 * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2)) :=
    (summable_inv_sq_shift (D + 1)).mul_left (2 * x ^ 2)
  refine hdom.of_nonneg_of_le (fun k => by split_ifs <;> [exact W_nonneg x _; exact le_rfl])
    fun k => ?_
  have hd1 : 1 ≤ k + (D + 1) := by omega
  have hgt : x < ((k + (D + 1) : ℕ) : ℝ) ^ 2 := by
    have hsx_lt : Real.sqrt x < ((D + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hle : ((D + 1 : ℕ) : ℝ) ≤ ((k + (D + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : D + 1 ≤ k + (D + 1))
    have : Real.sqrt x < ((k + (D + 1) : ℕ) : ℝ) := hsx_lt.trans_le hle
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg x]) this
    rwa [Real.sq_sqrt hx.le] at hsq
  simp only [hd1, ↓reduceIte]
  calc W x (k + (D + 1))
      ≤ 2 * x ^ 2 / ((k + (D + 1) : ℕ) : ℝ) ^ 4 := W_le_tail hx hd1 hgt
    _ ≤ 2 * x ^ 2 / ((k + (D + 1) : ℕ) : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h1 : (1 : ℝ) ≤ ((k + (D + 1) : ℕ) : ℝ) := by exact_mod_cast hd1
          exact pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 4)
    _ = 2 * x ^ 2 * (1 / ((D + 1 + k : ℕ) : ℝ) ^ 2) := by
          rw [show k + (D + 1) = D + 1 + k by omega]; ring

lemma smoothedCount_eq_tsum_W {x : ℝ} (hx : 0 < x) :
    smoothedCount x = ∑' d : ℕ, if 1 ≤ d then (μ d : ℝ) * W x d else 0 := by
  let F : ℕ × ℕ → ℝ := fun p =>
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then (μ p.1 : ℝ) * weight (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / x) else 0
  have hF_abs : Summable (fun p : ℕ × ℕ => ‖F p‖) := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (F p))).mpr ⟨?_, ?_⟩
    · intro d
      by_cases hd : 1 ≤ d
      · refine (summable_weight_scale hx d hd).of_nonneg_of_le (fun m => norm_nonneg _) fun m => ?_
        by_cases hm : 1 ≤ m
        · simp only [F, hd, hm, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (weight_nonneg _)]
          exact mul_le_of_le_one_left (weight_nonneg _) (abs_moebius_le_one_real d)
        · simp [F, hm]
      · simp [F, hd, summable_zero]
    · refine (summable_W hx).of_nonneg_of_le (fun d => tsum_nonneg fun m => norm_nonneg _) fun d => ?_
      by_cases hd : 1 ≤ d
      · simp only [hd, ↓reduceIte, W]
        have hle : ∀ m : ℕ, ‖F (d, m)‖ ≤
            if 1 ≤ m then weight (((d ^ 2 * m : ℕ) : ℝ) / x) else 0 := fun m => by
          by_cases hm : 1 ≤ m
          · simp only [F, hd, hm, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (weight_nonneg _)]
            exact mul_le_of_le_one_left (weight_nonneg _) (abs_moebius_le_one_real d)
          · simp [F, hm]
        have hs1 : Summable (fun m => ‖F (d, m)‖) :=
          (summable_weight_scale hx d hd).of_nonneg_of_le (fun _ => norm_nonneg _) hle
        exact hs1.tsum_le_tsum hle (summable_weight_scale hx d hd)
      · simp [F, hd]
  have hF_sum : Summable F := hF_abs.of_norm
  have hlhs : ∑' p : ℕ × ℕ, F p = smoothedCount x := by
    rw [← tsum_fiberwise_real hF_sum (fun p : ℕ × ℕ => p.1 ^ 2 * p.2)]
    unfold smoothedCount
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      have hz : ∀ p : (fun q : ℕ × ℕ => q.1 ^ 2 * q.2) ⁻¹' {0}, F p.1 = 0 := by
        intro ⟨⟨d, m⟩, hdm⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hdm
        have : d = 0 ∨ m = 0 := by
          rcases Nat.mul_eq_zero.mp hdm with h | h
          · left; exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp h
          · right; exact h
        rcases this with rfl | rfl <;> simp [F]
      simp [hz, not_squarefree_zero]
    · let S : Finset (ℕ × ℕ) := (n.divisors.filter (fun d => d ^ 2 ∣ n)).image (fun d => (d, n / d ^ 2))
      have hfib_eq : ∀ p : ℕ × ℕ, p.1 ^ 2 * p.2 = n ↔ p ∈ S := by
        rintro ⟨d, m⟩
        constructor
        · intro hdm
          have hsq : d ^ 2 ∣ n := ⟨m, hdm.symm⟩
          have hd_pos : 1 ≤ d := by
            by_contra hc; push Not at hc
            have : d = 0 := by omega
            subst this; simp [hn] at hsq
          have hdvd : d ∣ n := dvd_trans (dvd_pow_self d (by norm_num)) hsq
          have hm_eq : n / d ^ 2 = m := by
            rw [← hdm, Nat.mul_div_cancel_left m (by positivity)]
          exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hsq⟩,
            Prod.ext rfl hm_eq⟩
        · intro hp
          rcases Finset.mem_image.mp hp with ⟨d, hd, hpeq⟩
          rcases Finset.mem_filter.mp hd with ⟨_, hsq⟩
          rcases Prod.mk.inj hpeq with ⟨rfl, hm_eq⟩
          rw [← hm_eq, Nat.mul_div_cancel' hsq]
      have hts : ∑' p : (fun q : ℕ × ℕ => q.1 ^ 2 * q.2) ⁻¹' {n}, F p.1 = ∑ p ∈ S, F p := by
        have hset : (fun q : ℕ × ℕ => q.1 ^ 2 * q.2) ⁻¹' {n} = (S : Set (ℕ × ℕ)) := by
          ext p; exact hfib_eq p
        rw [tsum_subtype ((fun q : ℕ × ℕ => q.1 ^ 2 * q.2) ⁻¹' {n}) F, hset]
        rw [tsum_eq_sum (s := S) (fun p hp => by simp [hp])]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]
      rw [hts]
      have hinj : Set.InjOn (fun d : ℕ => (d, n / d ^ 2)) (n.divisors.filter (fun d => d ^ 2 ∣ n) : Set ℕ) :=
        fun _ _ _ _ h => (Prod.mk.inj h).1
      rw [Finset.sum_image hinj]
      have hterm : ∀ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n),
          F (d, n / d ^ 2) = (μ d : ℝ) * weight ((n : ℝ) / x) := by
        intro d hd
        have hsq : d ^ 2 ∣ n := (Finset.mem_filter.mp hd).2
        have hd_pos : 1 ≤ d := by
          by_contra hc; push Not at hc
          have : d = 0 := by omega
          subst this; simp [hn] at hsq
        have hm_pos : 1 ≤ n / d ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hsq) (by positivity)
        have hmul : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' hsq
        have hmul_r : ((d ^ 2 * (n / d ^ 2) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
        simp only [F, hd_pos, hm_pos, and_self, ↓reduceIte, hmul_r]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_moebius_sq_dvd hn]
      split_ifs <;> simp
  have hrhs : ∑' p : ℕ × ℕ, F p = ∑' d : ℕ, if 1 ≤ d then (μ d : ℝ) * W x d else 0 := by
    rw [hF_sum.tsum_prod]
    refine tsum_congr fun d => ?_
    by_cases hd : 1 ≤ d
    · simp only [hd, ↓reduceIte, W, ← tsum_mul_left]
      refine tsum_congr fun m => by by_cases hm : 1 ≤ m <;> simp [F, hd, hm]
    · simp [F, hd]
  rw [← hlhs, hrhs]

lemma smoothedCount_bound {x : ℝ} (hx : 1 ≤ x) :
    |smoothedCount x - 12 / Real.pi ^ 2 * x| ≤ 10 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsx_ge : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  have hsx_pos : 0 < Real.sqrt x := by linarith
  set D := ⌊Real.sqrt x⌋₊ with hD_def
  have hD_pos : 1 ≤ D := Nat.le_floor (by simpa using hsx_ge)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD_le : (D : ℝ) ≤ Real.sqrt x := Nat.floor_le hsx_pos.le
  have hsx_lt : Real.sqrt x < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2D : Real.sqrt x ≤ 2 * (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    linarith
  have hS_split : smoothedCount x =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * W x d) +
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)) := by
    rw [smoothedCount_eq_tsum_W hx_pos]
    have hsum : Summable (fun d : ℕ => if 1 ≤ d then (μ d : ℝ) * W x d else 0) :=
      (summable_W hx_pos).of_norm_bounded fun d => by
        by_cases hd : 1 ≤ d
        · simp only [hd, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (W_nonneg x d)]
          exact mul_le_of_le_one_left (W_nonneg x d) (abs_moebius_le_one_real d)
        · simp [hd]
    have hsp := hsum.sum_add_tsum_nat_add (D + 1)
    have hfin : ∑ d ∈ Finset.range (D + 1), (if 1 ≤ d then (μ d : ℝ) * W x d else 0) =
        ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * W x d := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro d hd
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
        exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp
    rw [← hsp, hfin]
    congr 1
    refine tsum_congr fun k => by simp [show k + (D + 1) = D + 1 + k by omega]
  have hmain_split : 12 / Real.pi ^ 2 * x =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (2 * (x / (d : ℝ) ^ 2))) +
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))) := by
    have h12 : 12 / Real.pi ^ 2 * x = (6 / Real.pi ^ 2) * (2 * x) := by ring
    rw [h12, ← moebius_zeta_two_consts.1, ← tsum_mul_right]
    have hsum := summable_moebius_div_sq.mul_right (2 * x)
    have hsp := hsum.sum_add_tsum_nat_add (D + 1)
    have hfin : ∑ d ∈ Finset.range (D + 1), (μ d : ℝ) / (d : ℝ) ^ 2 * (2 * x) =
        ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (2 * (x / (d : ℝ) ^ 2)) := by
      rw [Finset.sum_range_succ']
      simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro d hd
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
        exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; ring
    rw [← hsp, hfin]
    congr 1
    refine tsum_congr fun k => by rw [show k + (D + 1) = D + 1 + k by omega]; ring
  rw [hS_split, hmain_split]
  have hrearr :
      ((∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * W x d) +
       (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k))) -
      ((∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (2 * (x / (d : ℝ) ^ 2))) +
       (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)))) =
      (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))) +
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)) -
      (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))) := by
    rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + b - d by intros; ring,
      ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrearr]
  have hb1 : |∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))| ≤
      2 * Real.sqrt x := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 D, |(μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 D, (2 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
            have hd_sq_le : (d : ℝ) ^ 2 ≤ x := by
              have hle_sx : (d : ℝ) ≤ Real.sqrt x := (by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD_le
              nlinarith [Real.sq_sqrt hx_pos.le, (by positivity : (0 : ℝ) ≤ d)]
            rw [abs_mul]
            nlinarith [abs_moebius_le_one_real d, W_approx_main hx_pos hd1 hd_sq_le,
              abs_nonneg (W x d - 2 * (x / (d : ℝ) ^ 2))]
      _ = 2 * (D : ℝ) := by simp [Nat.card_Icc]; ring
      _ ≤ 2 * Real.sqrt x := by linarith
  have hD1_sq : x < ((D : ℝ) + 1) ^ 2 := by
    have := sq_lt_sq' (by linarith [Real.sqrt_nonneg x]) hsx_lt
    rwa [Real.sq_sqrt hx_pos.le] at this
  have hx_div_D : x / (D : ℝ) ≤ 2 * Real.sqrt x := by
    rw [div_le_iff₀ hD_rpos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith
  have hb2 : |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)| ≤ 4 * Real.sqrt x := by
    have hdom : Summable (fun k : ℕ => 2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2)) :=
      (summable_inv_sq_shift (D + 1)).mul_left (2 * x)
    have hpt : ∀ k : ℕ,
        ‖(μ (D + 1 + k) : ℝ) * W x (D + 1 + k)‖ ≤
          2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2) := by
      intro k
      have hk_ge : (D : ℝ) + 1 ≤ ((D + 1 + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : D + 1 ≤ D + 1 + k)
      have hk_sq : x < ((D + 1 + k : ℕ) : ℝ) ^ 2 :=
        hD1_sq.trans_le (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W_nonneg x _)]
      calc |(μ (D + 1 + k) : ℝ)| * W x (D + 1 + k)
          ≤ W x (D + 1 + k) := mul_le_of_le_one_left (W_nonneg x _) (abs_moebius_le_one_real _)
        _ ≤ 2 * x ^ 2 / ((D + 1 + k : ℕ) : ℝ) ^ 4 := W_le_tail hx_pos (by omega) hk_sq
        _ ≤ 2 * x / ((D + 1 + k : ℕ) : ℝ) ^ 2 := by
              have hp2 : (0 : ℝ) < ((D + 1 + k : ℕ) : ℝ) ^ 2 := by positivity
              have heq : 2 * x ^ 2 / ((D + 1 + k : ℕ) : ℝ) ^ 4 =
                  (x / ((D + 1 + k : ℕ) : ℝ) ^ 2) * (2 * x / ((D + 1 + k : ℕ) : ℝ) ^ 2) := by ring
              rw [heq]
              have hlt1 : x / ((D + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 := (div_le_one hp2).mpr hk_sq.le
              exact mul_le_of_le_one_left (by positivity) hlt1
        _ = 2 * x * (1 / ((D + 1 + k : ℕ) : ℝ) ^ 2) := by ring
    calc |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)|
        ≤ ∑' k : ℕ, ‖(μ (D + 1 + k) : ℝ) * W x (D + 1 + k)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hdom.of_norm_bounded hpt).norm
      _ ≤ ∑' k : ℕ, 2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2) :=
            (hdom.of_norm_bounded hpt).norm.tsum_le_tsum hpt hdom
      _ = 2 * x * ∑' k : ℕ, (1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ 2 * x * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hD_pos) (by positivity)
      _ = 2 * (x / (D : ℝ)) := by ring
      _ ≤ 4 * Real.sqrt x := by linarith
  have hb3 : |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))| ≤
      4 * Real.sqrt x := by
    have hdom : Summable (fun k : ℕ => 2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2)) :=
      (summable_inv_sq_shift (D + 1)).mul_left (2 * x)
    have hpt : ∀ k : ℕ,
        ‖(μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))‖ ≤
          2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2) := fun k => by
      have hnn : 0 ≤ 2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2) :=
        mul_nonneg (by norm_num) (div_nonneg hx_pos.le (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      calc |(μ (D + 1 + k) : ℝ)| * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))
          ≤ 2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2) :=
              mul_le_of_le_one_left hnn (abs_moebius_le_one_real _)
        _ = 2 * x * (1 / ((D + 1 + k : ℕ) : ℝ) ^ 2) := by ring
    calc |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))|
        ≤ ∑' k : ℕ, ‖(μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))‖ := by
            rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hdom.of_norm_bounded hpt).norm
      _ ≤ ∑' k : ℕ, 2 * x * ((1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2) :=
            (hdom.of_norm_bounded hpt).norm.tsum_le_tsum hpt hdom
      _ = 2 * x * ∑' k : ℕ, (1 : ℝ) / ((D + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ 2 * x * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hD_pos) (by positivity)
      _ = 2 * (x / (D : ℝ)) := by ring
      _ ≤ 4 * Real.sqrt x := by linarith
  calc |(∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))) +
          (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)) -
          (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2)))|
      ≤ |(∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))) +
          (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k))| +
          |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))| := abs_sub _ _
    _ ≤ (|∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))| +
          |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k)|) +
          |∑' k : ℕ, (μ (D + 1 + k) : ℝ) * (2 * (x / ((D + 1 + k : ℕ) : ℝ) ^ 2))| :=
          by linarith [abs_add_le (∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * (W x d - 2 * (x / (d : ℝ) ^ 2))) (∑' k : ℕ, (μ (D + 1 + k) : ℝ) * W x (D + 1 + k))]
    _ ≤ (2 * Real.sqrt x + 4 * Real.sqrt x) + 4 * Real.sqrt x :=
          add_le_add (add_le_add hb1 hb2) hb3
    _ = 10 * Real.sqrt x := by ring

lemma smoothedCount_tendsto :
    Tendsto (fun x : ℝ => smoothedCount x / x) atTop (𝓝 (12 / Real.pi ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun x : ℝ => 10 / Real.sqrt x) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    have hx1 : 1 ≤ x := hx
    have hx_pos : 0 < x := by linarith
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    rw [Real.norm_eq_abs, show smoothedCount x / x - 12 / Real.pi ^ 2 =
        (smoothedCount x - 12 / Real.pi ^ 2 * x) / x by field_simp [hx_pos.ne'],
      abs_div, abs_of_pos hx_pos]
    calc |smoothedCount x - 12 / Real.pi ^ 2 * x| / x
        ≤ 10 * Real.sqrt x / x := div_le_div_of_nonneg_right (smoothedCount_bound hx1) hx_pos.le
      _ = 10 / Real.sqrt x := by
            have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
            calc 10 * Real.sqrt x / x
                = 10 * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [← hx_eq]
              _ = 10 / Real.sqrt x := by field_simp [hsx_pos.ne']
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)

/-! ### 7. Divergence of the `1 / t` typo weight -/

lemma not_summable_typoWeight {x : ℝ} (hx : 0 < x) :
    ¬ Summable (fun n : ℕ => if Squarefree n then typoWeight ((n : ℝ) / x) else 0) := by
  intro hsum
  have hp_sum : Summable (fun p : Nat.Primes => typoWeight (((p : ℕ) : ℝ) / x)) := by
    have hcomp := hsum.comp_injective (i := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective
    refine hcomp.congr fun p => ?_
    simp [p.2.squarefree]
  have h1_sum : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ)) := by
    have hinv_sum : Summable (fun p : Nat.Primes => x⁻¹ * typoWeight (((p : ℕ) : ℝ) / x)) :=
      hp_sum.mul_left x⁻¹
    have hfin : {p : Nat.Primes | (p : ℕ) ≤ ⌊x⌋₊}.Finite :=
      (Set.finite_Iic ⌊x⌋₊).preimage (Subtype.val_injective.injOn)
    have hco : ∀ p : Nat.Primes, p ∉ {p : Nat.Primes | (p : ℕ) ≤ ⌊x⌋₊} →
        (1 : ℝ) / ((p : ℕ) : ℝ) = x⁻¹ * typoWeight (((p : ℕ) : ℝ) / x) := by
      intro p hp
      simp only [Set.mem_ofPred_eq, not_le] at hp
      have hgt : x < ((p : ℕ) : ℝ) := by
        calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          _ ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp
      have hgt1 : 1 < ((p : ℕ) : ℝ) / x := (one_lt_div hx).mpr hgt
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
      simp only [typoWeight, if_neg (not_le_of_gt hgt1)]
      field_simp [hx.ne', hp_pos.ne']
    exact (hinv_sum.congr_cofinite (Filter.eventually_cofinite.mpr
      (hfin.subset fun p hp => by by_contra h; exact hp (hco p h).symm)))
  exact not_summable_one_div_on_primes ((summable_subtype_iff_indicator (s := {p : ℕ | Nat.Prime p}) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))).mp h1_sum)

end OMA.P_mo_120115_c2

theorem OMA.solution : type_of% @OMA.S_mo_120115_c2.main :=
  ⟨OMA.P_mo_120115_c2.integral_weight_pieces,
   OMA.P_mo_120115_c2.integral_weight_Ioi,
   OMA.P_mo_120115_c2.moebius_zeta_two_consts,
   fun _ hx => OMA.P_mo_120115_c2.sqfreeCount_bound hx,
   ⟨fun _ hx => OMA.P_mo_120115_c2.summable_smoothed hx,
    fun _ hx => OMA.P_mo_120115_c2.smoothedCount_bound hx,
    OMA.P_mo_120115_c2.smoothedCount_tendsto⟩,
   fun _ hx => OMA.P_mo_120115_c2.not_summable_typoWeight hx⟩
