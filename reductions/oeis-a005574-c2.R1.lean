import OMAStatements.S_oeis_a005574_c2

-- Reduction oeis-a005574-c2.R1 of A005574: Hardy-Littlewood conjecture for k^2 + 1 primes.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a005574_c2_R1

open Filter Topology
open scoped BigOperators
open OMA.S_oeis_a005574_c2

section Helpers

/-! ### Part 1: Local congruence structure, Gaussian primes, and parity reduction -/

private lemma prime_dvd_sq_add_one_mod_four {p k : ℕ} (hp : p.Prime) (hdvd : p ∣ k ^ 2 + 1) :
    p = 2 ∨ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((k : ZMod p) ^ 2 + 1) = 0 := by
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨(k : ZMod p), by
    have : (k : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hmod
    rw [← sq, this]⟩
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  by_cases h2 : p = 2
  · exact Or.inl h2
  · right
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl h2
      · exact h
    omega

private lemma even_of_prime_sq_add_one {k : ℕ} (hk : 2 ≤ k) (hp : (k ^ 2 + 1).Prime) :
    2 ∣ k := by
  by_contra hnot
  have hodd : k % 2 = 1 := by omega
  have h2dvd : 2 ∣ k ^ 2 + 1 := by
    refine ⟨2 * (k / 2) ^ 2 + 2 * (k / 2) + 1, ?_⟩
    have hkeq : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hkeq]
    ring
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · have : 5 ≤ k ^ 2 + 1 := by nlinarith
    omega

private lemma gaussianInt_norm_mk (a b : ℤ) :
    (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
  simp [Zsqrtd.norm]
  ring

private lemma gaussianInt_prime_of_norm_prime (z : GaussianInt)
    (hnp : z.norm.natAbs.Prime) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have h1 : z.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [h1] at hnp
    exact Nat.not_prime_one hnp
  · have hnm : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hnp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnm⟩ with ha1 | haself
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · right
      have hpos : 0 < a.norm.natAbs := hnp.pos.trans_eq haself.symm
      have hb1 : b.norm.natAbs = 1 := by nlinarith
      exact Zsqrtd.norm_eq_one_iff.mp hb1

private lemma prime_sq_add_one_iff_gaussianPrime (k : ℕ) :
    (k ^ 2 + 1).Prime ↔ Prime (⟨(k : ℤ), 1⟩ : GaussianInt) := by
  set z : GaussianInt := ⟨(k : ℤ), 1⟩
  have hznorm : z.norm = (k : ℤ) ^ 2 + 1 := by
    simp [z, gaussianInt_norm_mk]
  have hznat : z.norm.natAbs = k ^ 2 + 1 := by
    rw [hznorm]
    have hcast : ((k ^ 2 + 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 + 1 := by push_cast; ring
    rw [← hcast, Int.natAbs_natCast]
  constructor
  · intro hp
    exact gaussianInt_prime_of_norm_prime z (by rwa [hznat])
  · intro hz
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      have hu : IsUnit z := Zsqrtd.norm_eq_one_iff.mp (by simpa using hznat)
      exact hz.not_isUnit hu
    have hk1 : 1 ≤ k := by omega
    have hge2 : 2 ≤ k ^ 2 + 1 := by nlinarith
    set p : ℕ := (k ^ 2 + 1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ k ^ 2 + 1 := Nat.minFac_dvd (k ^ 2 + 1)
    have hp4 : p % 4 ≠ 3 := by
      rcases prime_dvd_sq_add_one_mod_four hp hpdvd with h2 | h1 <;> omega
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
    set π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    have hπnorm : π.norm = (p : ℤ) := by
      rw [gaussianInt_norm_mk]
      exact_mod_cast hab
    have hπnat : π.norm.natAbs = p := by
      rw [hπnorm, Int.natAbs_natCast]
    have hπprime : Prime π := gaussianInt_prime_of_norm_prime π (by rwa [hπnat])
    have hπdvd : π ∣ z * star z := by
      rcases hpdvd with ⟨q, hq⟩
      refine ⟨star π * (q : GaussianInt), ?_⟩
      have hzz : z * star z = ((k ^ 2 + 1 : ℕ) : GaussianInt) := by
        rw [← Zsqrtd.norm_eq_mul_conj, hznorm]
        push_cast
        ring
      have hππ : π * star π = (p : GaussianInt) := by
        rw [← Zsqrtd.norm_eq_mul_conj, hπnorm]
        simp
      rw [hzz, hq, Nat.cast_mul, ← hππ, mul_assoc]
    have hex_w : ∃ w : GaussianInt, w.norm.natAbs = p ∧ w ∣ z := by
      rcases hπprime.dvd_or_dvd hπdvd with h1 | h2
      · exact ⟨π, hπnat, h1⟩
      · rcases h2 with ⟨q, hq⟩
        refine ⟨star π, by rw [Zsqrtd.norm_conj, hπnat], ⟨star q, ?_⟩⟩
        have hst := congrArg star hq
        simp only [star_star, star_mul] at hst
        rw [mul_comm] at hst
        exact hst
    obtain ⟨w, hwnat, ⟨u, hu⟩⟩ := hex_w
    have hwnu : ¬ IsUnit w := by
      intro hwu
      have := Zsqrtd.norm_eq_one_iff.mpr hwu
      rw [hwnat] at this
      exact hp.ne_one this
    have hu_unit : IsUnit u := by
      rcases hz.irreducible.isUnit_or_isUnit hu with hw | hu'
      · exact absurd hw hwnu
      · exact hu'
    have hunat : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu_unit
    have hkeq : k ^ 2 + 1 = p := by
      have hnm : z.norm.natAbs = w.norm.natAbs * u.norm.natAbs := by
        rw [hu, Zsqrtd.norm_mul, Int.natAbs_mul]
      rw [hznat, hwnat, hunat, mul_one] at hnm
      exact hnm
    rwa [hkeq]

private lemma count_eq_gaussianPrime_card (n : ℕ) :
    open Classical in
    count n = ((Finset.Icc 1 n).filter (fun k : ℕ => Prime (⟨(k : ℤ), 1⟩ : GaussianInt))).card := by
  classical
  unfold count
  congr 1
  ext k
  simp [prime_sq_add_one_iff_gaussianPrime]

private lemma vonMangoldt_odd_sq_add_one_eq_zero {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    ArithmeticFunction.vonMangoldt (k ^ 2 + 1) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  rw [if_neg]
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, r, hp, hr, hpr⟩ := hpp
  have hm_eq : k = 2 * (k / 2) + 1 := by omega
  set m := k / 2
  have hm1 : 1 ≤ m := by omega
  have hval : k ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by
    rw [hm_eq]
    ring
  have h2dvd : 2 ∣ p ^ r := by
    rw [hpr, hval]
    exact dvd_mul_right 2 _
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have hp2 : p = 2 := by
    rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
    · omega
    · exact h2.symm
  subst hp2
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    rw [pow_one] at hpr
    have : 10 ≤ k ^ 2 + 1 := by nlinarith
    omega
  have h4dvd : 4 ∣ 2 ^ r := by
    have : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 hr2
    simpa using this
  rw [hpr, hval] at h4dvd
  rcases h4dvd with ⟨t, ht⟩
  omega

private noncomputable def psi (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt (k ^ 2 + 1)

private noncomputable def theta (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime), Real.log ((k ^ 2 + 1 : ℕ) : ℝ)

private noncomputable def psiEven (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt (4 * m ^ 2 + 1)

private lemma psi_eq_log_two_add_psiEven {n : ℕ} (hn : 1 ≤ n) :
    psi n = Real.log 2 + psiEven (n / 2) := by
  unfold psi psiEven
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => k % 2 = 0)]
  have heven :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 0),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1) =
        ∑ m ∈ Finset.Icc 1 (n / 2), ArithmeticFunction.vonMangoldt (4 * m ^ 2 + 1) := by
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k1 hk1 k2 hk2 hdiv
      rw [Finset.mem_filter] at hk1 hk2
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨2 * m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hkeq : k = 2 * (k / 2) := by omega
      have hsq : k ^ 2 + 1 = 4 * (k / 2) ^ 2 + 1 := by
        conv_lhs => rw [hkeq]
        ring
      rw [hsq]
  have hodd :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k % 2 = 0),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1) = Real.log 2 := by
    have h1mem : 1 ∈ (Finset.Icc 1 n).filter (fun k => ¬ k % 2 = 0) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [Finset.sum_eq_single 1]
    · norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    · intro k hk hne1
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact vonMangoldt_odd_sq_add_one_eq_zero (by omega) (by omega)
    · intro hnot
      exact absurd h1mem hnot
  rw [heven, hodd, add_comm]

/-! ### Part 2: Hardy-Littlewood Euler product convergence and positivity -/

private noncomputable def hlFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 ≤ p then
    if p % 4 = 1 then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
    else (1 : ℝ) + 1 / ((p : ℝ) ^ 2 - 1)
  else (1 : ℝ)

private noncomputable def hlConst : ℝ :=
  (4 / Real.pi) * ∏' p : ℕ, hlFactor p

private lemma hlFactor_pos (p : ℕ) : 0 < hlFactor p := by
  unfold hlFactor
  split_ifs with h1 h2
  · have hp5 : 5 ≤ p := by
      have := h1.2
      omega
    have hpr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsq : (16 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hsq : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  · norm_num

private lemma abs_log_hlFactor_le (p : ℕ) :
    |Real.log (hlFactor p)| ≤ 4 / (p : ℝ) ^ 2 := by
  unfold hlFactor
  split_ifs with h1 h2
  · have hp5 : 5 ≤ p := by
      have := h1.2
      omega
    have hpr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsq_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hsq_ge : (16 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hsq_ge
    have h1mu_pos : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos (le_of_lt h1mu_pos) (by linarith)
    rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
    have hinv_pos : 0 < (1 - u)⁻¹ := inv_pos.mpr h1mu_pos
    have hlog_ub : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    have hsub_eq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [ne_of_gt h1mu_pos]
      ring
    have hfrac_le : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ h1mu_pos]
      nlinarith
    have h2u_le : 2 * u ≤ 4 / (p : ℝ) ^ 2 := by
      show 2 * (1 / ((p : ℝ) - 1) ^ 2) ≤ 4 / (p : ℝ) ^ 2
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hsq_pos hp_pos]
      nlinarith
    linarith
  · have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hsq_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have hpos : (0 : ℝ) < 1 + 1 / ((p : ℝ) ^ 2 - 1) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (1 + 1 / ((p : ℝ) ^ 2 - 1)) :=
      Real.log_nonneg (by linarith [div_pos zero_lt_one hsq_pos])
    rw [abs_of_nonneg hlog_nonneg]
    have hlog_ub : Real.log (1 + 1 / ((p : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((p : ℝ) ^ 2 - 1)) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_le : 1 / ((p : ℝ) ^ 2 - 1) ≤ 4 / (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hsq_pos hp_pos]
      nlinarith
    linarith
  · rw [Real.log_one, abs_zero]
    positivity

private lemma summable_log_hlFactor :
    Summable (fun p : ℕ => Real.log (hlFactor p)) := by
  have hdom : Summable (fun p : ℕ => 4 / (p : ℝ) ^ 2) := by
    have h2 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine (h2.mul_left 4).congr fun p => ?_
    ring
  exact Summable.of_norm_bounded hdom fun p => by
    simpa [Real.norm_eq_abs] using abs_log_hlFactor_le p

private lemma hasProd_hlFactor :
    HasProd hlFactor (Real.exp (∑' p : ℕ, Real.log (hlFactor p))) := by
  have hsum := summable_log_hlFactor.hasSum
  have hexp : Tendsto (fun s : Finset ℕ => Real.exp (∑ p ∈ s, Real.log (hlFactor p)))
      atTop (𝓝 (Real.exp (∑' p : ℕ, Real.log (hlFactor p)))) :=
    (Real.continuous_exp.tendsto _).comp hsum
  change Tendsto (fun s : Finset ℕ => ∏ p ∈ s, hlFactor p) atTop _
  refine hexp.congr fun s => ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ => Real.exp_log (hlFactor_pos p)

private lemma hlConst_pos : 0 < hlConst := by
  unfold hlConst
  rw [hasProd_hlFactor.tprod_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-! ### Part 3: Higher prime-power vanishing (`psi n - theta n = o(n)`) -/

private lemma not_sq_add_one_eq_sq {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : k ^ 2 + 1 ≠ p ^ 2 := by
  intro h
  by_cases hle : p ≤ k
  · have : p ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : k + 1 ≤ p := by omega
    have : (k + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith

private lemma psi_sub_theta_nonneg (n : ℕ) : 0 ≤ psi n - theta n := by
  unfold psi theta
  have hsub :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime), Real.log ((k ^ 2 + 1 : ℕ) : ℝ) =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    exact (ArithmeticFunction.vonMangoldt_apply_prime hk.2).symm
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => (k ^ 2 + 1).Prime)]
  have hnn : 0 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (k ^ 2 + 1).Prime),
      ArithmeticFunction.vonMangoldt (k ^ 2 + 1) :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  linarith

private lemma psi_sub_theta_le (n : ℕ) (hn : 3 ≤ n) :
    psi n - theta n ≤
      (((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) * (Nat.log 2 (n ^ 2 + 1) + 1) : ℕ) : ℝ) *
        Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
  unfold psi theta
  have hsub :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime), Real.log ((k ^ 2 + 1 : ℕ) : ℝ) =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    exact (ArithmeticFunction.vonMangoldt_apply_prime hk.2).symm
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => (k ^ 2 + 1).Prime)]
  have hrew :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1)) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1)) -
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1)) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (k ^ 2 + 1).Prime),
        ArithmeticFunction.vonMangoldt (k ^ 2 + 1) := by ring
  rw [hrew]
  set S : Finset ℕ := (Finset.Icc 1 n).filter
    (fun k => IsPrimePow (k ^ 2 + 1) ∧ ¬ (k ^ 2 + 1).Prime)
  have hsum_eq :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (k ^ 2 + 1).Prime),
          ArithmeticFunction.vonMangoldt (k ^ 2 + 1) =
        ∑ k ∈ S, ArithmeticFunction.vonMangoldt (k ^ 2 + 1) := by
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · simp only [S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    · simp only [S, Finset.mem_filter] at hk hnot
      have hnp : ¬ IsPrimePow (k ^ 2 + 1) := fun hpp => hnot ⟨hk.1, hpp, hk.2⟩
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnp]
  rw [hsum_eq]
  have hterm : ∀ k ∈ S, ArithmeticFunction.vonMangoldt (k ^ 2 + 1) ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hle1 : ArithmeticFunction.vonMangoldt (k ^ 2 + 1) ≤ Real.log ((k ^ 2 + 1 : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hpos : (0 : ℝ) < ((k ^ 2 + 1 : ℕ) : ℝ) := by positivity
    have hle2 : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by
      have : k ^ 2 + 1 ≤ n ^ 2 + 1 := by nlinarith [hk.1.2]
      exact_mod_cast this
    exact hle1.trans (Real.log_le_log hpos hle2)
  have hsum_le : ∑ k ∈ S, ArithmeticFunction.vonMangoldt (k ^ 2 + 1) ≤
      (S.card : ℝ) * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
    calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt (k ^ 2 + 1)
        ≤ ∑ _ ∈ S, Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  set Pmax : ℕ := Nat.sqrt (Nat.sqrt (n ^ 3))
  set Rmax : ℕ := Nat.log 2 (n ^ 2 + 1)
  have hcard : S.card ≤ (Pmax + 1) * (Rmax + 1) := by
    have hmem_pair : ∀ k ∈ S, ∃ pr : ℕ × ℕ,
        pr ∈ Finset.range (Pmax + 1) ×ˢ Finset.range (Rmax + 1) ∧ pr.1 ^ pr.2 = k ^ 2 + 1 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, hpp, hnp⟩ := hk
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, r, hp, hr, hpr⟩ := hpp
      have hr3 : 3 ≤ r := by
        by_contra hlt
        have hr12 : r = 1 ∨ r = 2 := by omega
        rcases hr12 with rfl | rfl
        · rw [pow_one] at hpr
          exact hnp (hpr ▸ hp)
        · exact not_sq_add_one_eq_sq hk1 p hpr.symm
      have hpr_le : p ^ r ≤ n ^ 2 + 1 := by
        rw [hpr]
        nlinarith
      have hp3_le : p ^ 3 ≤ n ^ 2 + 1 :=
        le_trans (Nat.pow_le_pow_right hp.pos hr3) hpr_le
      have hn9 : (n ^ 2 + 1) ^ 4 ≤ n ^ 9 := by
        have h1 : (n ^ 2 + 1) ^ 4 = n ^ 8 + 4 * n ^ 6 + 6 * n ^ 4 + 4 * n ^ 2 + 1 := by ring
        have h2 : n ^ 9 = n * n ^ 8 := by ring
        have h3 : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : n ^ 4 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : n ^ 2 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        have h6 : 4 * n ^ 6 + 6 * n ^ 4 + 4 * n ^ 2 + 1 ≤ 2 * n ^ 8 := by
          have ha : 9 * n ^ 6 ≤ n ^ 8 := by
            calc 9 * n ^ 6 = 9 * n ^ 6 := rfl
              _ ≤ n ^ 2 * n ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
              _ = n ^ 8 := by ring
          have hb : 9 * n ^ 4 ≤ n ^ 6 := by
            calc 9 * n ^ 4 ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
              _ = n ^ 6 := by ring
          have hc : 9 * n ^ 2 ≤ n ^ 4 := by
            calc 9 * n ^ 2 ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
              _ = n ^ 4 := by ring
          have hd : 1 ≤ n ^ 2 := by nlinarith
          omega
        have h7 : 3 * n ^ 8 ≤ n * n ^ 8 := Nat.mul_le_mul_right _ hn
        omega
      have hp4_le : p ^ 4 ≤ n ^ 3 := by
        by_contra hgt
        have hlt : n ^ 3 < p ^ 4 := Nat.lt_of_not_le hgt
        have h1 : (n ^ 3) ^ 3 < (p ^ 4) ^ 3 := Nat.pow_lt_pow_left hlt (by omega)
        have h2 : (p ^ 4) ^ 3 = (p ^ 3) ^ 4 := by ring
        have h3 : (n ^ 3) ^ 3 = n ^ 9 := by ring
        have h4 : (p ^ 3) ^ 4 ≤ (n ^ 2 + 1) ^ 4 := Nat.pow_le_pow_left hp3_le 4
        omega
      have hp_le : p ≤ Pmax := by
        have h1 : p ^ 2 ≤ Nat.sqrt (n ^ 3) := by
          rw [Nat.le_sqrt]
          calc p ^ 2 * p ^ 2 = p ^ 4 := by ring
            _ ≤ n ^ 3 := hp4_le
        rw [Nat.le_sqrt]
        calc p * p = p ^ 2 := by ring
          _ ≤ Nat.sqrt (n ^ 3) := h1
      have hr_le : r ≤ Rmax := by
        have h2r : 2 ^ r ≤ n ^ 2 + 1 :=
          le_trans (Nat.pow_le_pow_left hp.two_le r) hpr_le
        exact Nat.le_log_of_pow_le (by omega) h2r
      refine ⟨(p, r), ?_, hpr⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    let f : ℕ → ℕ × ℕ := fun k =>
      if h : k ∈ S then Classical.choose (hmem_pair k h) else (0, 0)
    have hf_maps : ∀ k ∈ S, f k ∈ Finset.range (Pmax + 1) ×ˢ Finset.range (Rmax + 1) := by
      intro k hk
      simp only [f, dif_pos hk]
      exact (Classical.choose_spec (hmem_pair k hk)).1
    have hf_inj : Set.InjOn f S := by
      intro k1 hk1 k2 hk2 heq
      have hk1' : k1 ∈ S := Finset.mem_coe.mp hk1
      have hk2' : k2 ∈ S := Finset.mem_coe.mp hk2
      simp only [f, dif_pos hk1', dif_pos hk2'] at heq
      have h1 := (Classical.choose_spec (hmem_pair k1 hk1')).2
      have h2 := (Classical.choose_spec (hmem_pair k2 hk2')).2
      rw [heq] at h1
      have hsq : k1 ^ 2 = k2 ^ 2 := by omega
      nlinarith
    calc S.card ≤ (Finset.range (Pmax + 1) ×ˢ Finset.range (Rmax + 1)).card :=
          Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = (Pmax + 1) * (Rmax + 1) := by
          rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hlog_nn : 0 ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n ^ 2 + 1))
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn)

private lemma psi_sub_theta_div_tendsto_zero :
    Tendsto (fun n : ℕ => (psi n - theta n) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog8 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 8 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 8 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((psi n - theta n) / (n : ℝ)) ^ 4 ≤ 3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3e : Real.exp 1 ≤ (3 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (le_trans h3e hn_ge3)
    have hP_pos : 1 ≤ Nat.sqrt (Nat.sqrt (n ^ 3)) := by
      have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      have h2 : 1 ≤ Nat.sqrt (n ^ 3) := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hP4 : (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by
      have h1 : (Nat.sqrt (Nat.sqrt (n ^ 3))) ^ 2 ≤ Nat.sqrt (n ^ 3) := by
        simpa [sq] using Nat.sqrt_le (Nat.sqrt (n ^ 3))
      have h2 : (Nat.sqrt (n ^ 3)) ^ 2 ≤ n ^ 3 := by
        simpa [sq] using Nat.sqrt_le (n ^ 3)
      have h3 : (Nat.sqrt (Nat.sqrt (n ^ 3))) ^ 4 ≤ n ^ 3 := by
        calc (Nat.sqrt (Nat.sqrt (n ^ 3))) ^ 4
            = ((Nat.sqrt (Nat.sqrt (n ^ 3))) ^ 2) ^ 2 := by ring
          _ ≤ (Nat.sqrt (n ^ 3)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ n ^ 3 := h2
      exact_mod_cast h3
    have hP1 : ((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1 : ℕ) : ℝ) ≤
        2 * (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) := by
      have : (1 : ℝ) ≤ (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) := by exact_mod_cast hP_pos
      push_cast
      linarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          have := Real.exp_one_lt_d9
          linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_lt_log (Real.exp_pos (1 / 2)) h2
      rwa [Real.log_exp] at this
    have hlog_sq : Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      have hle : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
        have : n ^ 2 + 1 ≤ n ^ 3 := by nlinarith
        exact_mod_cast this
      have h1 : Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hle
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hR_le : ((Nat.log 2 (n ^ 2 + 1) + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (n ^ 2 + 1)) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ^ 2 + 1 ≠ 0)
      have hlogpow : (Nat.log 2 (n ^ 2 + 1) : ℝ) * Real.log 2 ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have hR1 : (Nat.log 2 (n ^ 2 + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) := by
        nlinarith
      push_cast
      linarith
    have hstep := psi_sub_theta_le n hn
    have hnn := psi_sub_theta_nonneg n
    have hdiv_le : (psi n - theta n) / (n : ℝ) ≤
        ((Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) * (42 * Real.log (n : ℝ) ^ 2)) / (n : ℝ) := by
      have hprod :
          (((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) * (Nat.log 2 (n ^ 2 + 1) + 1) : ℕ) : ℝ) *
            Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤
          (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) * (42 * Real.log (n : ℝ) ^ 2) := by
        have hcast : (((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) * (Nat.log 2 (n ^ 2 + 1) + 1) : ℕ) : ℝ) =
            ((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1 : ℕ) : ℝ) * ((Nat.log 2 (n ^ 2 + 1) + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        have hnn2 : 0 ≤ ((Nat.log 2 (n ^ 2 + 1) + 1 : ℕ) : ℝ) := by positivity
        have hnn3 : 0 ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n ^ 2 + 1))
        have h12 : ((Nat.sqrt (Nat.sqrt (n ^ 3)) + 1 : ℕ) : ℝ) * ((Nat.log 2 (n ^ 2 + 1) + 1 : ℕ) : ℝ) ≤
            (2 * (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ)) * (7 * Real.log (n : ℝ)) :=
          mul_le_mul hP1 hR_le hnn2 (by positivity)
        have h123 := mul_le_mul h12 hlog_sq hnn3 (by positivity)
        linarith
      exact div_le_div_of_nonneg_right (hstep.trans hprod) (le_of_lt hn_pos)
    have hpow4 := pow_le_pow_left₀ (div_nonneg hnn (le_of_lt hn_pos)) hdiv_le 4
    have hexp :
        (((Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) * (42 * Real.log (n : ℝ) ^ 2)) / (n : ℝ)) ^ 4 =
          ((Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) ^ 4 / (n : ℝ) ^ 3) *
            (3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ))) := by
      field_simp [ne_of_gt hn_pos]
      ring
    have hfrac1 : (Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) ^ 4 / (n : ℝ) ^ 3 ≤ 1 :=
      (div_le_one (by positivity)).mpr hP4
    have hfac2_nn : 0 ≤ 3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ)) := by positivity
    calc ((psi n - theta n) / (n : ℝ)) ^ 4
        ≤ (((Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) * (42 * Real.log (n : ℝ) ^ 2)) / (n : ℝ)) ^ 4 := hpow4
      _ = ((Nat.sqrt (Nat.sqrt (n ^ 3)) : ℝ) ^ 4 / (n : ℝ) ^ 3) *
            (3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ))) := hexp
      _ ≤ 1 * (3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hfrac1 hfac2_nn
      _ = 3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ)) := one_mul _
  have hpow4_tend : Tendsto (fun n : ℕ => ((psi n - theta n) / (n : ℝ)) ^ 4) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => 3111696 * (Real.log (n : ℝ) ^ 8 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hlog8.const_mul 3111696
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ hbound
    filter_upwards with n
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow4_tend (ε ^ 4) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hN' := hN n (le_trans (le_max_left _ _) hn)
  have hnn : 0 ≤ (psi n - theta n) / (n : ℝ) :=
    div_nonneg (psi_sub_theta_nonneg n) (Nat.cast_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn 4)] at hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_pow_lt_pow_left₀ 4 (le_of_lt hε) hN'

/-! ### Part 4: Bidirectional Chebyshev-von Mangoldt equivalence -/

private lemma theta_le_count_mul_log (n : ℕ) :
    theta n ≤ (count n : ℝ) * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
  unfold theta count
  calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime), Real.log ((k ^ 2 + 1 : ℕ) : ℝ)
      ≤ ∑ _ ∈ (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime), Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        refine Real.log_le_log (by positivity) ?_
        have : k ^ 2 + 1 ≤ n ^ 2 + 1 := by nlinarith [hk.1.2]
        exact_mod_cast this
    _ = (((Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime)).card : ℝ) *
          Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma count_sub_mul_log_le_theta {n m : ℕ} :
    ((count n : ℝ) - (m : ℝ)) * Real.log ((m ^ 2 + 1 : ℕ) : ℝ) ≤ theta n := by
  set S : Finset ℕ := (Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime)
  set S_hi : Finset ℕ := S.filter (fun k => m < k)
  set S_lo : Finset ℕ := S.filter (fun k => ¬ m < k)
  have hcard_split : S.card = S_hi.card + S_lo.card := by
    have hdisj : Disjoint S_hi S_lo := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_hi, S_lo, Finset.mem_filter] at hk1 hk2
      exact hk2.2 hk1.2
    have hunion : S_hi ∪ S_lo = S := by
      ext k
      simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlo_le : S_lo.card ≤ m := by
    have hsub : S_lo ⊆ Finset.Icc 1 m := by
      intro k hk
      simp only [S_lo, S, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    calc S_lo.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  have hdiff_le : (count n : ℝ) - (m : ℝ) ≤ (S_hi.card : ℝ) := by
    have h1 : (count n : ℝ) = (S_hi.card : ℝ) + (S_lo.card : ℝ) := by
      show (S.card : ℝ) = _
      exact_mod_cast hcard_split
    have h2 : (S_lo.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo_le
    linarith
  have hlog_nn : 0 ≤ Real.log ((m ^ 2 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m ^ 2 + 1))
  have hstep1 : ((count n : ℝ) - (m : ℝ)) * Real.log ((m ^ 2 + 1 : ℕ) : ℝ) ≤
      (S_hi.card : ℝ) * Real.log ((m ^ 2 + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hdiff_le hlog_nn
  have hstep2 : (S_hi.card : ℝ) * Real.log ((m ^ 2 + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ S_hi, Real.log ((k ^ 2 + 1 : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [S_hi, Finset.mem_filter] at hk
    refine Real.log_le_log (by positivity) ?_
    have : m ^ 2 + 1 ≤ k ^ 2 + 1 := by nlinarith [hk.2]
    exact_mod_cast this
  have hstep3 : ∑ k ∈ S_hi, Real.log ((k ^ 2 + 1 : ℕ) : ℝ) ≤ theta n := by
    unfold theta
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro k _ _
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k ^ 2 + 1))
  exact hstep1.trans (hstep2.trans hstep3)

private lemma tendsto_log_sq_add_one_div_log :
    Tendsto (fun n : ℕ => Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 2) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => 2 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ hlog_pos]
    have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      push_cast
      linarith
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    exact h1
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_le_iff₀ hlog_pos]
    have h1 : Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ) ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      have : n ^ 2 + 1 ≤ 2 * n ^ 2 := by nlinarith
      exact_mod_cast this
    have h2 : Real.log (2 * (n : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have h3 : (2 + Real.log 2 / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log 2 + 2 * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hlog_pos]
      ring
    linarith

private noncomputable def cutoff (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / Real.log (n : ℝ) ^ 2)

private lemma tendsto_cutoff_div_n_div_log :
    Tendsto (fun n : ℕ => (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfl : (cutoff n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    rw [div_le_iff₀ (div_pos hn_pos hlog_pos)]
    have heq : 1 / Real.log (n : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) =
        (n : ℝ) / Real.log (n : ℝ) ^ 2 := by
      field_simp [ne_of_gt hlog_pos]
    linarith

private lemma tendsto_log_cutoff_sq_add_one_div_log :
    Tendsto (fun n : ℕ => Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 2) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hratio_gt2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) / Real.log (n : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2, hlog2_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn hlt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_iff₀ hn_pos] at hlt
    rw [lt_div_iff₀ (pow_pos hlog_pos 2)]
    linarith
  have hloglog_div : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    exact h1.comp hlog_atTop
  have hlower : Tendsto
      (fun n : ℕ => 2 - 2 * Real.log 2 / Real.log (n : ℝ) -
        4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => 2 * Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h2 : Tendsto (fun n : ℕ => 4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using hloglog_div.const_mul 4
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_log_sq_add_one_div_log ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3, hratio_gt2] with n hn hgt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfl_gt : (n : ℝ) / (2 * Real.log (n : ℝ) ^ 2) ≤ (cutoff n : ℝ) := by
      have h1 : (n : ℝ) / Real.log (n : ℝ) ^ 2 - 1 < (cutoff n : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (n : ℝ) / (2 * Real.log (n : ℝ) ^ 2) = (n : ℝ) / Real.log (n : ℝ) ^ 2 / 2 := by ring
      linarith
    have hfl_pos : (0 : ℝ) < (cutoff n : ℝ) := lt_of_lt_of_le (by positivity) hfl_gt
    have hlog_ge : Real.log ((n : ℝ) / (2 * Real.log (n : ℝ) ^ 2)) ≤ Real.log (cutoff n : ℝ) :=
      Real.log_le_log (by positivity) hfl_gt
    have hlog_exp : Real.log ((n : ℝ) / (2 * Real.log (n : ℝ) ^ 2)) =
        Real.log (n : ℝ) - Real.log 2 - 2 * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_div (ne_of_gt hn_pos) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
      ring
    have hsq_ge : 2 * Real.log (cutoff n : ℝ) ≤ Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) := by
      have h1 : Real.log ((cutoff n : ℝ) ^ 2) ≤ Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        push_cast
        linarith
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    rw [le_div_iff₀ hlog_pos]
    have hrew : (2 - 2 * Real.log 2 / Real.log (n : ℝ) -
        4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) * Real.log (n : ℝ) =
        2 * (Real.log (n : ℝ) - Real.log 2 - 2 * Real.log (Real.log (n : ℝ))) := by
      field_simp [ne_of_gt hlog_pos]
      ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3e : Real.exp 1 ≤ (3 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (le_trans h3e (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hcm_le : cutoff n ≤ n := by
      have h1 : (cutoff n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) / Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) := by
        rw [div_le_iff₀ (pow_pos hlog_pos 2)]
        have : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact_mod_cast h1.trans h2
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog_pos)
    refine Real.log_le_log (by positivity) ?_
    have : (cutoff n) ^ 2 + 1 ≤ n ^ 2 + 1 := by nlinarith
    exact_mod_cast this

private lemma count_tendsto_iff_theta_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => (count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => theta n / (n : ℝ)) atTop (𝓝 (2 * c)) := by
  constructor
  · intro hc
    have hupper : Tendsto
        (fun n : ℕ => ((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
          (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (2 * c)) := by
      simpa [mul_comm] using hc.mul tendsto_log_sq_add_one_div_log
    have hlower : Tendsto
        (fun n : ℕ => (((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) -
          (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
          (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (2 * c)) := by
      have hsub := hc.sub tendsto_cutoff_div_n_div_log
      rw [sub_zero] at hsub
      simpa [mul_comm] using hsub.mul tendsto_log_cutoff_sq_add_one_div_log
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hrew :
          (((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) -
            (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
            (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) =
          (((count n : ℝ) - (cutoff n : ℝ)) * Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
      rw [hrew]
      exact div_le_div_of_nonneg_right count_sub_mul_log_le_theta (le_of_lt hn_pos)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hrew :
          ((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
            (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) =
          ((count n : ℝ) * Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
      rw [hrew]
      exact div_le_div_of_nonneg_right (theta_le_count_mul_log n) (le_of_lt hn_pos)
  · intro hth
    have hlower : Tendsto
        (fun n : ℕ => (theta n / (n : ℝ)) / (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 c) := by
      have h : Tendsto
          (fun n : ℕ => (theta n / (n : ℝ)) / (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)))
          atTop (𝓝 (2 * c / 2)) :=
        hth.div tendsto_log_sq_add_one_div_log (by norm_num)
      rwa [mul_div_cancel_left₀ c (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hupper : Tendsto
        (fun n : ℕ => (theta n / (n : ℝ)) / (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) +
          (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 c) := by
      have h : Tendsto
          (fun n : ℕ => (theta n / (n : ℝ)) / (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) +
            (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
          atTop (𝓝 (2 * c / 2 + 0)) :=
        (hth.div tendsto_log_cutoff_sq_add_one_div_log (by norm_num)).add
          tendsto_cutoff_div_n_div_log
      rwa [add_zero, mul_div_cancel_left₀ c (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hcut_log_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) :=
      tendsto_log_cutoff_sq_add_one_div_log.eventually (lt_mem_nhds (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogsq_pos : 0 < Real.log ((n ^ 2 + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by nlinarith : 1 < n ^ 2 + 1))
      rw [div_le_iff₀ (div_pos hlogsq_pos hlog_pos)]
      have hrew : ((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
          (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) =
          ((count n : ℝ) * Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
      rw [hrew]
      exact div_le_div_of_nonneg_right (theta_le_count_mul_log n) (le_of_lt hn_pos)
    · filter_upwards [Filter.eventually_ge_atTop 2, hcut_log_pos] with n hn hclp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hrew :
          (((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) -
            (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
            (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) =
          (((count n : ℝ) - (cutoff n : ℝ)) * Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
      have hle :
          (((count n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) -
            (cutoff n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
            (Real.log (((cutoff n) ^ 2 + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ≤
          theta n / (n : ℝ) := by
        rw [hrew]
        exact div_le_div_of_nonneg_right count_sub_mul_log_le_theta (le_of_lt hn_pos)
      have hdiv := (le_div_iff₀ hclp).mpr hle
      linarith

private lemma theta_tendsto_iff_psiEven_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => theta n / (n : ℝ)) atTop (𝓝 (2 * c)) ↔
      Tendsto (fun N : ℕ => psiEven N / (N : ℝ)) atTop (𝓝 (4 * c)) := by
  have hpsi_iff :
      Tendsto (fun n : ℕ => theta n / (n : ℝ)) atTop (𝓝 (2 * c)) ↔
        Tendsto (fun n : ℕ => psi n / (n : ℝ)) atTop (𝓝 (2 * c)) := by
    constructor
    · intro hth
      have h := hth.add psi_sub_theta_div_tendsto_zero
      rw [add_zero] at h
      refine h.congr fun n => ?_
      ring
    · intro hpsi
      have h := hpsi.sub psi_sub_theta_div_tendsto_zero
      rw [sub_zero] at h
      refine h.congr fun n => ?_
      ring
  rw [hpsi_iff]
  constructor
  · intro hpsi
    have hcomp : Tendsto (fun N : ℕ => psi (2 * N) / ((2 * N : ℕ) : ℝ)) atTop (𝓝 (2 * c)) :=
      hpsi.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩)
    have h2 := hcomp.const_mul 2
    have hlog2 : Tendsto (fun N : ℕ => Real.log 2 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := h2.sub hlog2
    have hlim : 2 * (2 * c) - 0 = 4 * c := by ring
    rw [hlim] at hsub
    refine Tendsto.congr' ?_ hsub
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [psi_eq_log_two_add_psiEven (by omega : 1 ≤ 2 * N)]
    have hdiv2 : 2 * N / 2 = N := by omega
    rw [hdiv2]
    push_cast
    field_simp [ne_of_gt hNpos]
    ring
  · intro hev
    have hhalf_atTop : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
    have hcomp := hev.comp hhalf_atTop
    have hratio : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [le_div_iff₀ hn_pos]
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have h1R : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hrew : ((1 / 2 : ℝ) - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 - 1 := by
          field_simp [ne_of_gt hn_pos]
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_iff₀ hn_pos]
        have h1 : 2 * (n / 2) ≤ n := by omega
        have h1R : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
    have hlog2 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hprod := hlog2.add (hcomp.mul hratio)
    have hlim : 0 + 4 * c * (1 / 2 : ℝ) = 2 * c := by ring
    rw [hlim] at hprod
    refine Tendsto.congr' ?_ hprod
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
    rw [psi_eq_log_two_add_psiEven (by omega : 1 ≤ n)]
    change Real.log 2 / (n : ℝ) + psiEven (n / 2) / ((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) / (n : ℝ)) =
      (Real.log 2 + psiEven (n / 2)) / (n : ℝ)
    field_simp [ne_of_gt hn_pos, ne_of_gt hhalf_pos]

private lemma count_isEquivalent_iff_psiEven (c : ℝ) (hc : 0 < c) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (count n : ℝ))
        (fun n : ℕ => c * (n : ℝ) / Real.log n) ↔
      Tendsto (fun N : ℕ => psiEven N / (N : ℝ)) atTop (𝓝 (4 * c)) := by
  have hnz : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz, ← theta_tendsto_iff_psiEven_tendsto,
    ← count_tendsto_iff_theta_tendsto]
  constructor
  · intro h1
    have hmul := h1.const_mul c
    rw [mul_one] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hc, ne_of_gt hn_pos, ne_of_gt hlog_pos]
  · intro hc_tend
    have hdiv := hc_tend.div_const c
    rw [div_self (ne_of_gt hc)] at hdiv
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hc, ne_of_gt hn_pos, ne_of_gt hlog_pos]

end Helpers

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ((8 / Real.pi) *
          (∏' p : ℕ,
            if p.Prime ∧ 3 ≤ p then
              if p % 4 = 1 then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
              else (1 : ℝ) + 1 / ((p : ℝ) ^ 2 - 1)
            else (1 : ℝ)) - ε) * (N : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt (4 * m ^ 2 + 1)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt (4 * m ^ 2 + 1) ≤
        ((8 / Real.pi) *
          (∏' p : ℕ,
            if p.Prime ∧ 3 ≤ p then
              if p % 4 = 1 then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
              else (1 : ℝ) + 1 / ((p : ℝ) ^ 2 - 1)
            else (1 : ℝ)) + ε) * (N : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005574_c2.main := by
  intro h1 h2
  refine ⟨hlConst / 2, by linarith [hlConst_pos], ?_⟩
  rw [count_isEquivalent_iff_psiEven (hlConst / 2) (by linarith [hlConst_pos])]
  have h4c : 4 * (hlConst / 2) = 2 * hlConst := by ring
  rw [h4c]
  have h2hl :
      2 * hlConst =
        (8 / Real.pi) *
          (∏' p : ℕ,
            if p.Prime ∧ 3 ≤ p then
              if p % 4 = 1 then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
              else (1 : ℝ) + 1 / ((p : ℝ) ^ 2 - 1)
            else (1 : ℝ)) := by
    unfold hlConst hlFactor
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 (ε / 2) (by linarith))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 (ε / 2) (by linarith))
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlo := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hhi := hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  rw [← h2hl] at hlo hhi
  change dist (psiEven N / (N : ℝ)) (2 * hlConst) < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 2 * hlConst - ε / 2 ≤ psiEven N / (N : ℝ) := (le_div_iff₀ hNpos).mpr hlo
    linarith
  · have : psiEven N / (N : ℝ) ≤ 2 * hlConst + ε / 2 := (div_le_iff₀ hNpos).mpr hhi
    linarith

private theorem hardyLittlewood_iff_H1_H2 :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (count n : ℝ))
        (fun n : ℕ => (hlConst / 2) * (n : ℝ) / Real.log n) ↔
      H1 ∧ H2 := by
  have h2hl :
      2 * hlConst =
        (8 / Real.pi) *
          (∏' p : ℕ,
            if p.Prime ∧ 3 ≤ p then
              if p % 4 = 1 then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
              else (1 : ℝ) + 1 / ((p : ℝ) ^ 2 - 1)
            else (1 : ℝ)) := by
    unfold hlConst hlFactor
    ring
  rw [count_isEquivalent_iff_psiEven (hlConst / 2) (by linarith [hlConst_pos])]
  have h4c : 4 * (hlConst / 2) = 2 * hlConst := by ring
  rw [h4c]
  constructor
  · intro htend
    constructor
    · intro ε hε
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine Filter.eventually_atTop.mpr ⟨max N0 1, fun N hN => ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdist := hN0 N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, abs_lt] at hdist
      rw [← h2hl]
      change (2 * hlConst - ε) * (N : ℝ) ≤ psiEven N
      exact (le_div_iff₀ hNpos).mp (by linarith)
    · intro ε hε
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine Filter.eventually_atTop.mpr ⟨max N0 1, fun N hN => ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdist := hN0 N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, abs_lt] at hdist
      rw [← h2hl]
      change psiEven N ≤ (2 * hlConst + ε) * (N : ℝ)
      exact (div_le_iff₀ hNpos).mp (by linarith)
  · rintro ⟨h1, h2⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 (ε / 2) (by linarith))
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 (ε / 2) (by linarith))
    refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlo := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have hhi := hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    rw [← h2hl] at hlo hhi
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : 2 * hlConst - ε / 2 ≤ psiEven N / (N : ℝ) := (le_div_iff₀ hNpos).mpr hlo
      linarith
    · have : psiEven N / (N : ℝ) ≤ 2 * hlConst + ε / 2 := (div_le_iff₀ hNpos).mpr hhi
      linarith

end OMA.R_oeis_a005574_c2_R1
