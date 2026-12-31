import OMAReductions.R_arxiv_2509_20144_R1

/-! Logarithmic product formula for p-units in number fields via CRT and the Iwasawa p-adic logarithm. -/

-- Credit: @Qwert-ly

open OMA.S_arxiv_2509_20144

namespace OMA.ProductFormula
noncomputable section

open Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

private lemma inv_bound {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p)))

private def series (a : ℚ_[p]) :=
  ∑' k : ℕ, (-1 : ℚ_[p]) ^ k * a ^ (k + 1) / ((k : ℚ_[p]) + 1)

private def truncLog (n : ℕ) (P : Polynomial ℚ_[p]) :=
  ∑ k ∈ Finset.range n, C ((-1 : ℚ_[p]) ^ k / ((k : ℚ_[p]) + 1)) * P ^ (k + 1)

private lemma eval_limit (P : Polynomial ℚ_[p]) (x : ℚ_[p]) (h : ‖P.eval x‖ < 1) :
    Tendsto (fun n => (truncLog n P).eval x) atTop (𝓝 (series (P.eval x))) := by
  have hs : Summable (fun k : ℕ =>
      (-1 : ℚ_[p]) ^ k * P.eval x ^ (k + 1) / ((k : ℚ_[p]) + 1)) := by
    have ht := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖‖P.eval x‖‖ < 1 by rwa [norm_norm])
    refine ((summable_nat_add_iff 1).mpr ht).of_norm_bounded fun k => ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Nat.cast_add, Nat.cast_one] using
        (inv_bound (p := p) (show k + 1 ≠ 0 from Nat.succ_ne_zero k))) (by positivity)
  refine hs.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  simp only [truncLog, eval_finsetSum, eval_mul, eval_C, eval_pow]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [div_mul_eq_mul_div]

private lemma trunc_degree {P : Polynomial ℚ_[p]} (h : P.natDegree ≤ 1) (n : ℕ) :
    (truncLog n P).natDegree ≤ n := by
  unfold truncLog
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact (natDegree_pow_le_of_le (k + 1) h).trans (by rw [mul_one]; exact Finset.mem_range.mp hk)

private lemma trunc_deriv (P : Polynomial ℚ_[p]) (n : ℕ) :
    (1 + P) * derivative (truncLog n P) = (1 - (-P) ^ n) * derivative P := by
  induction n with
  | zero => simp [truncLog]
  | succ n ih =>
    have hn : (n : ℚ_[p]) + 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_ne_zero (R := ℚ_[p])).mpr (show n + 1 ≠ 0 from Nat.succ_ne_zero n)
    have step : derivative (C ((-1 : ℚ_[p]) ^ n / ((n : ℚ_[p]) + 1)) * P ^ (n + 1)) =
        (-P) ^ n * derivative P := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow_succ,
        ← mul_assoc, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hn, map_pow,
        map_neg, map_one, ← mul_pow, neg_one_mul]
    unfold truncLog at ih ⊢
    rw [Finset.sum_range_succ, map_add, step, mul_add, ih, pow_succ]
    ring

private lemma coeff_pow_bound {P : Polynomial ℚ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖P.coeff i‖ ≤ r) (n i : ℕ) : ‖(P ^ n).coeff i‖ ≤ r ^ n := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, coeff_mul, pow_succ]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (ih _) (h _) (norm_nonneg _) (by positivity)

private lemma sub_bound {u v : ℚ_[p]} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u - v‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean ..).trans (max_le hu (by rwa [norm_neg]))

private lemma cancel_linear {D : Polynomial ℚ_[p]} {b : ℚ_[p]} {s : ℝ}
    (hb : ‖b‖ ≤ 1) (h : ∀ i, ‖((1 + C b * X) * D).coeff i‖ ≤ s) (i : ℕ) :
    ‖D.coeff i‖ ≤ s := by
  induction i with
  | zero =>
    simpa only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero,
      mul_zero, add_zero] using h 0
  | succ i ih =>
    have hi := h (i + 1)
    rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul] at hi
    have ht : ‖b * D.coeff i‖ ≤ s := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans ih
    simpa only [add_sub_cancel_right] using sub_bound hi ht

private lemma eval_variation (P : Polynomial ℚ_[p]) {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hd : P.natDegree ≤ n) (h : ∀ i, ‖(derivative P).coeff i‖ ≤ s) :
    ‖P.eval 1 - P.eval 0‖ ≤ (n : ℝ) * s := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← coeff_zero_eq_eval_zero,
    Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [one_pow, mul_one]
  have hn : ((i + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have he : P.coeff (i + 1) = ((i + 1 : ℕ) : ℚ_[p])⁻¹ * (derivative P).coeff i := by
    rw [coeff_derivative, ← Nat.cast_one (R := ℚ_[p]), ← Nat.cast_add, mul_comm,
      mul_inv_cancel_right₀ hn]
  rw [he, norm_mul]
  exact mul_le_mul ((inv_bound (p := p) (Nat.succ_ne_zero i)).trans
    (Nat.cast_le.mpr (Finset.mem_range.mp hi))) (h i) (norm_nonneg _) (by positivity)

-- Vary the second input along bX. Multiplying by 1 + bX leaves only two powers
-- of small polynomials in the derivative of the error.
private lemma trunc_error {a b : ℚ_[p]} {r : ℝ} (hr : r < 1)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    let B : Polynomial ℚ_[p] := C b * X
    let A := C a + C (1 + a) * B
    let D := truncLog n A - truncLog n B
    ‖D.eval 1 - D.eval 0‖ ≤ (n : ℝ) * r ^ n := by
  intro B A D
  have hr0 := (norm_nonneg _).trans ha
  have hdB : B.natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp)
  have hdA : A.natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp)
      (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hdB)))
  have hb1 := hb.trans hr.le
  have hB (i : ℕ) : ‖B.coeff i‖ ≤ r := by
    unfold B
    rw [coeff_C_mul_X]
    split
    · exact hb
    · rwa [norm_zero]
  have hA (i : ℕ) : ‖A.coeff i‖ ≤ r := by
    have hu : ‖1 + a‖ ≤ 1 :=
      (Padic.nonarchimedean ..).trans (max_le (le_of_eq norm_one) (ha.trans hr.le))
    unfold A
    rw [coeff_add, coeff_C_mul]
    refine (Padic.nonarchimedean ..).trans (max_le ?_ ?_)
    · rw [coeff_C]
      split
      · exact ha
      · rwa [norm_zero]
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hB i)
  have hder : (1 + B) * derivative D = C b * ((-B) ^ n - (-A) ^ n) := by
    have h₁ : (1 + B) * C (1 + a) = 1 + A := by
      unfold A
      rw [map_add, map_one]
      ring
    have h₃ : derivative B = C b := derivative_C_mul_X b
    have h₂ : derivative A = C (1 + a) * C b := by
      unfold A
      rw [derivative_add, derivative_C, zero_add, derivative_C_mul, h₃]
    have ht := trunc_deriv A n
    rw [h₂, ← h₁, mul_assoc] at ht
    -- Cancel the unit 1 + a in the polynomial identity.
    have hu : 1 + a ≠ 0 := by
      intro e
      have he : a = -1 := eq_neg_of_add_eq_zero_right e
      have := ha.trans_lt hr
      rw [he, norm_neg, norm_one] at this
      exact lt_irrefl _ this
    have ht' : (1 + B) * derivative (truncLog n A) = (1 - (-A) ^ n) * C b := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hu)
      calc
        _ = (1 + B) * (C (1 + a) * derivative (truncLog n A)) := by ring
        _ = _ := ht.trans (by ring)
    unfold D
    rw [derivative_sub, mul_sub, ht', trunc_deriv, h₃]
    ring
  refine eval_variation D (by positivity)
    ((natDegree_sub_le ..).trans (max_le (trunc_degree hdA n) (trunc_degree hdB n)))
    (cancel_linear hb1 ?_)
  intro i
  rw [show (1 + C b * X) * derivative D = _ from hder, coeff_C_mul, coeff_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb1).trans (sub_bound ?_ ?_)
  · exact coeff_pow_bound (P := -B) hr0 (fun j => by rw [coeff_neg, norm_neg]; exact hB j) n i
  · exact coeff_pow_bound (P := -A) hr0 (fun j => by rw [coeff_neg, norm_neg]; exact hA j) n i

private lemma series_add {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖a + (1 + a) * b‖ < 1) :
    series (a + (1 + a) * b) = series a + series b := by
  let B : Polynomial ℚ_[p] := C b * X
  let A := C a + C (1 + a) * B
  let D (n : ℕ) := truncLog n A - truncLog n B
  have hA : A.eval 1 = a + (1 + a) * b := by simp [A, B]
  have hB : B.eval 1 = b := by simp [B]
  have lim : Tendsto (fun n => (D n).eval 1 - (D n).eval 0) atTop
      (𝓝 ((series (a + (1 + a) * b) - series b) - series a)) := by
    have h₁ := eval_limit A 1 (by rwa [hA])
    have h₂ := eval_limit B 1 (by rwa [hB])
    have h₃ := eval_limit A 0 (by simpa [A, B] using ha)
    have h₄ := eval_limit B 0 (by simp [B])
    rw [hA] at h₁
    rw [hB] at h₂
    rw [show A.eval 0 = a by simp [A, B]] at h₃
    rw [show B.eval 0 = 0 by simp [B], show series (0 : ℚ_[p]) = 0 by simp [series]] at h₄
    simpa only [D, eval_sub, sub_zero] using (h₁.sub h₂).sub (h₃.sub h₄)
  have hr := max_lt ha hb
  have ht := tendsto_self_mul_const_pow_of_lt_one ((norm_nonneg a).trans (le_max_left ..)) hr
  have hz : Tendsto (fun n => (D n).eval 1 - (D n).eval 0) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => trunc_error hr (le_max_left ‖a‖ ‖b‖) (le_max_right ‖a‖ ‖b‖) n) ht
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp (tendsto_nhds_unique lim hz))

private def unitPart (x : ℚ_[p]) := x * (p : ℚ_[p]) ^ (-x.valuation)

private def small (x : ℚ_[p]) := unitPart x ^ (p - 1) - 1

private lemma small_lt {x : ℚ_[p]} (hx : x ≠ 0) : ‖small x‖ < 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : ‖unitPart x‖ = 1 := by
    rw [unitPart, norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow,
      ← zpow_add₀ hp, add_neg_cancel, zpow_zero]
  let u : ℤ_[p] := ⟨unitPart x, hu.le⟩
  have hu' : IsUnit u := PadicInt.isUnit_iff.mpr hu
  have hmod : PadicInt.toZMod u ≠ 0 := (hu'.map PadicInt.toZMod).ne_zero
  change ‖u ^ (p - 1) - 1‖ < 1
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hmod, sub_self]

private lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    iwasawaLog p (x * y) = iwasawaLog p x + iwasawaLog p y := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : unitPart (x * y) = unitPart x * unitPart y := by
    unfold unitPart
    rw [Padic.valuation_mul hx hy, neg_add, zpow_add₀ hp]
    ring
  have he : small (x * y) = small x + (1 + small x) * small y := by
    unfold small
    rw [hu, mul_pow]
    ring
  have hs := small_lt (mul_ne_zero hx hy)
  rw [he] at hs
  change series (small (x * y)) / ((p - 1 : ℕ) : ℚ_[p]) =
    series (small x) / ((p - 1 : ℕ) : ℚ_[p]) + series (small y) / ((p - 1 : ℕ) : ℚ_[p])
  rw [he, series_add (small_lt hx) (small_lt hy) hs, add_div]

private lemma log_one (p : ℕ) [Fact p.Prime] : iwasawaLog p 1 = 0 := by
  simp [iwasawaLog]

private lemma log_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    iwasawaLog p ((p : ℚ_[p]) ^ n) = 0 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : unitPart ((p : ℚ_[p]) ^ n) = 1 := by
    rw [unitPart, Padic.valuation_pow, Padic.valuation_p, mul_one, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero n hp)]
  change series (small ((p : ℚ_[p]) ^ n)) / ((p - 1 : ℕ) : ℚ_[p]) = 0
  simp [small, hu, series]

private lemma log_prod {ι : Type} (f : ι → ℚ_[p]) (s : Finset ι)
    (h : ∏ i ∈ s, f i ≠ 0) :
    ∑ i ∈ s, iwasawaLog p (f i) = iwasawaLog p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, log_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_ne_zero_iff] at h
    rw [Finset.sum_insert ha, Finset.prod_insert ha, log_mul h.1 h.2, ih h.2]

-- The CRT decomposition on geometric points groups the embeddings by
-- the minimal polynomial of the image of the generator over the local field.
private lemma norm_roots {K : Type} [Field K] [CharZero K]
    (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] [DecidableEq E]
    {f : Polynomial K} (hf : f.Monic) (hi : Irreducible f) (q : Polynomial K) :
    algebraMap K E (Algebra.norm K (aeval (AdjoinRoot.root f) q)) =
      ∏ z : {z : E // z ∈ f.aroots E}, aeval z.val q := by
  have : Fact (Irreducible f) := ⟨hi⟩
  have : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  rw [Algebra.norm_eq_prod_embeddings K E]
  refine Fintype.prod_equiv (AdjoinRoot.equiv E K f hf.ne_zero) _ _ fun σ => ?_
  change σ (aeval (AdjoinRoot.root f) q) = aeval (σ (AdjoinRoot.root f)) q
  exact (aeval_algHom_apply σ _ _).symm

variable {g : Polynomial ℚ}

private def joinRoots (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ)
    (E : Type) [Field E] [Algebra ℚ_[p] E] [CharZero E]
    (z : Σ f : LocalFactor p g, {z : E // z ∈ f.val.aroots E}) (hg : g.Monic) :
    {z : E // z ∈ g.aroots E} := by
  refine ⟨z.2.val, mem_aroots.mpr ⟨hg.ne_zero, ?_⟩⟩
  rw [← aeval_map_algebraMap ℚ_[p]]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero z.1.property.2.2 (mem_aroots.mp z.2.property).2

private lemma join_bijective (p : ℕ) [Fact p.Prime] (hg : g.Monic)
    (E : Type) [Field E] [Algebra ℚ_[p] E] [CharZero E] :
    Function.Bijective (fun z => joinRoots p g E z hg) := by
  constructor
  · rintro ⟨f, u⟩ ⟨k, v⟩ e
    have eq : u.val = v.val := congrArg Subtype.val e
    have ef : f.val = minpoly ℚ_[p] u.val :=
      minpoly.eq_of_irreducible_of_monic f.property.2.1 (mem_aroots.mp u.property).2 f.property.1
    have ek : k.val = minpoly ℚ_[p] v.val :=
      minpoly.eq_of_irreducible_of_monic k.property.2.1 (mem_aroots.mp v.property).2 k.property.1
    have fk : f = k := Subtype.ext (by rw [ef, ek, eq])
    subst k
    have huv : u = v := Subtype.ext eq
    rw [huv]
  · intro z
    have he : aeval z.val (g.map (algebraMap ℚ ℚ_[p])) = 0 := by
      rw [aeval_map_algebraMap]
      exact (mem_aroots.mp z.property).2
    have hz : IsIntegral ℚ_[p] z.val := ⟨_, hg.map (algebraMap ℚ ℚ_[p]), he⟩
    let f : LocalFactor p g :=
      ⟨minpoly ℚ_[p] z.val, minpoly.monic hz, minpoly.irreducible hz, minpoly.dvd _ _ he⟩
    exact ⟨⟨f, z.val, mem_aroots.mpr ⟨f.property.1.ne_zero, minpoly.aeval ℚ_[p] z.val⟩⟩, rfl⟩

private def localNorm (p : ℕ) [Fact p.Prime] (q : Polynomial ℚ) (f : LocalFactor p g) :=
  Algebra.norm ℚ_[p] (aeval (AdjoinRoot.root f.val) (q.map (algebraMap ℚ ℚ_[p])))

private lemma norm_product (p : ℕ) [Fact p.Prime] (hg : g.Monic) (hi : Irreducible g)
    [Fintype (LocalFactor p g)] (q : Polynomial ℚ) :
    (∏ f : LocalFactor p g, localNorm p q f) =
      algebraMap ℚ ℚ_[p] (Algebra.norm ℚ (aeval (AdjoinRoot.root g) q)) := by
  classical
  let E := AlgebraicClosure ℚ_[p]
  apply (algebraMap ℚ_[p] E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply ℚ ℚ_[p] E, norm_roots E hg hi]
  calc
    _ = ∏ f : LocalFactor p g, ∏ z : {z : E // z ∈ f.val.aroots E}, aeval z.val q := by
      refine Finset.prod_congr rfl fun f _ => ?_
      rw [localNorm, norm_roots E f.property.1 f.property.2.1]
      exact Finset.prod_congr rfl fun z _ => aeval_map_algebraMap ℚ_[p] z.val q
    _ = _ := by
      rw [← Fintype.prod_sigma']
      exact Fintype.prod_equiv (Equiv.ofBijective _ (join_bijective p hg E)) _ _ fun _ => rfl

omit [Fact p.Prime] in
private lemma clear_norm [Fact (Irreducible g)] {x : AdjoinRoot g}
    (hx : ∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * x)) :
    ∃ (m : ℕ) (a : ℤ), (a : ℚ) = (p : ℚ) ^ m * Algebra.norm ℚ x := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hm)
  rw [map_mul, map_pow, Algebra.norm_natCast, ← pow_mul] at ha
  exact ⟨Module.finrank ℚ (AdjoinRoot g) * m, a, ha⟩

private lemma log_integer {a : ℤ} {n : ℕ} (ha : a.natAbs ∣ p ^ n) :
    iwasawaLog p (a : ℚ_[p]) = 0 := by
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ha
  have hs : a ^ 2 = ((p : ℤ) ^ r) ^ 2 :=
    Int.natAbs_eq_iff_sq_eq.mp (by rw [hr, Int.natAbs_pow, Int.natAbs_natCast])
  have he : (a : ℚ_[p]) ^ 2 = ((p : ℚ_[p]) ^ r) ^ 2 := by exact_mod_cast hs
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : (a : ℚ_[p]) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at he
    exact pow_ne_zero 2 (pow_ne_zero r hp) he.symm
  have hz := log_pow p (r * 2)
  rw [pow_mul, ← he, sq, log_mul hn hn, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private lemma global_log (hi : Irreducible g) {x : AdjoinRoot g} (hx : IsPUnit p x) :
    let t := algebraMap ℚ ℚ_[p] (Algebra.norm ℚ x)
    t ≠ 0 ∧ iwasawaLog p t = 0 := by
  have : Fact (Irreducible g) := ⟨hi⟩
  obtain ⟨y, hy, hx', hy'⟩ := hx
  obtain ⟨m, a, ha⟩ := clear_norm hx'
  obtain ⟨n, b, hb⟩ := clear_norm hy'
  have hxy : Algebra.norm ℚ x * Algebra.norm ℚ y = 1 := by rw [← map_mul, hy, map_one]
  have hn : Algebra.norm ℚ x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hab : (a : ℚ) * (b : ℚ) = (p : ℚ) ^ (m + n) := by
    rw [ha, hb, mul_mul_mul_comm, hxy, mul_one, pow_add]
  have hd : a ∣ ((p ^ (m + n) : ℕ) : ℤ) := ⟨b, by exact_mod_cast hab.symm⟩
  have hz := log_integer (p := p) (Int.dvd_natCast.mp hd)
  have he := congrArg (algebraMap ℚ ℚ_[p]) ha
  rw [map_intCast, map_mul, map_pow, map_natCast] at he
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht := (_root_.map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hn
  rw [he, log_mul (pow_ne_zero m hp) ht, log_pow, zero_add] at hz
  exact ⟨ht, hz⟩

end
end OMA.ProductFormula

open OMA.ProductFormula

theorem OMA.solution : OMA.R_arxiv_2509_20144_R1.H2 := by
  intro p _ g hg hi _ x hx
  let q := AdjoinRoot.modByMonicHom hg x
  have he := norm_product p hg hi q
  have hq : Polynomial.aeval (AdjoinRoot.root g) q = x := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_leftInverse hg x
  rw [hq] at he
  obtain ⟨hn, hz⟩ := global_log hi hx
  have hp : (∏ f : LocalFactor p g, localNorm p q f) ≠ 0 := by rwa [he]
  change (∑ f : LocalFactor p g, -iwasawaLog p (localNorm p q f)) = 0
  rw [Finset.sum_neg_distrib, log_prod _ _ hp, he, hz, neg_zero]
