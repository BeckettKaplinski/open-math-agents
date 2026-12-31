import OMAReductions.R_wp_leopoldt_s_conjecture_R1_H2_R1

/-! Non-vanishing of the local p-adic logarithm for an infinite-order global unit. -/

-- Credit: @Qwert-ly

open Filter Finset NumberField IsDedekindDomain OMA.S_wp_leopoldt_s_conjecture
open scoped Topology

namespace LeopoldtSingleUnit

section Limits

variable {L : Type} [NormedField L] [CharZero L] {p : ℕ}

private lemma chooseStep (m k : ℕ) (hm : 0 < m) :
    (m.choose (k + 1) : L) =
      (m : L) * ((m - 1).choose k : L) / ((k + 1 : ℕ) : L) := by
  have hk : ((k + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply (eq_div_iff hk).mpr
  have h := Nat.add_one_mul_choose_eq (m - 1) k
  rw [Nat.sub_add_cancel hm] at h
  exact_mod_cast h.symm

-- Pascal's identity gives the limiting coefficients without a factorial estimate.
private lemma chooseLimit (hp : 0 < p) (hs : ‖(p : L)‖ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => ((p ^ n - 1).choose k : L)) atTop (𝓝 ((-1 : L) ^ k)) := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    have ht : Tendsto (fun n : ℕ => ((p ^ n : ℕ) : L)) atTop (𝓝 0) := by
      simpa only [Nat.cast_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
    have h := (((ht.mul ih).div_const ((k + 1 : ℕ) : L)).sub ih)
    rw [zero_mul, zero_div, zero_sub] at h
    rw [pow_succ, mul_neg_one]
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hn : 0 < p ^ n := pow_pos hp n
    change (↑(p ^ n : ℕ) : L) * ↑((p ^ n - 1).choose k) / ↑(k + 1 : ℕ) -
      ↑((p ^ n - 1).choose k) = ↑((p ^ n - 1).choose (k + 1))
    rw [← chooseStep _ _ hn, sub_eq_iff_eq_add', ← Nat.cast_add,
      ← Nat.choose_succ_succ', Nat.sub_add_cancel hn]

private lemma binomialQuotient (z : L) (m : ℕ) (hm : 0 < m) :
    ((z + 1) ^ m - 1) / (m : L) =
      ∑' k : ℕ, ((m - 1).choose k : L) * z ^ (k + 1) / ((k + 1 : ℕ) : L) := by
  rw [tsum_eq_sum (f := fun k : ℕ => ((m - 1).choose k : L) * z ^ (k + 1) /
    ((k + 1 : ℕ) : L)) (s := range m) (fun k hk => by
    have hkm : m ≤ k := Nat.le_of_not_lt (mt mem_range.mpr hk)
    have hlt : m - 1 < k := lt_of_lt_of_le (Nat.sub_lt hm Nat.one_pos) hkm
    simp [Nat.choose_eq_zero_of_lt hlt])]
  rw [add_pow, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [chooseStep _ _ hm]
  have hm' : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [div_eq_iff hm']
  ring

-- The inverse norms of nonzero integers grow at most polynomially.
omit [CharZero L] in
private lemma inverseBound (hp : p.Prime)
    (hu : ∀ d : ℕ, ¬ p ∣ d → ‖(d : L)‖ = 1) :
    ∃ D : ℕ, ∀ m : ℕ, 0 < m → ‖(m : L)‖⁻¹ ≤ (m : ℝ) ^ D := by
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt ‖(p : L)‖⁻¹
    (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  refine ⟨D, fun m hm => ?_⟩
  obtain ⟨e, d, hd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hle : (p : ℝ) ^ e ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hm (show p ^ e ∣ m from ⟨d, he⟩)
  calc
    ‖(m : L)‖⁻¹ = (‖(p : L)‖⁻¹) ^ e := by
      rw [he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hu d hd, mul_one, inv_pow]
    _ ≤ ((p : ℝ) ^ D) ^ e := pow_le_pow_left₀ (by positivity) hD.le e
    _ = ((p : ℝ) ^ e) ^ D := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (m : ℝ) ^ D := pow_le_pow_left₀ (by positivity) hle D

private lemma quotientLimit [CompleteSpace L] [IsUltrametricDist L]
    (hp : p.Prime) (hs : ‖(p : L)‖ < 1)
    (hu : ∀ d : ℕ, ¬ p ∣ d → ‖(d : L)‖ = 1) (z : L) (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => ((z + 1) ^ (p ^ n) - 1) / ((p ^ n : ℕ) : L)) atTop
      (𝓝 (∑' k : ℕ, (-1 : L) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : L))) := by
  obtain ⟨D, hD⟩ := inverseBound hp hu
  have hb : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ D * ‖z‖ ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ D * ‖z‖ ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one D (by rwa [Real.norm_of_nonneg (norm_nonneg z)]))
  let f (n k : ℕ) := ((p ^ n - 1).choose k : L) * z ^ (k + 1) / ((k + 1 : ℕ) : L)
  have heq : (fun n : ℕ => ((z + 1) ^ (p ^ n) - 1) / ((p ^ n : ℕ) : L)) =
      fun n => ∑' k, f n k :=
    funext fun n => binomialQuotient z _ (pow_pos hp.pos n)
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun k => (-1 : L) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : L)) hb (fun k =>
      ((chooseLimit hp.pos hs k).mul_const (z ^ (k + 1))).div_const ((k + 1 : ℕ) : L)) ?_
  refine Eventually.of_forall fun n k => ?_
  dsimp only [f]
  rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_comm _ (‖((k + 1 : ℕ) : L)‖⁻¹)]
  exact mul_le_mul (hD _ (Nat.succ_pos k))
    (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one L _))
    (by positivity) (by positivity)

-- Near 1 the geometric sum of length p has exactly the norm of p.
private lemma stableNorm [IsUltrametricDist L] (hp : 0 < p)
    (a : ℕ → L) (ha : Tendsto a atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ‖∑ i ∈ range p, a n ^ i‖ = ‖(p : L)‖ := by
  have ht : Tendsto (fun n => ∑ i ∈ range p, a n ^ i) atTop (𝓝 (p : L)) := by
    have h : Tendsto (fun n => ∑ i ∈ range p, a n ^ i) atTop
        (𝓝 (∑ i ∈ range p, (1 : L) ^ i)) :=
      tendsto_finsetSum (f := fun i n => a n ^ i) (range p) fun i _ => ha.pow i
    simpa using h
  have hpos : 0 < dist (p : L) 0 := dist_pos.mpr (Nat.cast_ne_zero.mpr hp.ne')
  filter_upwards [Metric.tendsto_nhds.mp ht _ hpos] with n hn
  have he := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hn.ne
  rw [max_eq_right hn.le] at he
  simpa only [dist_zero_right] using he

private lemma quotientNotZero [IsUltrametricDist L] (hp : 0 < p) (hs : ‖(p : L)‖ < 1)
    (w : L) (hw : ∀ n : ℕ, w ^ (p ^ n) ≠ 1)
    (ht : Tendsto (fun n : ℕ => (w ^ (p ^ n) - 1) / ((p ^ n : ℕ) : L)) atTop (𝓝 0)) :
    False := by
  let a (n : ℕ) := w ^ (p ^ n)
  let b (n : ℕ) := (a n - 1) / ((p ^ n : ℕ) : L)
  have hn (n : ℕ) : ((p ^ n : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp n).ne'
  have hb : Tendsto b atTop (𝓝 0) := ht
  have ha : Tendsto a atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ => ((p ^ n : ℕ) : L)) atTop (𝓝 0) := by
      simpa only [Nat.cast_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
    have h := (hb.mul hc).add_const 1
    rw [zero_mul, zero_add] at h
    exact h.congr' (Eventually.of_forall fun n => by
      dsimp only [b]
      rw [div_mul_cancel₀ _ (hn n), sub_add_cancel])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (stableNorm hp a ha)
  have hstep (n : ℕ) (h : N ≤ n) : ‖b (n + 1)‖ = ‖b n‖ := by
    have he : a (n + 1) = a n ^ p := by
      dsimp only [a]
      rw [pow_succ p, pow_mul]
    have hp' : ‖(p : L)‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')
    dsimp only [b]
    rw [he, ← geom_sum_mul, norm_div, norm_mul, hN n h, pow_succ p, Nat.cast_mul,
      norm_mul, mul_comm ‖(p : L)‖, mul_div_mul_right _ _ hp', norm_div]
  have hconst : ∀ n ≥ N, ‖b n‖ = ‖b N‖ := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (hstep n h).trans ih
  have hz : ‖b N‖ = ‖(0 : L)‖ :=
    tendsto_nhds_unique (tendsto_atTop_of_eventually_const (u := fun n => ‖b n‖) hconst) hb.norm
  rw [norm_zero, norm_eq_zero] at hz
  exact div_ne_zero (sub_ne_zero.mpr (hw N)) (hn N) hz

end Limits

section Places

private lemma placeExists (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    Nonempty (PlaceAbove K p) := by
  have h : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime h.ne_zero).mpr h).isMaximal (by simpa using h.ne_zero)
  obtain ⟨I, hI, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  have hm : (p : 𝓞 K) ∈ I := by
    have ha : (p : ℤ) ∈ I.comap (algebraMap ℤ (𝓞 K)) := by
      rw [he]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ I at ha
    simpa using ha
  have hn : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm
    exact Nat.cast_ne_zero.mpr hp.ne_zero hm
  exact ⟨⟨⟨I, hI.isPrime, hn⟩, hm⟩⟩

variable {K : Type} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 K))

private lemma residueZero (x : v.adicCompletionIntegers K) :
    IsLocalRing.residue _ x = 0 ↔ ‖(x : v.adicCompletion K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valued.toNormedField.norm_lt_one_iff]
  exact Valuation.mem_maximalIdeal_iff (K := v.adicCompletion K) (v := Valued.v) (a := x)

private lemma valuationMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

-- Approximate an integral local element first by a field element, then by an integer.
private lemma approximateInteger (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, ‖(algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) -
      (x : v.adicCompletion K)‖ < 1 := by
  let f := algebraMap K (v.adicCompletion K)
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap K).exists_dist_lt (x : v.adicCompletion K)
    (show (0 : ℝ) < 1 from zero_lt_one)
  rw [dist_comm, dist_eq_norm] at hy
  have hx : ‖(x : v.adicCompletion K)‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr x.property
  have hy' : ‖f y‖ ≤ 1 := by
    calc
      ‖f y‖ = ‖(f y - ↑x) + ↑x‖ := by rw [sub_add_cancel]
      _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hx)
  have hyv : v.valuation K y ≤ 1 := by
    rw [← valuationMap v, ← Valued.toNormedField.norm_le_one_iff]
    exact hy'
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hyv 1
  have ha' : ‖f (algebraMap (𝓞 K) K a) - f y‖ < 1 := by
    rw [← map_sub, Valued.toNormedField.norm_lt_one_iff]
    rw [show Valued.v (f (algebraMap (𝓞 K) K a - y)) = _ from
      valuationMap v (algebraMap (𝓞 K) K a - y)]
    exact ha
  refine ⟨a, ?_⟩
  change ‖f (algebraMap (𝓞 K) K a) - ↑x‖ < 1
  rw [← sub_add_sub_cancel _ (f y) (x : v.adicCompletion K)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' hy)

private lemma finiteResidue :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let R := v.adicCompletionIntegers K
  let f := (IsLocalRing.residue R).comp (algebraMap (𝓞 K) R)
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective t
    obtain ⟨a, ha⟩ := approximateInteger v x
    refine ⟨a, sub_eq_zero.mp ?_⟩
    change IsLocalRing.residue R (algebraMap (𝓞 K) R a) - IsLocalRing.residue R x = 0
    rw [← map_sub]
    exact (residueZero v _).mpr ha
  have hk : RingHom.ker f = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R (algebraMap (𝓞 K) R a) = 0 ↔ _
    rw [residueZero]
    exact FinitePlace.norm_lt_one_iff_mem K v a
  have : Finite (𝓞 K ⧸ RingHom.ker f) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by rw [hk]; exact v.ne_bot)
  exact Finite.of_surjective _ (RingHom.quotientKerEquivOfSurjective hf).surjective

private lemma principalPower (u : (𝓞 K)ˣ) :
    let q := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    1 < q ∧ ‖algebraMap K (v.adicCompletion K) ((u : 𝓞 K) : K) ^ (q - 1) - 1‖ < 1 := by
  let R := v.adicCompletionIntegers K
  let F := IsLocalRing.ResidueField R
  have : Finite F := finiteResidue v
  let _ : Fintype F := Fintype.ofFinite F
  let y : R := algebraMap (𝓞 K) R (u : 𝓞 K)
  have hy : IsUnit y := u.isUnit.map (algebraMap (𝓞 K) R)
  have hy' := (IsLocalRing.residue_ne_zero_iff_isUnit y).mpr hy
  have he : IsLocalRing.residue R (y ^ (Nat.card F - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ hy', sub_self]
  refine ⟨?_, (residueZero v (y ^ (Nat.card F - 1) - 1)).mp he⟩
  change 1 < Nat.card F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma unitNorm {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (d : ℕ) (hd : ¬ p ∣ d) : ‖(d : v.adicCompletion K)‖ = 1 := by
  have hc : IsCoprime (p : 𝓞 K) (d : 𝓞 K) := (hp.coprime_iff_not_dvd.mpr hd).cast
  have hn : (d : 𝓞 K) ∉ v.asIdeal := by
    intro h
    obtain ⟨a, b, hab⟩ := hc
    apply v.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← hab]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hv) (v.asIdeal.mul_mem_left b h)
  simpa only [map_natCast] using (FinitePlace.norm_eq_one_iff_notMem K v _).mpr hn

private lemma nonzeroLog {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (u : (𝓞 K)ˣ) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0) : localLog v u ≠ 0 := by
  let L := v.adicCompletion K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hs : ‖(p : L)‖ < 1 := by
    simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem K v _).mpr hv
  let m := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) - 1
  let x := algebraMap K L ((u : 𝓞 K) : K)
  let w := x ^ m
  obtain ⟨hq, hz⟩ := principalPower v u
  have hm : 0 < m := Nat.sub_pos_of_lt hq
  have hw (n : ℕ) : w ^ (p ^ n) ≠ 1 := by
    intro he
    have ht : u ^ ((m * p ^ n : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      apply Units.ext
      apply (RingOfIntegers.coe_injective (K := K))
      apply (algebraMap K L).injective
      change algebraMap K L (algebraMap (𝓞 K) K ((u ^ (m * p ^ n) : (𝓞 K)ˣ) : 𝓞 K)) =
        algebraMap K L (algebraMap (𝓞 K) K 1)
      rw [Units.val_pow_eq_pow_val, map_pow, map_pow, map_one, map_one, pow_mul]
      exact he
    exact (Nat.cast_ne_zero.mpr (Nat.mul_pos hm (pow_pos hp.pos n)).ne' :
      ((m * p ^ n : ℕ) : ℤ) ≠ 0) (hu _ ht)
  intro h
  change (m : L)⁻¹ * (∑' k : ℕ, (-1 : L) ^ k * (w - 1) ^ (k + 1) /
    ((k + 1 : ℕ) : L)) = 0 at h
  have hzero := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  have ht := quotientLimit (L := L) hp hs (unitNorm v hp hv) (w - 1) hz
  rw [sub_add_cancel, hzero] at ht
  exact quotientNotZero hp.pos hs w hw ht

end Places

end LeopoldtSingleUnit

theorem OMA.solution : OMA.R_wp_leopoldt_s_conjecture_R1_H2_R1.H1 := by
  intro K _ _ _ _ p hp u hu
  obtain ⟨v⟩ := LeopoldtSingleUnit.placeExists K hp.out
  exact ⟨v, LeopoldtSingleUnit.nonzeroLog v.val hp.out v.property u hu⟩
