import OMAStatements.S_mo_275026_c2

open MeasureTheory Filter Topology

namespace OMA_mo_275026_c2_aux

open OMA.S_mo_275026_c2

noncomputable def sampleDens (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 2 * x else 0

lemma sampleMeasure_eq_setLIntegral (s : Set ℝ) (hs : MeasurableSet s) :
    sampleMeasure s = ∫⁻ x in s, ENNReal.ofReal (sampleDens x) ∂volume := by
  unfold sampleMeasure sampleDens
  exact withDensity_apply _ hs

lemma sampleMeasure_Icc_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    sampleMeasure (Set.Icc a b) = ENNReal.ofReal (b ^ 2 - a ^ 2) := by
  rw [sampleMeasure_eq_setLIntegral _ measurableSet_Icc]
  have heq : ∀ x ∈ Set.Icc a b, ENNReal.ofReal (sampleDens x) = ENNReal.ofReal (2 * x) := by
    intro x hx
    unfold sampleDens
    rw [if_pos ⟨ha.trans hx.1, hx.2.trans hb⟩]
  rw [setLIntegral_congr_fun measurableSet_Icc heq]
  have h1 : ∫⁻ x in Set.Icc a b, ENNReal.ofReal (2 * x) ∂volume =
      ENNReal.ofReal (∫ x in Set.Icc a b, (2 * x : ℝ) ∂volume) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
    · exact Filter.eventually_of_mem (ae_restrict_mem measurableSet_Icc) fun x hx => mul_nonneg zero_le_two (ha.trans hx.1)
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

lemma sampleMeasure_Iic_eq {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    sampleMeasure (Set.Iic a) = ENNReal.ofReal (a ^ 2) := by
  have hsplit : Set.Iic a = Set.Iio 0 ∪ Set.Icc 0 a := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro hx
      by_cases h0 : x < 0
      · exact Or.inl h0
      · exact Or.inr ⟨le_of_not_gt h0, hx⟩
    · rintro (h0 | ⟨_, h1⟩)
      · linarith [ha.1]
      · exact h1
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 a) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt_of_ge hx2.1 hx1
  rw [hsplit, measure_union hdisj measurableSet_Icc]
  have hzero : sampleMeasure (Set.Iio 0) = 0 := by
    rw [sampleMeasure_eq_setLIntegral _ measurableSet_Iio]
    have : ∀ x ∈ Set.Iio (0 : ℝ), ENNReal.ofReal (sampleDens x) = 0 := by
      intro x hx; unfold sampleDens; rw [if_neg (fun h => not_lt_of_ge h.1 hx)]; simp
    rw [setLIntegral_congr_fun measurableSet_Iio this]; simp
  rw [hzero, zero_add, sampleMeasure_Icc_sub le_rfl ha.1 ha.2]
  simp

lemma sampleMeasure_isProb : IsProbabilityMeasure sampleMeasure := by
  refine ⟨?_⟩
  have hsplit : (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]
    exact le_or_gt x 1
  have hdisj : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioi 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt_of_ge (Set.mem_Iic.mp hx1) (Set.mem_Ioi.mp hx2)
  rw [hsplit, measure_union hdisj measurableSet_Ioi, sampleMeasure_Iic_eq ⟨zero_le_one, le_rfl⟩]
  have hzero : sampleMeasure (Set.Ioi 1) = 0 := by
    rw [sampleMeasure_eq_setLIntegral _ measurableSet_Ioi]
    have : ∀ x ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (sampleDens x) = 0 := by
      intro x hx; unfold sampleDens; rw [if_neg (fun h => not_lt_of_ge h.2 hx)]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioi this]; simp
  rw [hzero]; simp

lemma sampleMeasure_noAtoms : NullSingletonClass sampleMeasure := by
  refine ⟨fun a => ?_⟩
  rw [sampleMeasure_eq_setLIntegral _ (measurableSet_singleton a)]
  simp

lemma sampleMeasure_score_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    sampleMeasure {x | score x ≤ θ} = ENNReal.ofReal (2 * Real.sqrt θ) := by
  have hu0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hu1 : Real.sqrt θ ≤ 1 / 2 := by
    have : Real.sqrt θ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hθ.2
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hset : {x : ℝ | score x ≤ θ} = Set.Icc (1 / 2 - Real.sqrt θ) (1 / 2 + Real.sqrt θ) := by
    ext x
    simp only [Set.mem_ofPred_eq, score, Set.mem_Icc]
    constructor
    · intro hx
      have hsq : |x - 1 / 2| ≤ Real.sqrt θ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx
      rw [abs_le] at hsq; constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have hsq : |x - 1 / 2| ≤ Real.sqrt θ := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (x - 1 / 2) ^ 2 = |x - 1 / 2| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt θ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsq 2
        _ = θ := Real.sq_sqrt hθ.1
  rw [hset, sampleMeasure_Icc_sub (by linarith) (by linarith) (by linarith)]
  congr 1; ring

lemma score_measurable : Measurable score := by
  unfold score; fun_prop

lemma map_score_isProb : IsProbabilityMeasure (sampleMeasure.map score) := by
  have := sampleMeasure_isProb
  exact Measure.isProbabilityMeasure_map score_measurable.aemeasurable

lemma map_score_noAtoms : NullSingletonClass (sampleMeasure.map score) := by
  have := sampleMeasure_noAtoms
  refine ⟨fun u => ?_⟩
  rw [Measure.map_apply score_measurable (measurableSet_singleton u)]
  by_cases hu : u < 0
  · have : score ⁻¹' {u} = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, score]
      intro h; nlinarith [sq_nonneg (x - 1 / 2)]
    simp [this]
  · push Not at hu
    have hsub : score ⁻¹' {u} ⊆ ({1 / 2 + Real.sqrt u} : Set ℝ) ∪ {1 / 2 - Real.sqrt u} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, score] at hx
      have hsq : (x - 1 / 2) ^ 2 = (Real.sqrt u) ^ 2 := by rw [hx, Real.sq_sqrt hu]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl (Set.mem_singleton_iff.mpr (by linarith))
      · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))

lemma successPoly_eq_binomialForm (m : ℕ) (q : ℝ) :
    successPoly m q = binomialForm m q := by
  unfold successPoly binomialForm
  have hpoly : ∀ x : ℝ,
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1) =
      (1 - q) * ∑ j ∈ Finset.range m, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_eq_single 1]
        · simp only [Nat.choose_one_right, pow_one, Nat.sub_self, pow_zero, mul_one,
            Nat.add_sub_cancel, mul_zero, add_zero]
          have : ∑ j ∈ Finset.range (m + 1), q ^ j * q ^ (m - j) =
              ∑ _j ∈ Finset.range (m + 1), q ^ m := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        · intro k hk hk1
          have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [zero_pow (by omega : k - 1 ≠ 0)]
        · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)).elim
    · have hmul : x * ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1) =
          x * ((1 - q) * ∑ j ∈ Finset.range m, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j)) := by
        have hlhs : x * ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1) =
            (q + (1 - q) * x) ^ m - q ^ m := by
          rw [Finset.mul_sum]
          have hterm : ∀ k ∈ Finset.Icc 1 m,
              x * ((Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1)) =
              ((1 - q) * x) ^ k * q ^ (m - k) * (Nat.choose m k : ℝ) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [mul_pow]
            have : x * x ^ (k - 1) = x ^ k := by
              conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            calc x * ((Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1))
                = (1 - q) ^ k * (x * x ^ (k - 1)) * q ^ (m - k) * (Nat.choose m k : ℝ) := by ring
              _ = (1 - q) ^ k * x ^ k * q ^ (m - k) * (Nat.choose m k : ℝ) := by rw [this]
          rw [Finset.sum_congr rfl hterm, add_comm q ((1 - q) * x), add_pow]
          have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hr, Finset.sum_insert (by simp)]
          simp
        have hrhs : x * ((1 - q) * ∑ j ∈ Finset.range m, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j)) =
            (q + (1 - q) * x) ^ m - q ^ m := by
          have hg := geom_sum₂_mul (q + (1 - q) * x) q m
          have hsub : (q + (1 - q) * x) - q = (1 - q) * x := by ring
          rw [hsub] at hg
          rw [← hg, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlhs, hrhs]
      exact mul_left_cancel₀ hx hmul
  have hint_eq : ∫ x in (0 : ℝ)..1,
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1) =
      ∫ x in (0 : ℝ)..1,
        (1 - q) * ∑ j ∈ Finset.range m, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j) :=
    intervalIntegral.integral_congr fun x _ => hpoly x
  have hlhs_int : ∫ x in (0 : ℝ)..1,
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1) =
      ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) / (k : ℝ) := by
    rw [intervalIntegral.integral_finsetSum (f := fun k x => (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) * x ^ (k - 1)) fun k _ => (continuous_const.mul (continuous_pow (k - 1))).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hkn : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel hk1
    rw [hkn, one_pow, zero_pow (by omega : k ≠ 0), sub_zero]
    rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast hkn]
    ring
  have hrhs_int : ∫ x in (0 : ℝ)..1,
      (1 - q) * ∑ j ∈ Finset.range m, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j) =
      ∑ r ∈ Finset.Icc 1 m, (q ^ (m - r) - q ^ m) / (r : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (f := fun j x => (q + (1 - q) * x) ^ j * q ^ (m - 1 - j)) fun j _ =>
          (((continuous_const.add (continuous_const.mul continuous_id)).pow j).mul continuous_const).intervalIntegrable 0 1,
        Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range m,
        (1 - q) * ∫ x in (0 : ℝ)..1, (q + (1 - q) * x) ^ j * q ^ (m - 1 - j) =
        (q ^ (m - (j + 1)) - q ^ m) / ((j + 1 : ℕ) : ℝ) := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_mul_const]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => (q + (1 - q) * x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
            ((1 - q) * (q + (1 - q) * x) ^ j) x := by
        intro x _
        have h1 : HasDerivAt (fun x : ℝ => q + (1 - q) * x) (1 - q) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - q)).const_add q
        have h2 := (h1.pow (j + 1)).div_const ((j + 1 : ℕ) : ℝ)
        refine h2.congr_deriv ?_
        have hjp : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; field_simp [hjp]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow j)).intervalIntegrable 0 1)
      have h1 : (1 - q) * (∫ x in (0 : ℝ)..1, (q + (1 - q) * x) ^ j) =
          (1 - q ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
        rw [← intervalIntegral.integral_const_mul, hftc]
        simp only [mul_one, add_sub_cancel, one_pow, mul_zero, add_zero]
        ring
      calc (1 - q) * ((∫ x in (0 : ℝ)..1, (q + (1 - q) * x) ^ j) * q ^ (m - 1 - j))
          = ((1 - q) * (∫ x in (0 : ℝ)..1, (q + (1 - q) * x) ^ j)) * q ^ (m - 1 - j) := by ring
        _ = (1 - q ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) * q ^ (m - 1 - j) := by rw [h1]
        _ = (q ^ (m - (j + 1)) - q ^ m) / ((j + 1 : ℕ) : ℝ) := by
            have hsub : m - 1 - j = m - (j + 1) := by omega
            have hpow : q ^ (j + 1) * q ^ (m - (j + 1)) = q ^ m := by
              rw [← pow_add, show (j + 1) + (m - (j + 1)) = m by omega]
            rw [hsub, div_mul_eq_mul_div, sub_mul, one_mul, hpow]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro r hr; have := Finset.mem_Icc.mp hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  linarith

lemma measure_pair_eq_zero {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {i j : Fin m} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin m => ν) {u : Fin m → ℝ | u i = u j} = 0 := by
  let μ := Measure.pi (fun _ : Fin m => ν)
  let p : Fin m → Prop := fun k => k = i ∨ k = j
  let : DecidablePred p := Classical.decPred p
  let e2 : Fin 2 ≃ {k : Fin m // p k} :=
    { toFun := fun b => if b = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun k => if k.1 = i then 0 else 1
      left_inv := fun b => by fin_cases b <;> simp [hij.symm]
      right_inv := fun k => by
        rcases k.2 with h | h
        · ext; simp [h]
        · ext; simp [h, hij.symm] }
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) p) μ
      ((Measure.pi fun _ : {k : Fin m // p k} => ν).prod
       (Measure.pi fun _ : {k : Fin m // ¬p k} => ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => ν) p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {k : Fin m // p k} => ν).prod
       (Measure.pi fun _ : {k : Fin m // ¬p k} => ν))
      (Measure.pi fun _ : {k : Fin m // p k} => ν) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin m // p k} => ℝ) e2).symm
      (Measure.pi fun _ : {k : Fin m // p k} => ν)
      (Measure.pi fun _ : Fin 2 => ν) :=
    (measurePreserving_piCongrLeft (fun _ : {k : Fin m // p k} => ν) e2).symm
  have h3 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      (Measure.pi fun _ : Fin 2 => ν) (ν.prod ν) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => ν)
  have hmp : MeasurePreserving (fun u : Fin m → ℝ => (u i, u j)) μ (ν.prod ν) := by
    have hcomp := ((h3.comp h2).comp hfst).comp h1
    convert hcomp using 1
    funext u
    apply Prod.ext
    · change u i = (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin m // p k} => ℝ) e2).symm (fun k => u k.1) 0
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, e2]
    · change u j = (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin m // p k} => ℝ) e2).symm (fun k => u k.1) 1
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, e2]
  have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {u : Fin m → ℝ | u i = u j} = (fun u => (u i, u j)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := rfl
  rw [hpre, hmp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
  have : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
    rw [hset, measure_singleton]
  simp_all

lemma measure_rawThresholdWins (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (θ : ℝ) :
    (Measure.pi fun _ : Fin m => ν) {u | rawThresholdWins m θ u} =
      ENNReal.ofReal (successPoly m (ν (Set.Iio θ)).toReal) := by
  let μ := Measure.pi (fun _ : Fin m => ν)
  let q : ℝ := (ν (Set.Iio θ)).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hlt_top : ν (Set.Iio θ) ≠ ⊤ := measure_ne_top _ _
  have hq_eq : ν (Set.Iio θ) = ENNReal.ofReal q := (ENNReal.ofReal_toReal hlt_top).symm
  have hq1 : q ≤ 1 := by
    have : ν (Set.Iio θ) ≤ 1 := prob_le_one
    rw [hq_eq, ← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
  have hci_eq : ν (Set.Ici θ) = ENNReal.ofReal (1 - q) := by
    have hc : Set.Ici θ = (Set.Iio θ)ᶜ := by ext x; simp
    rw [hc, prob_compl_eq_one_sub measurableSet_Iio, hq_eq, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hq0]
  let E : Finset (Fin m) → Set (Fin m → ℝ) := fun S => {u | ∀ j : Fin m, j ∈ S ↔ θ ≤ u j}
  let W : Finset (Fin m) → Fin m → Set (Fin m → ℝ) := fun S i => E S ∩ {u | ∀ j ∈ S, u j ≤ u i}
  have hE_meas : ∀ S, MeasurableSet (E S) := fun S => by
    have : E S = ⋂ j : Fin m, (fun u : Fin m → ℝ => u j) ⁻¹' (if j ∈ S then Set.Ici θ else Set.Iio θ) := by
      ext u; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun j => ?_
      by_cases hj : j ∈ S <;> simp [hj]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    exact (measurable_pi_apply j) (by split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iio])
  have hW_meas : ∀ S i, MeasurableSet (W S i) := fun S i => by
    refine (hE_meas S).inter ?_
    have : {u : Fin m → ℝ | ∀ j ∈ S, u j ≤ u i} = ⋂ j ∈ S, {u | u j ≤ u i} := by ext u; simp
    rw [this]
    exact MeasurableSet.biInter S.countable_toSet fun j _ =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have hE_val : ∀ S : Finset (Fin m),
      μ (E S) = ENNReal.ofReal ((1 - q) ^ S.card * q ^ (m - S.card)) := by
    intro S
    have hbox : E S = Set.univ.pi fun j : Fin m => if j ∈ S then Set.Ici θ else Set.Iio θ := by
      ext u; simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      refine forall_congr' fun j => ?_
      by_cases hj : j ∈ S <;> simp [hj]
    rw [hbox, Measure.pi_pi]
    have hprod : ∏ j : Fin m, ν (if j ∈ S then Set.Ici θ else Set.Iio θ) =
        (∏ _j ∈ S, ENNReal.ofReal (1 - q)) * (∏ _j ∈ Sᶜ, ENNReal.ofReal q) := by
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => by simp [hj, hci_eq]
      · refine Finset.prod_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj, hq_eq]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hq0,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
  have hW_swap : ∀ (S : Finset (Fin m)) {i₁ i₂ : Fin m}, i₁ ∈ S → i₂ ∈ S →
      μ (W S i₁) = μ (W S i₂) := by
    intro S i₁ i₂ h1 h2
    let σ := Equiv.swap i₁ i₂
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ) μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin m => ν) σ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ) ⁻¹' W S i₁ = W S i₂ := by
      ext u
      simp only [Set.mem_preimage, W, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hmem_σ : ∀ j : Fin m, σ j ∈ S ↔ j ∈ S := by
        intro j
        by_cases hj1 : j = i₁
        · subst hj1; simp [σ, h1, h2]
        · by_cases hj2 : j = i₂
          · subst hj2; simp [σ, h1, h2]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have happly : ∀ j : Fin m, (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ u) (σ j) = u j :=
        fun j => by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
      constructor
      · rintro ⟨hE, hmax⟩
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · rw [← happly j, ← hE (σ j), hmem_σ j]
        · have := hmax (σ j) ((hmem_σ j).mpr hj)
          have hσ1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ u) i₁ = u i₂ := by
            have := happly i₂; simpa [σ] using this
          rw [happly j, hσ1] at this; exact this
      · rintro ⟨hE, hmax⟩
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · have hσk := happly (σ k)
          rw [Equiv.swap_apply_self] at hσk
          rw [hσk, ← hE (σ k), hmem_σ k]
        · have hσk := happly (σ k)
          rw [Equiv.swap_apply_self] at hσk
          have hσ1 := happly i₂
          have hi1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ u) i₁ = u i₂ := by
            simpa [σ] using hσ1
          rw [hσk, hi1]
          exact hmax (σ k) ((hmem_σ k).mpr hk)
    rw [← hpre, hmp.measure_preimage (hW_meas S i₁).nullMeasurableSet]
  have hW_val : ∀ (S : Finset (Fin m)) (hS : S.Nonempty),
      μ (W S (S.min' hS)) = ENNReal.ofReal ((1 - q) ^ S.card * q ^ (m - S.card) / (S.card : ℝ)) := by
    intro S hS
    have hcover : E S = ⋃ i ∈ S, W S i := by
      ext u; simp only [W, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hu
        obtain ⟨i, hi, himax⟩ := Finset.exists_max_image S u hS
        exact ⟨i, hi, hu, himax⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hae_disj : Set.Pairwise (S : Set (Fin m)) (fun i j => μ (W S i ∩ W S j) = 0) := by
      intro i hi j hj hij
      refine measure_mono_null ?_ (measure_pair_eq_zero ν hij)
      intro u ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact le_antisymm (h2 i hi) (h1 j hj)
    have hsum_eq : μ (E S) = ∑ i ∈ S, μ (W S i) := by
      rw [hcover]
      exact measure_biUnion_finset₀ (by
        intro i hi j hj hij; exact hae_disj hi hj hij) (fun i _ => (hW_meas S i).nullMeasurableSet)
    have hmul : (S.card : ENNReal) * μ (W S (S.min' hS)) = μ (E S) := by
      rw [hsum_eq, Finset.sum_congr rfl fun i hi => hW_swap S hi (Finset.min'_mem S hS),
          Finset.sum_const, nsmul_eq_mul]
    rw [hE_val S] at hmul
    have hc_pos : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hc_ne0 : (S.card : ENNReal) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    have hc_net : (S.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hrhs : (S.card : ENNReal) * ENNReal.ofReal ((1 - q) ^ S.card * q ^ (m - S.card) / (S.card : ℝ)) =
        ENNReal.ofReal ((1 - q) ^ S.card * q ^ (m - S.card)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
    exact (ENNReal.mul_right_inj hc_ne0 hc_net).mp (hmul.trans hrhs.symm)
  let nonemptySubs : Finset (Finset (Fin m)) := Finset.univ.filter fun S => S.Nonempty
  have hpart : {u : Fin m → ℝ | rawThresholdWins m θ u} =
      ⋃ S ∈ nonemptySubs, if hS : S.Nonempty then W S (S.min' hS) else ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, rawThresholdWins, Set.mem_iUnion, nonemptySubs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hlt, hge, hmax⟩
      let S : Finset (Fin m) := Finset.univ.filter fun j => θ ≤ u j
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩
      have hS : S.Nonempty := ⟨i, hiS⟩
      have hmin : S.min' hS = i := by
        refine le_antisymm (Finset.min'_le S i hiS) ?_
        by_contra h
        push Not at h
        have := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        linarith [hlt (S.min' hS) h]
      refine ⟨S, hS, ?_⟩
      simp only [hS, ↓reduceDIte, hmin, W, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun j => by simp [S], fun j _ => hmax j⟩
    · rintro ⟨S, hS, hu⟩
      simp only [hS, ↓reduceDIte, W, E, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu
      refine ⟨S.min' hS, fun j hj => ?_, (hu.1 _).mp (Finset.min'_mem S hS), fun j => ?_⟩
      · by_contra hge; push Not at hge
        exact not_lt_of_ge (Finset.min'_le S j ((hu.1 j).mpr hge)) hj
      · by_cases hjS : j ∈ S
        · exact hu.2 j hjS
        · have hlt : u j < θ := lt_of_not_ge fun hge => hjS ((hu.1 j).mpr hge)
          exact hlt.le.trans ((hu.1 _).mp (Finset.min'_mem S hS))
  have hdisj : Set.Pairwise (nonemptySubs : Set (Finset (Fin m))) fun S₁ S₂ =>
      Disjoint (if h1 : S₁.Nonempty then W S₁ (S₁.min' h1) else ∅)
        (if h2 : S₂.Nonempty then W S₂ (S₂.min' h2) else ∅) := by
    intro S₁ h1 S₂ h2 hne
    have hne1 : S₁.Nonempty := (Finset.mem_filter.mp h1).2
    have hne2 : S₂.Nonempty := (Finset.mem_filter.mp h2).2
    simp only [hne1, hne2, ↓reduceDIte]
    rw [Set.disjoint_left]
    intro u hu1 hu2
    apply hne; ext j
    exact (hu1.1 j).trans (hu2.1 j).symm
  rw [hpart, measure_biUnion_finset hdisj (fun S hS => by
      have hneS : S.Nonempty := (Finset.mem_filter.mp hS).2
      simp only [hneS, ↓reduceDIte]; exact hW_meas S _)]
  have hsum_real : ∑ S ∈ nonemptySubs,
      μ (if hS : S.Nonempty then W S (S.min' hS) else ∅) =
      ENNReal.ofReal (binomialForm m q) := by
    have h1 : ∀ S ∈ nonemptySubs,
        μ (if hS : S.Nonempty then W S (S.min' hS) else ∅) =
        ENNReal.ofReal ((1 - q) ^ S.card * q ^ (m - S.card) / (S.card : ℝ)) := by
      intro S hS
      have hneS : S.Nonempty := (Finset.mem_filter.mp hS).2
      simp only [hneS, ↓reduceDIte, hW_val S hneS]
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg fun S _ =>
      div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hq0 _)) (Nat.cast_nonneg _)]
    congr 1
    unfold binomialForm
    have hfiber : nonemptySubs = (Finset.Icc 1 m).biUnion fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
      ext S
      simp only [nonemptySubs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hS; exact ⟨S.card, ⟨hS.card_pos, by simpa using S.card_le_univ⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, _⟩, hcard⟩; exact Finset.card_pos.mp (by omega)
    rw [hfiber, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (1 - q) ^ S.card * q ^ (m - S.card) / (S.card : ℝ) =
          (1 - q) ^ k * q ^ (m - k) / (k : ℝ) := fun S hS => by
        rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_fin, nsmul_eq_mul]
      ring
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hsum_real, successPoly_eq_binomialForm]

lemma measure_thresholdWins (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (Measure.pi fun _ : Fin m => sampleMeasure) {x | thresholdWins m θ x} =
      ENNReal.ofReal (successPoly m (2 * Real.sqrt θ)) := by
  have := sampleMeasure_isProb
  have := sampleMeasure_noAtoms
  have := map_score_isProb
  have := map_score_noAtoms
  let ν := sampleMeasure.map score
  have hmp : MeasurePreserving (fun (x : Fin m → ℝ) (i : Fin m) => score (x i))
      (Measure.pi fun _ : Fin m => sampleMeasure) (Measure.pi fun _ : Fin m => ν) :=
    ⟨measurable_pi_lambda _ fun i => score_measurable.comp (measurable_pi_apply i),
      (Measure.pi_map_pi fun _ => score_measurable.aemeasurable)⟩
  have hmeas : MeasurableSet {u : Fin m → ℝ | rawThresholdWins m θ u} := by
    have : {u : Fin m → ℝ | rawThresholdWins m θ u} =
        ⋃ i : Fin m, (⋂ j ∈ Finset.univ.filter (· < i), {u | u j < θ}) ∩
          {u | θ ≤ u i} ∩ (⋂ j : Fin m, {u | u j ≤ u i}) := by
      ext u; simp [rawThresholdWins, Set.mem_inter_iff, and_assoc]
    rw [this]
    refine MeasurableSet.iUnion fun i => ?_
    refine ((MeasurableSet.biInter (Finset.finite_toSet _).countable fun j _ =>
        measurableSet_lt (measurable_pi_apply j) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply i))).inter ?_
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have hpre : {x : Fin m → ℝ | thresholdWins m θ x} =
      (fun x i => score (x i)) ⁻¹' {u | rawThresholdWins m θ u} := rfl
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, measure_rawThresholdWins m ν θ]
  have hν_eq : ν (Set.Iio θ) = ENNReal.ofReal (2 * Real.sqrt θ) := by
    have hdiff : ν (Set.Iic θ) = ν (Set.Iio θ) + ν {θ} := by
      rw [← measure_union (by rw [Set.disjoint_left]; intro x hx1 hx2; simp_all)
            (measurableSet_singleton θ)]
      congr 1; ext x; simp [le_iff_lt_or_eq]
    rw [measure_singleton, add_zero] at hdiff
    rw [← hdiff, Measure.map_apply score_measurable measurableSet_Iic]
    exact sampleMeasure_score_le hθ
  rw [hν_eq, ENNReal.toReal_ofReal (by positivity)]

noncomputable def optFunc (m : ℕ) (q : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (m - 1), ((m - r : ℕ) : ℝ) / (r : ℝ) * q ^ (m - 1 - r) -
    (m : ℝ) * harmonicNum m * q ^ (m - 1)

noncomputable def decFunc (m : ℕ) (q : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (m - 1), ((m - r : ℕ) : ℝ) / (r : ℝ) * (q⁻¹) ^ r -
    (m : ℝ) * harmonicNum m

lemma hasDerivAt_successPoly (m : ℕ) (q : ℝ) :
    HasDerivAt (successPoly m) (optFunc m q) q := by
  unfold successPoly optFunc harmonicNum
  have hd : ∀ r ∈ Finset.Icc 1 m,
      HasDerivAt (fun t : ℝ => (t ^ (m - r) - t ^ m) / (r : ℝ))
        ((((m - r : ℕ) : ℝ) * q ^ (m - r - 1) - (m : ℝ) * q ^ (m - 1)) / (r : ℝ)) q := by
    intro r _
    exact ((hasDerivAt_pow (m - r) q).sub (hasDerivAt_pow m q)).div_const (r : ℝ)
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  have hsub : ∑ r ∈ Finset.Icc 1 m,
      (((m - r : ℕ) : ℝ) * q ^ (m - r - 1) - (m : ℝ) * q ^ (m - 1)) / (r : ℝ) =
      (∑ r ∈ Finset.Icc 1 m, ((m - r : ℕ) : ℝ) / (r : ℝ) * q ^ (m - r - 1)) -
      (m : ℝ) * (∑ r ∈ Finset.Icc 1 m, 1 / (r : ℝ)) * q ^ (m - 1) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsub]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_add, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun r _ => by rw [show m + 1 - r - 1 = m - r by omega]

lemma optFunc_eq_mul_decFunc {m : ℕ} {q : ℝ} (hq : q ≠ 0) :
    optFunc m q = q ^ (m - 1) * decFunc m q := by
  unfold optFunc decFunc
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ m - 1 := (Finset.mem_Icc.mp hr).2
    have hpow : q ^ (m - 1) * (q⁻¹) ^ r = q ^ (m - 1 - r) := by
      conv_lhs => rw [show m - 1 = (m - 1 - r) + r by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hq, one_pow, mul_one]
    calc ((m - r : ℕ) : ℝ) / (r : ℝ) * q ^ (m - 1 - r)
        = ((m - r : ℕ) : ℝ) / (r : ℝ) * (q ^ (m - 1) * (q⁻¹) ^ r) := by rw [hpow]
      _ = q ^ (m - 1) * (((m - r : ℕ) : ℝ) / (r : ℝ) * (q⁻¹) ^ r) := by ring
  · ring

lemma decFunc_one (m : ℕ) (hm : 1 ≤ m) : decFunc m 1 = -(m : ℝ) := by
  unfold decFunc harmonicNum
  have hterm : ∀ r ∈ Finset.Icc 1 (m - 1),
      ((m - r : ℕ) : ℝ) / (r : ℝ) * ((1 : ℝ)⁻¹) ^ r = (m : ℝ) * (1 / (r : ℝ)) - 1 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrm : r ≤ m := by have := (Finset.mem_Icc.mp hr).2; omega
    have hrne : (r : ℝ) ≠ 0 := by positivity
    rw [inv_one, one_pow, mul_one, Nat.cast_sub hrm]
    field_simp [hrne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hm_split : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hm_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hmne : (m : ℝ) ≠ 0 := by positivity
  have hcard : ((m - 1 + 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [show m - 1 + 1 - 1 = m - 1 by omega, Nat.cast_sub hm, Nat.cast_one]
  rw [hcard]
  field_simp [hmne]
  ring

lemma decFunc_strictAntiOn (m : ℕ) (hm : 2 ≤ m) : StrictAntiOn (decFunc m) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold decFunc
  refine sub_lt_sub_right ?_ _
  refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  · intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrm : r < m := by have := (Finset.mem_Icc.mp hr).2; omega
    have ha_pos : 0 < a := ha
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) (inv_anti₀ ha_pos hab.le) r) (by positivity)
  · have hc : 0 < ((m - 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
      have : 0 < m - 1 := by omega
      positivity
    rw [pow_one, pow_one]
    exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hb ha).mpr hab) hc

lemma exists_unique_opt_root (m : ℕ) (hm : 2 ≤ m) :
    ∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 ∧ isOptEquation m q := by
  have hanti := decFunc_strictAntiOn m hm
  have hpos_small : ∃ a ∈ Set.Ioo (0 : ℝ) 1, 0 < decFunc m a := by
    let C : ℝ := max 1 ((m : ℝ) * harmonicNum m + 1)
    let a : ℝ := min (1 / 2) (1 / C)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
    have ha_lt1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨a, ⟨ha_pos, ha_lt1⟩, ?_⟩
    unfold decFunc
    have h1_mem : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsum_ge : ((m - 1 : ℕ) : ℝ) / (1 : ℝ) * a⁻¹ ≤
        ∑ r ∈ Finset.Icc 1 (m - 1), ((m - r : ℕ) : ℝ) / (r : ℝ) * (a⁻¹) ^ r := by
      simpa using Finset.single_le_sum (f := fun r => ((m - r : ℕ) : ℝ) / (r : ℝ) * (a⁻¹) ^ r)
        (fun r _ => by positivity) h1_mem
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have ha_inv : C ≤ a⁻¹ := by
      have : a ≤ C⁻¹ := by dsimp only [a]; rw [← one_div]; exact min_le_right (1 / 2) (1 / C)
      calc C = (C⁻¹)⁻¹ := (inv_inv C).symm
        _ ≤ a⁻¹ := inv_anti₀ ha_pos this
    have hC_ge : (m : ℝ) * harmonicNum m + 1 ≤ C := le_max_right _ _
    have hge1 : C ≤ ((m - 1 : ℕ) : ℝ) / (1 : ℝ) * a⁻¹ := by rw [div_one]; nlinarith
    linarith
  obtain ⟨a, ha_mem, hda⟩ := hpos_small
  have hcont : ContinuousOn (decFunc m) (Set.Icc a 1) := by
    unfold decFunc
    refine ContinuousOn.sub ?_ continuousOn_const
    refine continuousOn_finsetSum _ fun r _ => continuousOn_const.mul ?_
    exact (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le ha_mem.1 hx.1).ne').pow r
  have h1_neg : decFunc m 1 < 0 := by
    rw [decFunc_one m (by omega)]
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith
  obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := intermediate_value_Icc' ha_mem.2.le hcont ⟨h1_neg.le, hda.le⟩
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le ha_mem.1 hq₀_mem.1
  have hq₀_lt1 : q₀ < 1 := lt_of_le_of_ne hq₀_mem.2 fun h => by rw [h] at hq₀_eq; linarith
  have hiff : ∀ q ∈ Set.Ioo (0 : ℝ) 1, isOptEquation m q ↔ decFunc m q = 0 := by
    intro q hq
    unfold isOptEquation
    rw [← sub_eq_zero]
    change optFunc m q = 0 ↔ decFunc m q = 0
    rw [optFunc_eq_mul_decFunc hq.1.ne', mul_eq_zero]
    simp [pow_ne_zero _ hq.1.ne']
  refine ⟨q₀, ⟨⟨hq₀_pos, hq₀_lt1⟩, (hiff q₀ ⟨hq₀_pos, hq₀_lt1⟩).mpr hq₀_eq⟩, ?_⟩
  rintro q ⟨hq_mem, hq_eq⟩
  have hdq : decFunc m q = 0 := (hiff q hq_mem).mp hq_eq
  rcases lt_trichotomy q q₀ with hlt | heq | hgt
  · linarith [hanti hq_mem.1 hq₀_pos hlt]
  · exact heq
  · linarith [hanti hq₀_pos hq_mem.1 hgt]

lemma max_iff_eq_opt_root (m : ℕ) (hm : 2 ≤ m) {q₀ : ℝ}
    (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1) (heq₀ : isOptEquation m q₀) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, successPoly m t ≤ successPoly m q) ↔ q = q₀ := by
  have hd₀ : decFunc m q₀ = 0 := by
    have : optFunc m q₀ = 0 := sub_eq_zero.mpr heq₀
    rw [optFunc_eq_mul_decFunc hq₀.1.ne', mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hq₀.1.ne')
  have hanti := decFunc_strictAntiOn m hm
  have hmono_left : StrictMonoOn (successPoly m) (Set.Icc 0 q₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 q₀)
    · exact fun x _ => (hasDerivAt_successPoly m x).continuousAt.continuousWithinAt
    · intro x hx
      have hxm : x ∈ Set.Ioo 0 q₀ := by rwa [interior_Icc] at hx
      rw [(hasDerivAt_successPoly m x).deriv, optFunc_eq_mul_decFunc hxm.1.ne']
      exact mul_pos (pow_pos hxm.1 _) (by rw [← hd₀]; exact hanti hxm.1 hq₀.1 hxm.2)
  have hanti_right : StrictAntiOn (successPoly m) (Set.Icc q₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc q₀ 1)
    · exact fun x _ => (hasDerivAt_successPoly m x).continuousAt.continuousWithinAt
    · intro x hx
      have hxm : x ∈ Set.Ioo q₀ 1 := by rwa [interior_Icc] at hx
      rw [(hasDerivAt_successPoly m x).deriv, optFunc_eq_mul_decFunc (hq₀.1.trans hxm.1).ne']
      exact mul_neg_of_pos_of_neg (pow_pos (hq₀.1.trans hxm.1) _) (by rw [← hd₀]; exact hanti hq₀.1 (hq₀.1.trans hxm.1) hxm.1)
  have hstrict_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ q₀ → successPoly m t < successPoly m q₀ := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨ht.1, hlt.le⟩ ⟨hq₀.1.le, le_rfl⟩ hlt
    · exact hanti_right ⟨le_rfl, hq₀.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
  intro q hq
  constructor
  · intro hmax
    by_contra hne
    exact not_lt_of_ge (hmax q₀ ⟨hq₀.1.le, hq₀.2.le⟩) (hstrict_max q hq hne)
  · rintro rfl t ht
    by_cases h : t = q
    · rw [h]
    · exact (hstrict_max t ht h).le

lemma sqrt_bij_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    2 * Real.sqrt θ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith [Real.sqrt_le_sqrt hθ.2]

lemma sqrt_bij_Ioo {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    2 * Real.sqrt θ ∈ Set.Ioo (0 : ℝ) 1 ↔ θ ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra h; push Not at h
      have : θ = 0 := le_antisymm h hθ.1
      simp [this] at h1
    · have : Real.sqrt θ < 1 / 2 := by linarith
      calc θ = (Real.sqrt θ) ^ 2 := (Real.sq_sqrt hθ.1).symm
        _ < (1 / 2) ^ 2 := pow_lt_pow_left₀ this (Real.sqrt_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
  · rintro ⟨h1, h2⟩
    refine ⟨by positivity, ?_⟩
    have : Real.sqrt θ < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hθ.1 h2
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

lemma theta_surj {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q ^ 2 / 4 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ 2 * Real.sqrt (q ^ 2 / 4) = q := by
  refine ⟨⟨by positivity, by nlinarith [hq.1, hq.2]⟩, ?_⟩
  rw [show q ^ 2 / 4 = (q / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hq.1])]
  ring

noncomputable def limitG (l : ℝ) : ℝ :=
  Real.exp (-l) * ∑' k : ℕ, l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ))

noncomputable def limitF (l : ℝ) : ℝ :=
  1 - ∑' k : ℕ, l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))

lemma summable_ein_term (l : ℝ) :
    Summable fun k : ℕ => l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |l| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
    ((Real.summable_pow_div_factorial |l|).comp_injective Nat.succ_injective) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ))]
  refine div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg l) _) (by positivity) ?_
  have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) by positivity]

lemma summable_limitF_term (l : ℝ) :
    Summable fun k : ℕ => l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |l| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
    ((Real.summable_pow_div_factorial |l|).comp_injective Nat.succ_injective) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))]
  refine div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg l) _) (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have h2 : (Nat.factorial (k + 1) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) by positivity]

lemma limitF_eq_diff {l : ℝ} (hl : 0 < l) :
    limitF l = (Real.exp l - 1) / l -
      ∑' k : ℕ, l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
  have hexp_s : HasSum (fun k : ℕ => l ^ k / (Nat.factorial k : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
  have hexp_tail : HasSum (fun k : ℕ => l ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) (Real.exp l - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp_s
  have hdiv_s : HasSum (fun k : ℕ => l ^ k / (Nat.factorial (k + 1) : ℝ)) ((Real.exp l - 1) / l) :=
    (hexp_tail.div_const l).congr_fun fun k => by rw [pow_succ]; field_simp [hl.ne']
  have hdiv_tail : HasSum (fun k : ℕ => l ^ (k + 1) / (Nat.factorial (k + 2) : ℝ))
      ((Real.exp l - 1) / l - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hdiv_s
  have hsub := hdiv_tail.sub (summable_ein_term l).hasSum
  have hterm : ∀ k : ℕ,
      l ^ (k + 1) / (Nat.factorial (k + 2) : ℝ) -
        l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) =
      -(l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))) := by
    intro k
    have hf : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
    rw [hf]; field_simp [h1, h2, h3]; push_cast; ring
  have hneg := (summable_limitF_term l).hasSum.neg.congr_fun fun k => hterm k
  have heq := hsub.unique (hneg.congr_fun fun _ => rfl)
  unfold limitF; linarith

lemma limitF_strictAntiOn : StrictAntiOn limitF (Set.Ici 0) := by
  intro a ha b hb hab
  unfold limitF
  refine sub_lt_sub_left ?_ 1
  refine (summable_limitF_term a).tsum_lt_tsum (i := 0) ?_ ?_ (summable_limitF_term b)
  · intro k; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab.le (k + 1)) (by positivity)
  · simp only [zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_lt_div_of_pos_right hab (by norm_num)

lemma limitF_continuousOn : ContinuousOn limitF (Set.Ici 0) := by
  intro l hl
  have hR : l ∈ Set.Icc (0 : ℝ) (l + 1) := ⟨hl, by linarith⟩
  have hunif : ContinuousOn
      (fun x : ℝ => ∑' k : ℕ, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)))
      (Set.Icc 0 (l + 1)) := by
    refine continuousOn_tsum (u := fun k : ℕ => (l + 1) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (fun k => (continuous_pow (k + 1) |>.div_const _).continuousOn)
      ((Real.summable_pow_div_factorial (l + 1)).comp_injective Nat.succ_injective)
      fun k x hx => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hx.1,
        abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))]
    refine div_le_div₀ (pow_nonneg (by linarith [hR.1]) _) (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity) ?_
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : (Nat.factorial (k + 1) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) by positivity]
  exact ((continuousOn_const.sub hunif).continuousWithinAt hR).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith : l < l + 1)))
      fun x hx => ⟨hx.1, hx.2.le⟩)

lemma exists_unique_lamStar : ∃! l : ℝ, 0 < l ∧ limitF l = 0 := by
  have hf1 : 0 < limitF 1 := by
    unfold limitF
    have hle : ∑' k : ℕ, (1 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) ≤
        Real.exp 1 - 2 := by
      have hexp : HasSum (fun k : ℕ => (1 : ℝ) ^ k / (Nat.factorial k : ℝ)) (Real.exp 1) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
      have h := ((hasSum_nat_add_iff' 2).mpr hexp).tsum_eq
      simp [Finset.sum_range_succ, Nat.factorial] at h
      calc ∑' k : ℕ, (1 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))
          ≤ ∑' k : ℕ, (1 : ℝ) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) :=
            (summable_limitF_term 1).tsum_le_tsum (fun k => by
              simp only [one_pow]
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) by positivity])
              ((Real.summable_pow_div_factorial 1).comp_injective fun _ _ h => by omega)
        _ = ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + 2) : ℝ) := tsum_congr fun k => by rw [one_pow]
        _ = Real.exp 1 - 2 := by
          have heq : ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + 2) : ℝ) =
              ∑' b : ℕ, ((b.factorial : ℝ))⁻¹ * ((b : ℝ) + 1)⁻¹ * ((b : ℝ) + 1 + 1)⁻¹ :=
            tsum_congr fun k => by
              rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
              push_cast
              field_simp
          linarith [h, heq]
    linarith [Real.exp_one_lt_d9]
  have hf2 : limitF 2 < 0 := by
    unfold limitF
    have hge : (4 : ℝ) / 3 ≤ ∑' k : ℕ, (2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) :=
      calc (4 : ℝ) / 3 = ∑ k ∈ Finset.range 2, (2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
        _ ≤ _ := (summable_limitF_term 2).sum_le_tsum (Finset.range 2) fun k _ => by positivity
    linarith
  have hcont : ContinuousOn limitF (Set.Icc 1 2) :=
    limitF_continuousOn.mono fun x hx => show 0 ≤ x by linarith [hx.1]
  obtain ⟨ls, hls_mem, hls_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨hf2.le, hf1.le⟩
  have hls_pos : 0 < ls := lt_of_lt_of_le zero_lt_one hls_mem.1
  refine ⟨ls, ⟨hls_pos, hls_eq⟩, ?_⟩
  rintro l ⟨hl_pos, hl_eq⟩
  rcases lt_trichotomy l ls with hlt | heq | hgt
  · have := limitF_strictAntiOn hl_pos.le hls_pos.le hlt; linarith
  · exact heq
  · have := limitF_strictAntiOn hls_pos.le hl_pos.le hgt; linarith

lemma limitG_unique_max {ls : ℝ} (hls_pos : 0 < ls) (hls_eq : limitF ls = 0) :
    (∀ l : ℝ, 0 ≤ l → l ≠ ls → limitG l < limitG ls) ∧
    limitG ls = (1 - Real.exp (-ls)) / ls ∧
    ls ∈ Set.Ioo (1 : ℝ) 2 ∧
    1 / 2 < limitG ls := by
  have hderiv : ∀ l : ℝ, 0 < l → HasDerivAt limitG (Real.exp (-l) * limitF l) l := by
    intro l hl
    let s : ℝ → ℝ := fun x => ∑' k : ℕ, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ))
    have hs_deriv : HasDerivAt s ((Real.exp l - 1) / l) l := by
      let R : ℝ := l + 1
      have hterm_d : ∀ (k : ℕ) (x : ℝ),
          HasDerivAt (fun y : ℝ => y ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)))
            (x ^ k / (Nat.factorial (k + 1) : ℝ)) x := by
        intro k x
        refine ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv ?_
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h1, h2]
      have hu_sum : Summable fun k : ℕ => R ^ k / (Nat.factorial (k + 1) : ℝ) :=
        (Real.summable_pow_div_factorial R).of_nonneg_of_le (fun _ => by positivity) fun k =>
          div_le_div_of_nonneg_left (pow_nonneg (by positivity) _) (by positivity)
            (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
      have hball : HasDerivAt s (∑' k : ℕ, l ^ k / (Nat.factorial (k + 1) : ℝ)) l := by
        refine hasDerivAt_tsum_of_isPreconnected
          (g := fun k x => x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)))
          (g' := fun k x => x ^ k / (Nat.factorial (k + 1) : ℝ))
          (u := fun k => R ^ k / (Nat.factorial (k + 1) : ℝ))
          (t := Metric.ball 0 R) (y₀ := 0)
          hu_sum Metric.isOpen_ball (convex_ball 0 R).isPreconnected
          (fun k x _ => hterm_d k x)
          (fun k x hx => by
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ))]
            have hxr : |x| ≤ R := by
              rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx; exact hx.le
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hxr k) (by positivity))
          (Metric.mem_ball_self (by positivity : 0 < R))
          (summable_ein_term 0)
          (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hl]; linarith)
      have hsum_val : ∑' k : ℕ, l ^ k / (Nat.factorial (k + 1) : ℝ) = (Real.exp l - 1) / l := by
        have hexp : HasSum (fun k : ℕ => l ^ k / (Nat.factorial k : ℝ)) (Real.exp l) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
        have htail : HasSum (fun k : ℕ => l ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) (Real.exp l - 1) := by
          simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
        exact ((htail.div_const l).congr_fun fun k => by rw [pow_succ]; field_simp [hl.ne']).tsum_eq
      rwa [hsum_val] at hball
    have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-l)) l :=
      ((Real.hasDerivAt_exp (-l)).comp l (hasDerivAt_id l).neg).congr_deriv (by ring)
    refine (hexp_d.mul hs_deriv).congr_deriv ?_
    rw [limitF_eq_diff hl]; dsimp only [s]; ring
  have hcont_G : ContinuousOn limitG (Set.Ici 0) := by
    intro l hl
    have hR : l ∈ Set.Icc (0 : ℝ) (l + 1) := ⟨hl, by linarith⟩
    have hunif : ContinuousOn
        (fun x : ℝ => ∑' k : ℕ, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)))
        (Set.Icc 0 (l + 1)) := by
      refine continuousOn_tsum (u := fun k : ℕ => (l + 1) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        (fun k => (continuous_pow (k + 1) |>.div_const _).continuousOn)
        ((Real.summable_pow_div_factorial (l + 1)).comp_injective Nat.succ_injective)
        fun k x hx => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hx.1, abs_of_pos (by positivity)]
      refine div_le_div₀ (pow_nonneg (by linarith [hR.1]) _) (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity) ?_
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) by positivity]
    exact (((Real.continuous_exp.comp continuous_neg).continuousOn.mul hunif).continuousWithinAt hR).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith : l < l + 1)))
        fun x hx => ⟨hx.1, hx.2.le⟩)
  have hmono : StrictMonoOn limitG (Set.Icc 0 ls) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 ls) (hcont_G.mono fun x hx => hx.1)
    intro x hx
    have hxm : x ∈ Set.Ioo 0 ls := by rwa [interior_Icc] at hx
    rw [(hderiv x hxm.1).deriv]
    exact mul_pos (Real.exp_pos _) (by rw [← hls_eq]; exact limitF_strictAntiOn hxm.1.le hls_pos.le hxm.2)
  have hanti : StrictAntiOn limitG (Set.Ici ls) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici ls) (hcont_G.mono fun x hx => hls_pos.le.trans hx)
    intro x hx
    have hxm : ls < x := by rwa [interior_Ici] at hx
    rw [(hderiv x (hls_pos.trans hxm)).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by rw [← hls_eq]; exact limitF_strictAntiOn hls_pos.le (hls_pos.trans hxm).le hxm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hl, hlt.le⟩ ⟨hls_pos.le, le_rfl⟩ hlt
    · exact hanti (le_rfl : ls ≤ ls) hgt.le hgt
  · have hfeq := limitF_eq_diff hls_pos
    rw [hls_eq] at hfeq
    have hts : ∑' k : ℕ, ls ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) =
        (Real.exp ls - 1) / ls := by linarith
    unfold limitG; rw [hts]
    rw [show Real.exp (-ls) * ((Real.exp ls - 1) / ls) = (Real.exp (-ls) * Real.exp ls - Real.exp (-ls)) / ls by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · refine ⟨?_, ?_⟩
    · have hf1 : 0 < limitF 1 := by
        unfold limitF
        have hexp : HasSum (fun k : ℕ => (1 : ℝ) ^ k / (Nat.factorial k : ℝ)) (Real.exp 1) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
        have h := ((hasSum_nat_add_iff' 2).mpr hexp).tsum_eq
        simp [Finset.sum_range_succ, Nat.factorial] at h
        have hle : ∑' k : ℕ, (1 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) ≤
            Real.exp 1 - 2 := by
          calc ∑' k : ℕ, (1 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ))
              ≤ ∑' k : ℕ, (1 : ℝ) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) :=
                (summable_limitF_term 1).tsum_le_tsum (fun k => by
                  simp only [one_pow]
                  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
                  have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                  nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) by positivity])
                  ((Real.summable_pow_div_factorial 1).comp_injective fun _ _ h => by omega)
            _ = ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + 2) : ℝ) := tsum_congr fun k => by rw [one_pow]
            _ = Real.exp 1 - 2 := by
              have heq : ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + 2) : ℝ) =
                  ∑' b : ℕ, ((b.factorial : ℝ))⁻¹ * ((b : ℝ) + 1)⁻¹ * ((b : ℝ) + 1 + 1)⁻¹ :=
                tsum_congr fun k => by
                  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
                  push_cast
                  field_simp
              linarith [h, heq]
        linarith [Real.exp_one_lt_d9]
      by_contra h; push Not at h
      have hle_f := limitF_strictAntiOn.antitoneOn hls_pos.le (by norm_num : (0 : ℝ) ≤ 1) h
      linarith
    · have hf2 : limitF 2 < 0 := by
        unfold limitF
        have hge : (4 : ℝ) / 3 ≤ ∑' k : ℕ, (2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) :=
          calc (4 : ℝ) / 3 = ∑ k ∈ Finset.range 2, (2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ)) := by
                norm_num [Finset.sum_range_succ, Nat.factorial]
            _ ≤ _ := (summable_limitF_term 2).sum_le_tsum (Finset.range 2) fun k _ => by positivity
        linarith
      by_contra h; push Not at h
      have hle_f := limitF_strictAntiOn.antitoneOn (by norm_num : (0 : ℝ) ≤ 2) hls_pos.le h
      linarith
  · have hge_g32 : limitG (3 / 2) ≤ limitG ls := by
      rcases lt_trichotomy (3 / 2 : ℝ) ls with h | h | h
      · exact (hmono ⟨by norm_num, h.le⟩ ⟨hls_pos.le, le_rfl⟩ h).le
      · rw [h]
      · exact (hanti (le_rfl : ls ≤ ls) h.le h).le
    have hsum4 : (1179 : ℝ) / 512 ≤
        ∑' k : ℕ, (3 / 2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) :=
      calc (1179 : ℝ) / 512 = ∑ k ∈ Finset.range 4, (3 / 2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
        _ ≤ _ := (summable_ein_term (3 / 2)).sum_le_tsum (Finset.range 4) fun k _ => by positivity
    have hexp_ub : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
      have h1 : Real.exp (1 : ℝ) < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp (3 / 2 : ℝ) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
        rw [hsq, he3]
        have := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
        nlinarith
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hg32 : (1 / 2 : ℝ) < limitG (3 / 2) := by
      unfold limitG; rw [Real.exp_neg]
      calc (1 / 2 : ℝ) < (9 / 2 : ℝ)⁻¹ * (2.3 : ℝ) := by norm_num
        _ ≤ (Real.exp (3 / 2))⁻¹ * (2.3 : ℝ) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) hexp_ub.le) (by norm_num)
        _ ≤ (Real.exp (3 / 2))⁻¹ * ∑' k : ℕ, (3 / 2 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

lemma binomialForm_chebyshev_le {m : ℕ} {l : ℝ} (hl0 : 0 < l) (hlm : l ≤ m) :
    binomialForm m (1 - l / (m : ℝ)) ≤ 6 / l := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hl0 hlm
  let p : ℝ := l / (m : ℝ)
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; exact (div_le_one hm_pos).mpr hlm
  have h1p : 1 - (1 - p) = p := by ring
  have hnorm : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) = 1 := by
    have : ∀ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) = p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl this, ← add_pow, add_sub_cancel, one_pow]
  have hmean : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) = l := by
    cases m with
    | zero => simp at hlm; linarith
    | succ m =>
      have hr : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
          (k : ℝ) * ((Nat.choose (m + 1) k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k)) =
          ((m + 1 : ℕ) : ℝ) * p * ((Nat.choose m (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (m - (k - 1))) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hch := Nat.add_one_mul_choose_eq m (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hch
        have hchR : (k : ℝ) * (Nat.choose (m + 1) k : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.choose m (k - 1) : ℝ) := by
          exact_mod_cast (by linarith : k * Nat.choose (m + 1) k = (m + 1) * Nat.choose m (k - 1))
        have hpk : p ^ k = p * p ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hpk, show m + 1 - k = m - (k - 1) by omega]
        calc (k : ℝ) * ((Nat.choose (m + 1) k : ℝ) * (p * p ^ (k - 1)) * (1 - p) ^ (m - (k - 1)))
            = ((k : ℝ) * (Nat.choose (m + 1) k : ℝ)) * p * p ^ (k - 1) * (1 - p) ^ (m - (k - 1)) := by ring
          _ = _ := by rw [hchR]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.Icc 1 (m + 1), (Nat.choose m (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (m - (k - 1)) =
          ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 heq; have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        · intro j hj; have := Finset.mem_range.mp hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; ring
      rw [hbij, ← add_pow, add_sub_cancel, one_pow, mul_one]
      dsimp only [p]; field_simp [hm_pos.ne']
  have hfact2 : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) * ((k : ℝ) - 1)) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) ≤ l ^ 2 := by
    cases m with
    | zero => simp; positivity
    | succ m =>
      cases m with
      | zero => simp [Finset.sum_range_succ]; positivity
      | succ m =>
        have hr : Finset.range (m + 3) = insert 0 (insert 1 (Finset.Icc 2 (m + 2))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, sub_self, mul_zero]
        have hterm : ∀ k ∈ Finset.Icc 2 (m + 2),
            ((k : ℝ) * ((k : ℝ) - 1)) * ((Nat.choose (m + 2) k : ℝ) * p ^ k * (1 - p) ^ (m + 2 - k)) =
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2) *
              ((Nat.choose m (k - 2) : ℝ) * p ^ (k - 2) * (1 - p) ^ (m - (k - 2))) := by
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have h1 := Nat.add_one_mul_choose_eq (m + 1) (k - 1)
          have h2 := Nat.add_one_mul_choose_eq m (k - 2)
          rw [show (k - 1) + 1 = k by omega] at h1
          rw [show (k - 2) + 1 = k - 1 by omega] at h2
          have hch : k * (k - 1) * Nat.choose (m + 2) k = (m + 2) * (m + 1) * Nat.choose m (k - 2) := by
            calc k * (k - 1) * Nat.choose (m + 2) k
                = (k - 1) * (Nat.choose (m + 2) k * k) := by ring
              _ = (k - 1) * ((m + 2) * Nat.choose (m + 1) (k - 1)) := by rw [h1]
              _ = (m + 2) * (Nat.choose (m + 1) (k - 1) * (k - 1)) := by ring
              _ = (m + 2) * ((m + 1) * Nat.choose m (k - 2)) := by rw [h2]
              _ = _ := by ring
          have hchR : (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (m + 2) k : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m (k - 2) : ℝ) := by
            have := congr_arg (fun t : ℕ => (t : ℝ)) hch
            simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
            exact this
          have hpk : p ^ k = p ^ 2 * p ^ (k - 2) := by conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]; ring
          rw [hpk, show m + 2 - k = m - (k - 2) by omega]
          calc (k : ℝ) * ((k : ℝ) - 1) * ((Nat.choose (m + 2) k : ℝ) * (p ^ 2 * p ^ (k - 2)) * (1 - p) ^ (m - (k - 2)))
              = ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (m + 2) k : ℝ)) * p ^ 2 * p ^ (k - 2) * (1 - p) ^ (m - (k - 2)) := by ring
            _ = _ := by rw [hchR]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hbij : ∑ k ∈ Finset.Icc 2 (m + 2), (Nat.choose m (k - 2) : ℝ) * p ^ (k - 2) * (1 - p) ^ (m - (k - 2)) =
            ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) := by
          refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
          · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro k₁ h1 k₂ h2 heq; have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
          · intro j hj; have := Finset.mem_range.mp hj; exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; ring
        rw [hbij, ← add_pow, add_sub_cancel, one_pow, mul_one]
        dsimp only [p]
        have : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
          have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
          nlinarith
        calc ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (l / ((m + 2 : ℕ) : ℝ)) ^ 2
            ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (l / ((m + 2 : ℕ) : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = l ^ 2 := by field_simp [hm_pos.ne']
  have hvar : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) - l) ^ 2 * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) ≤ l := by
    have hexp : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) - l) ^ 2 * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) =
        (∑ k ∈ Finset.range (m + 1), ((k : ℝ) * ((k : ℝ) - 1)) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))) +
        (1 - 2 * l) * (∑ k ∈ Finset.range (m + 1), (k : ℝ) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))) +
        l ^ 2 * (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hmean, hnorm]; linarith
  unfold binomialForm; rw [h1p]
  have hterm_bd : ∀ k ∈ Finset.Icc 1 m,
      (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) / (k : ℝ) ≤
      (2 / l + 4 / l ^ 2 * ((k : ℝ) - l) ^ 2) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hcoeff : 1 / (k : ℝ) ≤ 2 / l + 4 / l ^ 2 * ((k : ℝ) - l) ^ 2 := by
      by_cases hkl : l / 2 < (k : ℝ)
      · have h1 : 1 / (k : ℝ) ≤ 2 / l := (div_le_div_iff₀ (by linarith) hl0).mpr (by linarith)
        have h2 : 0 ≤ 4 / l ^ 2 * ((k : ℝ) - l) ^ 2 := by positivity
        linarith
      · push Not at hkl
        have hsq : l ^ 2 / 4 ≤ ((k : ℝ) - l) ^ 2 := by nlinarith
        have h1 : 1 ≤ 4 / l ^ 2 * ((k : ℝ) - l) ^ 2 := by
          have : 4 / l ^ 2 * (l ^ 2 / 4) = 1 := by field_simp [hl0.ne']
          nlinarith [show (0 : ℝ) < 4 / l ^ 2 by positivity]
        have h2 : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hk1
        have h3 : 0 ≤ 2 / l := by positivity
        linarith
    have hwt : 0 ≤ (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right hcoeff hwt
  calc ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 m, (2 / l + 4 / l ^ 2 * ((k : ℝ) - l) ^ 2) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) :=
        Finset.sum_le_sum hterm_bd
    _ ≤ ∑ k ∈ Finset.range (m + 1), (2 / l + 4 / l ^ 2 * ((k : ℝ) - l) ^ 2) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
          (fun k _ _ => mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)))
    _ = 2 / l * (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) +
        4 / l ^ 2 * (∑ k ∈ Finset.range (m + 1), ((k : ℝ) - l) ^ 2 * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 / l * 1 + 4 / l ^ 2 * l := by
        rw [hnorm]; gcongr
    _ = 6 / l := by field_simp [hl0.ne']; ring

lemma abs_exp_sub_one_le_mul_exp (d : ℝ) : |Real.exp d - 1| ≤ |d| * Real.exp |d| := by
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hd)), abs_of_nonneg hd]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (Real.exp_pos d).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  · push Not at hd
    rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hd)), abs_of_neg hd]
    have h1 : 1 - Real.exp d ≤ -d := by linarith [Real.add_one_le_exp d]
    have h2 : 1 ≤ Real.exp (-d) := Real.one_le_exp (by linarith)
    nlinarith

lemma uniform_conv_binomialForm (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ l ∈ Set.Icc (0 : ℝ) R,
      |binomialForm m (1 - l / (m : ℝ)) - limitG l| < ε := by
  have hts_R : Summable fun k : ℕ => R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
    (Real.summable_pow_div_factorial R).comp_injective Nat.succ_injective
  have htail_ev : ∃ K : ℕ, ∑' k : ℕ, R ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ) < ε / 6 := by
    have hlim := tendsto_sum_nat_add (fun k : ℕ => R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
    exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).exists
  obtain ⟨K, hK_tail⟩ := htail_ev
  let SB : ℝ := 1 + ∑ k ∈ Finset.range K, R ^ (k + 1)
  have hSB_pos : 0 < SB := by
    dsimp only [SB]
    linarith [Finset.sum_nonneg (s := Finset.range K) fun k _ => pow_nonneg hR.le (k + 1)]
  have hcoeff_ev : ∀ k ∈ Finset.range K,
      ∃ Mk : ℕ, ∀ m : ℕ, Mk ≤ m →
        |((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) - 1 / (Nat.factorial (k + 1) : ℝ)| <
          ε / (6 * SB) := by
    intro k _
    have hlim_ch : Tendsto (fun m : ℕ => (Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1))
        atTop (nhds (1 / (Nat.factorial (k + 1) : ℝ))) := by
      have hnum : ∀ᶠ m : ℕ in atTop,
          (Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1) =
          (∏ i ∈ Finset.range (k + 1), (1 - (i : ℝ) / (m : ℝ))) / (Nat.factorial (k + 1) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (k + 1)] with m hm
        have hdesc : (Nat.descFactorial m (k + 1) : ℝ) = (Nat.choose m (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
          exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm])
        have hdp : (Nat.descFactorial m (k + 1) : ℝ) = ∏ i ∈ Finset.range (k + 1), ((m : ℝ) - (i : ℝ)) := by
          have : Nat.descFactorial m (k + 1) = ∏ i ∈ Finset.range (k + 1), (m - i) := by
            induction (k + 1) with
            | zero => simp
            | succ r ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih]; ring
          rw [this, Nat.cast_prod]
          exact Finset.prod_congr rfl fun i hi => Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hf0 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
        have hprod_eq : ∏ i ∈ Finset.range (k + 1), (1 - (i : ℝ) / (m : ℝ)) =
            (∏ i ∈ Finset.range (k + 1), ((m : ℝ) - (i : ℝ))) / (m : ℝ) ^ (k + 1) := by
          rw [show (m : ℝ) ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), (m : ℝ) by simp, ← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun i _ => by field_simp [hm0]
        rw [hprod_eq, ← hdp, hdesc]; field_simp [hf0, hm0]
      have htend_prod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range (k + 1), (1 - (i : ℝ) / (m : ℝ)))
          atTop (nhds 1) := by
        simpa using tendsto_finsetProd (Finset.range (k + 1)) fun i _ =>
          show Tendsto (fun m : ℕ => (1 : ℝ) - (i : ℝ) / (m : ℝ)) atTop (nhds (1 - 0)) from
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      exact (htend_prod.div_const _).congr' (hnum.mono fun _ h => h.symm)
    exact Metric.tendsto_atTop.mp hlim_ch _ (by positivity : 0 < ε / (6 * SB))
  choose Mk hMk using hcoeff_ev
  let M1 : ℕ := (Finset.range K).sup fun k => if hk : k ∈ Finset.range K then Mk k hk else 0
  let B : ℝ := 2 * R ^ 2 + (K : ℝ) * R
  let M2 : ℕ := max (Nat.ceil (max (2 * R) B) + 1)
    (Nat.ceil (9 * Real.exp R * B / ε) + 1)
  refine ⟨max (max K M1) M2, fun m hm l hl => ?_⟩
  have hmK : K ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmM1 : M1 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm2 : max (2 * R) B < (m : ℝ) := by
    have h1 : Nat.ceil (max (2 * R) B) + 1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    have h2 : (Nat.ceil (max (2 * R) B) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (max (2 * R) B)]
  have hm2R : 2 * R < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm2
  have hmB : B < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlm0 : 0 ≤ l / (m : ℝ) := div_nonneg hl.1 hm_pos.le
  have hlm_half : l / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith [hl.2]
  have hm_eps : 9 * Real.exp R * B / ε < (m : ℝ) := by
    have h1 : Nat.ceil (9 * Real.exp R * B / ε) + 1 ≤ m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hm)
    have h2 : (Nat.ceil (9 * Real.exp R * B / ε) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (9 * Real.exp R * B / ε)]
  have hpow_err : ∀ k ∈ Finset.range K,
      |(1 - l / (m : ℝ)) ^ (m - (k + 1)) - Real.exp (-l)| < ε / (3 * Real.exp R) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hpos_base : 0 < 1 - l / (m : ℝ) := by linarith
    have hlog_bd : |Real.log (1 - l / (m : ℝ)) + l / (m : ℝ)| ≤ 2 * (l / (m : ℝ)) ^ 2 := by
      have hub : Real.log (1 - l / (m : ℝ)) ≤ -(l / (m : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hpos_base]
      have hlb : -(l / (m : ℝ)) - 2 * (l / (m : ℝ)) ^ 2 ≤ Real.log (1 - l / (m : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_base)
        rw [Real.log_inv] at h
        have hml : (m : ℝ) - l ≠ 0 := by linarith [hl.2]
        have hinv : (1 - l / (m : ℝ))⁻¹ - 1 = (l / (m : ℝ)) / (1 - l / (m : ℝ)) := by
          field_simp [hpos_base.ne', hm_pos.ne', hml]; ring
        have h2 : (l / (m : ℝ)) / (1 - l / (m : ℝ)) ≤ l / (m : ℝ) + 2 * (l / (m : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hpos_base]; nlinarith
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set d := ((m - (k + 1) : ℕ) : ℝ) * Real.log (1 - l / (m : ℝ)) - (-l)
    have hpow_eq : (1 - l / (m : ℝ)) ^ (m - (k + 1)) = Real.exp (-l + d) := by
      rw [show -l + d = ((m - (k + 1) : ℕ) : ℝ) * Real.log (1 - l / (m : ℝ)) by dsimp only [d]; ring,
          Real.exp_nat_mul, Real.exp_log hpos_base]
    have hd_bd : |d| ≤ B / (m : ℝ) := by
      have hm_sub : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - ((k + 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
      have hm_le : ((m - (k + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (k + 1)
      have heq_d : d = ((m - (k + 1) : ℕ) : ℝ) * (Real.log (1 - l / (m : ℝ)) + l / (m : ℝ)) +
          ((k + 1 : ℕ) : ℝ) * (l / (m : ℝ)) := by
        dsimp only [d]; rw [hm_sub]; field_simp [hm_pos.ne']; ring
      rw [heq_d]
      calc |((m - (k + 1) : ℕ) : ℝ) * (Real.log (1 - l / (m : ℝ)) + l / (m : ℝ)) + ((k + 1 : ℕ) : ℝ) * (l / (m : ℝ))|
          ≤ ((m - (k + 1) : ℕ) : ℝ) * |Real.log (1 - l / (m : ℝ)) + l / (m : ℝ)| +
            ((k + 1 : ℕ) : ℝ) * (l / (m : ℝ)) := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m - (k + 1) : ℕ) : ℝ)), abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)), abs_of_nonneg hlm0]
        _ ≤ (m : ℝ) * (2 * (l / (m : ℝ)) ^ 2) + (K : ℝ) * (R / (m : ℝ)) :=
              add_le_add (mul_le_mul hm_le hlog_bd (abs_nonneg _) hm_pos.le)
                (mul_le_mul (by exact_mod_cast hk_lt) (div_le_div_of_nonneg_right hl.2 hm_pos.le) hlm0 (Nat.cast_nonneg _))
        _ ≤ B / (m : ℝ) := by
              dsimp only [B]
              have hlsq : l ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hl.1 hl.2 2
              rw [div_pow, show (m : ℝ) * (2 * (l ^ 2 / (m : ℝ) ^ 2)) = 2 * l ^ 2 / (m : ℝ) by field_simp [hm_pos.ne'],
                  mul_div_assoc', ← add_div]
              exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hd_le1 : |d| ≤ 1 := hd_bd.trans ((div_le_one hm_pos).mpr hmB.le)
    have hexp_d : Real.exp |d| ≤ 3 := (Real.exp_le_exp.mpr hd_le1).trans Real.exp_one_lt_d9.le |>.trans (by norm_num)
    have hexp_neg : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hl.1])
    have hlt_B : 3 * (B / (m : ℝ)) < ε / (3 * Real.exp R) := by
      have h1 : 9 * Real.exp R * B < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_eps
      rw [mul_div_assoc', div_lt_div_iff₀ hm_pos (by positivity)]
      linarith
    rw [hpow_eq, Real.exp_add, show Real.exp (-l) * Real.exp d - Real.exp (-l) = Real.exp (-l) * (Real.exp d - 1) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-l) * |Real.exp d - 1|
        ≤ 1 * (|d| * Real.exp |d|) := mul_le_mul hexp_neg (abs_exp_sub_one_le_mul_exp d) (abs_nonneg _) zero_le_one
      _ ≤ |d| * 3 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_d (abs_nonneg _)
      _ = 3 * |d| := mul_comm _ _
      _ ≤ 3 * (B / (m : ℝ)) := mul_le_mul_of_nonneg_left hd_bd (by norm_num)
      _ < ε / (3 * Real.exp R) := hlt_B
  -- Split both binomialForm and limitG at K
  have hbinom_eq : binomialForm m (1 - l / (m : ℝ)) =
      ∑ k ∈ Finset.range m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) := by
    unfold binomialForm
    rw [show 1 - (1 - l / (m : ℝ)) = l / (m : ℝ) by ring]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ h1 k₂ h2 h; have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
    · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show (k - 1) + 1 = k by omega, div_pow]
      ring
  have hch_le : ∀ k : ℕ, (Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1) ≤ 1 / (Nat.factorial (k + 1) : ℝ) := by
    intro k
    have h1 : (Nat.choose m (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) ≤ (m : ℝ) ^ (k + 1) := by
      have hdesc : Nat.choose m (k + 1) * Nat.factorial (k + 1) = Nat.descFactorial m (k + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hle : Nat.descFactorial m (k + 1) ≤ m ^ (k + 1) := Nat.descFactorial_le_pow m (k + 1)
      exact_mod_cast hdesc.le.trans hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hbinom_split : binomialForm m (1 - l / (m : ℝ)) =
      (∑ k ∈ Finset.range K, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))) +
      (∑ k ∈ Finset.Ico K m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))) := by
    rw [hbinom_eq, ← Finset.sum_range_add_sum_Ico _ hmK]
  have hbinom_tail_nn : 0 ≤ ∑ k ∈ Finset.Ico K m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
      (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hl.1 _) (by positivity)))
      (pow_nonneg (by linarith) _)
  have hbinom_tail_le : ∑ k ∈ Finset.Ico K m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
      (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) < ε / 6 := by
    have hle1 : ∑ k ∈ Finset.Ico K m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) ≤
        ∑ k ∈ Finset.Ico K m, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpow1 : (1 - l / (m : ℝ)) ^ (m - (k + 1)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hkl1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) * (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))
          ≤ (1 / (Nat.factorial (k + 1) : ℝ)) * (R ^ (k + 1) / 1) * 1 := by
              refine mul_le_mul (mul_le_mul (hch_le k) (div_le_div₀ (pow_nonneg hR.le _) (pow_le_pow_left₀ hl.1 hl.2 _) zero_lt_one hkl1)
                (div_nonneg (pow_nonneg hl.1 _) (by positivity)) (by positivity)) hpow1 (pow_nonneg (by linarith) _) (by positivity)
        _ = R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring
    have hle2 : ∑ k ∈ Finset.Ico K m, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
        ∑' k : ℕ, R ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ) := by
      have hbij : ∑ k ∈ Finset.Ico K m, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) =
          ∑ j ∈ Finset.range (m - K), R ^ (j + K + 1) / (Nat.factorial (j + K + 1) : ℝ) := by
        refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 h; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
        · intro j hj; have := Finset.mem_range.mp hj; exact ⟨j + K, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1; rw [show k - K + K = k by omega]
      rw [hbij]
      exact (hts_R.comp_injective (fun _ _ h => by omega)).sum_le_tsum _ fun _ _ => by positivity
    linarith
  have hg_split : limitG l =
      (∑ k ∈ Finset.range K, (1 / (Nat.factorial (k + 1) : ℝ)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.exp (-l)) +
      Real.exp (-l) * ∑' k : ℕ, l ^ (k + K + 1) / (((k + K + 1 : ℕ) : ℝ) * (Nat.factorial (k + K + 1) : ℝ)) := by
    unfold limitG
    rw [← (summable_ein_term l).sum_add_tsum_nat_add K, mul_add]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hg_tail_nn : 0 ≤ Real.exp (-l) * ∑' k : ℕ, l ^ (k + K + 1) / (((k + K + 1 : ℕ) : ℝ) * (Nat.factorial (k + K + 1) : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => div_nonneg (pow_nonneg hl.1 _) (by positivity))
  have hg_tail_le : Real.exp (-l) * ∑' k : ℕ, l ^ (k + K + 1) / (((k + K + 1 : ℕ) : ℝ) * (Nat.factorial (k + K + 1) : ℝ)) < ε / 6 := by
    have h1 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hl.1])
    have h2 : ∑' k : ℕ, l ^ (k + K + 1) / (((k + K + 1 : ℕ) : ℝ) * (Nat.factorial (k + K + 1) : ℝ)) ≤
        ∑' k : ℕ, R ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ) := by
      refine ((summable_ein_term l).comp_injective (fun _ _ h => by omega)).tsum_le_tsum ?_
        (hts_R.comp_injective (fun _ _ h => by omega))
      intro k
      refine div_le_div₀ (pow_nonneg hR.le _) (pow_le_pow_left₀ hl.1 hl.2 _) (by positivity) ?_
      have : (1 : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + K)
      nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + K + 1) : ℝ) by positivity]
    have hmul := mul_le_mul h1 h2 (tsum_nonneg fun _ => div_nonneg (pow_nonneg hl.1 _) (by positivity)) zero_le_one
    linarith
  have hhead_err : |(∑ k ∈ Finset.range K, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))) -
      (∑ k ∈ Finset.range K, (1 / (Nat.factorial (k + 1) : ℝ)) *
        (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.exp (-l))| < ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range K, (((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
            (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) -
            (1 / (Nat.factorial (k + 1) : ℝ)) * (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.exp (-l))|
        ≤ ∑ k ∈ Finset.range K, |((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
            (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1)) -
            (1 / (Nat.factorial (k + 1) : ℝ)) * (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.exp (-l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K,
            (R ^ (k + 1) * (ε / (6 * SB)) +
             (R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (ε / (3 * Real.exp R))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          set a_m := (Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)
          set a := 1 / (Nat.factorial (k + 1) : ℝ)
          set c := l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
          set b_m := (1 - l / (m : ℝ)) ^ (m - (k + 1))
          set b := Real.exp (-l)
          have hcmk : Mk k hk ≤ m := by
            have hle := Finset.le_sup (f := fun j => if hj : j ∈ Finset.range K then Mk j hj else 0) hk
            simp only [hk, ↓reduceDIte] at hle
            exact hle.trans hmM1
          have ha_err : |a_m - a| ≤ ε / (6 * SB) := (hMk k hk m hcmk).le
          have hb_err : |b_m - b| ≤ ε / (3 * Real.exp R) := (hpow_err k hk).le
          have hbm_le1 : |b_m| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
            exact pow_le_one₀ (by linarith) (by linarith)
          have hc_le : c ≤ R ^ (k + 1) := by
            dsimp only [c]
            have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            calc l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
                ≤ R ^ (k + 1) / 1 := div_le_div₀ (pow_nonneg hR.le _) (pow_le_pow_left₀ hl.1 hl.2 _) zero_lt_one h1
              _ = R ^ (k + 1) := div_one _
          have hc_nn : 0 ≤ c := div_nonneg (pow_nonneg hl.1 _) (by positivity)
          have hdecomp : a_m * c * b_m - a * c * b = (a_m - a) * c * b_m + a * c * (b_m - b) := by ring
          rw [hdecomp]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
            calc |a_m - a| * c * |b_m|
                ≤ (ε / (6 * SB)) * R ^ (k + 1) * 1 :=
                  mul_le_mul (mul_le_mul ha_err hc_le hc_nn (by positivity)) hbm_le1 (abs_nonneg _) (by positivity)
              _ = R ^ (k + 1) * (ε / (6 * SB)) := by ring
          · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a), abs_of_nonneg hc_nn]
            calc a * c * |b_m - b|
                ≤ (1 / (Nat.factorial (k + 1) : ℝ)) * R ^ (k + 1) * (ε / (3 * Real.exp R)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hb_err (abs_nonneg _) (by positivity)
              _ = (R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (ε / (3 * Real.exp R)) := by ring
      _ = (∑ k ∈ Finset.range K, R ^ (k + 1)) * (ε / (6 * SB)) +
          (∑ k ∈ Finset.range K, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (ε / (3 * Real.exp R)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ < ε / 6 + ε / 3 := by
          have h1 : (∑ k ∈ Finset.range K, R ^ (k + 1)) * (ε / (6 * SB)) < ε / 6 := by
            have hlt : ∑ k ∈ Finset.range K, R ^ (k + 1) < SB := by dsimp only [SB]; linarith
            calc (∑ k ∈ Finset.range K, R ^ (k + 1)) * (ε / (6 * SB))
                < SB * (ε / (6 * SB)) := mul_lt_mul_of_pos_right hlt (by positivity)
              _ = ε / 6 := by field_simp [hSB_pos.ne']
          have h2 : (∑ k ∈ Finset.range K, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (ε / (3 * Real.exp R)) ≤ ε / 3 := by
            have hle_exp : ∑ k ∈ Finset.range K, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp R := by
              have hexp : HasSum (fun k : ℕ => R ^ k / (Nat.factorial k : ℝ)) (Real.exp R) := by
                rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp R
              calc ∑ k ∈ Finset.range K, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
                  ≤ ∑' k : ℕ, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
                    hts_R.sum_le_tsum _ fun _ _ => by positivity
                _ ≤ ∑' k : ℕ, R ^ k / (Nat.factorial k : ℝ) := by
                    have h := (hasSum_nat_add_iff' 1).mpr hexp
                    have := h.tsum_eq
                    simp at this
                    rw [this, hexp.tsum_eq]; linarith
                _ = Real.exp R := hexp.tsum_eq
            calc _ ≤ Real.exp R * (ε / (3 * Real.exp R)) := mul_le_mul_of_nonneg_right hle_exp (by positivity)
              _ = ε / 3 := by field_simp [(Real.exp_pos R).ne']
          linarith
      _ = ε / 2 := by ring
  rw [hbinom_split, hg_split]
  set H1 := ∑ k ∈ Finset.range K, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
    (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))
  set H2 := ∑ k ∈ Finset.range K, (1 / (Nat.factorial (k + 1) : ℝ)) *
    (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.exp (-l)
  set T1 := ∑ k ∈ Finset.Ico K m, ((Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
    (l ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - l / (m : ℝ)) ^ (m - (k + 1))
  set T2 := Real.exp (-l) * ∑' k : ℕ, l ^ (k + K + 1) / (((k + K + 1 : ℕ) : ℝ) * (Nat.factorial (k + K + 1) : ℝ))
  have : |H1 + T1 - (H2 + T2)| ≤ |H1 - H2| + |T1 - T2| := by
    rw [show H1 + T1 - (H2 + T2) = (H1 - H2) + (T1 - T2) by ring]; exact abs_add_le _ _
  have hT : |T1 - T2| < ε / 6 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

lemma main_proof : type_of% @OMA.S_mo_275026_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    exact ⟨sampleMeasure_isProb, fun _ ha => sampleMeasure_Iic_eq ha, fun _ hθ => sampleMeasure_score_le hθ⟩
  · -- Part 2
    exact ⟨measure_thresholdWins, successPoly_eq_binomialForm,
      fun m ν _ _ θ => measure_rawThresholdWins m ν θ⟩
  · -- Part 3
    refine ⟨⟨?_, ?_⟩, ?_, ?_, exists_unique_opt_root⟩
    · refine ⟨⟨0, ⟨le_rfl, by norm_num⟩, by simp [successPoly]⟩, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      simp [successPoly]
    · intro θ hθ
      simp only [successPoly, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
        pow_one, Nat.cast_one, div_one]
      constructor
      · intro h
        have hsq : Real.sqrt θ = 0 := by linarith
        exact (Real.sqrt_eq_zero hθ.1).mp hsq
      · rintro rfl; norm_num
    · intro m hm
      obtain ⟨q₀, ⟨hq₀_ioo, hq₀_eq⟩, _⟩ := exists_unique_opt_root m hm
      have ⟨hθ₀_mem, hθ₀_sq⟩ := theta_surj ⟨hq₀_ioo.1.le, hq₀_ioo.2.le⟩
      have hmax_iff := max_iff_eq_opt_root m hm hq₀_ioo hq₀_eq
      refine ⟨q₀ ^ 2 / 4, ⟨hθ₀_mem, fun t ht => by
        rw [hθ₀_sq]; exact (hmax_iff q₀ ⟨hq₀_ioo.1.le, hq₀_ioo.2.le⟩).mpr rfl _ (sqrt_bij_Icc ht)⟩, ?_⟩
      rintro θ ⟨hθ_mem, hθ_max⟩
      have hq_max : 2 * Real.sqrt θ = q₀ :=
        (hmax_iff _ (sqrt_bij_Icc hθ_mem)).mp fun s hs => by
          have ⟨ht_mem, ht_sq⟩ := theta_surj hs
          have hle := hθ_max _ ht_mem; rwa [ht_sq] at hle
      have : (2 * Real.sqrt θ) ^ 2 = q₀ ^ 2 := by rw [hq_max]
      rw [mul_pow, Real.sq_sqrt hθ_mem.1] at this
      linarith
    · intro m hm θ hθ
      obtain ⟨q₀, ⟨hq₀_ioo, hq₀_eq⟩, hq₀_uniq⟩ := exists_unique_opt_root m hm
      have hmax_iff := max_iff_eq_opt_root m hm hq₀_ioo hq₀_eq
      constructor
      · intro hθ_max
        have hq_eq : 2 * Real.sqrt θ = q₀ :=
          (hmax_iff _ (sqrt_bij_Icc hθ)).mp fun s hs => by
            have ⟨ht_mem, ht_sq⟩ := theta_surj hs
            have hle := hθ_max _ ht_mem; rwa [ht_sq] at hle
        rw [hq_eq]
        exact ⟨(sqrt_bij_Ioo hθ).mp (by rwa [hq_eq]), hq₀_eq⟩
      · rintro ⟨hθ_ioo, hopt⟩
        have hq_eq : 2 * Real.sqrt θ = q₀ := hq₀_uniq _ ⟨(sqrt_bij_Ioo hθ).mpr hθ_ioo, hopt⟩
        intro t ht
        rw [hq_eq]
        exact (hmax_iff q₀ ⟨hq₀_ioo.1.le, hq₀_ioo.2.le⟩).mpr rfl _ (sqrt_bij_Icc ht)
  · -- Part 4
    have h2_opt : isOptEquation 2 (1 / 3) := by
      unfold isOptEquation harmonicNum
      norm_num [Finset.sum_Icc_succ_top]
    have h3_opt : isOptEquation 3 ((2 + Real.sqrt 15) / 11) := by
      unfold isOptEquation harmonicNum
      norm_num [Finset.sum_Icc_succ_top]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
    have h3_ioo : (2 + Real.sqrt 15) / 11 ∈ Set.Ioo (0 : ℝ) 1 := by
      have hs_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
      have hs_lt : Real.sqrt 15 < 4 := by
        have : Real.sqrt 15 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      constructor <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · intro θ hθ
      have hmax_iff := max_iff_eq_opt_root 2 le_rfl (by norm_num) h2_opt
      constructor
      · intro hmax
        have hq : 2 * Real.sqrt θ = 1 / 3 :=
          (hmax_iff _ (sqrt_bij_Icc hθ)).mp fun s hs => by
            have ⟨ht_mem, ht_sq⟩ := theta_surj hs; have hle := hmax _ ht_mem; rwa [ht_sq] at hle
        nlinarith [Real.sq_sqrt hθ.1]
      · rintro rfl t ht
        have hq : 2 * Real.sqrt (1 / 36 : ℝ) = 1 / 3 := by
          rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
        rw [hq]; exact (hmax_iff (1 / 3) (by norm_num)).mpr rfl _ (sqrt_bij_Icc ht)
    · have hq : 2 * Real.sqrt (1 / 36 : ℝ) = 1 / 3 := by
        rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [hq]; unfold successPoly; norm_num [Finset.sum_Icc_succ_top]
    · intro θ hθ
      have hmax_iff := max_iff_eq_opt_root 3 (by norm_num) h3_ioo h3_opt
      have hq3_val : 2 * Real.sqrt (((2 + Real.sqrt 15) / 11) ^ 2 / 4) = (2 + Real.sqrt 15) / 11 :=
        (theta_surj ⟨h3_ioo.1.le, h3_ioo.2.le⟩).2
      constructor
      · intro hmax
        have hq : 2 * Real.sqrt θ = (2 + Real.sqrt 15) / 11 :=
          (hmax_iff _ (sqrt_bij_Icc hθ)).mp fun s hs => by
            have ⟨ht_mem, ht_sq⟩ := theta_surj hs; have hle := hmax _ ht_mem; rwa [ht_sq] at hle
        have hsq : (2 * Real.sqrt θ) ^ 2 = ((2 + Real.sqrt 15) / 11) ^ 2 := by rw [hq]
        rw [mul_pow, Real.sq_sqrt hθ.1] at hsq; linarith
      · rintro rfl t ht
        rw [hq3_val]; exact (hmax_iff _ ⟨h3_ioo.1.le, h3_ioo.2.le⟩).mpr rfl _ (sqrt_bij_Icc ht)
  · -- Part 5
    obtain ⟨ls, ⟨hls_pos, hls_eq⟩, hls_uniq⟩ := exists_unique_lamStar
    obtain ⟨hg_max, hg_val, hls_ioo, hg_gt_half⟩ := limitG_unique_max hls_pos hls_eq
    refine ⟨ls, hls_pos, hls_ioo, ?_, ?_, ?_⟩
    · have := limitF_eq_diff hls_pos; linarith
    · intro l hl heq
      exact hls_uniq l ⟨hl, by rw [limitF_eq_diff hl]; linarith⟩
    · intro θOpt hθOpt
      let lOpt : ℕ → ℝ := fun m => (m : ℝ) * (1 - 2 * Real.sqrt (θOpt m))
      have hcont_G : ContinuousOn limitG (Set.Icc 0 16) := by
        have hunif : ContinuousOn
            (fun x : ℝ => ∑' k : ℕ, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)))
            (Set.Icc 0 16) := by
          refine continuousOn_tsum (u := fun k : ℕ => (16 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (fun k => (continuous_pow (k + 1) |>.div_const _).continuousOn)
            ((Real.summable_pow_div_factorial 16).comp_injective Nat.succ_injective)
            fun k x hx => ?_
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hx.1, abs_of_pos (by positivity)]
          refine div_le_div₀ (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (k + 1)) (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity) ?_
          have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith [show (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) by positivity]
        exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul hunif
      have hlOpt_tend : Tendsto lOpt atTop (nhds ls) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let S : Set ℝ := Set.Icc 0 16 \ Metric.ball ls ε
        have hS_comp : IsCompact S := isCompact_Icc.diff Metric.isOpen_ball
        have hgap : ∃ δ : ℝ, 0 < δ ∧ δ < limitG ls - 1 / 2 ∧
            ∀ l ∈ S, limitG l ≤ limitG ls - 2 * δ := by
          by_cases hSne : S.Nonempty
          · obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := hS_comp.exists_isMaxOn hSne (hcont_G.mono Set.sdiff_subset)
            have hne : l₀ ≠ ls := fun h => hl₀_mem.2 (h ▸ Metric.mem_ball_self hε)
            have hlt : limitG l₀ < limitG ls := hg_max l₀ hl₀_mem.1.1 hne
            let δ := min ((limitG ls - limitG l₀) / 2) ((limitG ls - 1 / 2) / 2)
            refine ⟨δ, lt_min (by linarith) (by linarith), ?_, fun l hl => ?_⟩
            · have := min_le_right ((limitG ls - limitG l₀) / 2) ((limitG ls - 1 / 2) / 2); linarith
            · have := min_le_left ((limitG ls - limitG l₀) / 2) ((limitG ls - 1 / 2) / 2)
              have hle : limitG l ≤ limitG l₀ := hl₀_max hl; linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hSne
            refine ⟨(limitG ls - 1 / 2) / 4, by linarith, by linarith, fun l hl => by simp [hSne] at hl⟩
        obtain ⟨δ, hδ_pos, hδ_half, hδ_gap⟩ := hgap
        obtain ⟨M, hM⟩ := uniform_conv_binomialForm 16 (by norm_num) δ hδ_pos
        refine ⟨max (max M 16) 2, fun m hm => ?_⟩
        have hmM : M ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
        have hm16 : (16 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
        have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have ⟨hθ_mem, hθ_max⟩ := hθOpt m hm2
        have hq_mem : 2 * Real.sqrt (θOpt m) ∈ Set.Icc (0 : ℝ) 1 := sqrt_bij_Icc hθ_mem
        have hl_nn : 0 ≤ lOpt m := mul_nonneg hm_pos.le (by linarith [hq_mem.2])
        have hl_lem : lOpt m ≤ (m : ℝ) := by
          dsimp only [lOpt]; nlinarith [hq_mem.1]
        have hopt_ge : limitG ls - δ < binomialForm m (1 - lOpt m / (m : ℝ)) := by
          have hq_eq : 1 - lOpt m / (m : ℝ) = 2 * Real.sqrt (θOpt m) := by
            dsimp only [lOpt]; field_simp [hm_pos.ne']; ring
          rw [hq_eq, ← successPoly_eq_binomialForm]
          have hls_in : 1 - ls / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by have : ls / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith [hls_ioo.2]); linarith,
             by have : 0 ≤ ls / (m : ℝ) := div_nonneg hls_pos.le hm_pos.le; linarith⟩
          have ⟨ht_mem, ht_sq⟩ := theta_surj hls_in
          have hle_opt := hθ_max _ ht_mem
          rw [ht_sq, successPoly_eq_binomialForm] at hle_opt
          have hnear := hM m hmM ls ⟨hls_pos.le, by linarith [hls_ioo.2]⟩
          linarith [(abs_lt.mp hnear).1]
        have hl_le16 : lOpt m ≤ 16 := by
          by_contra hgt; push Not at hgt
          have hcheb := binomialForm_chebyshev_le (by linarith : 0 < lOpt m) hl_lem
          have h6 : 6 / lOpt m ≤ 6 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt.le
          linarith
        have hnear_l := hM m hmM (lOpt m) ⟨hl_nn, hl_le16⟩
        have hG_gt : limitG ls - 2 * δ < limitG (lOpt m) := by linarith [(abs_lt.mp hnear_l).2]
        by_contra hfar
        have hmemS : lOpt m ∈ S := ⟨⟨hl_nn, hl_le16⟩, fun hb => hfar (by simpa [Metric.mem_ball] using hb)⟩
        linarith [hδ_gap (lOpt m) hmemS]
      refine ⟨hlOpt_tend, ?_⟩
      have hG_tend : Tendsto (fun m => limitG (lOpt m)) atTop (nhds (limitG ls)) := by
        have hmem : ∀ᶠ m in atTop, lOpt m ∈ Set.Icc (0 : ℝ) 16 := by
          filter_upwards [hlOpt_tend.eventually (Metric.ball_mem_nhds ls (by norm_num : (0 : ℝ) < 1 / 2)),
            Filter.eventually_ge_atTop 2] with m hm hm2
          have hmR := (Metric.mem_ball.mp hm)
          rw [Real.dist_eq, abs_lt] at hmR
          exact ⟨by linarith [hls_ioo.1], by linarith [hls_ioo.2]⟩
        have hc : ContinuousAt limitG ls :=
          (hcont_G.continuousWithinAt ⟨hls_pos.le, by linarith [hls_ioo.2]⟩).continuousAt
            (Icc_mem_nhds (by linarith [hls_ioo.1]) (by linarith [hls_ioo.2]))
        exact hc.tendsto.comp hlOpt_tend
      have hdiff_tend : Tendsto (fun m => binomialForm m (1 - lOpt m / (m : ℝ)) - limitG (lOpt m))
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := uniform_conv_binomialForm 16 (by norm_num) ε hε
        have hev : ∀ᶠ m in atTop, lOpt m ∈ Set.Icc (0 : ℝ) 16 := by
          filter_upwards [hlOpt_tend.eventually (Metric.ball_mem_nhds ls (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
          rw [Real.dist_eq, abs_lt] at hm
          exact ⟨by linarith [hls_ioo.1], by linarith [hls_ioo.2]⟩
        obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hev
        refine ⟨max M M2, fun m hm => ?_⟩
        rw [Real.dist_eq, sub_zero]
        exact hM m ((le_max_left _ _).trans hm) (lOpt m) (hM2 m ((le_max_right _ _).trans hm))
      have hcomb : Tendsto (fun m => successPoly m (2 * Real.sqrt (θOpt m))) atTop (nhds (0 + limitG ls)) :=
        (hdiff_tend.add hG_tend).congr' (by
          filter_upwards [Filter.eventually_ge_atTop 2] with m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hq_eq : 1 - lOpt m / (m : ℝ) = 2 * Real.sqrt (θOpt m) := by
            dsimp only [lOpt]; field_simp [hm_pos.ne']; ring
          rw [sub_add_cancel, hq_eq, ← successPoly_eq_binomialForm])
      rwa [zero_add, hg_val] at hcomb
  · -- Part 6 (parent mo-275026 verbatim)
    constructor
    · intro u _ _
      rw [integral_id]
      nlinarith [sq_nonneg (3 * u - 1)]
    · rw [integral_id]
      norm_num

end OMA_mo_275026_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_275026_c2.main :=
  OMA_mo_275026_c2_aux.main_proof
