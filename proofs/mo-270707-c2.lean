import OMAStatements.S_mo_270707_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private abbrev Bit := ZMod 2
private abbrev Sample (k : ℕ) := Option (Fin k) → Bit

private def bitPair {k : ℕ} (i : Fin k ⊕ Fin k) (w : Sample k) : Bit :=
  match i with
  | Sum.inl j => w (some j)
  | Sum.inr j => w (some j) + w none

private lemma bitPair_add {k : ℕ} (i : Fin k ⊕ Fin k) (w v : Sample k) :
    bitPair i (w + v) = bitPair i w + bitPair i v := by
  cases i <;> simp [bitPair, Pi.add_apply] <;> abel

private lemma bitPair_joint_surj {k : ℕ} (i j : Fin k ⊕ Fin k) (h : i ≠ j) :
    Function.Surjective (fun w : Sample k => (bitPair i w, bitPair j w)) := by
  classical
  rintro ⟨a,b⟩
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hn : j ≠ i := by aesop
      exact ⟨fun x => if x = some i then a else b, by simp [bitPair, hn]⟩
    | inr j =>
      exact ⟨fun x => if x = none then b - a else a, by simp [bitPair]⟩
  | inr i =>
    cases j with
    | inl j =>
      exact ⟨fun x => if x = none then a - b else b, by simp [bitPair]⟩
    | inr j =>
      have hn : j ≠ i := by aesop
      exact ⟨fun x => if x = none then 0 else if x = some i then a else b,
        by simp [bitPair, hn]⟩

private lemma bitPair_sum {k : ℕ} (w : Sample k) (hw : w none = 1) :
    (∑ i : Fin k ⊕ Fin k, ((bitPair i w : Fin 2).val : ℝ)) = k := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have h (j : Fin k) :
      ((bitPair (Sum.inl j) w : Fin 2).val : ℝ) +
        ((bitPair (Sum.inr j) w : Fin 2).val : ℝ) = 1 := by
    simp only [bitPair, hw]
    generalize w (some j) = x
    have hx : (x : Fin 2).val + ((x + 1 : Bit) : Fin 2).val = 1 := by
      fin_cases x <;> decide
    exact_mod_cast hx
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma uniform_add_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (f : A → B) (hm : Measurable f)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) :
    HasLaw f (uniformOn Set.univ) (uniformOn Set.univ) := by
  let μ := (uniformOn (Set.univ : Set A)).map f
  let ν := uniformOn (Set.univ : Set B)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hμ (a b : B) : μ {a} = μ {b} := by
    obtain ⟨d, hd⟩ := hs (b - a)
    simp only [μ, Measure.map_apply hm (measurableSet_singleton _), uniformOn_univ,
      Measure.count_apply (hm (measurableSet_singleton _))]
    congr 1
    apply congrArg (fun n : ℕ∞ => (n : ℝ≥0∞))
    apply Set.encard_congr
    refine (Equiv.addRight d).subtypeEquiv ?_
    intro x
    change f x ∈ ({a} : Set B) ↔ f (x + d) ∈ ({b} : Set B)
    simp only [Set.mem_singleton_iff, ha, hd]
    constructor
    · intro h
      rw [h]
      abel
    · intro h
      exact add_right_cancel (h.trans (show b = a + (b - a) by abel))
  have hν (a b : B) : ν {a} = ν {b} := by
    simp [ν, uniformOn_univ]
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton fun a => ?_⟩
  have hu (ρ : Measure B) [IsProbabilityMeasure ρ] :
      (∑ x : B, ρ {x}) = 1 := by simp
  have hm' := hu μ
  have hn' := hu ν
  simp only [hμ _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm'
  simp only [hν _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn'
  apply (ENNReal.mul_left_inj (c := (Fintype.card B : ℝ≥0∞)) (by positivity)
    (ENNReal.natCast_ne_top _)).mp
  rw [mul_comm (μ {a}), mul_comm (ν {a}), hm', hn']

theorem OMA.solution : type_of% @OMA.S_mo_270707_c2.main := by
  rintro ⟨C,a,b,hb,H⟩
  let M := max 1 (2 * (C * (2 : ℝ) ^ a))
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (M ^ b⁻¹)
  have hkpos : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < M ^ b⁻¹) hk)
  have hpow : M < ((k + k : ℕ) : ℝ) ^ b := by
    have h := Real.rpow_lt_rpow (by positivity : 0 ≤ M ^ b⁻¹) hk hb
    rw [Real.rpow_inv_rpow (zero_le_one.trans hM) hb.ne'] at h
    exact h.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show k ≤ k + k by omega)) hb.le)
  letI : MeasurableSpace (Sample k) := ⊤
  let P : Measure (Sample k) := uniformOn Set.univ
  letI : IsProbabilityMeasure P := by infer_instance
  let X (i : Fin (k + k)) (w : Sample k) : Fin 2 := bitPair (finSumFinEquiv.symm i) w
  have laws (i) : HasLaw (X i) (uniformOn Set.univ) P := by
    apply uniform_add_map _ measurable_from_top (bitPair_add _)
    intro x
    cases hi : finSumFinEquiv.symm i with
    | inl j => exact ⟨fun _ => x, by simp [X, hi, bitPair]⟩
    | inr j =>
      exact ⟨fun t => if t = none then 0 else x, by simp [X, hi, bitPair]⟩
  have indep (i j) (h : i ≠ j) : IndepFun (X i) (X j) P := by
    apply (indepFun_iff_hasLaw_prodMk_prod (laws i) (laws j)).mpr
    have he : uniformOn (Set.univ : Set (Fin 2 × Fin 2)) =
        (uniformOn (Set.univ : Set (Fin 2))).prod (uniformOn Set.univ) := by
      apply Measure.ext_of_singleton
      rintro ⟨x,y⟩
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
      simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_ofNat, one_div]
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [← he]
    apply uniform_add_map _ measurable_from_top
    · intro w v
      exact Prod.ext (bitPair_add _ w v) (bitPair_add _ w v)
    · exact bitPair_joint_surj _ _ (fun e => h (finSumFinEquiv.symm.injective e))
  have hnone : HasLaw (fun w : Sample k => (w none : Fin 2)) (uniformOn Set.univ) P :=
    uniform_add_map _ measurable_from_top (fun _ _ => rfl) (fun x => ⟨fun _ => x, rfl⟩)
  have hmass : P {w | w none = 1} = (1 / 2 : ℝ≥0∞) := by
    have hm := hnone.measure_eq (p := fun x => x = (1 : Fin 2))
      (measurableSet_singleton (1 : Fin 2))
    calc
      P {w | w none = 1} = uniformOn Set.univ ({1} : Set (Fin 2)) := hm
      _ = _ := by simp [uniformOn_univ]
  have lower : (1 / 2 : ℝ≥0∞) ≤
      P {w | |(∑ i, ((X i w).val : ℝ)) - ((k + k : ℕ) : ℝ) * ((2 : ℝ) - 1) / 2| ≤ 0} := by
    rw [← hmass]
    apply measure_mono
    intro w hw
    change w none = 1 at hw
    have hs := (finSumFinEquiv (m := k) (n := k)).symm.sum_comp
      (fun i => ((bitPair i w : Fin 2).val : ℝ))
    change |(∑ i, ((X i w).val : ℝ)) - ((k + k : ℕ) : ℝ) * ((2 : ℝ) - 1) / 2| ≤ 0
    change (∑ i, ((X i w).val : ℝ)) = _ at hs
    rw [hs, bitPair_sum w hw]
    simp <;> ring
  have hu := H (Sample k) P (k + k) 2 (by omega) (by omega) X 0 (by norm_num) laws indep
  have hlt : C * (0 + (2 : ℝ) ^ a) / ((k + k : ℕ) : ℝ) ^ b < 1 / 2 := by
    have hp : 0 < ((k + k : ℕ) : ℝ) ^ b := lt_of_lt_of_le (by norm_num) (hM.trans hpow.le)
    apply (div_lt_iff₀ hp).mpr
    have h := (le_max_right 1 (2 * (C * (2 : ℝ) ^ a))).trans_lt hpow
    linarith
  have he := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlt
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  have hle := lower.trans hu
  norm_num at he hle
  exact (not_lt_of_ge hle) he
