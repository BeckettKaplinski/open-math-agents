import OMAStatements.S_mo_412641

open OMA.S_mo_412641 Finset

-- W: a majority vote over three blocks turns the mean x of a randomized test into 3x^2 - 2x^3. For the converse,
-- geometric Hahn-Banach separates the open convex set tv p q < 1/3 from the mixtures; the separating functional,
-- rescaled, is a test with means 5/12 and at least 7/12, and two majority votes push these past 1/3 and 2/3.
theorem W {A X} [Fintype X] (P : (A → ℝ) → X → ℝ) {t : X → ℝ} (h : t ∈ Set.Icc 0 1) : ∃ v ∈ Set.Icc 0 1,
    ∀ q, P q ∈ stdSimplex ℝ X → avg (P q) t ≤ 1 ∧ triple P q ∈ stdSimplex ℝ _ ∧ avg (triple P q) v = 3 * avg (P q) t ^ 2 - 2 * avg (P q) t ^ 3 := by
  have k i : 0 ≤ t i ∧ t i ≤ 1 := ⟨h.1 i, h.2 i⟩
  refine ⟨fun x => t x.1 * t x.2.1 + t x.1 * t x.2.2 + t x.2.1 * t x.2.2 - 2 * (t x.1 * t x.2.1 * t x.2.2), ?_, fun q h => ?_⟩
  · constructor <;> intro x <;> have ⟨a, b⟩ := k x.1 <;> have ⟨c, d⟩ := k x.2.1 <;> have ⟨e, f⟩ := k x.2.2 <;> simp
    · have : 0 ≤ t x.1 * t x.2.1 * (1 - t x.2.2) + t x.1 * t x.2.2 * (1 - t x.2.1) + t x.2.1 * t x.2.2 := by positivity
      linarith
    · have : 0 ≤ (1 - t x.1) * (1 - t x.2.1) * t x.2.2 + (1 - t x.1) * (1 - t x.2.2) * t x.2.1 + (1 - t x.2.1) * (1 - t x.2.2) := by positivity
      linarith
  have e (f g h : X → ℝ) : ∑ x, triple P q x * (f x.1 * g x.2.1 * h x.2.2) = avg (P q) f * avg (P q) g * avg (P q) h := by
    rw [mul_assoc]
    trans ∑ x : X × X × X, P q x.1 * f x.1 * (P q x.2.1 * g x.2.1 * (P q x.2.2 * h x.2.2))
    · congr! 1
      simp only [triple]
      ring
    · simp only [avg, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  have o : avg (P q) 1 = 1 := by simpa [avg] using h.2
  have a := e 1 1 1
  have b := e t t 1
  have c := e 1 t t
  have d := e t 1 t
  have f := e t t t
  simp [o] at a b c d f
  refine ⟨h.2 ▸ sum_le_sum fun i _ => mul_le_of_le_one_right (h.1 i) (k i).2, ⟨fun x => mul_nonneg (mul_nonneg (h.1 _) (h.1 _)) (h.1 _), a⟩, ?_⟩
  simp only [avg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ (2:ℝ), ← mul_sum] at *
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_412641.main := by
  classical
  intro A _ D H ε _ _ n
  have I q (h : q ∈ stdSimplex ℝ A) : iid n q ∈ stdSimplex ℝ _ :=
    ⟨fun x => prod_nonneg fun i _ => h.1 _, by simpa [iid, h.2] using (Fintype.sum_pow q n).symm⟩
  generalize iid n = P at *
  refine ⟨fun ⟨t, k, a, b⟩ Q h => ?_, fun c => ?_⟩
  · have h : Q ∈ {Q | 2/3 ≤ avg Q t} := convexHull_min (by rintro _ ⟨q, h, rfl⟩; exact b q h)
      (convex_halfSpace_ge ⟨by simp [avg, add_mul, sum_add_distrib], by simp [avg, mul_assoc, mul_sum]⟩ _) h
    have : avg Q t ≤ avg (P D) t + tv (P D) Q := by
      simp only [avg, tv, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have j : 0 ≤ t i := k.1 i
      have l : t i ≤ 1 := k.2 i
      cases max_cases (Q i - P D i) 0 <;> nlinarith
    linarith [h.out]
  obtain e | ⟨r, R⟩ := (alternatives D ε).eq_empty_or_nonempty
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [avg], by simp [e]⟩
  have O := I D H
  have ⟨g, k, b⟩ : ∃ g, (∀ i, 0 ≤ g i ∧ g i ≤ 1/2) ∧ ∀ q ∈ alternatives D ε, avg (P D) g + 1/6 ≤ avg (P q) g := by
    generalize P D = p at *
    obtain ⟨f, u, a, b⟩ := geometric_hahn_banach_open (s := {q | tv p q < 1/3}) (t := convexHull ℝ (P '' alternatives D ε)) (by
        intro q h r k a b i j l
        refine lt_of_le_of_lt (b := a * tv p q + b * tv p r) ?_ (convex_Iio (𝕜 := ℝ) (1/3 : ℝ) h k i j l)
        simp only [tv, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun x _ => max_le ?_ (by positivity)
        simp
        linear_combination a * le_max_left (q x - p x) 0 + b * le_max_left (r x - p x) 0 + p x * l)
      (isOpen_lt (by unfold tv; fun_prop) continuous_const) (convex_convexHull ..)
      (Set.disjoint_left.2 fun q h k => h.not_ge (c q k))
    have K := sub_pos.2 (a p (by simp [tv]))
    let g i := f (fun j => if i = j then 1 else 0) / (6 * (u - f p))
    have F x : avg x g = f x / (6 * (u - f p)) := by
      rw [← f.coe_coe, f.toLinearMap.pi_apply_eq_sum_univ x]
      simp [avg, g, sum_div, mul_div_assoc]
    refine ⟨g, fun i => ?_, fun q h => ?_⟩
    · have B s (h : s < 1/3) : s * g i < 1/6 := by
        have := a (p + s • fun j => if i = j then 1 else 0) (by simpa [tv, apply_ite (max · (0:ℝ))] using h)
        rw [map_add, map_smul, smul_eq_mul] at this
        simp only [g]
        field_simp
        linarith
      generalize g i = x at *
      constructor <;> by_contra! l
      · have := B x⁻¹ (by linarith [inv_lt_zero.2 l])
        rw [inv_mul_cancel₀ l.ne] at this
        linarith
      · have := B (x⁻¹ / 6) (by linarith [inv_strictAnti₀ (by simp) l])
        rw [div_mul_eq_mul_div, inv_mul_cancel₀ (by linarith)] at this
        exact this.false
    · rw [F, F]
      have := b _ (subset_convexHull ℝ _ ⟨q, h, rfl⟩)
      field_simp
      linarith
  have L q (h : P q ∈ stdSimplex ℝ _) c : avg (P q) (fun i => g i + c) = avg (P q) g + c := by
    simp [avg, mul_add, sum_add_distrib, ← sum_mul, h.2]
  have o : avg (P r) (fun i => g i + 1/2) ≤ 1 := (sum_le_sum fun i _ => mul_le_of_le_one_right ((I _ R.1).1 i) (by linarith [k i])).trans_eq (I _ R.1).2
  have : 0 ≤ avg (P D) g := sum_nonneg fun i _ => mul_nonneg (O.1 i) (k i).1
  rw [L _ (I _ R.1)] at o
  have := b r R
  obtain ⟨s, S, T⟩ := W P (t := fun i => g i + (5/12 - avg (P D) g)) (by
    constructor <;> intro i <;> have := k i <;> simp <;> linarith!)
  obtain ⟨v, V, U⟩ := W _ S
  refine ⟨v, V, ?_, fun q h => ?_⟩
  · rw [(U _ (T _ O).2.1).2.2, (T _ O).2.2, L _ O]
    norm_num
  have i := I q h.1
  have ⟨l, m, j⟩ := T _ i
  have ⟨k, _, n⟩ := U _ m
  have := b q h
  rw [n]
  rw [j] at *
  rw [L _ i] at *
  have := mul_nonneg (by linarith : 0 ≤ avg (P q) g + (5/12 - avg (P D) g) - 7/12) (sub_nonneg.2 l)
  generalize avg (P q) g + _ = x at *
  have : 0.62 ≤ 3 * x^2 - 2*x^3 := by nlinarith
  have := mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 k)
  nlinarith
