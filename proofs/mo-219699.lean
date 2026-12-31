import OMAStatements.S_mo_219699
import Mathlib

open OMA.S_mo_219699

open Polynomial

/-- Termwise bound for a finite binomial-type sum. -/
lemma sumbound_mo219699 (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (2 * m + 1))
    (g : ℕ → ℝ) (B : ℝ) (hg : ∀ j ∈ s, |g j| ≤ B) (hB : 0 ≤ B) :
    |∑ j ∈ s, ((2 * m).choose j : ℝ) * g j| ≤ 4 ^ m * B := by
  calc |∑ j ∈ s, ((2 * m).choose j : ℝ) * g j|
      ≤ ∑ j ∈ s, |((2 * m).choose j : ℝ) * g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, ((2 * m).choose j : ℝ) * B := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hg j hj) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ) * B := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro j _ _; positivity
    _ = 4 ^ m * B := by
        rw [← Finset.sum_mul]
        have h := Nat.sum_range_choose (2 * m)
        have h' : (∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ)) = 2 ^ (2 * m) := by
          exact_mod_cast h
        rw [h', pow_mul]; norm_num

/-- The Bernstein-type step polynomial of degree `2m`. -/
lemma bern_mo219699 (m : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ 2 * m ∧
    (∀ v : ℝ, |v| ≤ 1 / 16 → |P.eval v| ≤ (1 / 3) ^ m) ∧
    (∀ v : ℝ, |v - 1| ≤ 1 / 16 → |P.eval v - 1| ≤ (1 / 3) ^ m) := by
  set s := (Finset.range (2 * m + 1)).filter (fun j => m < j) with hs
  set t := (Finset.range (2 * m + 1)).filter (fun j => ¬ m < j) with ht
  have key : (289 / 1024 : ℝ) ^ m ≤ (1 / 3) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have e4 : (4 : ℝ) ^ m * ((1 / 16) ^ m * (17 / 16) ^ (2 * m)) = (289 / 1024) ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num
  have term (v w : ℝ) (a b : ℕ) (hv : |v| ≤ 1/16) (e : v+w=1)
      (ha : m ≤ a) (hb : b ≤ 2*m) :
      |v^a * w^b| ≤ (1/16)^m * (17/16)^(2*m) := by
    have hw : |w| ≤ 17/16 := by
      rw [abs_le] at hv ⊢
      constructor <;> linarith
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul
      ((pow_le_pow_of_le_one (abs_nonneg _) (by linarith : |v| ≤ 1) ha).trans
        (pow_le_pow_left₀ (abs_nonneg _) hv _))
      ((pow_le_pow_left₀ (abs_nonneg _) hw _).trans (pow_le_pow_right₀ (by norm_num) hb))
      (by positivity) (by positivity)
  refine ⟨∑ j ∈ s, C ((2 * m).choose j : ℝ) * X ^ j * (1 - X) ^ (2 * m - j), ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ 2 * m := by
      simp only [hs, Finset.mem_filter, Finset.mem_range] at hj; omega
    refine natDegree_mul_le.trans ((add_le_add ?_ ?_).trans (Nat.add_sub_of_le hj').le)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    · refine natDegree_pow_le.trans ?_
      have h : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left (2*m-j) h
  · intro v hv
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, mul_assoc]
    refine le_trans ?_ key
    rw [← e4]
    refine sumbound_mo219699 m s (Finset.filter_subset _ _) _ _ ?_ (by positivity)
    intro j hj
    exact term _ _ _ _ hv (by ring) (Finset.mem_filter.mp hj).2.le (by omega)
  · intro v hv
    let g := fun j => ((2*m).choose j : ℝ) * (v^j * (1-v)^(2*m-j))
    have hall : (∑ j ∈ s, g j) + (∑ j ∈ t, g j) = 1 := by
      rw [hs, ht, Finset.sum_filter_add_sum_filter_not]
      have h := (add_pow v (1-v) (2*m)).symm
      rw [show v+(1-v)=1 by ring, one_pow] at h
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by dsimp [g]; ring) h
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, mul_assoc]
    rw [abs_sub_comm, sub_eq_iff_eq_add'.mpr hall.symm]
    refine le_trans ?_ key
    rw [← e4]
    refine sumbound_mo219699 m t (Finset.filter_subset _ _) (fun j => v^j * (1-v)^(2*m-j)) _ ?_ (by positivity)
    intro j hj
    simp only [ht, Finset.mem_filter, Finset.mem_range] at hj
    rw [abs_sub_comm] at hv
    rw [mul_comm (v^j)]
    exact term _ _ _ _ hv (by ring) (by omega) (by omega)

lemma err_mo219699 (s Δ w η ε K : ℝ) (hs : 0 ≤ s) (hw : |w| ≤ η) (hη1 : η ≤ 1) (hη0 : 0 ≤ η)
    (hK : |Δ| * (2 * s + |Δ|) ≤ K) (hKε : K * η ≤ ε) : |(s + Δ * w) ^ 2 - s ^ 2| ≤ ε := by
  rw [show (s + Δ * w) ^ 2 - s ^ 2 = Δ * w * (2 * s + Δ * w) by ring, abs_mul, abs_mul]
  have h1 : |2 * s + Δ * w| ≤ 2 * s + |Δ| := by
    calc |2 * s + Δ * w| ≤ |2 * s| + |Δ * w| := abs_add_le _ _
      _ = 2 * s + |Δ| * |w| := by rw [abs_of_nonneg (show (0:ℝ) ≤ 2 * s by linarith), abs_mul]
      _ ≤ 2 * s + |Δ| * 1 := by gcongr; linarith
      _ = 2 * s + |Δ| := by ring
  calc |Δ| * |w| * |2 * s + Δ * w| ≤ |Δ| * η * (2 * s + |Δ|) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) h1 (abs_nonneg _)
          (by positivity)
    _ = η * (|Δ| * (2 * s + |Δ|)) := by ring
    _ ≤ η * K := mul_le_mul_of_nonneg_left hK hη0
    _ = K * η := by ring
    _ ≤ ε := hKε

lemma core_mo219699 (y0 y1 a b c d L R : ℝ) (f : ℝ → ℝ) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hf : ContinuousOn f (Set.Icc L R))
    (h0 : ∀ x ∈ Set.Icc a b, f x = 0) (h1 : ∀ x ∈ Set.Icc c d, f x = 1)
    (hab : Set.Icc a b ⊆ Set.Icc L R) (hcd : Set.Icc c d ⊆ Set.Icc L R) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ C * Real.log (1 / ε) ∧
        (∀ x : ℝ, 0 ≤ p.eval x) ∧
        (∀ x ∈ Set.Icc a b, |p.eval x - y0| ≤ ε) ∧
        (∀ x ∈ Set.Icc c d, |p.eval x - y1| ≤ ε) := by
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn L R f hf (1 / 16) (by norm_num)
  set s0 := Real.sqrt y0 with hs0
  set s1 := Real.sqrt y1 with hs1
  have hs0n : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs1n : 0 ≤ s1 := Real.sqrt_nonneg _
  set Δ := s1 - s0 with hΔ
  set K := 1 + |Δ| * (2 * s0 + 2 * s1 + |Δ|) with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) := by positivity
    linarith
  have hK0 : |Δ| * (2 * s0 + |Δ|) ≤ K := by
    have : |Δ| * (2 * s0 + |Δ|) ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hK1' : |Δ| * (2 * s1 + |Δ|) ≤ K := by
    have : |Δ| * (2 * s1 + |Δ|) ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  set D := r.natDegree with hD
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have lK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨4 * D * ((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2), ?_⟩
  intro ε hε hε2
  set m := ⌈Real.log (K / ε) / Real.log 3⌉₊ with hm
  obtain ⟨P, hPdeg, hP0, hP1⟩ := bern_mo219699 m
  have hKε0 : 0 < K / ε := by positivity
  have hlKε : Real.log (K / ε) = Real.log K - Real.log ε :=
    Real.log_div (by linarith) hε.ne'
  have hlam : Real.log (1 / ε) = - Real.log ε := by rw [one_div, Real.log_inv]
  have hlam2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlKε0 : 0 ≤ Real.log (K / ε) := by rw [hlKε]; linarith
  -- the error is at most (1/3)^m, and K (1/3)^m ≤ ε
  have h3m : K / ε ≤ (3 : ℝ) ^ m := by
    have hm1 : Real.log (K / ε) / Real.log 3 ≤ m := Nat.le_ceil _
    have hm2 : Real.log (K / ε) ≤ m * Real.log 3 := by rwa [div_le_iff₀ l3] at hm1
    calc K / ε = Real.exp (Real.log (K / ε)) := (Real.exp_log hKε0).symm
      _ ≤ Real.exp (m * Real.log 3) := Real.exp_le_exp.mpr hm2
      _ = (3 : ℝ) ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hη0 : (0 : ℝ) ≤ (1 / 3) ^ m := by positivity
  have hη1 : ((1 : ℝ) / 3) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hKη : K * (1 / 3) ^ m ≤ ε := by
    have h3 : (0 : ℝ) < 3 ^ m := by positivity
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ h3]
    rw [div_le_iff₀ hε] at h3m
    linarith
  set q : ℝ[X] := C s0 + C Δ * P.comp r with hq
  have hqe : ∀ x, q.eval x = s0 + Δ * P.eval (r.eval x) := by
    intro x; simp [hq, eval_comp]
  refine ⟨q ^ 2, ?_, ?_, ?_, ?_⟩
  · have hdq : q.natDegree ≤ 2 * m * D := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_comp_le.trans ?_
      exact Nat.mul_le_mul_right _ hPdeg
    have hdp : (q ^ 2).natDegree ≤ 4 * m * D := by
      refine natDegree_pow_le.trans ?_
      calc 2 * q.natDegree ≤ 2 * (2 * m * D) := Nat.mul_le_mul_left _ hdq
        _ = 4 * m * D := by ring
    have hdpR : ((q ^ 2).natDegree : ℝ) ≤ 4 * m * D := by exact_mod_cast hdp
    have hmR : (m : ℝ) ≤ ((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2) *
        Real.log (1 / ε) := by
      have hm3 : (m : ℝ) < Real.log (K / ε) / Real.log 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      have e1 : Real.log K ≤ Real.log K / Real.log 2 * Real.log (1 / ε) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ l2]
        exact mul_le_mul_of_nonneg_left hlam2 lK
      have e2 : 1 ≤ 1 / Real.log 2 * Real.log (1 / ε) := by
        rw [one_div_mul_eq_div, le_div_iff₀ l2]; linarith
      have e3 : Real.log (K / ε) / Real.log 3 ≤
          (Real.log K / Real.log 2 + 1) / Real.log 3 * Real.log (1 / ε) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ l3.le
        rw [hlKε]; nlinarith
      nlinarith
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    calc ((q ^ 2).natDegree : ℝ) ≤ 4 * m * D := hdpR
      _ = 4 * D * m := by ring
      _ ≤ 4 * D * (((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2) *
          Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hmR (by positivity)
      _ = _ := by ring
  · intro x; rw [eval_pow]; positivity
  · intro x hx
    have hr0 : |r.eval x| ≤ 1 / 16 := by
      have := hr x (hab hx); rw [h0 x hx, sub_zero] at this; exact this.le
    have hu := hP0 _ hr0
    rw [eval_pow, hqe, show y0 = s0 ^ 2 from (Real.sq_sqrt hy0).symm]
    exact err_mo219699 s0 Δ _ _ ε K hs0n hu hη1 hη0 hK0 hKη
  · intro x hx
    have hr1 : |r.eval x - 1| ≤ 1 / 16 := by
      have := hr x (hcd hx); rw [h1 x hx] at this; exact this.le
    have hu := hP1 _ hr1
    rw [eval_pow, hqe, show y1 = s1 ^ 2 from (Real.sq_sqrt hy1).symm,
      show s0 + Δ * P.eval (r.eval x) = s1 + Δ * (P.eval (r.eval x) - 1) by rw [hΔ]; ring]
    exact err_mo219699 s1 Δ _ _ ε K hs1n hu hη1 hη0 hK1' hKη

theorem OMA.solution : type_of% @OMA.S_mo_219699.main := by
  intro y0 y1 a b c d hy0 hy1 _ hab hcd hdisj
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_Icc isClosed_Icc hdisj
  exact core_mo219699 y0 y1 a b c d (min a c) (max b d) f hy0 hy1
    f.continuous.continuousOn (fun _ h => h0 h) (fun _ h => h1 h)
    (Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
    (Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
