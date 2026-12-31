import OMAStatements.S_oeis_a329662_c2

open OMA.S_oeis_a329662_c2
open Filter

/-!
依次跟踪最大素因子 1249、5、3 的替换。由于 1250 = 2 · 5^4，
每个 1249 最终贡献 9 步。这给出了整条子序列 a(9m) 的上界。
-/

private def FactorsLe (p r : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ r → q ≤ p

private lemma factors_pow {b p : ℕ} (hb : 0 < b) (h : b ≤ p) (i : ℕ) :
    FactorsLe p (b ^ i) := by
  intro q hq hd
  exact (Nat.le_of_dvd hb (hq.dvd_of_dvd_pow hd)).trans h

private lemma factors_mul {p r s : ℕ} (hr : FactorsLe p r) (hs : FactorsLe p s) :
    FactorsLe p (r * s) := by
  intro q hq hd
  exact (hq.dvd_mul.mp hd).elim (hr q hq) (hs q hq)

/-- p 是最大素因子且 p > 2，因此替换 p 为 p+1 恰好消耗一步。 -/
private lemma hit_step {p r n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : 0 < r)
    (hfac : FactorsLe p r) (h : A331410 ((p + 1) * r) n) :
    A331410 (p * r) (n + 1) := by
  have hmax : (p * r).primeFactors.sup id = p := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
      rcases hq'.dvd_mul.mp hd with hqp | hqr
      · exact Nat.le_of_dvd hp.pos hqp
      · exact hfac q hq' hqr
    · have hmem : p ∈ (p * r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p r, (mul_pos hp.pos hr).ne'⟩
      exact Finset.le_sup (f := id) hmem
  have hs : step (p * r) = (p + 1) * r := by
    unfold step
    rw [hmax, Nat.mul_div_cancel_left _ hp.pos, add_one_mul]
  constructor
  · obtain ⟨m, hm⟩ := h.1
    exact ⟨m, by rw [Function.iterate_succ_apply, hs, hm]⟩
  · rintro i ⟨m, hm⟩
    cases i with
    | zero =>
      change p * r = 2 ^ m at hm
      have hd : p ∣ 2 ^ m := hm ▸ dvd_mul_right p r
      exact absurd (Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd))
        (not_le.mpr hp2)
    | succ i =>
      rw [Function.iterate_succ_apply, hs] at hm
      exact Nat.succ_le_succ (h.2 (show i ∈ {j : ℕ | ∃ e : ℕ, step^[j] ((p + 1) * r) = 2 ^ e}
        from ⟨m, hm⟩))

private lemma hit_three (i k : ℕ) : A331410 (3 ^ i * 2 ^ k) i := by
  induction i generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨⟨k, rfl⟩, fun _ _ => Nat.zero_le _⟩
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    apply hit_step (by norm_num) (by decide) (by positivity)
      (factors_mul (factors_pow (by decide) (by decide) i)
        (factors_pow (by decide) (by decide) k))
    convert ih (k + 2) using 1
    rw [pow_add]
    ring

private lemma hit_five (i j k : ℕ) :
    A331410 (5 ^ i * (3 ^ j * 2 ^ k)) (2 * i + j) := by
  induction i generalizing j k with
  | zero => simpa using hit_three j k
  | succ i ih =>
    rw [pow_succ', mul_assoc, show 2 * (i + 1) + j = 2 * i + (j + 1) + 1 by omega]
    apply hit_step (by norm_num) (by decide) (by positivity)
      (factors_mul (factors_pow (by decide) (by decide) i)
        (factors_mul (factors_pow (by decide) (by decide) j)
          (factors_pow (by decide) (by decide) k)))
    convert ih (j + 1) (k + 1) using 1
    simp only [pow_succ]
    ring

private lemma hit_1249 (i j k : ℕ) :
    A331410 (1249 ^ i * (5 ^ j * 2 ^ k)) (9 * i + 2 * j) := by
  induction i generalizing j k with
  | zero => simpa using hit_five j 0 k
  | succ i ih =>
    rw [pow_succ', mul_assoc, show 9 * (i + 1) + 2 * j = 9 * i + 2 * (j + 4) + 1 by omega]
    apply hit_step (by norm_num) (by decide) (by positivity)
      (factors_mul (factors_pow (by decide) (by decide) i)
        (factors_mul (factors_pow (by decide) (by decide) j)
          (factors_pow (by decide) (by decide) k)))
    convert ih (j + 4) (k + 1) using 1
    simp only [pow_add]
    ring

/-- 对每个 n，位置 3^n 给出一个实际出现，因此取下确界确实得到正整数位置。 -/
private lemma first_mem (n : ℕ) : 1 ≤ a n ∧ A331410 (a n) n := by
  refine Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ A331410 k n}) ?_
  exact ⟨3 ^ n, show 0 < 3 ^ n by positivity, by simpa using hit_three n 0⟩

private lemma upper (m : ℕ) : a (9 * m) ≤ 1249 ^ m := by
  unfold a
  apply Nat.sInf_le
  exact ⟨show 0 < 1249 ^ m by positivity, by simpa using hit_1249 m 0 0⟩

/-- 选择有理数 111/50，使它小于 √5 且九次幂大于 1249。 -/
private lemma ratio_not_sqrt_five :
    ¬ Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (nhds (Real.sqrt 5)) := by
  intro h
  have hs : (111 / 50 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 _ hs)
  -- 从 9N 开始逐次使用比值下界，便于在 9 的倍数处比较。
  have lower (k : ℕ) : (111 / 50 : ℝ) ^ k ≤ (a (9 * N + k) : ℝ) := by
    induction k with
    | zero =>
      rw [pow_zero, add_zero]
      exact_mod_cast (first_mem (9 * N)).1
    | succ k ih =>
      have hpos : (0 : ℝ) < a (9 * N + k) := by
        exact_mod_cast (show 0 < a (9 * N + k) from (first_mem _).1)
      have hstep := (lt_div_iff₀ hpos).mp (hN (9 * N + k) (by omega))
      rw [pow_succ', ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans hstep.le
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((1249 : ℝ) ^ N)
    (show 1 < (111 / 50 : ℝ) ^ 9 / 1249 by norm_num)
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add, ← pow_mul] at hm
  apply (not_le.mpr hm)
  calc
    (111 / 50 : ℝ) ^ (9 * m) ≤ (a (9 * N + 9 * m) : ℝ) := lower (9 * m)
    _ = (a (9 * (N + m)) : ℝ) := by rw [Nat.mul_add]
    _ ≤ (1249 : ℝ) ^ (N + m) := by exact_mod_cast upper (N + m)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329662_c2.main) := by
  intro h
  exact ratio_not_sqrt_five h.2
