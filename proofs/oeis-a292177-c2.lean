import OMAStatements.S_oeis_a292177_c2

open HahnSeries Finset Filter OMA.S_oeis_a292177_c2

namespace A292177

noncomputable section

/- 展开二项式，先按选取含 x^K 的项的次数 i 分类。
i ≥ 2 时次数已超过目标。一次项的条件留给正负两种指标分别验证。 -/
private lemma drop_shift {p K : ℕ} (hK : p < K) (u a b m : ℕ) (r c : ℚ)
    (hlin : 1 ≤ m → p = b + (m - 1) * a + u → c = 0) :
    ((single ((b : ℤ) + K) c + single (a : ℤ) r) ^ m).coeff
        ((p : ℤ) + K - u) =
      (single (a : ℤ) r ^ m).coeff ((p : ℤ) + K - u) := by
  rw [add_pow, coeff_sum, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i hi hi0
  have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← single_zero_natCast, coeff_mul_single_zero, single_pow, single_pow,
    single_mul_single, nsmul_eq_mul, nsmul_eq_mul, coeff_single]
  split_ifs with he
  · rw [sub_eq_iff_eq_add] at he
    have hd : p + K = i * (b + K) + (m - i) * a + u := by exact_mod_cast he
    by_cases hi1 : i = 1
    · subst i
      rw [one_mul] at hd
      rw [hlin him (by omega), pow_one, zero_mul, zero_mul]
    · have hlarge := Nat.mul_le_mul_right (b + K) (show 2 ≤ i by omega)
      omega
  · exact zero_mul _

/- cell j d 是去掉扰动后正指标 d 的第 j 个二项式项在目标次数的系数。
它也等于负指标 -(j+1) 的展开中第 d-j 项的相反数。 -/
private def cell (p K j d : ℕ) : ℚ :=
  if p + K = d * (j + 1) then (-1 : ℚ) ^ j * (d.choose j : ℚ) else 0

private lemma pos_coeff {p K : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : p < K)
    (d : ℕ) :
    (summand K (d : ℤ)).coeff (p : ℤ) = ∑ j ∈ range (d+1), cell p K j d := by
  let c := ((d : ℤ) : ℚ) * (((d : ℤ) : ℚ) + 1) / 6
  have hbase : (1 - single (d : ℤ) (1 : ℚ) + single ((d : ℤ) + K) c) =
      (single ((d : ℤ) + K) c + single (d : ℤ) (-1 : ℚ)) + 1 := by
    rw [single_neg]
    abel
  unfold summand
  rw [coeff_single_mul, one_mul, show (p : ℤ) - (d - K : ℤ) = (p : ℤ) + K - d by ring,
    zpow_natCast, hbase, add_pow, coeff_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  have hlin : 1 ≤ j → p = d + (j - 1) * d + d → c = 0 := by
    intro hj1 he
    have hd : d ∣ p := by rw [he]; exact dvd_add (dvd_add dvd_rfl (dvd_mul_left _ _)) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd d hd with h | h
    · subst d
      rw [mul_one] at he
      omega
    · omega
  rw [one_pow, mul_one, ← single_zero_natCast, coeff_mul_single_zero,
    drop_shift hK d d d j (-1) c hlin, single_pow, nsmul_eq_mul, coeff_single]
  have hiff : (p : ℤ) + K - d = j * (d : ℤ) ↔ p + K = d * (j + 1) := by
    rw [sub_eq_iff_eq_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm d j]
    norm_cast
  simp only [cell, hiff, ite_mul, zero_mul]

/- 对 n = -m，从括号中提出 -x^(-m)，把剩余部分写成常数项为 1 的级数。 -/
private lemma factor_neg (K m : ℕ) (c : ℚ) :
    single (-(m : ℤ) - K) 1 *
        (1 - single (-(m : ℤ)) 1 + single (-(m : ℤ) + K) c) ^ (-(m : ℤ)) =
      single ((m : ℤ) * m - m - K) ((-1 : ℚ) ^ m) *
        ((1 - (single (K : ℤ) c + single (m : ℤ) 1)) ^ m)⁻¹ := by
  have hbase : 1 - single (-(m : ℤ)) 1 + single (-(m : ℤ) + K) c =
      single (-(m : ℤ)) (-1 : ℚ) * (1 - (single (K : ℤ) c + single (m : ℤ) 1)) := by
    rw [mul_sub, mul_one, mul_add, single_mul_single, single_mul_single]
    simp only [neg_add_cancel, neg_one_mul, single_neg, single_zero_one]
    abel
  rw [hbase, zpow_neg, zpow_natCast, mul_pow, mul_inv, ← mul_assoc, ← inv_pow,
    inv_single, neg_neg, inv_neg, inv_one, single_pow, single_mul_single, one_mul,
    nsmul_eq_mul, show -(m : ℤ) - K + m * (m : ℤ) = (m : ℤ) * m - m - K by ring]

/- 将 (1-X)^(-(j+1)) 的幂级数恒等式沿 X ↦ B 代入。
B 有正阶，因而每个系数的展开是局部有限的。 -/
private lemma inv_coeff (j : ℕ) (B : HahnSeries ℤ ℚ) (hB : 0 < B.orderTop) (g : ℤ) :
    (((1 - B) ^ (j + 1))⁻¹).coeff g =
      ∑ᶠ t : ℕ, ((j + t).choose j : ℚ) * (B ^ t).coeff g := by
  have he := congrArg (PowerSeries.heval B)
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ j)
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.heval_X B hB] at he
  rw [← eq_inv_of_mul_eq_one_left he, PowerSeries.coeff_heval]
  apply finsum_congr
  intro t
  rw [SummableFamily.coeff_def, SummableFamily.powerSeriesFamily_of_orderTop_pos hB,
    PowerSeries.coeff_mk, coeff_smul, smul_eq_mul]

private lemma neg_power {p K : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : p < K)
    (j t : ℕ) (c : ℚ) (hc : j = 0 → c = 0) :
    ((single (K : ℤ) c + single ((j+1 : ℕ) : ℤ) 1) ^ t).coeff
        ((p : ℤ) + K - ((j + 1) * j : ℕ)) =
      if p + K = (j + t) * (j + 1) then 1 else 0 := by
  have hlin : 1 ≤ t → p = 0 + (t - 1) * (j + 1) + (j + 1) * j → c = 0 := by
    intro ht he
    rw [zero_add, Nat.mul_comm (t-1), ← Nat.mul_add] at he
    rcases hp.eq_one_or_self_of_dvd (j+1) ⟨_, he⟩ with hj | hj
    · exact hc (by omega)
    · have hge : 2 ≤ t - 1 + j := by omega
      have := Nat.mul_le_mul_left (j+1) hge
      omega
  have hh := drop_shift hK ((j+1)*j) (j+1) 0 t 1 c hlin
  rw [Nat.cast_zero, zero_add] at hh
  rw [hh, single_pow, nsmul_eq_mul, one_pow, coeff_single, sub_eq_iff_eq_add]
  rw [show (j + t) * (j + 1) = t * (j + 1) + (j + 1) * j by ring]
  norm_cast

private lemma degree_ne {p K N d : ℕ} (hN : p + K < N) (hd : N ≤ d) (j : ℕ) :
    p + K ≠ d * (j + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma neg_coeff {p K N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : p < K)
    (hN : p + K < N) (j : ℕ) :
    (summand K (Int.negSucc j)).coeff (p : ℤ) = -∑ d ∈ Ico j N, cell p K j d := by
  let c := ((-((j+1 : ℕ) : ℤ) : ℤ) : ℚ) * (((-((j+1 : ℕ) : ℤ) : ℤ) : ℚ) + 1) / 6
  have hc : j = 0 → c = 0 := by
    intro hj
    simp [c, hj]
  let B := single (K : ℤ) c + single ((j+1 : ℕ) : ℤ) 1
  have hB : 0 < B.orderTop := by
    apply lt_of_lt_of_le _ min_orderTop_le_orderTop_add
    exact lt_min (lt_orderTop_single (show (0 : ℤ) < K by omega))
      (lt_orderTop_single (show (0 : ℤ) < (↑(j+1 : ℕ) : ℤ) by omega))
  have hdeg : (p : ℤ) - ((↑(j+1 : ℕ) : ℤ) * ↑(j+1 : ℕ) - ↑(j+1 : ℕ) - K) =
      (p : ℤ) + K - ((j+1)*j : ℕ) := by push_cast; ring
  rw [summand, show Int.negSucc j = -((j+1 : ℕ) : ℤ) by omega,
    factor_neg K (j+1) c, coeff_single_mul, hdeg, inv_coeff j B hB]
  simp_rw [show ∀ t : ℕ, (B ^ t).coeff ((p : ℤ) + K - ((j+1)*j : ℕ)) =
      if p + K = (j + t) * (j + 1) then 1 else 0 from
    fun t => neg_power hp hp3 hK j t c hc]
  rw [finsum_eq_sum_of_support_subset _ (s := range (N-j)) ?_, sum_Ico_eq_sum_range,
    Finset.mul_sum, ← sum_neg_distrib]
  · refine sum_congr rfl ?_
    intro t _
    unfold cell
    split_ifs <;> simp [pow_succ]
  · intro t ht
    change t ∈ range (N-j)
    rw [mem_range]
    by_contra h
    have hne := degree_ne hN (show N ≤ j + t by omega) j
    exact ht (by simp [hne])

/- 区间 [-N, N) 同时包含 N 个非负指标和 N 个负指标。
当 N > p+K 时，求和范围再扩大也不会改变目标系数。 -/
private def window (N : ℕ) : Finset ℤ :=
  (range N).image Int.ofNat ∪ (range N).image Int.negSucc

private lemma outside {p K N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : p < K)
    (hN : p + K < N) (n : ℤ) (hn : n ∉ window N) :
    (summand K n).coeff (p : ℤ) = 0 := by
  cases n with
  | ofNat d =>
    have hd : N ≤ d := by
      by_contra! h
      exact hn (mem_union.mpr (.inl (mem_image_of_mem _ (mem_range.mpr h))))
    rw [Int.ofNat_eq_natCast, pos_coeff hp hp3 hK]
    exact sum_eq_zero (fun j _ => if_neg (degree_ne hN hd j))
  | negSucc j =>
    have hj : N ≤ j := by
      by_contra! h
      exact hn (mem_union.mpr (.inr (mem_image_of_mem _ (mem_range.mpr h))))
    rw [neg_coeff hp hp3 hK hN, Ico_eq_empty_of_le hj, sum_empty, neg_zero]

private lemma cancel {p K N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : p < K)
    (hN : p + K < N) :
    ∑ n ∈ window N, (summand K n).coeff (p : ℤ) = 0 := by
  have hd : Disjoint ((range N).image Int.ofNat) ((range N).image Int.negSucc) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨d, _, rfl⟩ := mem_image.mp hn
    obtain ⟨j, _, h⟩ := mem_image.mp hn'
    cases h
  have hi : Function.Injective Int.ofNat := fun _ _ h => Int.ofNat.inj h
  have hj : Function.Injective Int.negSucc := fun _ _ h => Int.negSucc.inj h
  rw [window, sum_union hd, sum_image hi.injOn, sum_image hj.injOn]
  simp_rw [Int.ofNat_eq_natCast, pos_coeff hp hp3 hK, neg_coeff hp hp3 hK hN]
  have htri := sum_Ico_Ico_comm 0 N (cell p K)
  simp only [Nat.Ico_zero_eq_range] at htri
  rw [sum_neg_distrib, htri, add_neg_cancel]

theorem vanish (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ s : Finset ℤ in atTop,
      (∑ n ∈ s, summand K n).coeff (p : ℤ) = 0 := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := ho
    have := hp.two_le
    omega
  filter_upwards [eventually_gt_atTop p] with K hK
  let N := p + K + 1
  have hN : p + K < N := Nat.lt_succ_self _
  filter_upwards [eventually_ge_atTop (window N)] with s hs
  rw [coeff_sum, ← sum_subset (show window N ⊆ s from hs)
    (fun n _ hn => outside hp hp3 hK hN n hn)]
  exact cancel hp hp3 hK hN

end
end A292177

theorem OMA.solution : type_of% @OMA.S_oeis_a292177_c2.main :=
  A292177.vanish
