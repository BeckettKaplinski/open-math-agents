import OMAStatements.S_oeis_a317358_c2

open OMA.S_oeis_a317358_c2 Finset

/-- 若所有非零剩余类的幂都为 1，则素因子 p 也满足原同余，违反最小性。 -/
private theorem avoids {n k : ℕ} (ha : a n = k) (hk : 1 < k) (hc : ¬ k.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ k) :
    ∃ x : ZMod p, x ≠ 0 ∧ x ^ (k - 1) ≠ 1 := by
  have hq : qualifies n k := by
    rw [← ha]
    apply Nat.sInf_mem (s := {j | qualifies n j})
    by_contra he
    unfold a at ha
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at ha
    omega
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hall
  have hsum : (∑ i ∈ Icc 1 n, i ^ (k - 1)) ≡ n [MOD k] := hq.2
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hsum.of_dvd hd)
  push_cast at he
  have hsmall : qualifies n p := by
    refine ⟨hp.one_lt, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast
    rw [← he]
    apply sum_congr rfl
    intro i _
    by_cases hi : (i : ZMod p) = 0
    · rw [hi, zero_pow (by have := hp.one_lt; omega), zero_pow (by omega)]
    · rw [ZMod.pow_card_sub_one_eq_one hi, hall _ hi]
  have hle : a n ≤ p := Nat.sInf_le (s := {j | qualifies n j}) hsmall
  exact hc ((show p = k from le_antisymm (Nat.le_of_dvd (by omega) hd) (ha ▸ hle)) ▸ hp)

/-- 单位乘法置换所有剩余类。若幂和非零，其加法阶的任一素因子都会违反上面的限制。 -/
private theorem fullSum {n k : ℕ} (ha : a n = k) (hk : 1 < k) (hc : ¬ k.Prime) :
    k ∣ ∑ i ∈ Ico 1 k, i ^ (k - 1) := by
  let : NeZero k := ⟨by omega⟩
  let S := ∑ i : ZMod k, i ^ (k - 1)
  have hs : S = 0 := by
    by_contra hne
    have ho : addOrderOf S ≠ 1 := by
      intro h
      have := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
      exact hne (by simpa using this)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
    have hd : p ∣ k := hpd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]))
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx, hxpow⟩ := avoids ha hk hc hp hd
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (Units.mk0 x hx)
    have hu' : (u.val.val : ZMod p) = x := by
      have h := congrArg Units.val hu
      rw [ZMod.unitsMap_def] at h
      change ZMod.castHom hd (ZMod p) u.val = x at h
      rw [← h, ← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val]
    have hmul : u.val ^ (k - 1) * S = S := by
      unfold S
      rw [mul_sum]
      simp_rw [← mul_pow]
      exact Equiv.sum_comp u.mulLeft (fun i => i ^ (k - 1))
    have hann : (addOrderOf S : ℤ) ∣ (u.val.val : ℤ) ^ (k - 1) - 1 := by
      apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
      rw [zsmul_eq_mul]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_mul, hmul, one_mul, sub_self]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((Int.natCast_dvd_natCast.mpr hpd).trans hann)
    push_cast at hz
    rw [hu'] at hz
    exact hxpow (sub_eq_zero.mp hz)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [← hs]
  unfold S
  have he : Ico 1 k = (range k).erase 0 := by
    ext i
    simp only [mem_Ico, mem_erase, mem_range]
    omega
  have h0 := sum_erase_add (range k) (fun i : ℕ => (i : ZMod k) ^ (k - 1))
    (mem_range.mpr (show 0 < k by omega))
  simp only [Nat.cast_zero, zero_pow (show k - 1 ≠ 0 by omega), add_zero] at h0
  rw [he, h0]
  symm
  apply sum_bij (fun x _ => x.val)
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun x _ y _ h => by simpa using congrArg (Nat.cast : ℕ → ZMod k) h
  · intro i hi
    exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

/-- 在 d³ = 0 时展开到二次项，两边乘 2 以避免除法。 -/
private theorem expansion {R : Type} [CommRing R] (x d : R) (hd : d ^ 3 = 0) (m : ℕ) :
    2 * (x + d) ^ (m + 2) =
      2 * x ^ (m + 2) + 2 * (m + 2 : R) * d * x ^ (m + 1) +
      (m + 2 : R) * (m + 1) * d ^ 2 * x ^ m := by
  induction m with
  | zero => norm_num; ring
  | succ m ih =>
    rw [show m.succ + 2 = (m + 2) + 1 by omega, pow_succ (x + d),
      ← mul_assoc, ih]
    push_cast
    ring_nf
    simp [hd]

/-- 模 k³ 配对 i 和 k − i，二次项的系数含有因子 k。 -/
private theorem paired {k : ℕ} (hk : 1 < k) (ho : Odd k) (x : ZMod (k ^ 3)) :
    2 * (x ^ k + ((k : ZMod (k ^ 3)) - x) ^ k) =
      2 * (k : ZMod (k ^ 3)) ^ 2 * x ^ (k - 1) := by
  have hd : (k : ZMod (k ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := expansion (-x) (k : ZMod (k ^ 3)) hd (k - 2)
  have he : Even (k - 1) := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, by omega⟩
  have hc : ((k - 2 : ℕ) : ZMod (k ^ 3)) + 2 = k := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod (k ^ 3)) (show k - 2 + 2 = k by omega)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega,
    hc, ho.neg_pow, he.neg_pow, add_comm (-x), ← sub_eq_add_neg] at h
  rw [mul_add, h]
  ring_nf
  simp [hd]

theorem OMA.solution : type_of% @OMA.S_oeis_a317358_c2.main := by
  intro n _ k ha hk hc
  have h2 : ¬ 2 ∣ k := by
    intro hd
    obtain ⟨x, hx, hxpow⟩ := avoids ha hk hc Nat.prime_two hd
    have hx1 : x = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hx
    exact hxpow (by rw [hx1, one_pow])
  have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
  have hcop := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_right 3).symm
  apply hcop.dvd_of_dvd_mul_left
  apply hcop.dvd_of_dvd_mul_left
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have href : (∑ i ∈ Ico 1 k, (i : ZMod (k ^ 3)) ^ k) =
      ∑ i ∈ Ico 1 k, ((k : ZMod (k ^ 3)) - i) ^ k := by
    symm
    apply sum_bij (fun i _ => k - i)
    · simp only [mem_Ico]; intros; omega
    · simp only [mem_Ico]; intros; omega
    · intro i hi
      simp only [mem_Ico] at hi
      exact ⟨k - i, mem_Ico.mpr (by omega), by omega⟩
    · intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le]
  have hsum := sum_congr (s₁ := Ico 1 k) rfl
    (fun (i : ℕ) _ => paired hk ho (i : ZMod (k ^ 3)))
  rw [← mul_sum, sum_add_distrib, ← href, ← two_mul, ← mul_sum] at hsum
  rw [hsum]
  have hz : k ^ 3 ∣ k ^ 2 * (∑ i ∈ Ico 1 k, i ^ (k - 1)) := by
    rw [pow_succ k 2]
    exact Nat.mul_dvd_mul_left _ (fullSum ha hk hc)
  have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  push_cast at hz'
  rw [mul_assoc, hz', mul_zero]
