import OMAStatements.S_oeis_a238373_c2

open OMA.S_oeis_a238373_c2 Function

namespace InwardProof

variable {m n a b c i : ℕ}

private lemma sc_trans (h : sameClass m a b) (g : sameClass m b c) :
    sameClass m a c := by
  unfold sameClass at *
  rcases h with h | h <;> rcases g with g | g <;> simp [h, g]

private lemma sc_symm (h : sameClass m a b) : sameClass m b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private lemma sc_mul (h : sameClass m a b) (c : ℕ) : sameClass m (c * a) (c * b) := by
  unfold sameClass at *
  rcases h with h | h <;> simp [h]

private lemma canonical (ha : a ≤ m) (hb : b ≤ m) (h : sameClass (2*m+1) a b) :
    a = b := by
  rcases h with h | h
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : a < 2*m+1),
      Nat.mod_eq_of_lt (by omega : b < 2*m+1)] at h
    exact h
  · have hz : ((a + b : ℕ) : ZMod (2*m+1)) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    by_cases hp : 0 < a + b
    · have := Nat.le_of_dvd hp hd
      omega
    · omega

private lemma signed_least (m a : ℕ) :
    IsLeast {k : ℕ | 0 < k ∧ sameClass (2*m+1) (2 ^ k * a) a}
      (signedPeriod (2*m+1) a) := by
  have hc : Nat.Coprime 2 (2*m+1) := Nat.coprime_two_left.mpr ⟨m, rfl⟩
  have he := Nat.ModEq.pow_totient hc
  refine ⟨Nat.sInf_mem ⟨Nat.totient (2*m+1), Nat.totient_pos.mpr (by omega), Or.inl ?_⟩,
    fun _ hk => Nat.sInf_le hk⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa using he.mul_right a)

private lemma inward_lt (hi : i < n) : inward n i < n := by
  unfold inward
  split <;> omega

private lemma pfister_lt (hi : i < n) : pfister n i < n := by
  unfold pfister
  split <;> omega

private lemma inverse (hi : i < n) :
    pfister n (inward n i) = i ∧ inward n (pfister n i) = i := by
  unfold pfister inward
  split_ifs <;> omega

private lemma iter_inv {f g : ℕ → ℕ} (hf : ∀ j < n, f j < n)
    (hg : ∀ j < n, g (f j) = j) (hi : i < n) (k : ℕ) : g^[k] (f^[k] i) = i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply f, iterate_succ_apply' g, ih (hf i hi), hg i hi]

private lemma pfister_returns (n : ℕ) :
    returnTimes n (inward n) = returnTimes n (pfister n) := by
  ext k
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have he := iter_inv (f := inward n) (g := pfister n) (fun _ h => inward_lt h)
      (fun _ h => (inverse h).1) hj k
    rwa [h j hj] at he
  · have he := iter_inv (f := pfister n) (g := inward n) (fun _ h => pfister_lt h)
      (fun _ h => (inverse h).2) hj k
    rwa [h j hj] at he

private lemma double_step (ha : a ≤ m) :
    sameClass (2*m+1) (2*a) (inward (m+1) a) := by
  unfold inward
  split
  · exact Or.inl rfl
  · right
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add]
    have he : 2*a + (2*(m+1)-1-2*a) = 2*m+1 := by omega
    rw [he, ZMod.natCast_self]

private lemma iterate_bound (ha : a ≤ m) (k : ℕ) : (inward (m+1))^[k] a ≤ m := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [iterate_succ_apply']
    exact Nat.le_of_lt_succ (inward_lt (Nat.lt_succ_of_le ih))

private lemma double_iter (ha : a ≤ m) (k : ℕ) :
    sameClass (2*m+1) (2^k*a) ((inward (m+1))^[k] a) := by
  induction k with
  | zero => simp [sameClass]
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact sc_trans (sc_mul ih 2) (double_step (iterate_bound ha k))

private lemma iterate_iff (ha : a ≤ m) (hb : b ≤ m) (k : ℕ) :
    (inward (m+1))^[k] a = b ↔ sameClass (2*m+1) (2^k*a) b := by
  have h := double_iter ha k
  exact ⟨fun e => e ▸ h, fun g => canonical (iterate_bound ha k) hb (sc_trans (sc_symm h) g)⟩

private lemma period_eq (ha : a ≤ m) :
    minimalPeriod (inward (m+1)) a = signedPeriod (2*m+1) a := by
  have h := signed_least m a
  have hp : IsPeriodicPt (inward (m+1)) (signedPeriod (2*m+1) a) a :=
    (iterate_iff ha ha _).2 h.1.2
  exact le_antisymm (hp.minimalPeriod_le h.1.1)
    (h.2 ⟨hp.minimalPeriod_pos h.1.1, (iterate_iff ha ha _).1 iterate_minimalPeriod⟩)

private lemma inward_least (hm : 1 ≤ m) :
    IsLeast (returnTimes (m+1) (inward (m+1))) (suborder m) := by
  have h := signed_least m 1
  refine ⟨⟨h.1.1, fun j hj => ?_⟩, fun k hk => h.2 ⟨hk.1, ?_⟩⟩
  · apply (iterate_iff (m := m) (by omega : j ≤ m) (by omega : j ≤ m) _).2
    have he := sc_mul h.1.2 j
    simpa only [suborder, mul_one, one_mul, mul_comm j] using he
  · exact (iterate_iff hm hm _).1 (hk.2 1 (by omega))

/- 由逐张插入得到闭式。标记左边依次是 3,5,…，右边是递减的偶数号牌。 -/
private lemma topped_formula (hi : i < n) :
    toppedInward n i =
      if i < (n-1)/2 then 2*i+2 else if i = (n-1)/2 then 0 else 2*n-1-2*i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [toppedInward]
    split
    all_goals
      split
      · rw [ih (i := i) (by omega)]
        split_ifs <;> omega
      · split
        · split_ifs <;> omega
        · rw [ih (i := i - 1) (by omega)]
          split_ifs <;> omega

/- 将位置 i 平移到 i+2。在 n+3 张牌的变体中，n+2 映到 1，1 映到 2。
原洗法在即将到达 n+2 时直接回到 2。 -/
private lemma topped_step (hi : i < n) :
    toppedInward n i < n ∧
    toppedInward n i + 2 =
      if inward (n+3) (i+2) = n+2 then 2 else inward (n+3) (i+2) := by
  rw [topped_formula hi]
  unfold inward
  split_ifs <;> omega

private lemma topped_bound (hi : i < n) (k : ℕ) : (toppedInward n)^[k] i < n := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (topped_step ih).1

private lemma one_step (n : ℕ) : inward (n+3) 1 = 2 := by
  unfold inward
  split <;> omega

private lemma last_step (n : ℕ) : inward (n+3) (n+2) = 1 := by
  unfold inward
  split <;> omega

private lemma one_period (n : ℕ) :
    minimalPeriod (inward (n+3)) 1 = suborder (n+2) :=
  period_eq (m := n+2) (by omega)

private lemma order_gt_two (hn : 3 ≤ n) : 2 < suborder (n+2) := by
  have hpos : 0 < suborder (n+2) := (signed_least (n+2) 1).1.1
  have he : (inward (n+3))^[suborder (n+2)] 1 = 1 := by
    rw [← one_period, iterate_minimalPeriod]
  by_contra! h
  rcases (by omega : suborder (n+2) = 1 ∨ suborder (n+2) = 2) with h1 | h2
  · rw [h1, iterate_one, one_step] at he
    omega
  · rw [h2, iterate_succ_apply', iterate_one, one_step] at he
    unfold inward at he
    split at he <;> omega

private lemma last_visit (hn : 3 ≤ n) :
    (inward (n+3))^[suborder (n+2) - 1] 1 = n+2 := by
  have hp := order_gt_two hn
  have he : (inward (n+3))^[suborder (n+2)] 1 = 1 := by
    rw [← one_period, iterate_minimalPeriod]
  have hb := iterate_bound (m := n+2) (a := 1) (by omega) (suborder (n+2) - 1)
  have hh := (inverse (n := n+3) (i := (inward (n+3))^[suborder (n+2) - 1] 1)
    (Nat.lt_succ_of_le hb)).1
  rw [← iterate_succ_apply' (inward (n+3)),
      show (suborder (n+2)-1).succ = suborder (n+2) by omega, he] at hh
  rw [← hh]
  simp [pfister]

private lemma first_run (hn : 3 ≤ n) (k : ℕ) (hk : k < suborder (n+2) - 2) :
    (toppedInward n)^[k] 0 + 2 = (inward (n+3))^[k+1] 1 := by
  induction k with
  | zero => exact (one_step n).symm
  | succ k ih =>
    have hne : (inward (n+3))^[k+1+1] 1 ≠ n+2 := by
      intro he
      have hret : IsPeriodicPt (inward (n+3)) (k+1+1+1) 1 := by
        change (inward (n+3))^[k+1+1+1] 1 = 1
        rw [iterate_succ_apply', he, last_step]
      have hle := hret.minimalPeriod_le (by omega)
      rw [one_period] at hle
      omega
    rw [iterate_succ_apply' (toppedInward n), (topped_step (topped_bound (by omega : 0 < n) k)).2,
        ih (by omega), ← iterate_succ_apply' (inward (n+3)), if_neg hne]

private lemma zero_period (hn : 3 ≤ n) :
    minimalPeriod (toppedInward n) 0 = suborder (n+2) - 2 := by
  have hp := order_gt_two hn
  have hret : IsPeriodicPt (toppedInward n) (suborder (n+2)-2) 0 := by
    change (toppedInward n)^[suborder (n+2)-2] 0 = 0
    have h := (topped_step (topped_bound (by omega : 0 < n) (suborder (n+2)-3))).2
    rw [first_run hn _ (by omega), ← iterate_succ_apply' (inward (n+3)),
        show (suborder (n+2)-3+1).succ = suborder (n+2)-1 by omega,
        last_visit hn, if_pos rfl, ← iterate_succ_apply' (toppedInward n),
        show (suborder (n+2)-3).succ = suborder (n+2)-2 by omega] at h
    omega
  apply le_antisymm (hret.minimalPeriod_le (by omega))
  by_contra! hlt
  have hpos := hret.minimalPeriod_pos (by omega)
  have he := first_run hn _ hlt
  rw [iterate_minimalPeriod, zero_add] at he
  have he' : (inward (n+3))^[minimalPeriod (toppedInward n) 0 + 1] 1 =
      (inward (n+3))^[1] 1 := he.symm.trans (one_step n).symm
  have hle := le_of_lt_minimalPeriod_of_iterate_eq
    (by rw [one_period]; omega) he'
  omega

private lemma on_cycle (hn : 3 ≤ n) (hi : i < n)
    (h : ∃ t < suborder (n+2), (inward (n+3))^[t] 1 = i+2) :
    minimalPeriod (toppedInward n) i = suborder (n+2) - 2 := by
  obtain ⟨t, ht, he⟩ := h
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at he
  have hlast : t ≠ suborder (n+2)-1 := by
    intro h'
    rw [h', last_visit hn] at he
    omega
  have hrun := first_run hn (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), he] at hrun
  have hmem : 0 ∈ periodicPts (toppedInward n) := by
    rw [← minimalPeriod_pos_iff_mem_periodicPts, zero_period hn]
    have := order_gt_two hn
    omega
  have hi' : (toppedInward n)^[t-1] 0 = i := Nat.add_right_cancel hrun
  rw [← hi', minimalPeriod_apply_iterate hmem, zero_period hn]

private lemma reverse_path {f : ℕ → ℕ} {p k x y : ℕ} (hp : 0 < p)
    (hx : IsPeriodicPt f p x) (hy : IsPeriodicPt f p y) (he : f^[k] x = y) :
    ∃ t < p, f^[t] y = x := by
  refine ⟨(p - k % p) % p, Nat.mod_lt _ hp, ?_⟩
  rw [hy.iterate_mod_apply, ← he, ← hx.iterate_mod_apply k, ← iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt k hp).le]
  exact hx

private lemma off_cycle (hi : i < n)
    (h : ¬ ∃ t < suborder (n+2), (inward (n+3))^[t] 1 = i+2) :
    minimalPeriod (toppedInward n) i = minimalPeriod (inward (n+3)) (i+2) := by
  have hr := (inward_least (m := n+2) (by omega)).1
  have hx : IsPeriodicPt (inward (n+3)) (suborder (n+2)) (i+2) :=
    hr.2 (i+2) (by omega)
  have hy : IsPeriodicPt (inward (n+3)) (suborder (n+2)) 1 := hr.2 1 (by omega)
  have he (k : ℕ) : (toppedInward n)^[k] i + 2 = (inward (n+3))^[k] (i+2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hne : inward (n+3) ((inward (n+3))^[k] (i+2)) ≠ n+2 := by
        intro hit
        apply h
        apply reverse_path (k := k+1+1) hr.1 hx hy
        rw [iterate_succ_apply', iterate_succ_apply', hit, last_step]
      rw [iterate_succ_apply', (topped_step (topped_bound hi k)).2, ih, if_neg hne,
          iterate_succ_apply' (inward (n+3))]
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change (toppedInward n)^[k] i = i ↔ (inward (n+3))^[k] (i+2) = i+2
  rw [← he, Nat.add_right_cancel_iff]

private lemma factor_spec (hn : 3 ≤ n) (hi : i < n) :
    minimalPeriod (toppedInward n) i = toppedFactor n i ∧ 0 < toppedFactor n i := by
  have hiff (t : ℕ) :
      (inward (n+3))^[t] 1 = i+2 ↔ sameClass (2*(n+2)+1) (2^t) (i+2) := by
    simpa only [mul_one] using
      (iterate_iff (m := n+2) (by omega : 1 ≤ n+2) (by omega : i+2 ≤ n+2) t)
  unfold toppedFactor
  rw [show 2*n+5 = 2*(n+2)+1 by omega]
  split
  next h =>
    obtain ⟨t, ht, he⟩ := h
    exact ⟨on_cycle hn hi ⟨t, ht, (hiff t).2 he⟩, Nat.sub_pos_of_lt (order_gt_two hn)⟩
  next h =>
    have hn' : ¬ ∃ t < suborder (n+2), (inward (n+3))^[t] 1 = i+2 := by
      rintro ⟨t, ht, he⟩
      exact h ⟨t, ht, (hiff t).1 he⟩
    exact ⟨(off_cycle hi hn').trans (period_eq (by omega : i+2 ≤ n+2)),
      (signed_least (n+2) (i+2)).1.1⟩

private lemma topped_least (hn : 3 ≤ n) :
    IsLeast (returnTimes n (toppedInward n)) ((Finset.range n).lcm (toppedFactor n)) := by
  refine ⟨⟨?_, fun i hi => ?_⟩, fun k hk => ?_⟩
  · apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr fun i hi =>
      (factor_spec hn (Finset.mem_range.mp hi)).2.ne'
  · apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    rw [(factor_spec hn hi).1]
    exact Finset.dvd_lcm (Finset.mem_range.mpr hi)
  · apply Nat.le_of_dvd hk.1
    apply Finset.lcm_dvd
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← (factor_spec hn hi').1]
    exact isPeriodicPt_iff_minimalPeriod_dvd.mp (hk.2 i hi')

end InwardProof

open InwardProof

theorem OMA.solution : type_of% @OMA.S_oeis_a238373_c2.main := by
  refine ⟨fun _ hn => topped_least hn, ?_⟩
  rintro (_ | m) hn
  · omega
  · have h := inward_least (by omega : 1 ≤ m)
    exact ⟨fun _ hi => inverse hi, h, pfister_returns (m+1) ▸ h⟩
