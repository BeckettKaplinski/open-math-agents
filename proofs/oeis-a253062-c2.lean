import OMAStatements.S_oeis_a253062_c2

open OMA.S_oeis_a253062_c2

namespace CaterpillarExtremum

/- 先提出候选上界。下文分别对任意分支数证明上界，且逐阶构造取等的树。 -/
def bound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | 6 => 7
  | 7 => 11
  | 8 => 16
  | 9 => 23
  | k + 10 => 3 * bound (k + 7) + 1

theorem step (m : ℕ) (hm : 7 ≤ m) : bound (m + 3) = 3 * bound m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  change bound (k + 10) = _
  rw [bound]

/-- 分支数为 0 到 3 的情形可一起按步长 3 归纳。 -/
theorem small (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ bound m ∧ bound m + 1 ≤ bound (m + 1) ∧
    2 * bound m + 1 ≤ bound (m + 2) ∧ 3 * bound m + 1 ≤ bound (m + 3) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ 9
    · interval_cases m <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    obtain ⟨b0, b1, b2, b3⟩ := ih k (by omega) (by omega)
    have e0 := step k (by omega)
    have e1 := step (k + 1) (by omega)
    have e2 := step (k + 2) (by omega)
    have e3 := step (k + 3) (by omega)
    change bound (k + 3 + 1) = 3 * bound (k + 1) + 1 at e1
    change bound (k + 3 + 2) = 3 * bound (k + 2) + 1 at e2
    omega

/-- 当 d ≥ 4 时，先分成两枝、再各分 d - 2 枝，足以支配直接分成 d 枝。 -/
theorem branchBound (m d : ℕ) (hm : 2 ≤ m) :
    d * bound m + 1 ≤ bound (m + d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d ≤ 3
    · obtain ⟨b0, b1, b2, b3⟩ := small m hm
      interval_cases d
      · simpa using b0
      · simpa using b1
      · exact b2
      · exact b3
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hmul : (k + 2) * bound m ≤ 2 * (k * bound m) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hi := ih k (by omega)
    have htwo := (small (m + k) (by omega)).2.2.1
    rw [← Nat.add_assoc]
    omega

theorem hasStar {d : ℕ} (child : Fin d → RTree) (k : ℕ) (hk : k ≤ d) :
    HasCaterpillar (.node d child) (k + 1) := by
  simpa using HasCaterpillar.star (child := child) (Finset.univ.map (Fin.castLEEmb hk))

/-- 根若有 d 个孩子，任一孩子下的毛毛虫都能加上根和全部兄弟，增加 d 个顶点。 -/
theorem upper (t : RTree) (n : ℕ) (hn : 2 ≤ n) (h : ¬ HasCaterpillar t n) :
    t.order ≤ bound n := by
  induction t generalizing n with
  | node d child ih =>
    have hd : d + 2 ≤ n := by
      by_contra! hlarge
      apply h
      have hs := hasStar child (n - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
    have hchild (i : Fin d) : (child i).order ≤ bound (n - d) := by
      apply ih i (n - d) (by omega)
      intro hc
      apply h
      have he := HasCaterpillar.extend (child := child) Finset.univ i (Finset.mem_univ i) hc
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel (by omega : d ≤ n)] using he
    calc
      (RTree.node d child).order = (∑ i : Fin d, (child i).order) + 1 := by rw [RTree.order]
      _ ≤ (∑ _i : Fin d, bound (n - d)) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => hchild i)) 1
      _ = d * bound (n - d) + 1 := by simp
      _ ≤ bound (n - d + d) := branchBound (n - d) d (by omega)
      _ = bound n := by rw [Nat.sub_add_cancel (by omega : d ≤ n)]

/-- 给出达到候选界的分支选择。 -/
theorem splitBound (n : ℕ) (hn : 3 ≤ n) :
    ∃ m d : ℕ, 2 ≤ m ∧ m < n ∧ n = m + d ∧ bound n = d * bound m + 1 := by
  by_cases h : n ≤ 9
  · interval_cases n
    · exact ⟨2, 1, by decide⟩
    · exact ⟨2, 2, by decide⟩
    · exact ⟨3, 2, by decide⟩
    · exact ⟨4, 2, by decide⟩
    · exact ⟨5, 2, by decide⟩
    · exact ⟨5, 3, by decide⟩
    · exact ⟨7, 2, by decide⟩
  · refine ⟨n - 3, 3, by omega, by omega, by omega, ?_⟩
    have hs := step (n - 3) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)] at hs

/-- 将 d 份相同的极值树接在新根下，同时控制所有可能的毛毛虫阶数。 -/
theorem attain (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : RTree, t.order = bound n ∧ ∀ k : ℕ, HasCaterpillar t k → k < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 2
    · subst n
      refine ⟨.node 0 Fin.elim0, by simp [RTree.order, bound], ?_⟩
      intro k hc
      cases hc with
      | star s =>
        have hs : s.card ≤ 0 := by simpa using s.card_le_univ
        omega
      | extend s i hi tail => exact Fin.elim0 i
    obtain ⟨m, d, hm, hlt, rfl, heq⟩ := splitBound n (by omega)
    obtain ⟨t, ht, hav⟩ := ih m hlt hm
    refine ⟨.node d (fun _ => t), ?_, ?_⟩
    · simp [RTree.order, ht, heq]
    · intro k hc
      cases hc with
      | star s =>
        have hs : s.card ≤ d := by simpa using s.card_le_univ
        omega
      | extend s i hi tail =>
        have hs : s.card ≤ d := by simpa using s.card_le_univ
        have ht' := hav _ tail
        omega

theorem greatest (n : ℕ) (hn : 2 ≤ n) : IsGreatest (orders n) (bound n) := by
  constructor
  · obtain ⟨t, ht, hav⟩ := attain n hn
    exact ⟨t, ht, fun hc => (lt_irrefl n) (hav n hc)⟩
  · rintro k ⟨t, rfl, h⟩
    exact upper t n hn h

theorem eval (n : ℕ) : a n = bound n := by
  by_cases hn : 2 ≤ n
  · rw [a, if_neg (by omega), (greatest n hn).csSup_eq]
  have h1 : orders 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨t, _, h⟩
    cases t with
    | node d child => exact h (hasStar child 0 (Nat.zero_le _))
  interval_cases n <;> simp [a, bound, h1]

theorem recurrence (n : ℕ) (hn : 11 ≤ n) :
    (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  simp only [eval]
  have e1 := step (n - 3) (by omega)
  have e2 := step (n - 4) (by omega)
  rw [show n - 3 + 3 = n by omega] at e1
  rw [show n - 4 + 3 = n - 1 by omega] at e2
  omega

open PowerSeries

/-- 乘以分母后，次数不小于 11 的系数由递推式消去。 -/
theorem generating :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) := by
  let S : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))
  have den : S * ((X - 1) * (3 * X ^ 3 - 1)) =
      S - S * X ^ 1 - (3 : ℕ) • (S * X ^ 3) + (3 : ℕ) • (S * X ^ 4) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have num : (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) =
      X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 := by ring
  rw [den, num]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : 11 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := recurrence n hn
    omega
  · simp only [eval]
    interval_cases n <;> decide

end CaterpillarExtremum

open CaterpillarExtremum

theorem OMA.solution : type_of% @OMA.S_oeis_a253062_c2.main := by
  refine ⟨?_, recurrence, generating⟩
  intro n hn
  rw [eval]
  exact greatest n hn
