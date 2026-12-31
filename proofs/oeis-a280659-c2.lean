import OMAStatements.S_oeis_a280659_c2

open Finset Filter OMA.S_oeis_a280659_c2

namespace A280659

/- 对任意 D，在任意给定的素数下界之后，都能选出模数 M 使 D φ(M) ≤ M。
   用有限乘积的不等式即可从素数倒数和的发散推出这一点。 -/

private lemma prime_block (b D : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ b ≤ p) ∧
      (D : ℝ) ≤ ∑ p ∈ s, (1 : ℝ) / p := by
  let f := fun p : ℕ => if p.Prime ∧ b ≤ p then (1 : ℝ) / p else 0
  have hne : ¬ Summable f := by
    have he : Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) =ᶠ[atTop] f := by
      filter_upwards [eventually_ge_atTop b] with p hp
      simp [Set.indicator, f, hp]
    exact fun h => not_summable_one_div_on_primes ((summable_congr_atTop he).mpr h)
  by_contra! h
  apply hne
  refine summable_of_sum_le (c := (D : ℝ)) ?_ ?_
  · intro p
    change 0 ≤ f p
    unfold f
    split <;> positivity
  · intro t
    have ht := h (t.filter fun p => p.Prime ∧ b ≤ p)
      (fun p hp => (mem_filter.mp hp).2)
    rw [sum_filter] at ht
    exact ht.le

private lemma prod_estimate (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (1 + ∑ p ∈ s, (1 : ℝ) / p) * (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) ≤
      ∏ p ∈ s, (p : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self p s)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hsum : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := by positivity
    have hstep :
        (1 + (1 / (p : ℝ) + ∑ q ∈ s, (1 : ℝ) / q)) * ((p - 1 : ℕ) : ℝ) ≤
          p * (1 + ∑ q ∈ s, (1 : ℝ) / q) := by
      rw [Nat.cast_sub hpr.pos, Nat.cast_one]
      nlinarith [one_div_mul_cancel hpos.ne', one_div_pos.mpr hpos]
    rw [sum_insert hp, prod_insert hp, prod_insert hp, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hstep (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (fun q hq => hs q (mem_insert_of_mem hq))) hpos.le

private lemma sparse_modulus (b D : ℕ) :
    ∃ M : ℕ, 0 < M ∧ D * M.totient ≤ M ∧ ∀ p ∈ M.primeFactors, b ≤ p := by
  obtain ⟨s, hs, hsum⟩ := prime_block b D
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (hs p h).1
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos (fun p h => (hp p h).pos)
  have he : M.primeFactors = s := Nat.primeFactors_prod hp
  refine ⟨M, hM, ?_, by rw [he]; exact fun p h => (hs p h).2⟩
  rw [Nat.totient_eq_div_primeFactors_mul, he, Nat.div_self hM, one_mul]
  have h : (D : ℝ) * (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) ≤ ∏ p ∈ s, (p : ℝ) :=
    (mul_le_mul_of_nonneg_right (hsum.trans (le_add_of_nonneg_left zero_le_one))
      (by positivity)).trans (prod_estimate s hp)
  have h' : ((D * ∏ p ∈ s, (p - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
    unfold M
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    exact h
  exact Nat.cast_le.mp h'

/- 在正整数区间 [u,u+n) 中，统计不同素因子（只计 ≥ b 的素数）不足 k 个的数。
   每次选取一个新的素数块。与其乘积不互素的数至少获得一个新的素因子。 -/

private def factorsFrom (b x : ℕ) := x.primeFactors.filter (fun p => b ≤ p)

private lemma few_factors (D k b : ℕ) :
    ∃ C : ℕ, ∀ u n : ℕ, 0 < u →
      D * #{x ∈ Ico u (u + n) | (factorsFrom b x).card < k} ≤ k * n + C := by
  induction k generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨M, hM, hφ, hb⟩ := sparse_modulus b D
    obtain ⟨C, hC⟩ := ih (M + b + 1)
    refine ⟨C + D * M.totient, ?_⟩
    intro u n hu
    let I := Ico u (u + n)
    have hsub : {x ∈ I | (factorsFrom b x).card < k + 1} ⊆
        {x ∈ I | (factorsFrom (M + b + 1) x).card < k} ∪
          {x ∈ I | M.Coprime x} := by
      intro x hx
      obtain ⟨hxI, hsmall⟩ := mem_filter.mp hx
      by_cases h : M.Coprime x
      · exact mem_union_right _ (mem_filter.mpr ⟨hxI, h⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨hxI, ?_⟩
      obtain ⟨p, hp, hd, hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hpb := hb p (Nat.mem_primeFactors.mpr ⟨hp, hd, hM.ne'⟩)
      have hxp : 0 < x := hu.trans_le (mem_Ico.mp hxI).1
      have hpm := Nat.le_of_dvd hM hd
      have hnew : p ∉ factorsFrom (M + b + 1) x :=
        fun h' => by have := (mem_filter.mp h').2; omega
      have hinc : insert p (factorsFrom (M + b + 1) x) ⊆ factorsFrom b x := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hx, hxp.ne'⟩, hpb⟩
        · obtain ⟨h₁, h₂⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨h₁, by omega⟩
      have hcard := card_le_card hinc
      rw [card_insert_of_notMem hnew] at hcard
      omega
    have hbound := Nat.mul_le_mul_left D
      ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.mul_add] at hbound
    have hcop := Nat.mul_le_mul_left D (Nat.Ico_filter_coprime_le u n hM.ne')
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at hcop
    have hdiv := (Nat.mul_le_mul_right (n / M) hφ).trans (Nat.mul_div_le n M)
    specialize hC u n hu
    dsimp only [I] at hbound
    rw [Nat.succ_mul]
    omega

private lemma sparse (D : ℕ) :
    ∃ C : ℕ, ∀ u n : ℕ, 0 < u →
      D * #{x ∈ Ico u (u + n) | x.primeFactors.card < 5} ≤ 5 * n + C := by
  simpa [factorsFrom] using few_factors D 5 0


/- 为便于前缀计数，f 从 0 编号，f i = a (i+1)。 -/

private noncomputable def f (i : ℕ) := a (i + 1)

private def candidates (i : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ pre (i + 1) ∧ 5 ≤ (f i + m).primeFactors.card}

private lemma first : f 0 = 1 := by simp [f, a, pre]

private lemma step (i : ℕ) : f (i + 1) = sInf (candidates i) := by
  unfold f a
  rw [pre, List.getLastD_concat]
  rfl

private lemma extend (i : ℕ) : pre (i + 1) = pre i ++ [f i] := by
  cases i with
  | zero => simp [pre, first]
  | succ i =>
    rw [step, pre]
    rfl

private lemma length_pre (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => simp [pre]
  | succ n ih => simp [extend n, ih]

private lemma mem_pre (m n : ℕ) : m ∈ pre n ↔ ∃ i < n, f i = m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [extend n, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h.symm⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inl ⟨i, hlt, h⟩
      · exact Or.inr h.symm

private lemma block_factors : 5 ≤ (2310 : ℕ).primeFactors.card := by
  have h : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ (2310 : ℕ).primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rw [Nat.mem_primeFactors] <;> decide
  exact le_trans (by decide) (card_le_card h)

private lemma next_mem (i : ℕ) : f (i + 1) ∈ candidates i := by
  rw [step]
  apply Nat.sInf_mem
  let B := (pre (i + 1)).toFinset.sup id
  let m := 2310 * (B + f i + 1) - f i
  have hm : B < m := by unfold m; omega
  have he : f i + m = 2310 * (B + f i + 1) := by unfold m; omega
  refine ⟨m, by omega, ?_, ?_⟩
  · intro h
    have hle : m ≤ B := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    omega
  · exact block_factors.trans (card_le_card (Nat.primeFactors_mono
      (show 2310 ∣ f i + m from ⟨_, he⟩) (by omega)))

private lemma positive (i : ℕ) : 0 < f i := by
  cases i with
  | zero => rw [first]; decide
  | succ i => exact (next_mem i).1

private lemma unused (i : ℕ) : f i ∉ pre i := by
  cases i with
  | zero => simp [pre]
  | succ i => exact (next_mem i).2.1

private lemma inj : Function.Injective f := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (unused j ((mem_pre _ _).mpr ⟨i, hij, h⟩)).elim
  · exact hij
  · exact (unused i ((mem_pre _ _).mpr ⟨j, hij, h.symm⟩)).elim

private lemma skipped {m i : ℕ} (hm : 0 < m) (hu : m ∉ pre (i + 1))
    (hlt : m < f (i + 1)) : (f i + m).primeFactors.card < 5 := by
  by_contra! h
  rw [step] at hlt
  exact (not_le.mpr hlt) (Nat.sInf_le (show m ∈ candidates i from ⟨hm, hu, h⟩))


/- 若 f n 很大，则在 1 到 f n 之间，除已用项外的每个数都对应一个
   不合格的和。此处区间估计与区间起点无关。 -/

private lemma upper (D : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, D * f n ≤ D * (n + 1) + 5 * f n + C := by
  obtain ⟨C, hC⟩ := sparse D
  refine ⟨C, ?_⟩
  intro n
  cases n with
  | zero => rw [first]; simp; omega
  | succ i =>
    let v := f (i + 1)
    let I := Ico 1 (1 + v)
    let u := f i + 1
    have hused : #{x ∈ I | x ∈ pre (i + 2)} ≤ i + 2 := by
      calc
        _ ≤ (pre (i + 2)).toFinset.card := card_le_card (by
          intro x hx
          exact List.mem_toFinset.mpr (mem_filter.mp hx).2)
        _ ≤ _ := (List.toFinset_card_le _).trans (length_pre _).le
    have hbad : #{x ∈ I | x ∉ pre (i + 2)} ≤
        #{x ∈ Ico u (u + v) | x.primeFactors.card < 5} := by
      apply card_le_card_of_injOn (fun x => f i + x)
      · intro x hx
        obtain ⟨hxI, hnot⟩ := mem_filter.mp hx
        obtain ⟨hpos, hlt⟩ := mem_Ico.mp hxI
        rw [extend (i + 1), List.mem_append, List.mem_singleton, not_or] at hnot
        have hne : x ≠ v := hnot.2
        refine mem_filter.mpr ⟨mem_Ico.mpr ?_, skipped hpos hnot.1 ?_⟩
        · dsimp [u]
          omega
        · change x < v
          omega
      · intro x _ y _ he
        exact Nat.add_left_cancel he
    have hsplit := card_filter_add_card_filter_not (s := I) (fun x => x ∈ pre (i + 2))
    have hsize : I.card = v := by simp [I]
    rw [hsize] at hsplit
    have hc := Nat.mul_le_mul_left D (hsplit.symm.le.trans (Nat.add_le_add hused hbad))
    rw [Nat.mul_add] at hc
    have hrare := hC u v (by unfold u; omega)
    change D * v ≤ D * (i + 2) + 5 * v + C
    omega

private lemma linear_bound : ∃ B : ℕ, ∀ i, f i ≤ 2 * (i + 1) + B := by
  obtain ⟨B, hB⟩ := upper 10
  exact ⟨B, fun i => by have := hB i; omega⟩

/- 反过来，若 m 还未用过，则每次选取大于 m 的后继时，前项与 m 的和
   必不合格。前项两两不同，故这些和也两两不同。 -/

private lemma delay (D : ℕ) :
    ∃ K : ℕ, ∀ n m : ℕ, 0 < m → m ∉ pre n →
      D * n ≤ D * m + 10 * n + K := by
  obtain ⟨B, hB⟩ := linear_bound
  obtain ⟨C, hC⟩ := sparse D
  refine ⟨5 * B + C, ?_⟩
  intro n m hm hnot
  have hsmall : #{i ∈ range n | f (i + 1) ≤ m} ≤ m := by
    have hcard : (Ico 1 (1 + m)).card = m := by simp
    refine le_trans ?_ hcard.le
    apply card_le_card_of_injOn (fun i => f (i + 1))
    · intro i hi
      have h := (mem_filter.mp hi).2
      have hu : f (i + 1) < 1 + m := by omega
      exact mem_Ico.mpr ⟨positive _, hu⟩
    · intro i _ j _ hij
      exact Nat.succ.inj (inj hij)
  let u := m + 1
  let L := 2 * n + B
  have hlarge : #{i ∈ range n | ¬ f (i + 1) ≤ m} ≤
      #{x ∈ Ico u (u + L) | x.primeFactors.card < 5} := by
    apply card_le_card_of_injOn (fun i => f i + m)
    · intro i hi
      obtain ⟨hi', hgt⟩ := mem_filter.mp hi
      have hin := mem_range.mp hi'
      have hu : m ∉ pre (i + 1) := by
        intro h
        obtain ⟨j, hj, he⟩ := (mem_pre _ _).mp h
        exact hnot ((mem_pre _ _).mpr ⟨j, by omega, he⟩)
      refine mem_filter.mpr ⟨mem_Ico.mpr ?_, skipped hm hu (lt_of_not_ge hgt)⟩
      have hp := positive i
      have hub := hB i
      dsimp only [u, L]
      omega
    · intro i _ j _ hij
      exact inj (Nat.add_right_cancel hij)
  have hsplit := card_filter_add_card_filter_not (s := range n) (fun i => f (i + 1) ≤ m)
  rw [card_range] at hsplit
  have hc := Nat.mul_le_mul_left D (hsplit.symm.le.trans (Nat.add_le_add hsmall hlarge))
  rw [Nat.mul_add] at hc
  have hrare := hC u L (by unfold u; omega)
  dsimp only [L] at hc hrare
  omega

private lemma onto (m : ℕ) (hm : 0 < m) : ∃ i, f i = m := by
  obtain ⟨K, hK⟩ := delay 11
  let n := 11 * m + K + 1
  by_cases h : m ∈ pre n
  · obtain ⟨i, _, he⟩ := (mem_pre _ _).mp h
    exact ⟨i, he⟩
  · have := hK n m hm h
    unfold n at this
    omega

private lemma sandwich (D : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n →
      D * a n ≤ D * n + 10 * n + K ∧ D * n ≤ D * a n + 10 * n + K := by
  obtain ⟨B, hB⟩ := linear_bound
  obtain ⟨C, hC⟩ := upper D
  obtain ⟨A, hA⟩ := delay D
  refine ⟨5 * B + C + A + D, ?_⟩
  rintro (_ | i) hi
  · omega
  · change D * f i ≤ D * (i + 1) + 10 * (i + 1) + _ ∧
      D * (i + 1) ≤ D * f i + 10 * (i + 1) + _
    specialize hB i
    specialize hC i
    specialize hA i (f i) (positive i) (unused i)
    rw [Nat.mul_succ] at hC ⊢
    omega


private lemma asymptotic :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (11 / ε)
  have hεD := (div_lt_iff₀ hε).mp hD
  obtain ⟨K, hK⟩ := sandwich D
  refine ⟨K + 1, ?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hp
  have hk : (K : ℝ) < n := by exact_mod_cast (show K < n by omega)
  obtain ⟨hu, hl⟩ := hK n hp
  have hu' : (D : ℝ) * a n ≤ D * (n : ℝ) + 10 * n + K := by exact_mod_cast hu
  have hl' : (D : ℝ) * n ≤ D * (a n : ℝ) + 10 * n + K := by exact_mod_cast hl
  have he := mul_lt_mul_of_pos_right hεD hn'
  have hnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn', div_lt_iff₀ hn']
  constructor
  · apply lt_of_mul_lt_mul_left _ hnonneg
    linarith only [hl', hk, he]
  · apply lt_of_mul_lt_mul_left _ hnonneg
    linarith only [hu', hk, he]

end A280659

open A280659

theorem OMA.solution : type_of% @OMA.S_oeis_a280659_c2.main := by
  refine ⟨?_, ?_, ?_, asymptotic⟩
  · rintro (_ | i) hi
    · omega
    · exact positive i
  · rintro (_ | i) (_ | j) hi hj h <;> try omega
    exact congrArg Nat.succ (inj (show f i = f j from h))
  · intro m hm
    obtain ⟨i, hi⟩ := onto m hm
    exact ⟨i + 1, by omega, hi⟩
