import OMAStatements.S_oeis_a255348_c2

namespace OMA.S_oeis_a255348_c2

private def related (x y : ℕ) : Prop :=
  x.primeFactors ⊆ y.primeFactors ∨ y.primeFactors ⊆ x.primeFactors

private lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a n] := by
  rw [pre, a]

private lemma length_pre (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => simp [pre]
  | succ n ih => simp [pre_succ, ih]

private lemma mem_pre {m n : ℕ} : m ∈ pre n ↔ ∃ i < n, a i = m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, he⟩
      · exact Or.inr he.symm

private lemma a_zero : a 0 = 1 := by simp [a, pre, next]

private lemma greedy {n : ℕ} (hn : 0 < n) :
    a (n + 1) = sInf {m : ℕ | 0 < m ∧ m ∉ pre (n + 1) ∧ related m (a n)} := by
  change next (pre (n + 1)) = _
  have hlen : ¬ (pre (n + 1)).length < 2 := by rw [length_pre]; omega
  have hlast : (pre (n + 1)).getLastD 0 = a n := by
    rw [pre_succ, List.getLastD_concat]
  rw [next, if_neg hlen, hlast]
  rfl

/-- 末项的足够大的倍数一定可选，故下确界总能取到。 -/
private lemma step {n : ℕ} (hn : 0 < n) (ha : 0 < a n) :
    0 < a (n + 1) ∧ a (n + 1) ∉ pre (n + 1) ∧ related (a (n + 1)) (a n) := by
  let b := (Finset.range (n + 1)).sup a + 1
  have hb : 0 < b := Nat.succ_pos _
  have hpos := Nat.mul_pos ha hb
  have hfresh : a n * b ∉ pre (n + 1) := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_pre.mp h
    have hil : a i < b := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hi))
    rw [he] at hil
    exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left b ha)) hil
  rw [greedy hn]
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ pre (n + 1) ∧ related m (a n)})
  exact ⟨a n * b, hpos, hfresh, Or.inr (Nat.primeFactors_mono (dvd_mul_right _ _) hpos.ne')⟩

private lemma pos_fresh (n : ℕ) : 0 < a n ∧ a n ∉ pre n := by
  induction n with
  | zero => simp [a_zero, pre]
  | succ n ih =>
    cases n with
    | zero => simp [a, pre, next]
    | succ n =>
      have h := step (Nat.succ_pos n) ih.1
      exact ⟨h.1, h.2.1⟩

private lemma a_pos (n : ℕ) : 0 < a n := (pos_fresh n).1

private lemma a_inj : Function.Injective a := by
  have diff : ∀ i j : ℕ, i < j → a i ≠ a j :=
    fun i j h he => (pos_fresh j).2 (mem_pre.mpr ⟨i, h, he⟩)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => diff j i h he.symm)
    (le_of_not_gt fun h => diff i j h he)

private lemma has_factor {n : ℕ} (hn : 0 < n) : ∃ q, q ∈ (a n).primeFactors := by
  have hne : a n ≠ 1 := fun h => hn.ne' (a_inj (h.trans a_zero.symm))
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hd, (a_pos n).ne'⟩⟩

private lemma eventually_large (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iic B).preimage a_inj.injOn).bddAbove
  refine ⟨M + 1, fun n hn => lt_of_not_ge fun h => ?_⟩
  exact (Nat.not_le_of_lt hn) (hM (show n ∈ a ⁻¹' Set.Iic B from h))

private lemma greedy_le {m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hu : m ∉ pre (n + 1)) (hr : related m (a n)) : a (n + 1) ≤ m := by
  rw [greedy hn]
  exact Nat.sInf_le ⟨hm, hu, hr⟩

/-- 若新引入素数 p > 2，将 p 换成 2 后仍含有上一项的全部素因子。
所得数严格变小，由贪心性可知这个偶数已出现过。 -/
private lemma earlier_even {n p : ℕ} (hn : 0 < n) (hp : 2 < p)
    (hnew : p ∈ (a (n + 1)).primeFactors) (hold : p ∉ (a n).primeFactors) :
    ∃ i < n + 1, 2 ∈ (a i).primeFactors ∧ (a n).primeFactors ⊆ (a i).primeFactors := by
  have hsub : (a n).primeFactors ⊆ (a (n + 1)).primeFactors :=
    (step hn (a_pos n)).2.2.resolve_left fun h => hold (h hnew)
  have hprime := Nat.prime_of_mem_primeFactors hnew
  obtain ⟨k, he⟩ := Nat.dvd_of_mem_primeFactors hnew
  have hk : 0 < k := by
    by_contra! h
    exact (a_pos (n + 1)).ne' (by rw [he, Nat.eq_zero_of_le_zero h, mul_zero])
  have hepos : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have hkeep : (a n).primeFactors ⊆ (2 * k).primeFactors := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors (hsub hq)
    rw [he] at hd
    have hqk : q ∣ k := (hqpr.dvd_mul.mp hd).resolve_left (by
      intro hqp
      have hmem := Nat.mem_primeFactors.mpr ⟨hqpr, hqp, hprime.ne_zero⟩
      rw [hprime.primeFactors, Finset.mem_singleton] at hmem
      exact hold (hmem ▸ hq))
    exact Nat.mem_primeFactors.mpr ⟨hqpr, dvd_mul_of_dvd_right hqk 2, hepos.ne'⟩
  have hused : 2 * k ∈ pre (n + 1) := by
    by_contra hu
    have hle := greedy_le hn hepos hu (Or.inr hkeep)
    rw [he] at hle
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hp hk)) hle
  obtain ⟨i, hi, hi'⟩ := mem_pre.mp hused
  refine ⟨i, hi, ?_⟩
  rw [hi']
  exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right _ _, hepos.ne'⟩, hkeep⟩

/-- 存在一个素数，它整除的序列项无上界。若每个素数都有界，则最终每项的
所有素因子都会大于所有已出现的偶数。此后无法引入新素因子，导致矛盾。 -/
private lemma recurrent_factor :
    ∃ p : ℕ, ∀ B : ℕ, ∃ n, B < a n ∧ p ∈ (a n).primeFactors := by
  by_contra! h
  choose f hf using h
  have bound {p n : ℕ} (hp : p ∈ (a n).primeFactors) : a n ≤ f p :=
    le_of_not_gt fun hgt => hf p n hgt hp
  let C := max 2 (f 2)
  obtain ⟨N, hN⟩ := eventually_large ((Finset.range (C + 1)).sup f)
  have large {n p : ℕ} (hn : N ≤ n) (hp : p ∈ (a n).primeFactors) : C < p := by
    by_contra! hle
    have hfp : f p ≤ (Finset.range (C + 1)).sup f :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact (Nat.not_le_of_lt (hN n hn)) ((bound hp).trans hfp)
  have decreasing (n : ℕ) (hn : N + 1 ≤ n) :
      (a (n + 1)).primeFactors ⊆ (a n).primeFactors := by
    intro p hp
    by_contra hprev
    have hp2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) (large (by omega) hp)
    obtain ⟨i, _, hi, hs⟩ := earlier_even (by omega) hp2 hp hprev
    obtain ⟨q, hq⟩ := has_factor (n := n) (by omega)
    have hqle : q ≤ C :=
      (Nat.le_of_mem_primeFactors (hs hq)).trans ((bound hi).trans (le_max_right _ _))
    exact (Nat.not_le_of_lt (large (by omega) hq)) hqle
  have tail (n : ℕ) (hn : N + 1 ≤ n) :
      (a n).primeFactors ⊆ (a (N + 1)).primeFactors := by
    induction n, hn using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ n hn ih => exact Finset.Subset.trans (decreasing n hn) ih
  obtain ⟨M, hM⟩ := eventually_large ((a (N + 1)).primeFactors.sup f)
  let j := max M (N + 1)
  obtain ⟨q, hq⟩ := has_factor (n := j) (by unfold j; omega)
  have hq' := tail j (le_max_right _ _) hq
  exact (Nat.not_le_of_lt (hM j (le_max_left _ _))) ((bound hq).trans (Finset.le_sup hq'))

/-- 若与 m 可比较的序列项无上界，则 m 必然出现。否则在这些项后面
总会选到不超过 m 的数，这与单射性矛盾。 -/
private lemma occurs {m : ℕ} (hm : 0 < m)
    (h : ∀ B : ℕ, ∃ n, B < a n ∧ related m (a n)) : ∃ i, a i = m := by
  by_contra hmiss
  obtain ⟨N, hN⟩ := eventually_large m
  obtain ⟨n, hn, hr⟩ := h ((Finset.range (N + 1)).sup a)
  have hlt : N < n := by
    by_contra! hle
    exact (Nat.not_le_of_lt hn) (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  have hu : m ∉ pre (n + 1) := by
    intro hmem
    obtain ⟨i, _, he⟩ := mem_pre.mp hmem
    exact hmiss ⟨i, he⟩
  exact (Nat.not_le_of_lt (hN (n + 1) (by omega))) (greedy_le (by omega) hm hu hr)

private lemma covers (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  obtain ⟨p, hrec⟩ := recurrent_factor
  obtain ⟨i, _, hi⟩ := hrec 0
  have hp := Nat.prime_of_mem_primeFactors hi
  -- 每个正次幂的素因子集都是单点集，因此这些幂都会出现。
  have powers (k : ℕ) : ∃ n, a n = p ^ (k + 1) := by
    apply occurs (pow_pos hp.pos _)
    intro B
    obtain ⟨n, hn, hpn⟩ := hrec B
    refine ⟨n, hn, Or.inl ?_⟩
    rw [Nat.primeFactors_pow p (Nat.succ_ne_zero _), hp.primeFactors]
    exact Finset.singleton_subset_iff.mpr hpn
  -- 这些幂无上界，故 p 的每个正倍数也都会出现。
  have multiples (x : ℕ) (hx : 0 < x) (hd : p ∣ x) : ∃ n, a n = x := by
    apply occurs hx
    intro B
    obtain ⟨n, hn⟩ := powers B
    refine ⟨n, ?_, Or.inr ?_⟩
    · rw [hn]
      exact lt_trans (Nat.lt_succ_self B) (Nat.lt_pow_self hp.one_lt)
    · rw [hn, Nat.primeFactors_pow p (Nat.succ_ne_zero _)]
      exact Nat.primeFactors_mono hd hx.ne'
  -- 最后使用 p 与 m 的任意大的公倍数。
  apply occurs hm
  intro B
  have hb := Nat.succ_pos B
  have hpos := Nat.mul_pos hp.pos (Nat.mul_pos hm hb)
  obtain ⟨n, hn⟩ := multiples (p * (m * (B + 1))) hpos (dvd_mul_right _ _)
  refine ⟨n, ?_, Or.inl ?_⟩
  · rw [hn]
    exact lt_of_lt_of_le (Nat.lt_succ_self B)
      ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_left _ hp.pos))
  · rw [hn]
    exact Nat.primeFactors_mono (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hpos.ne'

end OMA.S_oeis_a255348_c2

open OMA.S_oeis_a255348_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a255348_c2.main := by
  exact ⟨a_pos, a_inj, covers⟩
