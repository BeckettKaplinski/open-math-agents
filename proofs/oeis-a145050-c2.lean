import OMAStatements.S_oeis_a145050_c2

open OMA.S_oeis_a145050_c2

namespace A145050

private lemma good_self (p : ℕ) : Good p p := by
  unfold Good
  rw [Nat.sqrt_eq, sq, Nat.sub_self]
  exact ⟨0, by simp⟩

private lemma unique {p s t : ℕ} (hs : LeastGood p s) (ht : LeastGood p t) : s = t :=
  le_antisymm (le_of_not_gt fun h => hs.2.2 t ht.1 h ht.2.1)
    (le_of_not_gt fun h => ht.2.2 s hs.1 h hs.2.1)

private lemma exists_unique {p : ℕ} (hp : 0 < p) : ∃! s, LeastGood p s := by
  classical
  have h : ∃ s, 0 < s ∧ Good p s := ⟨p, hp, good_self p⟩
  have hs : LeastGood p (Nat.find h) :=
    ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
      fun t ht hts hg => Nat.find_min h hts ⟨ht, hg⟩⟩
  exact ⟨_, hs, fun _ ht => unique ht hs⟩

/-- 若大数的平方根下取整恰好是 q 的倍数，约去 q 后仍为正确的下取整。 -/
private lemma unscale {q a n : ℕ} (hq : 0 < q) (h : q * a = Nat.sqrt (q ^ 2 * n)) :
    a = Nat.sqrt n := by
  obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.mp h
  rw [mul_pow] at hl
  refine Nat.eq_sqrt'.mpr ⟨le_of_mul_le_mul_left hl (pow_pos hq 2), ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (calc
    q ^ 2 * n < (q * a + 1) ^ 2 := hu
    _ ≤ (q * (a + 1)) ^ 2 := by
      rw [mul_add, mul_one]
      gcongr
      exact hq
    _ = q ^ 2 * (a + 1) ^ 2 := mul_pow _ _ _)

/-- 在 s < p 的情形，最小性排除了两个平方根的任何公共素因子。 -/
private lemma primitive {p s x y : ℕ} (hp : p.Prime) (hs : LeastGood p s) (hsp : s < p)
    (hx : x = Nat.sqrt (s * p)) (he : s * p = x ^ 2 + y ^ 2) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro q hq hqx hqy
  obtain ⟨a, ha⟩ := hqx
  obtain ⟨b, hb⟩ := hqy
  have hprod : s * p = q ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [he, ha, hb, mul_pow, mul_pow, mul_add]
  have hd : q ^ 2 ∣ s * p := ⟨_, hprod⟩
  have hqp : q ≠ p := by
    have hle := Nat.le_of_dvd (Nat.mul_pos hs.1 hp.pos) hd
    rintro rfl
    rw [sq] at hle
    exact (Nat.mul_lt_mul_of_pos_right hsp hp.pos).not_ge hle
  have hc := ((Nat.coprime_primes hq hp).mpr hqp).pow_left 2
  obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_right hd
  have htpos : 0 < t := by
    by_contra! h
    have := hs.1
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    omega
  have hlt : t < s := by
    rw [ht]
    exact lt_mul_of_one_lt_left htpos (one_lt_pow₀ hq.one_lt (by decide))
  have hscale : s * p = q ^ 2 * (t * p) := by rw [ht, mul_assoc]
  have he' : t * p = a ^ 2 + b ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) (hscale.symm.trans hprod)
  rw [ha, hscale] at hx
  apply hs.2.2 t htpos hlt
  unfold Good
  rw [← unscale hq.pos hx, he', Nat.add_sub_cancel_left]
  exact ⟨b, sq b⟩

private lemma membership {p s : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hs : LeastGood p s) : InA008784 s := by
  refine ⟨hs.1, ?_⟩
  have hle : s ≤ p := le_of_not_gt fun h => hs.2.2 p hp.pos h (good_self p)
  rcases hle.eq_or_lt with rfl | hlt
  · let _ : Fact (Nat.Prime s) := ⟨hp⟩
    exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  · obtain ⟨y, hy⟩ := hs.2.1
    have he : s * p = Nat.sqrt (s * p) ^ 2 + y ^ 2 := by
      rw [sq y, ← hy, Nat.add_sub_of_le (Nat.sqrt_le' _)]
    exact ZMod.isSquare_neg_one_of_dvd (dvd_mul_right s p)
      (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime he (primitive hp hs hlt rfl he))

/- 以下只用于 A145050 评注的有限计算。 -/

private def squareTest (n : ℕ) : Bool := n.sqrt * n.sqrt == n

private lemma squareTest_iff (n : ℕ) : squareTest n = true ↔ IsSquare n := by
  rw [squareTest, beq_iff_eq, ← Nat.exists_mul_self]
  exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

private def test (p t : ℕ) : Bool :=
  decide (0 < t) && squareTest (t * p - Nat.sqrt (t * p) ^ 2)

private lemma test_iff (p t : ℕ) : test p t = true ↔ 0 < t ∧ Good p t := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, squareTest_iff, Good]

/-- 下标就是乘数。没有找到时，findIdx 返回区间长度 27，它不在 vals 中。 -/
private def search (p : ℕ) : ℕ := (List.range 27).findIdx (test p)

private lemma search_spec {p s : ℕ} (h : search p = s) (hs : s < 27) : LeastGood p s := by
  have hlen : s < (List.range 27).length := by simpa
  unfold search at h
  obtain ⟨hit, prev⟩ := (List.findIdx_eq hlen).mp h
  simp only [List.getElem_range] at hit prev
  obtain ⟨hpos, hg⟩ := (test_iff p s).mp hit
  refine ⟨hpos, hg, fun t ht hts hgt => ?_⟩
  have he := (test_iff p t).mpr ⟨ht, hgt⟩
  rw [prev t hts] at he
  contradiction

/-- 只在找到真因子时才可略过该数。 -/
private def hasFactor (n : ℕ) : Bool :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97].any
    fun d => decide (1 < d ∧ d < n) && n % d == 0

private def checkIndex (i : ℕ) : Bool :=
  let n := 4 * i + 1
  hasFactor n || decide (search n ∈ vals)

set_option maxRecDepth 100000 in
private lemma checked : (List.range' 1 2499).all checkIndex = true := by
  decide +kernel

private lemma finite_values (p s : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hp10 : p ≤ 10000) (hs : LeastGood p s) : s ∈ vals := by
  have hp2 := hp.two_le
  have hi : p / 4 ∈ List.range' 1 2499 := by
    rw [List.mem_range']
    exact ⟨p / 4 - 1, by omega, by omega⟩
  have h := List.all_eq_true.mp checked _ hi
  unfold checkIndex at h
  rw [show 4 * (p / 4) + 1 = p by omega, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hf | hm
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    exact (Nat.prime_def_lt'.mp hp |>.2 d hd.1.1 hd.1.2 (Nat.dvd_of_mod_eq_zero hd.2)).elim
  · have hu : search p < 27 := by
      simp only [vals, Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    rwa [unique hs (search_spec rfl hu)]

set_option maxRecDepth 10000 in
private lemma witnesses (s : ℕ) (hs : s ∈ vals) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ LeastGood p s := by
  have aux (p : ℕ) (h : p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ search p = s ∧ s < 27) :
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ LeastGood p s :=
    ⟨p, h.1, h.2.1, h.2.2.1, search_spec h.2.2.2.1 h.2.2.2.2⟩
  simp only [vals, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux 5 (by decide +kernel)
  · exact aux 41 (by decide +kernel)
  · exact aux 353 (by decide +kernel)
  · exact aux 1237 (by decide +kernel)
  · exact aux 2749 (by decide +kernel)
  · exact aux 3037 (by decide +kernel)
  · exact aux 6569 (by decide +kernel)

private lemma initial_segment (k : ℕ) (hk : k ≤ 26) : InA145017 k ↔ k ∈ vals := by
  have small : ∀ n : Fin 27, (0 < n.val ∧ Squarefree n.val ∧
      squareTest (n.val - Nat.sqrt n.val ^ 2) = true) ↔ n.val ∈ vals := by
    decide +kernel
  simpa only [InA145017, squareTest_iff] using small ⟨k, Nat.lt_succ_of_le hk⟩

end A145050

theorem OMA.solution : type_of% @OMA.S_oeis_a145050_c2.main := by
  refine ⟨?_, A145050.finite_values, A145050.witnesses, A145050.initial_segment⟩
  intro p hp hp4
  exact ⟨A145050.exists_unique hp.pos, fun _ hs => A145050.membership hp hp4 hs⟩
