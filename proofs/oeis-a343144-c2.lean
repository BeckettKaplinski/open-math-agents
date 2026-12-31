import OMAStatements.S_oeis_a343144_c2

/-!
用 50 个不同的下标反驳猜想。对每个下标 n，只需给出一个正整数 m
满足两项约数条件。由最小值的定义，a(n) 也满足条件，特别地它是正数。

部分见证来自 OEIS A343144。其余见证取 m = x² - 1，令 x = Bq，
其中 q 是不整除 B 的素数，B 的指数由 (n+1)/3 的分解确定。
对 q 指定同余类，使 x-1 和 x+1 分别含有所需的素数幂，再寻找使
两个余因子均为素数的 q。下文直接验证所得分解，无需假定搜索会成功。
-/

open OMA.S_oeis_a343144_c2

namespace A343144Certificates

/-- 素数幂列表的乘积。 -/
private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * value xs

/-- 列表中每个底数均有素性证明。 -/
private inductive Bases : List (ℕ × ℕ) → Prop where
  | done : Bases []
  | push {p : ℕ} {xs : List (ℕ × ℕ)} (hp : p.Prime) (e : ℕ) (hs : Bases xs) :
      Bases ((p, e) :: xs)

private theorem prime_in {xs : List (ℕ × ℕ)} (hs : Bases xs)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ value xs) : ∃ e, (q, e) ∈ xs := by
  induction hs with
  | done => exact (hq.not_dvd_one hd).elim
  | @push p xs hp e hs ih =>
    rw [value] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      exact ⟨e, List.mem_cons.mpr (Or.inl (by rw [he]))⟩
    · obtain ⟨k, hk⟩ := ih h
      exact ⟨k, List.mem_cons.mpr (Or.inr hk)⟩

/-- 依次读取指数的 k 个低位，每次平方后取模。 -/
private def modPower (p g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e => ((modPower p g k (e / 2)) ^ 2 * g ^ (e % 2)) % p

private theorem modPower_cast (p g k e : ℕ) (he : e < 2 ^ k) :
    (modPower p g k e : ZMod p) = (g : ZMod p) ^ e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    simp [modPower, show e = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at he
    have h : e / 2 < 2 ^ k := by omega
    rw [modPower, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ h, ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

private def oneMod (p g k e : ℕ) : Bool :=
  modPower p g k e % p == 1 % p

private theorem oneMod_iff (p g k e : ℕ) (he : e < 2 ^ k) :
    oneMod p g k e = true ↔ (g : ZMod p) ^ e = 1 := by
  rw [oneMod, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_one, modPower_cast _ _ _ _ he]

/-- Lucas 判据的证书，xs 给出 p-1 的完整分解。 -/
private def lucasTest (p g k : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (p - 1 < 2 ^ k) && (value xs == p - 1) && oneMod p g k (p - 1) &&
    xs.all (fun z => !oneMod p g k ((p - 1) / z.1))

private theorem certify (p g k : ℕ) {xs : List (ℕ × ℕ)} (hs : Bases xs)
    (ht : lucasTest p g k xs = true) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨hk, hv⟩, hg⟩, ha⟩ := ht
  apply lucas_primality p (g : ZMod p) ((oneMod_iff _ _ _ _ hk).mp hg)
  intro q hq hd he
  obtain ⟨e, hmem⟩ := prime_in hs hq (hv.symm ▸ hd)
  have htest := ha (q, e) hmem
  have hone := (oneMod_iff p g k _ (lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hk)).mpr he
  change (!oneMod p g k ((p - 1) / q)) = true at htest
  simp [hone] at htest

private def count : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: xs => (e + 1) * count xs

private def separate : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: xs => (value xs % p != 0) && separate xs

private theorem divisor_count {xs : List (ℕ × ℕ)} (hs : Bases xs)
    (hd : separate xs = true) : tau (value xs) = count xs := by
  unfold tau
  induction hs with
  | done => simp [value, count]
  | @push p xs hp e hs ih =>
    simp only [separate, Bool.and_eq_true, bne_iff_ne] at hd
    have hc : p.Coprime (value xs) :=
      hp.coprime_iff_not_dvd.mpr (fun h => hd.1 (Nat.mod_eq_zero_of_dvd h))
    rw [value, count, (hc.pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range, ih hd.2]

private def checkPair (n m : ℕ) (xs ys : List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ n ∧ n ≤ 1000 ∧ 0 < m) &&
    separate xs && separate ys && (value xs == m) && (value ys == m + 1) &&
    (count xs == n) && (count ys == n + 1)

private def Good (n : ℕ) : Prop := (1 ≤ n ∧ n ≤ 1000) ∧ a n ≠ 0

private theorem witness (n m : ℕ) {xs ys : List (ℕ × ℕ)} (hx : Bases xs) (hy : Bases ys)
    (h : checkPair n m xs ys = true) : Good n := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁, h₂, hm⟩, sx⟩, sy⟩, ex⟩, ey⟩, cx⟩, cy⟩ := h
  have hx' := divisor_count hx sx
  have hy' := divisor_count hy sy
  rw [ex, cx] at hx'
  rw [ey, cy] at hy'
  have hn : {t : ℕ | 0 < t ∧ tau t = n ∧ tau (t + 1) = n + 1}.Nonempty :=
    ⟨m, hm, hx', hy'⟩
  exact ⟨⟨h₁, h₂⟩, (Nat.sInf_mem hn).1.ne'⟩

private def AllGood (ns : List ℕ) : Prop := ∀ n ∈ ns, Good n

private theorem more {n : ℕ} {ns : List ℕ} (h : Good n) (t : AllGood ns) :
    AllGood (n :: ns) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact h
  · exact t _ hi

private theorem emptyGood : AllGood [] := by simp [AllGood]

private theorem bound {ns : List ℕ} (h : AllGood ns) (hn : ns.Nodup) (hl : ns.length = 50) :
    ((Finset.Icc 1 1000).filter (fun n : ℕ => a n = 0)).card ≤ 950 := by
  have sub : ns.toFinset ⊆ (Finset.Icc 1 1000).filter (fun n => ¬ a n = 0) := by
    intro n hmem
    obtain ⟨hb, ha⟩ := h n (List.mem_toFinset.mp hmem)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hb, ha⟩
  have hle := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, hl] at hle
  have ht := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 1000) (fun n => a n = 0)
  rw [Nat.card_Icc] at ht
  omega

open Bases

/- 所有素性证明从 2 出发，每一行仅引用更小素数的证书。 -/
private theorem p2 : Nat.Prime 2 := Nat.prime_two
private theorem p3 : Nat.Prime 3 :=
  certify 3 2 2 (push p2 1 done) (by decide +kernel)
private theorem p5 : Nat.Prime 5 :=
  certify 5 2 3 (push p2 2 done) (by decide +kernel)
private theorem p7 : Nat.Prime 7 :=
  certify 7 3 3 (push p2 1 (push p3 1 done)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 :=
  certify 11 2 4 (push p2 1 (push p5 1 done)) (by decide +kernel)
private theorem p13 : Nat.Prime 13 :=
  certify 13 2 4 (push p2 2 (push p3 1 done)) (by decide +kernel)
private theorem p17 : Nat.Prime 17 :=
  certify 17 3 5 (push p2 4 done) (by decide +kernel)
private theorem p19 : Nat.Prime 19 :=
  certify 19 2 5 (push p2 1 (push p3 2 done)) (by decide +kernel)
private theorem p23 : Nat.Prime 23 :=
  certify 23 5 5 (push p2 1 (push p11 1 done)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 :=
  certify 29 2 5 (push p2 2 (push p7 1 done)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 :=
  certify 31 3 5 (push p2 1 (push p3 1 (push p5 1 done))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 :=
  certify 37 2 6 (push p2 2 (push p3 2 done)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 :=
  certify 41 6 6 (push p2 3 (push p5 1 done)) (by decide +kernel)
private theorem p43 : Nat.Prime 43 :=
  certify 43 3 6 (push p2 1 (push p3 1 (push p7 1 done))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 :=
  certify 47 5 6 (push p2 1 (push p23 1 done)) (by decide +kernel)
private theorem p53 : Nat.Prime 53 :=
  certify 53 2 6 (push p2 2 (push p13 1 done)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 :=
  certify 59 2 6 (push p2 1 (push p29 1 done)) (by decide +kernel)
private theorem p61 : Nat.Prime 61 :=
  certify 61 2 6 (push p2 2 (push p3 1 (push p5 1 done))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 :=
  certify 67 2 7 (push p2 1 (push p3 1 (push p11 1 done))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  certify 71 7 7 (push p2 1 (push p5 1 (push p7 1 done))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  certify 73 5 7 (push p2 3 (push p3 2 done)) (by decide +kernel)
private theorem p79 : Nat.Prime 79 :=
  certify 79 3 7 (push p2 1 (push p3 1 (push p13 1 done))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  certify 83 2 7 (push p2 1 (push p41 1 done)) (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  certify 89 3 7 (push p2 3 (push p11 1 done)) (by decide +kernel)
private theorem p97 : Nat.Prime 97 :=
  certify 97 5 7 (push p2 5 (push p3 1 done)) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certify 101 2 7 (push p2 2 (push p5 2 done)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certify 103 5 7 (push p2 1 (push p3 1 (push p17 1 done))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certify 107 2 7 (push p2 1 (push p53 1 done)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certify 109 6 7 (push p2 2 (push p3 3 done)) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certify 113 3 7 (push p2 4 (push p7 1 done)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certify 131 2 8 (push p2 1 (push p5 1 (push p13 1 done))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certify 137 3 8 (push p2 3 (push p17 1 done)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certify 139 2 8 (push p2 1 (push p3 1 (push p23 1 done))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certify 149 2 8 (push p2 2 (push p37 1 done)) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certify 157 5 8 (push p2 2 (push p3 1 (push p13 1 done))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certify 167 5 8 (push p2 1 (push p83 1 done)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certify 173 2 8 (push p2 2 (push p43 1 done)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certify 179 2 8 (push p2 1 (push p89 1 done)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certify 181 2 8 (push p2 2 (push p3 2 (push p5 1 done))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certify 191 19 8 (push p2 1 (push p5 1 (push p19 1 done))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certify 193 5 8 (push p2 6 (push p3 1 done)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certify 211 2 8 (push p2 1 (push p3 1 (push p5 1 (push p7 1 done)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certify 223 3 8 (push p2 1 (push p3 1 (push p37 1 done))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certify 227 2 8 (push p2 1 (push p113 1 done)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certify 229 6 8 (push p2 2 (push p3 1 (push p19 1 done))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certify 233 3 8 (push p2 3 (push p29 1 done)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certify 239 7 8 (push p2 1 (push p7 1 (push p17 1 done))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certify 251 6 8 (push p2 1 (push p5 3 done)) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certify 257 3 9 (push p2 8 done) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certify 277 5 9 (push p2 2 (push p3 1 (push p23 1 done))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certify 281 3 9 (push p2 3 (push p5 1 (push p7 1 done))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certify 283 3 9 (push p2 1 (push p3 1 (push p47 1 done))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certify 293 2 9 (push p2 2 (push p73 1 done)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certify 307 5 9 (push p2 1 (push p3 2 (push p17 1 done))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certify 311 17 9 (push p2 1 (push p5 1 (push p31 1 done))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certify 313 10 9 (push p2 3 (push p3 1 (push p13 1 done))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certify 317 2 9 (push p2 2 (push p79 1 done)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certify 349 2 9 (push p2 2 (push p3 1 (push p29 1 done))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certify 353 3 9 (push p2 5 (push p11 1 done)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certify 359 7 9 (push p2 1 (push p179 1 done)) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certify 373 2 9 (push p2 2 (push p3 1 (push p31 1 done))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certify 389 2 9 (push p2 2 (push p97 1 done)) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certify 397 5 9 (push p2 2 (push p3 2 (push p11 1 done))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certify 409 21 9 (push p2 3 (push p3 1 (push p17 1 done))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certify 419 2 9 (push p2 1 (push p11 1 (push p19 1 done))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certify 421 2 9 (push p2 2 (push p3 1 (push p5 1 (push p7 1 done)))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certify 443 2 9 (push p2 1 (push p13 1 (push p17 1 done))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certify 467 2 9 (push p2 1 (push p233 1 done)) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certify 499 7 9 (push p2 1 (push p3 1 (push p83 1 done))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certify 503 5 9 (push p2 1 (push p251 1 done)) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certify 541 2 10 (push p2 2 (push p3 3 (push p5 1 done))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certify 563 2 10 (push p2 1 (push p281 1 done)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certify 577 5 10 (push p2 6 (push p3 2 done)) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certify 599 7 10 (push p2 1 (push p13 1 (push p23 1 done))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certify 607 3 10 (push p2 1 (push p3 1 (push p101 1 done))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certify 613 2 10 (push p2 2 (push p3 2 (push p17 1 done))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certify 619 2 10 (push p2 1 (push p3 1 (push p103 1 done))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certify 641 3 10 (push p2 7 (push p5 1 done)) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certify 647 5 10 (push p2 1 (push p17 1 (push p19 1 done))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certify 677 2 10 (push p2 2 (push p13 2 done)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certify 727 5 10 (push p2 1 (push p3 1 (push p11 2 done))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certify 733 6 10 (push p2 2 (push p3 1 (push p61 1 done))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certify 743 5 10 (push p2 1 (push p7 1 (push p53 1 done))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certify 751 3 10 (push p2 1 (push p3 1 (push p5 3 done))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certify 809 3 10 (push p2 3 (push p101 1 done)) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certify 839 11 10 (push p2 1 (push p419 1 done)) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certify 877 2 10 (push p2 2 (push p3 1 (push p73 1 done))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certify 883 2 10 (push p2 1 (push p3 2 (push p7 2 done))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certify 953 3 10 (push p2 3 (push p7 1 (push p17 1 done))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certify 1009 11 10 (push p2 4 (push p3 2 (push p7 1 done))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certify 1021 10 10 (push p2 2 (push p3 1 (push p5 1 (push p17 1 done)))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certify 1039 3 11 (push p2 1 (push p3 1 (push p173 1 done))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certify 1051 7 11 (push p2 1 (push p3 1 (push p5 2 (push p7 1 done)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certify 1109 2 11 (push p2 2 (push p277 1 done)) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certify 1117 2 11 (push p2 2 (push p3 2 (push p31 1 done))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certify 1123 2 11 (push p2 1 (push p3 1 (push p11 1 (push p17 1 done)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certify 1129 11 11 (push p2 3 (push p3 1 (push p47 1 done))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certify 1181 7 11 (push p2 2 (push p5 1 (push p59 1 done))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certify 1201 11 11 (push p2 4 (push p3 1 (push p5 2 done))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certify 1223 5 11 (push p2 1 (push p13 1 (push p47 1 done))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certify 1291 2 11 (push p2 1 (push p3 1 (push p5 1 (push p43 1 done)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certify 1423 3 11 (push p2 1 (push p3 2 (push p79 1 done))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certify 1487 5 11 (push p2 1 (push p743 1 done)) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certify 1489 14 11 (push p2 4 (push p3 1 (push p31 1 done))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certify 1607 5 11 (push p2 1 (push p11 1 (push p73 1 done))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certify 1861 2 11 (push p2 2 (push p3 1 (push p5 1 (push p31 1 done)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certify 1873 10 11 (push p2 4 (push p3 2 (push p13 1 done))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certify 1877 2 11 (push p2 2 (push p7 1 (push p67 1 done))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certify 1901 2 11 (push p2 2 (push p5 2 (push p19 1 done))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certify 1993 5 11 (push p2 3 (push p3 1 (push p83 1 done))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certify 2029 2 11 (push p2 2 (push p3 1 (push p13 2 done))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certify 2267 2 12 (push p2 1 (push p11 1 (push p103 1 done))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certify 2377 5 12 (push p2 3 (push p3 3 (push p11 1 done))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certify 2447 5 12 (push p2 1 (push p1223 1 done)) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certify 2477 2 12 (push p2 2 (push p619 1 done)) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certify 2707 2 12 (push p2 1 (push p3 1 (push p11 1 (push p41 1 done)))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certify 2897 3 12 (push p2 4 (push p181 1 done)) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certify 2927 5 12 (push p2 1 (push p7 1 (push p11 1 (push p19 1 done)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certify 3037 2 12 (push p2 2 (push p3 1 (push p11 1 (push p23 1 done)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certify 3121 7 12 (push p2 4 (push p3 1 (push p5 1 (push p13 1 done)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certify 3313 10 12 (push p2 4 (push p3 2 (push p23 1 done))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certify 3407 5 12 (push p2 1 (push p13 1 (push p131 1 done))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certify 3499 2 12 (push p2 1 (push p3 1 (push p11 1 (push p53 1 done)))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certify 3709 2 12 (push p2 2 (push p3 2 (push p103 1 done))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certify 3797 2 12 (push p2 2 (push p13 1 (push p73 1 done))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certify 3907 2 12 (push p2 1 (push p3 2 (push p7 1 (push p31 1 done)))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certify 4001 3 12 (push p2 5 (push p5 3 done)) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certify 4157 2 13 (push p2 2 (push p1039 1 done)) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certify 4363 2 13 (push p2 1 (push p3 1 (push p727 1 done))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certify 4397 2 13 (push p2 2 (push p7 1 (push p157 1 done))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certify 4507 2 13 (push p2 1 (push p3 1 (push p751 1 done))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certify 4513 7 13 (push p2 5 (push p3 1 (push p47 1 done))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certify 4909 6 13 (push p2 2 (push p3 1 (push p409 1 done))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certify 5107 2 13 (push p2 1 (push p3 1 (push p23 1 (push p37 1 done)))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certify 5113 19 13 (push p2 3 (push p3 2 (push p71 1 done))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certify 5441 3 13 (push p2 6 (push p5 1 (push p17 1 done))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certify 5641 14 13 (push p2 3 (push p3 1 (push p5 1 (push p47 1 done)))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certify 5783 7 13 (push p2 1 (push p7 2 (push p59 1 done))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certify 6131 2 13 (push p2 1 (push p5 1 (push p613 1 done))) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certify 6229 2 13 (push p2 2 (push p3 2 (push p173 1 done))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certify 6449 3 13 (push p2 4 (push p13 1 (push p31 1 done))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certify 7649 3 13 (push p2 5 (push p239 1 done)) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certify 7901 2 13 (push p2 2 (push p5 2 (push p79 1 done))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certify 9029 2 14 (push p2 2 (push p37 1 (push p61 1 done))) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  certify 9473 3 14 (push p2 8 (push p37 1 done)) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certify 10061 3 14 (push p2 2 (push p5 1 (push p503 1 done))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certify 10091 2 14 (push p2 1 (push p5 1 (push p1009 1 done))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certify 11321 3 14 (push p2 3 (push p5 1 (push p283 1 done))) (by decide +kernel)
private theorem p11503 : Nat.Prime 11503 :=
  certify 11503 3 14 (push p2 1 (push p3 4 (push p71 1 done))) (by decide +kernel)
private theorem p12011 : Nat.Prime 12011 :=
  certify 12011 2 14 (push p2 1 (push p5 1 (push p1201 1 done))) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certify 12821 2 14 (push p2 2 (push p5 1 (push p641 1 done))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certify 12899 2 14 (push p2 1 (push p6449 1 done)) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certify 13309 6 14 (push p2 2 (push p3 1 (push p1109 1 done))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certify 13417 5 14 (push p2 3 (push p3 1 (push p13 1 (push p43 1 done)))) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certify 15299 2 14 (push p2 1 (push p7649 1 done)) (by decide +kernel)
private theorem p15569 : Nat.Prime 15569 :=
  certify 15569 3 14 (push p2 4 (push p7 1 (push p139 1 done))) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certify 15787 2 14 (push p2 1 (push p3 2 (push p877 1 done))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certify 15803 2 14 (push p2 1 (push p7901 1 done)) (by decide +kernel)
private theorem p18059 : Nat.Prime 18059 :=
  certify 18059 2 15 (push p2 1 (push p9029 1 done)) (by decide +kernel)
private theorem p18371 : Nat.Prime 18371 :=
  certify 18371 11 15 (push p2 1 (push p5 1 (push p11 1 (push p167 1 done)))) (by decide +kernel)
private theorem p19489 : Nat.Prime 19489 :=
  certify 19489 19 15 (push p2 5 (push p3 1 (push p7 1 (push p29 1 done)))) (by decide +kernel)
private theorem p19841 : Nat.Prime 19841 :=
  certify 19841 3 15 (push p2 7 (push p5 1 (push p31 1 done))) (by decide +kernel)
private theorem p20183 : Nat.Prime 20183 :=
  certify 20183 5 15 (push p2 1 (push p10091 1 done)) (by decide +kernel)
private theorem p20323 : Nat.Prime 20323 :=
  certify 20323 2 15 (push p2 1 (push p3 2 (push p1129 1 done))) (by decide +kernel)
private theorem p20359 : Nat.Prime 20359 :=
  certify 20359 11 15 (push p2 1 (push p3 3 (push p13 1 (push p29 1 done)))) (by decide +kernel)
private theorem p22481 : Nat.Prime 22481 :=
  certify 22481 3 15 (push p2 4 (push p5 1 (push p281 1 done))) (by decide +kernel)
private theorem p22783 : Nat.Prime 22783 :=
  certify 22783 3 15 (push p2 1 (push p3 1 (push p3797 1 done))) (by decide +kernel)
private theorem p23531 : Nat.Prime 23531 :=
  certify 23531 2 15 (push p2 1 (push p5 1 (push p13 1 (push p181 1 done)))) (by decide +kernel)
private theorem p24917 : Nat.Prime 24917 :=
  certify 24917 2 15 (push p2 2 (push p6229 1 done)) (by decide +kernel)
private theorem p25643 : Nat.Prime 25643 :=
  certify 25643 2 15 (push p2 1 (push p12821 1 done)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certify 25799 7 15 (push p2 1 (push p12899 1 done)) (by decide +kernel)
private theorem p27919 : Nat.Prime 27919 :=
  certify 27919 3 15 (push p2 1 (push p3 3 (push p11 1 (push p47 1 done)))) (by decide +kernel)
private theorem p29789 : Nat.Prime 29789 :=
  certify 29789 2 15 (push p2 2 (push p11 1 (push p677 1 done))) (by decide +kernel)
private theorem p30643 : Nat.Prime 30643 :=
  certify 30643 2 15 (push p2 1 (push p3 1 (push p5107 1 done))) (by decide +kernel)
private theorem p31139 : Nat.Prime 31139 :=
  certify 31139 2 15 (push p2 1 (push p15569 1 done)) (by decide +kernel)
private theorem p37087 : Nat.Prime 37087 :=
  certify 37087 3 16 (push p2 1 (push p3 1 (push p7 1 (push p883 1 done)))) (by decide +kernel)
private theorem p38557 : Nat.Prime 38557 :=
  certify 38557 2 16 (push p2 2 (push p3 4 (push p7 1 (push p17 1 done)))) (by decide +kernel)
private theorem p40961 : Nat.Prime 40961 :=
  certify 40961 3 16 (push p2 13 (push p5 1 done)) (by decide +kernel)
private theorem p46819 : Nat.Prime 46819 :=
  certify 46819 2 16 (push p2 1 (push p3 4 (push p17 2 done))) (by decide +kernel)
private theorem p51287 : Nat.Prime 51287 :=
  certify 51287 5 16 (push p2 1 (push p25643 1 done)) (by decide +kernel)
private theorem p51599 : Nat.Prime 51599 :=
  certify 51599 7 16 (push p2 1 (push p25799 1 done)) (by decide +kernel)
private theorem p74551 : Nat.Prime 74551 :=
  certify 74551 11 17 (push p2 1 (push p3 1 (push p5 2 (push p7 1 (push p71 1 done))))) (by decide +kernel)
private theorem p75571 : Nat.Prime 75571 :=
  certify 75571 2 17 (push p2 1 (push p3 1 (push p5 1 (push p11 1 (push p229 1 done))))) (by decide +kernel)
private theorem p81749 : Nat.Prime 81749 :=
  certify 81749 2 17 (push p2 2 (push p107 1 (push p191 1 done))) (by decide +kernel)
private theorem p93851 : Nat.Prime 93851 :=
  certify 93851 2 17 (push p2 1 (push p5 2 (push p1877 1 done))) (by decide +kernel)
private theorem p122393 : Nat.Prime 122393 :=
  certify 122393 3 17 (push p2 3 (push p15299 1 done)) (by decide +kernel)
private theorem p128033 : Nat.Prime 128033 :=
  certify 128033 3 17 (push p2 5 (push p4001 1 done)) (by decide +kernel)
private theorem p143567 : Nat.Prime 143567 :=
  certify 143567 5 18 (push p2 1 (push p23 1 (push p3121 1 done))) (by decide +kernel)
private theorem p147097 : Nat.Prime 147097 :=
  certify 147097 5 18 (push p2 3 (push p3 4 (push p227 1 done))) (by decide +kernel)
private theorem p153941 : Nat.Prime 153941 :=
  certify 153941 2 18 (push p2 2 (push p5 1 (push p43 1 (push p179 1 done)))) (by decide +kernel)
private theorem p154229 : Nat.Prime 154229 :=
  certify 154229 2 18 (push p2 2 (push p38557 1 done)) (by decide +kernel)
private theorem p156781 : Nat.Prime 156781 :=
  certify 156781 2 18 (push p2 2 (push p3 2 (push p5 1 (push p13 1 (push p67 1 done))))) (by decide +kernel)
private theorem p203417 : Nat.Prime 203417 :=
  certify 203417 3 18 (push p2 3 (push p47 1 (push p541 1 done))) (by decide +kernel)
private theorem p205423 : Nat.Prime 205423 :=
  certify 205423 3 18 (push p2 1 (push p3 1 (push p7 1 (push p67 1 (push p73 1 done))))) (by decide +kernel)
private theorem p230539 : Nat.Prime 230539 :=
  certify 230539 10 18 (push p2 1 (push p3 1 (push p7 1 (push p11 1 (push p499 1 done))))) (by decide +kernel)
private theorem p252827 : Nat.Prime 252827 :=
  certify 252827 2 18 (push p2 1 (push p7 1 (push p18059 1 done))) (by decide +kernel)
private theorem p282677 : Nat.Prime 282677 :=
  certify 282677 2 19 (push p2 2 (push p17 1 (push p4157 1 done))) (by decide +kernel)
private theorem p308323 : Nat.Prime 308323 :=
  certify 308323 5 19 (push p2 1 (push p3 2 (push p7 1 (push p2447 1 done)))) (by decide +kernel)
private theorem p348839 : Nat.Prime 348839 :=
  certify 348839 7 19 (push p2 1 (push p7 1 (push p24917 1 done))) (by decide +kernel)
private theorem p350803 : Nat.Prime 350803 :=
  certify 350803 3 19 (push p2 1 (push p3 2 (push p19489 1 done))) (by decide +kernel)
private theorem p369751 : Nat.Prime 369751 :=
  certify 369751 7 19 (push p2 1 (push p3 1 (push p5 3 (push p17 1 (push p29 1 done))))) (by decide +kernel)
private theorem p372763 : Nat.Prime 372763 :=
  certify 372763 2 19 (push p2 1 (push p3 5 (push p13 1 (push p59 1 done)))) (by decide +kernel)
private theorem p389569 : Nat.Prime 389569 :=
  certify 389569 7 19 (push p2 6 (push p3 1 (push p2029 1 done))) (by decide +kernel)
private theorem p402511 : Nat.Prime 402511 :=
  certify 402511 3 19 (push p2 1 (push p3 1 (push p5 1 (push p13417 1 done)))) (by decide +kernel)
private theorem p411947 : Nat.Prime 411947 :=
  certify 411947 2 19 (push p2 1 (push p281 1 (push p733 1 done))) (by decide +kernel)
private theorem p412793 : Nat.Prime 412793 :=
  certify 412793 3 19 (push p2 3 (push p51599 1 done)) (by decide +kernel)
private theorem p852427 : Nat.Prime 852427 :=
  certify 852427 7 20 (push p2 1 (push p3 2 (push p23 1 (push p29 1 (push p71 1 done))))) (by decide +kernel)
private theorem p873659 : Nat.Prime 873659 :=
  certify 873659 2 20 (push p2 1 (push p19 1 (push p83 1 (push p277 1 done)))) (by decide +kernel)
private theorem p936407 : Nat.Prime 936407 :=
  certify 936407 5 20 (push p2 1 (push p83 1 (push p5641 1 done))) (by decide +kernel)
private theorem p1030019 : Nat.Prime 1030019 :=
  certify 1030019 2 20 (push p2 1 (push p11 1 (push p46819 1 done))) (by decide +kernel)
private theorem p1079069 : Nat.Prime 1079069 :=
  certify 1079069 2 21 (push p2 2 (push p23 1 (push p37 1 (push p317 1 done)))) (by decide +kernel)
private theorem p1273001 : Nat.Prime 1273001 :=
  certify 1273001 12 21 (push p2 3 (push p5 3 (push p19 1 (push p67 1 done)))) (by decide +kernel)
private theorem p1466383 : Nat.Prime 1466383 :=
  certify 1466383 3 21 (push p2 1 (push p3 1 (push p19 2 (push p677 1 done)))) (by decide +kernel)
private theorem p2022617 : Nat.Prime 2022617 :=
  certify 2022617 3 21 (push p2 3 (push p252827 1 done)) (by decide +kernel)
private theorem p2137987 : Nat.Prime 2137987 :=
  certify 2137987 2 22 (push p2 1 (push p3 2 (push p41 1 (push p2897 1 done)))) (by decide +kernel)
private theorem p3957479 : Nat.Prime 3957479 :=
  certify 3957479 7 22 (push p2 1 (push p7 1 (push p282677 1 done))) (by decide +kernel)
private theorem p6546541 : Nat.Prime 6546541 :=
  certify 6546541 10 23 (push p2 2 (push p3 1 (push p5 1 (push p7 1 (push p11 1 (push p13 1 (push p109 1 done))))))) (by decide +kernel)
private theorem p6989273 : Nat.Prime 6989273 :=
  certify 6989273 3 23 (push p2 3 (push p873659 1 done)) (by decide +kernel)
private theorem p8072293 : Nat.Prime 8072293 :=
  certify 8072293 2 23 (push p2 2 (push p3 1 (push p283 1 (push p2377 1 done)))) (by decide +kernel)
private theorem p8847577 : Nat.Prime 8847577 :=
  certify 8847577 5 24 (push p2 3 (push p3 3 (push p40961 1 done))) (by decide +kernel)
private theorem p8946313 : Nat.Prime 8946313 :=
  certify 8946313 7 24 (push p2 3 (push p3 1 (push p372763 1 done))) (by decide +kernel)
private theorem p11825227 : Nat.Prime 11825227 :=
  certify 11825227 2 24 (push p2 1 (push p3 2 (push p7 1 (push p93851 1 done)))) (by decide +kernel)
private theorem p12428803 : Nat.Prime 12428803 :=
  certify 12428803 2 24 (push p2 1 (push p3 4 (push p17 1 (push p4513 1 done)))) (by decide +kernel)
private theorem p17281357 : Nat.Prime 17281357 :=
  certify 17281357 2 25 (push p2 2 (push p3 1 (push p43 1 (push p107 1 (push p313 1 done))))) (by decide +kernel)
private theorem p17328319 : Nat.Prime 17328319 :=
  certify 17328319 7 25 (push p2 1 (push p3 1 (push p7 1 (push p31 1 (push p13309 1 done))))) (by decide +kernel)
private theorem p22079579 : Nat.Prime 22079579 :=
  certify 22079579 2 25 (push p2 1 (push p2029 1 (push p5441 1 done))) (by decide +kernel)
private theorem p23216717 : Nat.Prime 23216717 :=
  certify 23216717 2 25 (push p2 2 (push p71 1 (push p81749 1 done))) (by decide +kernel)
private theorem p40239541 : Nat.Prime 40239541 :=
  certify 40239541 2 26 (push p2 2 (push p3 2 (push p5 1 (push p11 1 (push p20323 1 done))))) (by decide +kernel)
private theorem p42321563 : Nat.Prime 42321563 :=
  certify 42321563 2 26 (push p2 1 (push p37 1 (push p443 1 (push p1291 1 done)))) (by decide +kernel)
private theorem p47344987 : Nat.Prime 47344987 :=
  certify 47344987 2 26 (push p2 1 (push p3 4 (push p13 1 (push p22481 1 done)))) (by decide +kernel)
private theorem p47479037 : Nat.Prime 47479037 :=
  certify 47479037 2 26 (push p2 2 (push p11 1 (push p1079069 1 done))) (by decide +kernel)
private theorem p61792051 : Nat.Prime 61792051 :=
  certify 61792051 10 26 (push p2 1 (push p3 1 (push p5 2 (push p411947 1 done)))) (by decide +kernel)
private theorem p66489307 : Nat.Prime 66489307 :=
  certify 66489307 3 26 (push p2 1 (push p3 1 (push p13 1 (push p852427 1 done)))) (by decide +kernel)
private theorem p69145357 : Nat.Prime 69145357 :=
  certify 69145357 2 27 (push p2 2 (push p3 1 (push p7 1 (push p733 1 (push p1123 1 done))))) (by decide +kernel)
private theorem p72788929 : Nat.Prime 72788929 :=
  certify 72788929 7 27 (push p2 6 (push p3 1 (push p23 1 (push p53 1 (push p311 1 done))))) (by decide +kernel)
private theorem p73547777 : Nat.Prime 73547777 :=
  certify 73547777 3 27 (push p2 14 (push p67 2 done)) (by decide +kernel)
private theorem p88475771 : Nat.Prime 88475771 :=
  certify 88475771 6 27 (push p2 1 (push p5 1 (push p8847577 1 done))) (by decide +kernel)
private theorem p105415441 : Nat.Prime 105415441 :=
  certify 105415441 11 27 (push p2 4 (push p3 1 (push p5 1 (push p13 2 (push p23 1 (push p113 1 done)))))) (by decide +kernel)
private theorem p109176541 : Nat.Prime 109176541 :=
  certify 109176541 6 27 (push p2 2 (push p3 1 (push p5 1 (push p11 1 (push p83 1 (push p1993 1 done)))))) (by decide +kernel)
private theorem p110909791 : Nat.Prime 110909791 :=
  certify 110909791 21 27 (push p2 1 (push p3 3 (push p5 1 (push p67 1 (push p6131 1 done))))) (by decide +kernel)
private theorem p112160861 : Nat.Prime 112160861 :=
  certify 112160861 2 27 (push p2 2 (push p5 1 (push p7 1 (push p563 1 (push p1423 1 done))))) (by decide +kernel)
private theorem p118252271 : Nat.Prime 118252271 :=
  certify 118252271 7 27 (push p2 1 (push p5 1 (push p11825227 1 done))) (by decide +kernel)
private theorem p121357021 : Nat.Prime 121357021 :=
  certify 121357021 2 27 (push p2 2 (push p3 1 (push p5 1 (push p2022617 1 done)))) (by decide +kernel)
private theorem p144763183 : Nat.Prime 144763183 :=
  certify 144763183 3 28 (push p2 1 (push p3 2 (push p353 1 (push p22783 1 done)))) (by decide +kernel)
private theorem p166863079 : Nat.Prime 166863079 :=
  certify 166863079 3 28 (push p2 1 (push p3 4 (push p1030019 1 done))) (by decide +kernel)
private theorem p265657261 : Nat.Prime 265657261 :=
  certify 265657261 14 28 (push p2 2 (push p3 1 (push p5 1 (push p11 1 (push p402511 1 done))))) (by decide +kernel)
private theorem p276271631 : Nat.Prime 276271631 :=
  certify 276271631 11 29 (push p2 1 (push p5 1 (push p23 1 (push p59 1 (push p20359 1 done))))) (by decide +kernel)
private theorem p276581429 : Nat.Prime 276581429 :=
  certify 276581429 2 29 (push p2 2 (push p69145357 1 done)) (by decide +kernel)
private theorem p311909743 : Nat.Prime 311909743 :=
  certify 311909743 5 29 (push p2 1 (push p3 2 (push p17328319 1 done))) (by decide +kernel)
private theorem p313753723 : Nat.Prime 313753723 :=
  certify 313753723 2 29 (push p2 1 (push p3 1 (push p1873 1 (push p27919 1 done)))) (by decide +kernel)
private theorem p334053847 : Nat.Prime 334053847 :=
  certify 334053847 5 29 (push p2 1 (push p3 2 (push p7 1 (push p89 1 (push p29789 1 done))))) (by decide +kernel)
private theorem p436599851 : Nat.Prime 436599851 :=
  certify 436599851 2 29 (push p2 1 (push p5 2 (push p727 1 (push p12011 1 done)))) (by decide +kernel)
private theorem p553162859 : Nat.Prime 553162859 :=
  certify 553162859 2 30 (push p2 1 (push p276581429 1 done)) (by decide +kernel)
private theorem p916531729 : Nat.Prime 916531729 :=
  certify 916531729 29 30 (push p2 4 (push p3 1 (push p7 1 (push p19 1 (push p143567 1 done))))) (by decide +kernel)
private theorem p988684439 : Nat.Prime 988684439 :=
  certify 988684439 7 30 (push p2 1 (push p7 1 (push p3499 1 (push p20183 1 done)))) (by decide +kernel)
private theorem p1106325719 : Nat.Prime 1106325719 :=
  certify 1106325719 7 31 (push p2 1 (push p553162859 1 done)) (by decide +kernel)
private theorem p1368945467 : Nat.Prime 1368945467 :=
  certify 1368945467 2 31 (push p2 1 (push p7 1 (push p251 1 (push p389569 1 done)))) (by decide +kernel)
private theorem p1718037059 : Nat.Prime 1718037059 :=
  certify 1718037059 2 31 (push p2 1 (push p37 1 (push p23216717 1 done))) (by decide +kernel)
private theorem p1848134429 : Nat.Prime 1848134429 :=
  certify 1848134429 2 31 (push p2 2 (push p7 1 (push p421 1 (push p156781 1 done)))) (by decide +kernel)
private theorem p1878392777 : Nat.Prime 1878392777 :=
  certify 1878392777 3 31 (push p2 3 (push p13 1 (push p239 1 (push p75571 1 done)))) (by decide +kernel)
private theorem p1977368879 : Nat.Prime 1977368879 :=
  certify 1977368879 13 31 (push p2 1 (push p988684439 1 done)) (by decide +kernel)
private theorem p2163100171 : Nat.Prime 2163100171 :=
  certify 2163100171 7 32 (push p2 1 (push p3 1 (push p5 1 (push p7 1 (push p11 1 (push p936407 1 done)))))) (by decide +kernel)
private theorem p4255246913 : Nat.Prime 4255246913 :=
  certify 4255246913 3 32 (push p2 6 (push p7 1 (push p839 1 (push p11321 1 done)))) (by decide +kernel)
private theorem p5359704313 : Nat.Prime 5359704313 :=
  certify 5359704313 5 33 (push p2 3 (push p3 1 (push p541 1 (push p412793 1 done)))) (by decide +kernel)
private theorem p10542759743 : Nat.Prime 10542759743 :=
  certify 10542759743 5 34 (push p2 1 (push p131 1 (push p40239541 1 done))) (by decide +kernel)
private theorem p10875308789 : Nat.Prime 10875308789 :=
  certify 10875308789 2 34 (push p2 2 (push p389 1 (push p6989273 1 done))) (by decide +kernel)
private theorem p11754967681 : Nat.Prime 11754967681 :=
  certify 11754967681 26 34 (push p2 7 (push p3 2 (push p5 1 (push p599 1 (push p3407 1 done))))) (by decide +kernel)
private theorem p12135702101 : Nat.Prime 12135702101 :=
  certify 12135702101 2 34 (push p2 2 (push p5 2 (push p121357021 1 done))) (by decide +kernel)
private theorem p14255534509 : Nat.Prime 14255534509 :=
  certify 14255534509 2 34 (push p2 2 (push p3 1 (push p5783 1 (push p205423 1 done)))) (by decide +kernel)
private theorem p21085519487 : Nat.Prime 21085519487 :=
  certify 21085519487 5 35 (push p2 1 (push p10542759743 1 done)) (by decide +kernel)
private theorem p25957202053 : Nat.Prime 25957202053 :=
  certify 25957202053 2 35 (push p2 2 (push p3 1 (push p2163100171 1 done))) (by decide +kernel)
private theorem p32405481341 : Nat.Prime 32405481341 :=
  certify 32405481341 2 35 (push p2 2 (push p5 1 (push p37 1 (push p1861 1 (push p23531 1 done))))) (by decide +kernel)
private theorem p34722468233 : Nat.Prime 34722468233 :=
  certify 34722468233 3 36 (push p2 3 (push p19 1 (push p1123 1 (push p203417 1 done)))) (by decide +kernel)
private theorem p36011331163 : Nat.Prime 36011331163 :=
  certify 36011331163 2 36 (push p2 1 (push p3 3 (push p1901 1 (push p350803 1 done)))) (by decide +kernel)
private theorem p62899028897 : Nat.Prime 62899028897 :=
  certify 62899028897 3 36 (push p2 5 (push p11 1 (push p41 1 (push p1489 1 (push p2927 1 done))))) (by decide +kernel)
private theorem p66367912069 : Nat.Prime 66367912069 :=
  certify 66367912069 2 36 (push p2 2 (push p3 2 (push p29 1 (push p53 1 (push p307 1 (push p3907 1 done)))))) (by decide +kernel)
private theorem p88539166151 : Nat.Prime 88539166151 :=
  certify 88539166151 7 37 (push p2 1 (push p5 2 (push p11503 1 (push p153941 1 done)))) (by decide +kernel)
private theorem p136096003793 : Nat.Prime 136096003793 :=
  certify 136096003793 5 37 (push p2 4 (push p7 1 (push p19 1 (push p29 1 (push p43 1 (push p51287 1 done)))))) (by decide +kernel)
private theorem p168684155897 : Nat.Prime 168684155897 :=
  certify 168684155897 3 38 (push p2 3 (push p21085519487 1 done)) (by decide +kernel)
private theorem p178784587937 : Nat.Prime 178784587937 :=
  certify 178784587937 3 38 (push p2 5 (push p53 1 (push p105415441 1 done))) (by decide +kernel)
private theorem p311245944539 : Nat.Prime 311245944539 :=
  certify 311245944539 2 39 (push p2 1 (push p19 1 (push p173 1 (push p47344987 1 done)))) (by decide +kernel)
private theorem p457658628373 : Nat.Prime 457658628373 :=
  certify 457658628373 5 39 (push p2 2 (push p3 2 (push p11 1 (push p3313 1 (push p348839 1 done))))) (by decide +kernel)
private theorem p503192231177 : Nat.Prime 503192231177 :=
  certify 503192231177 3 39 (push p2 3 (push p62899028897 1 done)) (by decide +kernel)
private theorem p598732449379 : Nat.Prime 598732449379 :=
  certify 598732449379 3 40 (push p2 1 (push p3 1 (push p7 1 (push p14255534509 1 done)))) (by decide +kernel)
private theorem p622491889079 : Nat.Prime 622491889079 :=
  certify 622491889079 7 40 (push p2 1 (push p311245944539 1 done)) (by decide +kernel)
private theorem p653680686397 : Nat.Prime 653680686397 :=
  certify 653680686397 5 40 (push p2 2 (push p3 1 (push p29 1 (push p1878392777 1 done)))) (by decide +kernel)
private theorem p708313329209 : Nat.Prime 708313329209 :=
  certify 708313329209 3 40 (push p2 3 (push p88539166151 1 done)) (by decide +kernel)
private theorem p776640654739 : Nat.Prime 776640654739 :=
  certify 776640654739 2 40 (push p2 1 (push p3 3 (push p13 1 (push p1106325719 1 done)))) (by decide +kernel)
private theorem p837975765313 : Nat.Prime 837975765313 :=
  certify 837975765313 13 40 (push p2 6 (push p3 3 (push p7 1 (push p19 1 (push p809 1 (push p4507 1 done)))))) (by decide +kernel)
private theorem p4075047540923 : Nat.Prime 4075047540923 :=
  certify 4075047540923 2 42 (push p2 1 (push p18371 1 (push p110909791 1 done))) (by decide +kernel)
private theorem p4960811652817 : Nat.Prime 4960811652817 :=
  certify 4960811652817 7 43 (push p2 4 (push p3 1 (push p15787 1 (push p6546541 1 done)))) (by decide +kernel)
private theorem p5473138229249 : Nat.Prime 5473138229249 :=
  certify 5473138229249 3 43 (push p2 14 (push p334053847 1 done)) (by decide +kernel)
private theorem p7890989424113 : Nat.Prime 7890989424113 :=
  certify 7890989424113 3 43 (push p2 4 (push p19 1 (push p25957202053 1 done))) (by decide +kernel)
private theorem p8280710492699 : Nat.Prime 8280710492699 :=
  certify 8280710492699 2 43 (push p2 1 (push p7 1 (push p139 1 (push p4255246913 1 done)))) (by decide +kernel)
private theorem p10891347785533 : Nat.Prime 10891347785533 :=
  certify 10891347785533 11 44 (push p2 2 (push p3 4 (push p17 1 (push p1977368879 1 done)))) (by decide +kernel)
private theorem p11707218844513 : Nat.Prime 11707218844513 :=
  certify 11707218844513 15 44 (push p2 5 (push p3 1 (push p1117 1 (push p109176541 1 done)))) (by decide +kernel)
private theorem p27901623342451 : Nat.Prime 27901623342451 :=
  certify 27901623342451 10 45 (push p2 1 (push p3 1 (push p5 2 (push p11 2 (push p13 1 (push p118252271 1 done)))))) (by decide +kernel)
private theorem p36142618934537 : Nat.Prime 36142618934537 :=
  certify 36142618934537 3 46 (push p2 3 (push p53 1 (push p230539 1 (push p369751 1 done)))) (by decide +kernel)
private theorem p44373168596797 : Nat.Prime 44373168596797 :=
  certify 44373168596797 6 46 (push p2 2 (push p3 1 (push p13 1 (push p167 1 (push p211 1 (push p8072293 1 done)))))) (by decide +kernel)
private theorem p54161042069153 : Nat.Prime 54161042069153 :=
  certify 54161042069153 3 46 (push p2 5 (push p47 1 (push p36011331163 1 done))) (by decide +kernel)
private theorem p122213030291921 : Nat.Prime 122213030291921 :=
  certify 122213030291921 3 47 (push p2 4 (push p5 1 (push p3499 1 (push p436599851 1 done)))) (by decide +kernel)
private theorem p126992833992223 : Nat.Prime 126992833992223 :=
  certify 126992833992223 3 47 (push p2 1 (push p3 1 (push p11 1 (push p359 1 (push p5359704313 1 done))))) (by decide +kernel)
private theorem p161021513976641 : Nat.Prime 161021513976641 :=
  certify 161021513976641 3 48 (push p2 6 (push p5 1 (push p503192231177 1 done))) (by decide +kernel)
private theorem p221804344544917 : Nat.Prime 221804344544917 :=
  certify 221804344544917 2 48 (push p2 2 (push p3 1 (push p7 1 (push p43 1 (push p67 1 (push p916531729 1 done)))))) (by decide +kernel)
private theorem p269391362301577 : Nat.Prime 269391362301577 :=
  certify 269391362301577 5 48 (push p2 3 (push p3 2 (push p29 1 (push p467 1 (push p276271631 1 done))))) (by decide +kernel)
private theorem p298230011419777 : Nat.Prime 298230011419777 :=
  certify 298230011419777 5 49 (push p2 7 (push p3 1 (push p776640654739 1 done))) (by decide +kernel)
private theorem p456967686339271 : Nat.Prime 456967686339271 :=
  certify 456967686339271 7 49 (push p2 1 (push p3 2 (push p5 1 (push p3709 1 (push p1368945467 1 done))))) (by decide +kernel)
private theorem p496949268807661 : Nat.Prime 496949268807661 :=
  certify 496949268807661 2 49 (push p2 2 (push p3 1 (push p5 1 (push p109 1 (push p4397 1 (push p17281357 1 done)))))) (by decide +kernel)
private theorem p574815228433687 : Nat.Prime 574815228433687 :=
  certify 574815228433687 6 50 (push p2 1 (push p3 2 (push p61 2 (push p97 1 (push p88475771 1 done))))) (by decide +kernel)
private theorem p834082850209793 : Nat.Prime 834082850209793 :=
  certify 834082850209793 3 50 (push p2 26 (push p12428803 1 done)) (by decide +kernel)
private theorem p2981695612845967 : Nat.Prime 2981695612845967 :=
  certify 2981695612845967 3 52 (push p2 1 (push p3 1 (push p496949268807661 1 done))) (by decide +kernel)
private theorem p3842275219836337 : Nat.Prime 3842275219836337 :=
  certify 3842275219836337 5 52 (push p2 4 (push p3 3 (push p2267 1 (push p30643 1 (push p128033 1 done))))) (by decide +kernel)
private theorem p5476736064709969 : Nat.Prime 5476736064709969 :=
  certify 5476736064709969 14 53 (push p2 4 (push p3 1 (push p23 1 (push p4960811652817 1 done)))) (by decide +kernel)
private theorem p6289902889712539 : Nat.Prime 6289902889712539 :=
  certify 6289902889712539 2 53 (push p2 1 (push p3 1 (push p22079579 1 (push p47479037 1 done)))) (by decide +kernel)
private theorem p12325976991072257 : Nat.Prime 12325976991072257 :=
  certify 12325976991072257 3 54 (push p2 20 (push p11754967681 1 done)) (by decide +kernel)
private theorem p13972407910828963 : Nat.Prime 13972407910828963 :=
  certify 13972407910828963 5 54 (push p2 1 (push p3 1 (push p7 1 (push p397 1 (push p837975765313 1 done))))) (by decide +kernel)
private theorem p84751180902694913 : Nat.Prime 84751180902694913 :=
  certify 84751180902694913 3 57 (push p2 38 (push p308323 1 done)) (by decide +kernel)
private theorem p195213190492980313 : Nat.Prime 195213190492980313 :=
  certify 195213190492980313 5 58 (push p2 3 (push p3 1 (push p193 1 (push p277 1 (push p1051 1 (push p144763183 1 done)))))) (by decide +kernel)
private theorem p813559985413980113 : Nat.Prime 813559985413980113 :=
  certify 813559985413980113 5 60 (push p2 4 (push p7 1 (push p11 1 (push p3957479 1 (push p166863079 1 done))))) (by decide +kernel)
private theorem p2587757790575460353 : Nat.Prime 2587757790575460353 :=
  certify 2587757790575460353 3 62 (push p2 44 (push p147097 1 done)) (by decide +kernel)
private theorem p3668536585931667589 : Nat.Prime 3668536585931667589 :=
  certify 3668536585931667589 2 62 (push p2 2 (push p3 2 (push p223 1 (push p456967686339271 1 done)))) (by decide +kernel)
private theorem p5672939139378261469 : Nat.Prime 5672939139378261469 :=
  certify 5672939139378261469 23 63 (push p2 2 (push p3 3 (push p139 1 (push p31139 1 (push p12135702101 1 done))))) (by decide +kernel)
private theorem p9492285419688769669 : Nat.Prime 9492285419688769669 :=
  certify 9492285419688769669 2 64 (push p2 2 (push p3 2 (push p37 1 (push p10061 1 (push p708313329209 1 done))))) (by decide +kernel)
private theorem p41493497705166712459 : Nat.Prime 41493497705166712459 :=
  certify 41493497705166712459 2 66 (push p2 1 (push p3 1 (push p11 1 (push p83 1 (push p647 1 (push p11707218844513 1 done)))))) (by decide +kernel)

/- 每个 witness 的参数依次给出 n、m、m 的分解与 m+1 的分解。 -/

private theorem w1 : Good 1 :=
  witness 1 1
    done
    (push p2 1 done) (by decide +kernel)

private theorem w2 : Good 2 :=
  witness 2 3
    (push p3 1 done)
    (push p2 2 done) (by decide +kernel)

private theorem w3 : Good 3 :=
  witness 3 9
    (push p3 2 done)
    (push p2 1 (push p5 1 done)) (by decide +kernel)

private theorem w4 : Good 4 :=
  witness 4 15
    (push p3 1 (push p5 1 done))
    (push p2 4 done) (by decide +kernel)

private theorem w6 : Good 6 :=
  witness 6 63
    (push p3 2 (push p7 1 done))
    (push p2 6 done) (by decide +kernel)

private theorem w7 : Good 7 :=
  witness 7 729
    (push p3 6 done)
    (push p2 1 (push p5 1 (push p73 1 done))) (by decide +kernel)

private theorem w8 : Good 8 :=
  witness 8 195
    (push p3 1 (push p5 1 (push p13 1 done)))
    (push p2 2 (push p7 2 done)) (by decide +kernel)

private theorem w9 : Good 9 :=
  witness 9 96393124
    (push p2 2 (push p4909 2 done))
    (push p5 4 (push p154229 1 done)) (by decide +kernel)

private theorem w11 : Good 11 :=
  witness 11 59049
    (push p3 10 done)
    (push p2 1 (push p5 2 (push p1181 1 done))) (by decide +kernel)

private theorem w15 : Good 15 :=
  witness 15 58564
    (push p2 2 (push p11 4 done))
    (push p5 1 (push p13 1 (push p17 1 (push p53 1 done)))) (by decide +kernel)

private theorem w16 : Good 16 :=
  witness 16 65535
    (push p3 1 (push p5 1 (push p17 1 (push p257 1 done))))
    (push p2 16 done) (by decide +kernel)

private theorem w20 : Good 20 :=
  witness 20 18224
    (push p2 4 (push p17 1 (push p67 1 done)))
    (push p3 6 (push p5 2 done)) (by decide +kernel)

private theorem w21 : Good 21 :=
  witness 21 339086603837890624
    (push p2 6 (push p72788929 2 done))
    (push p5 10 (push p34722468233 1 done)) (by decide +kernel)

private theorem w24 : Good 24 :=
  witness 24 456975
    (push p3 3 (push p5 2 (push p677 1 done)))
    (push p2 4 (push p13 4 done)) (by decide +kernel)

private theorem w27 : Good 27 :=
  witness 27 8990453124
    (push p2 2 (push p3 2 (push p15803 2 done)))
    (push p5 6 (push p29 1 (push p19841 1 done))) (by decide +kernel)

private theorem w32 : Good 32 :=
  witness 32 1476224
    (push p2 7 (push p19 1 (push p607 1 done)))
    (push p3 10 (push p5 2 done)) (by decide +kernel)

private theorem w39 : Good 39 :=
  witness 39 5633825050624
    (push p2 12 (push p37087 2 done))
    (push p5 4 (push p73 1 (push p97 1 (push p1273001 1 done)))) (by decide +kernel)

private theorem w44 : Good 44 :=
  witness 44 358913024
    (push p2 10 (push p37 1 (push p9473 1 done)))
    (push p3 4 (push p5 2 (push p421 2 done))) (by decide +kernel)

private theorem w48 : Good 48 :=
  witness 48 7529535
    (push p3 2 (push p5 1 (push p13 1 (push p61 1 (push p211 1 done)))))
    (push p2 6 (push p7 6 done)) (by decide +kernel)

private theorem w56 : Good 56 :=
  witness 56 8601122276288
    (push p2 6 (push p37 1 (push p2477 1 (push p1466383 1 done))))
    (push p3 18 (push p149 2 done)) (by decide +kernel)

private theorem w63 : Good 63 :=
  witness 63 288422289
    (push p3 6 (push p17 2 (push p37 2 done)))
    (push p2 1 (push p5 1 (push p13 1 (push p41 1 (push p53 1 (push p1021 1 done)))))) (by decide +kernel)

private theorem w64 : Good 64 :=
  witness 64 116985855
    (push p3 1 (push p5 1 (push p7 1 (push p29 1 (push p103 1 (push p373 1 done))))))
    (push p2 12 (push p13 4 done)) (by decide +kernel)

private theorem w68 : Good 68 :=
  witness 68 119820968305845624563499008
    (push p2 16 (push p334053847 1 (push p5473138229249 1 done)))
    (push p3 22 (push p61792051 2 done)) (by decide +kernel)

private theorem w80 : Good 80 :=
  witness 80 27709695
    (push p3 4 (push p5 1 (push p13 1 (push p19 1 (push p277 1 done)))))
    (push p2 8 (push p7 2 (push p47 2 done))) (by decide +kernel)

private theorem w92 : Good 92 :=
  witness 92 607718835137770711975622416007168
    (push p2 22 (push p11754967681 1 (push p12325976991072257 1 done)))
    (push p3 30 (push p1718037059 2 done)) (by decide +kernel)

private theorem w95 : Good 95 :=
  witness 95 281354730471424
    (push p2 18 (push p181 4 done))
    (push p5 2 (push p13 1 (push p17 1 (push p137 1 (push p3037 1 (push p122393 1 done)))))) (by decide +kernel)

private theorem w104 : Good 104 :=
  witness 104 9274308890624
    (push p2 12 (push p349 1 (push p1487 1 (push p4363 1 done))))
    (push p3 4 (push p5 6 (push p2707 2 done))) (by decide +kernel)

private theorem w116 : Good 116 :=
  witness 116 2782776804056364610645051572224
    (push p2 28 (push p12428803 1 (push p834082850209793 1 done)))
    (push p3 12 (push p5 2 (push p457658628373 2 done))) (by decide +kernel)

private theorem w128 : Good 128 :=
  witness 128 2326566604374015
    (push p3 1 (push p5 1 (push p37 1 (push p233 1 (push p373 1 (push p647 1 (push p74551 1 done)))))))
    (push p2 42 (push p23 2 done)) (by decide +kernel)

private theorem w140 : Good 140 :=
  witness 140 40512387442702488518530032059960000
    (push p2 6 (push p5 4 (push p161021513976641 1 (push p6289902889712539 1 done))))
    (push p3 46 (push p2137987 2 done)) (by decide +kernel)

private theorem w144 : Good 144 :=
  witness 144 5409275354546175
    (push p3 2 (push p5 2 (push p7 3 (push p953 1 (push p73547777 1 done)))))
    (push p2 28 (push p67 4 done)) (by decide +kernel)

private theorem w152 : Good 152 :=
  witness 152 75949245785934409962881024
    (push p2 18 (push p7 1 (push p66489307 1 (push p622491889079 1 done))))
    (push p3 16 (push p5 2 (push p265657261 2 done))) (by decide +kernel)

private theorem w164 : Good 164 :=
  witness 164 28731050657605275374406420213530624
    (push p2 40 (push p308323 1 (push p84751180902694913 1 done)))
    (push p3 10 (push p5 4 (push p27901623342451 2 done))) (by decide +kernel)

private theorem w176 : Good 176 :=
  witness 176 8436380723862508642158958880867807210992640
    (push p2 10 (push p5 1 (push p7 1 (push p5672939139378261469 1 (push p41493497705166712459 1 done)))))
    (push p3 58 (push p42321563 2 done)) (by decide +kernel)

private theorem w188 : Good 188 :=
  witness 188 26785961530735952481468786269197697024
    (push p2 46 (push p147097 1 (push p2587757790575460353 1 done)))
    (push p3 6 (push p5 2 (push p7 2 (push p5476736064709969 2 done)))) (by decide +kernel)

private theorem w224 : Good 224 :=
  witness 224 10702937024
    (push p2 6 (push p13 1 (push p23 1 (push p53 1 (push p61 1 (push p173 1 done))))))
    (push p3 4 (push p5 2 (push p11 4 (push p19 2 done)))) (by decide +kernel)

private theorem w255 : Good 255 :=
  witness 255 1778655385595664
    (push p2 4 (push p3 16 (push p1607 2 done)))
    (push p5 1 (push p29 1 (push p41 1 (push p61 1 (push p89 1 (push p149 1 (push p577 1 (push p641 1 done)))))))) (by decide +kernel)

private theorem w260 : Good 260 :=
  witness 260 67642295101953396793581171846017024
    (push p2 12 (push p7 4 (push p54161042069153 1 (push p126992833992223 1 done))))
    (push p3 28 (push p5 2 (push p10875308789 2 done))) (by decide +kernel)

private theorem w272 : Good 272 :=
  witness 272 104461859327862760836890624
    (push p2 16 (push p7 1 (push p11 1 (push p311909743 1 (push p66367912069 1 done)))))
    (push p3 12 (push p5 6 (push p112160861 2 done))) (by decide +kernel)

private theorem w296 : Good 296 :=
  witness 296 94490440488072360030538462316724224
    (push p2 36 (push p11 1 (push p8946313 1 (push p13972407910828963 1 done))))
    (push p3 10 (push p5 2 (push p7 2 (push p36142618934537 2 done)))) (by decide +kernel)

private theorem w368 : Good 368 :=
  witness 368 319173738741881566073353998143071163777024
    (push p2 22 (push p7 1 (push p11 1 (push p269391362301577 1 (push p3668536585931667589 1 done)))))
    (push p3 40 (push p5 2 (push p32405481341 2 done))) (by decide +kernel)

private theorem w384 : Good 384 :=
  witness 384 357507737015624
    (push p2 3 (push p13 1 (push p17 1 (push p43 2 (push p73 1 (push p293 1 (push p5113 1 done)))))))
    (push p3 4 (push p5 6 (push p7 10 done))) (by decide +kernel)

private theorem w440 : Good 440 :=
  witness 440 15881525595669714483139188890624
    (push p2 10 (push p11 4 (push p13 1 (push p136096003793 1 (push p598732449379 1 done)))))
    (push p3 6 (push p5 6 (push p7 2 (push p168684155897 2 done)))) (by decide +kernel)

private theorem w464 : Good 464 :=
  witness 464 2136894190705234626599211083361943367450624
    (push p2 28 (push p7 1 (push p11 1 (push p10891347785533 1 (push p9492285419688769669 1 done)))))
    (push p3 30 (push p5 4 (push p4075047540923 2 done))) (by decide +kernel)

private theorem w512 : Good 512 :=
  witness 512 14765267353599
    (push p3 7 (push p7 1 (push p17 1 (push p37 1 (push p41 1 (push p149 1 (push p251 1 done)))))))
    (push p2 18 (push p5 2 (push p19 2 (push p79 2 done)))) (by decide +kernel)

private theorem w560 : Good 560 :=
  witness 560 1435843921848724866292886337890624
    (push p2 6 (push p7 4 (push p11 1 (push p13 1 (push p7890989424113 1 (push p8280710492699 1 done))))))
    (push p3 16 (push p5 10 (push p1848134429 2 done))) (by decide +kernel)

private theorem w608 : Good 608 :=
  witness 608 152737776920493035783312610185738628890624
    (push p2 18 (push p7 1 (push p11 1 (push p13 1 (push p2981695612845967 1 (push p195213190492980313 1 done))))))
    (push p3 28 (push p5 6 (push p653680686397 2 done))) (by decide +kernel)

private theorem w620 : Good 620 :=
  witness 620 567519295895577159081767952733861332830388224
    (push p2 30 (push p11 4 (push p44373168596797 1 (push p813559985413980113 1 done))))
    (push p3 22 (push p5 2 (push p7 2 (push p3842275219836337 2 done)))) (by decide +kernel)

private theorem w728 : Good 728 :=
  witness 728 74491583027736858877494649384504193024
    (push p2 12 (push p17 6 (push p19 1 (push p178784587937 1 (push p221804344544917 1 done)))))
    (push p3 2 (push p5 2 (push p7 2 (push p11 2 (push p13 2 (push p574815228433687 2 done)))))) (by decide +kernel)

private theorem w896 : Good 896 :=
  witness 896 754198095821247785184495840087890624
    (push p2 6 (push p7 1 (push p11 1 (push p13 1 (push p17 1 (push p19 1 (push p122213030291921 1 (push p298230011419777 1 done))))))))
    (push p3 22 (push p5 12 (push p313753723 2 done))) (by decide +kernel)

private def indices : List ℕ :=
  [1, 2, 3, 4, 6, 7, 8, 9, 11, 15, 16, 20, 21, 24, 27, 32, 39, 44, 48, 56, 63, 64, 68, 80,
   92, 95, 104, 116, 128, 140, 144, 152, 164, 176, 188, 224, 255, 260, 272, 296, 368, 384,
   440, 464, 512, 560, 608, 620, 728, 896]

private theorem verified : AllGood indices :=
  more w1 <| more w2 <| more w3 <| more w4 <| more w6 <|
  more w7 <| more w8 <| more w9 <| more w11 <| more w15 <|
  more w16 <| more w20 <| more w21 <| more w24 <| more w27 <|
  more w32 <| more w39 <| more w44 <| more w48 <| more w56 <|
  more w63 <| more w64 <| more w68 <| more w80 <| more w92 <|
  more w95 <| more w104 <| more w116 <| more w128 <| more w140 <|
  more w144 <| more w152 <| more w164 <| more w176 <| more w188 <|
  more w224 <| more w255 <| more w260 <| more w272 <| more w296 <|
  more w368 <| more w384 <| more w440 <| more w464 <| more w512 <|
  more w560 <| more w608 <| more w620 <| more w728 <| more w896 <|
  emptyGood

end A343144Certificates

open A343144Certificates

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343144_c2.main) := by
  exact not_lt.mpr (bound verified (by decide +kernel) rfl)
