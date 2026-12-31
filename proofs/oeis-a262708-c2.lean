import OMAStatements.S_oeis_a262708_c2

open OMA.S_oeis_a262708_c2

private lemma fib_zero_of_pow {K : Type} [Field K] {x y : K}
    (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) (hne : x ≠ y)
    (n : ℕ) (he : x ^ n = y ^ n) : (Nat.fib n : K) = 0 := by
  have binet (k : ℕ) : (Nat.fib k : K) * (x - y) = x ^ k - y ^ k := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih ih' =>
      rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih, ih',
        pow_add x k 2, pow_add y k 2, hx, hy, pow_succ, pow_succ]
      ring
  exact (mul_eq_zero.mp ((binet n).trans (sub_eq_zero.mpr he))).resolve_right
    (sub_ne_zero.mpr hne)

private lemma index_dvd (p : ℕ) [hp : Fact p.Prime] [Fact (Nat.Prime 5)]
    (h : 5 < p) :
    p ∣ Nat.fib ((p : ℤ) - legendreSym 5 p).toNat := by
  let K := AlgebraicClosure (ZMod p)
  have small (m : ℕ) (hm : 0 < m) (hlt : m < p) : (m : K) ≠ 0 :=
    fun e => hlt.not_ge (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K p m).mp e))
  have h2 : (2 : K) ≠ 0 := by simpa using small 2 (by decide) (by omega)
  have h5 : (5 : K) ≠ 0 := by simpa using small 5 (by decide) h
  have hz : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro e
    apply h5
    have he := congrArg (algebraMap (ZMod p) K) e
    rw [map_intCast, map_zero, Int.cast_ofNat] at he
    exact he
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (n := 2) (by decide)
  have dn : d ≠ 0 := by
    intro e
    apply h5
    rw [← hd, e, zero_pow (by decide : 2 ≠ 0)]
  have eu : (5 : K) ^ (p / 2) = (legendreSym p 5 : K) := by
    have he := congrArg (algebraMap (ZMod p) K) (legendreSym.eq_pow p 5).symm
    rw [map_pow, map_intCast, map_intCast, Int.cast_ofNat] at he
    exact he
  have dp : d ^ p = (legendreSym p 5 : K) * d := by
    have ho := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
    calc
      d ^ p = d ^ (2 * (p / 2) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ, pow_mul, hd, eu]
  let x := (1 + d) / 2
  let y := (1 - d) / 2
  have x2 : x * 2 = 1 + d := div_mul_cancel₀ _ h2
  have y2 : y * 2 = 1 - d := div_mul_cancel₀ _ h2
  have hx : x ^ 2 = x + 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2*x + d - 1) * x2 + hd
  have hy : y ^ 2 = y + 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2*y - d - 1) * y2 + hd
  have ne : x ≠ y := by
    have hs : x - y = d := by
      apply mul_right_cancel₀ h2
      linear_combination x2 - y2
    exact sub_ne_zero.mp (by rw [hs]; exact dn)
  have tp : (2 : K) ^ p = 2 := by
    simpa only [one_pow, one_add_one_eq_two] using add_pow_char (1 : K) 1 p
  have xp : x ^ p = (1 + d ^ p) / 2 := by
    dsimp [x]
    rw [div_pow, add_pow_char, one_pow, tp]
  have yp : y ^ p = (1 - d ^ p) / 2 := by
    dsimp [y]
    rw [div_pow, sub_pow_char, one_pow, tp]
  rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (by decide)
    (q := p) (by omega)]
  norm_num only [Nat.cast_ofNat]
  apply (CharP.cast_eq_zero_iff K p _).mp
  apply fib_zero_of_pow hx hy ne
  rcases legendreSym.eq_one_or_neg_one p hz with hs | hs
  · rw [hs, show ((p : ℤ) - 1).toNat = p - 1 by omega]
    rw [hs, Int.cast_one, one_mul] at dp
    rw [dp] at xp yp
    have fixed (z : K) (he : z ^ 2 = z + 1) (hf : z ^ p = z) :
        z ^ (p - 1) = 1 := by
      have hn : z ≠ 0 := by intro e; simp [e] at he
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hf, one_mul]
    exact (fixed x hx xp).trans (fixed y hy yp).symm
  · rw [hs, show ((p : ℤ) - -1).toNat = p + 1 by omega]
    rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul] at dp
    rw [dp, ← sub_eq_add_neg] at xp
    rw [dp, sub_neg_eq_add] at yp
    change x ^ p = y at xp
    change y ^ p = x at yp
    rw [pow_succ, pow_succ, xp, yp, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a262708_c2.main := by
  intro n hn hw
  obtain ⟨hp, r, hr, hr2⟩ := hw
  have : Fact (nthPrime n).Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : 5 < nthPrime n := by
    have hle := Nat.nth_monotone (p := Nat.Prime) Nat.infinite_setOfPred_prime
      (show 3 ≤ n - 1 by omega)
    rw [Nat.nth_prime_three_eq_seven] at hle
    exact lt_of_lt_of_le (by decide : 5 < 7) hle
  have hq : nthPrime n ∣ Nat.fib (a n) := index_dvd _ h
  have hg : r ≤ Nat.gcd r (a n) := by
    apply hr.2
    refine ⟨Nat.gcd_pos_of_pos_left _ hr.1.1, ?_⟩
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hr.1.2 hq
  have eq := Nat.le_antisymm (Nat.le_of_dvd hr.1.1 (Nat.gcd_dvd_left r (a n))) hg
  have hf := Nat.gcd_dvd_right (Nat.fib r) (Nat.fib (a n))
  rw [← Nat.fib_gcd, eq] at hf
  exact dvd_trans hr2 hf
