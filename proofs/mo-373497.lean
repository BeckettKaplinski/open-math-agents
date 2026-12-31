import OMAStatements.S_mo_373497

/-!
MathOverflow 373497: a counterexample

Credit: @minilozio

The claim fails for

* `a = 21098708022153807217 = 72 s + 1` with `s = 293037611418802878`,
* `m = m1 * m2 * m3` with the primes `m1 = 21215686372601481749`, `m2 = 21143475556171711811`,
  `m3 = 307204001759383266071`, all larger than `a`.

Then `a * m + 1 = s * x1 * x2 * x3` with the primes `x1 = 2 m1 + 1`, `x2 = 2 m2 + 1`, `x3 = 18 m3 + 1`,
so `a * m + 1` is composite, while `m` divides `(x1 - 1) (x2 - 1) (x3 - 1)`, which divides `φ (a * m + 1)`.

The following uses the same fourteen Lucas certificates with Mathlib's modular arithmetic tactic.
-/

private abbrev factPair (p : ℕ) (k : ℕ := 1) (h : p.Prime := by norm_num) : Nat.Primes × ℕ := (⟨p,h⟩,k)

private theorem cert {n : ℕ} (a : ZMod n) (L : List (Nat.Primes × ℕ))
    (hf : (L.map fun x => x.1.val ^ x.2).prod = n-1 := by decide)
    (ha : a ^ (n-1) = 1 := by reduce_mod_char)
    (ht : ∀ x ∈ L, a ^ ((n-1)/x.1.val) ≠ 1 := by
      simp [List.forall_mem_cons, factPair]
      repeat' apply And.intro
      all_goals reduce_mod_char <;> decide) : n.Prime := by
  refine lucas_primality n a ha fun q hq hd => ?_
  rw [← hf] at hd
  clear hf
  induction L with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · have he := (x.1.property.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)
      rw [← he]
      exact ht x (by simp)
    · exact ih (fun y hy => ht y (by simp [hy])) h

set_option maxHeartbeats 2400000 in
private theorem p306893 : Nat.Prime 306893 :=
  cert 2 [factPair 2 2, factPair 73, factPair 1051]

set_option maxHeartbeats 2400000 in
private theorem p1068499 : Nat.Prime 1068499 :=
  cert 10 [factPair 2, factPair 3 3, factPair 47, factPair 421]

set_option maxHeartbeats 2400000 in
private theorem p21215686372601481749 : Nat.Prime 21215686372601481749 :=
  cert 2 [factPair 2 2, factPair 13, factPair 251, factPair 4957, factPair 306893 1 p306893, factPair 1068499 1 p1068499]

set_option maxHeartbeats 2400000 in
private theorem p442207 : Nat.Prime 442207 :=
  cert 3 [factPair 2, factPair 3 3, factPair 19, factPair 431]

set_option maxHeartbeats 2400000 in
private theorem p297509 : Nat.Prime 297509 :=
  cert 2 [factPair 2 2, factPair 74377]

set_option maxHeartbeats 2400000 in
private theorem p21143475556171711811 : Nat.Prime 21143475556171711811 :=
  cert 2 [factPair 2, factPair 5, factPair 109, factPair 283, factPair 521, factPair 297509 1 p297509, factPair 442207 1 p442207]

set_option maxHeartbeats 2400000 in
private theorem p1033841 : Nat.Prime 1033841 :=
  cert 3 [factPair 2 4, factPair 5, factPair 12923]

set_option maxHeartbeats 2400000 in
private theorem p6203047 : Nat.Prime 6203047 :=
  cert 3 [factPair 2, factPair 3, factPair 1033841 1 p1033841]

set_option maxHeartbeats 2400000 in
private theorem p111654847 : Nat.Prime 111654847 :=
  cert 17 [factPair 2, factPair 3 2, factPair 6203047 1 p6203047]

set_option maxHeartbeats 2400000 in
private theorem p3745020136040269 : Nat.Prime 3745020136040269 :=
  cert 6 [factPair 2 2, factPair 3, factPair 109, factPair 25643, factPair 111654847 1 p111654847]

set_option maxHeartbeats 2400000 in
private theorem p307204001759383266071 : Nat.Prime 307204001759383266071 :=
  cert 7 [factPair 2, factPair 5, factPair 13, factPair 631, factPair 3745020136040269 1 p3745020136040269]

set_option maxHeartbeats 2400000 in
private theorem p42431372745202963499 : Nat.Prime 42431372745202963499 :=
  cert 2 [factPair 2, factPair 21215686372601481749 1 p21215686372601481749]

set_option maxHeartbeats 2400000 in
private theorem p42286951112343423623 : Nat.Prime 42286951112343423623 :=
  cert 5 [factPair 2, factPair 21143475556171711811 1 p21143475556171711811]

set_option maxHeartbeats 2400000 in
private theorem p5529672031668898789279 : Nat.Prime 5529672031668898789279 :=
  cert 3 [factPair 2, factPair 3 2, factPair 307204001759383266071 1 p307204001759383266071]

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373497.main) := by
  intro h
  have hm1 := p21215686372601481749
  have hm2 := p21143475556171711811
  have hm3 := p307204001759383266071
  have hx1 := p42431372745202963499
  have hx2 := p42286951112343423623
  have hx3 := p5529672031668898789279
  let a := 21098708022153807217
  let m := 21215686372601481749 * 21143475556171711811 * 307204001759383266071
  have e : a*m+1 = 293037611418802878 *
      (42431372745202963499 * 42286951112343423623 * 5529672031668898789279) := by norm_num [a,m]
  suffices Nat.Prime (a*m+1) by
    rw [e] at this
    exact Nat.not_prime_mul (by decide) (by decide) this
  refine h a m (by unfold a; decide) (by unfold m; decide) ?_ ?_
  · have hp := Nat.minFac_prime (n := m) (by dsimp [m]; norm_num)
    have hd := Nat.minFac_dvd m
    unfold m at hd hp ⊢
    rw [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hm1,
      Nat.prime_dvd_prime_iff_eq hp hm2, Nat.prime_dvd_prime_iff_eq hp hm3] at hd
    unfold a
    omega
  · rw [e]
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
    rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime hx1, Nat.totient_prime hx2, Nat.totient_prime hx3]
    exact ⟨72,by norm_num [m]⟩
