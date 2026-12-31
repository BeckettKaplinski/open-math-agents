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

open Nat renaming Prime → pN, prime_dvd_prime_iff_eq → pdp, totient_prime → totP, totient_mul → totM

private abbrev fp (p : ℕ) (k : ℕ := 1) (h : p.Prime := by norm_num) : Nat.Primes × ℕ := (⟨p,h⟩,k)

private lemma cert {n : ℕ} (a : ZMod n) (L : List (Nat.Primes × ℕ))
    (hf : (L.map λ x ↦ x.1.val ^ x.2).prod = n-1 := by decide)
    (ha : a ^ (n-1) = 1 := by reduce_mod_char)
    (ht : ∀ x ∈ L, a ^ ((n-1)/x.1.val) ≠ 1 := by
      simp [List.forall_mem_cons, fp]
      repeat' apply And.intro
      all_goals reduce_mod_char <;> decide) : n.Prime := by
  refine lucas_primality n a ha λ q hq hd ↦ ?_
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
    · exact ih (λ y hy ↦ ht y (by simp [hy])) h

set_option maxHeartbeats 2400000 in
private lemma u0 : pN 306893 :=
  cert 2 [fp 2 2, fp 73, fp 1051]

set_option maxHeartbeats 2400000 in
private lemma u1 : pN 1068499 :=
  cert 10 [fp 2, fp 3 3, fp 47, fp 421]

set_option maxHeartbeats 2400000 in
private lemma hm1 : pN 21215686372601481749 :=
  cert 2 [fp 2 2, fp 13, fp 251, fp 4957, fp 306893 1 u0, fp 1068499 1 u1]

set_option maxHeartbeats 2400000 in
private lemma u2 : pN 442207 :=
  cert 3 [fp 2, fp 3 3, fp 19, fp 431]

set_option maxHeartbeats 2400000 in
private lemma u3 : pN 297509 :=
  cert 2 [fp 2 2, fp 74377]

set_option maxHeartbeats 2400000 in
private lemma hm2 : pN 21143475556171711811 :=
  cert 2 [fp 2, fp 5, fp 109, fp 283, fp 521, fp 297509 1 u3, fp 442207 1 u2]

set_option maxHeartbeats 2400000 in
private lemma u4 : pN 1033841 :=
  cert 3 [fp 2 4, fp 5, fp 12923]

set_option maxHeartbeats 2400000 in
private lemma u5 : pN 6203047 :=
  cert 3 [fp 2, fp 3, fp 1033841 1 u4]

set_option maxHeartbeats 2400000 in
private lemma u6 : pN 111654847 :=
  cert 17 [fp 2, fp 3 2, fp 6203047 1 u5]

set_option maxHeartbeats 2400000 in
private lemma u7 : pN 3745020136040269 :=
  cert 6 [fp 2 2, fp 3, fp 109, fp 25643, fp 111654847 1 u6]

set_option maxHeartbeats 2400000 in
private lemma hm3 : pN 307204001759383266071 :=
  cert 7 [fp 2, fp 5, fp 13, fp 631, fp 3745020136040269 1 u7]

set_option maxHeartbeats 2400000 in
private lemma hx1 : pN 42431372745202963499 :=
  cert 2 [fp 2, fp 21215686372601481749 1 hm1]

set_option maxHeartbeats 2400000 in
private lemma hx2 : pN 42286951112343423623 :=
  cert 5 [fp 2, fp 21143475556171711811 1 hm2]

set_option maxHeartbeats 2400000 in
private lemma hx3 : pN 5529672031668898789279 :=
  cert 3 [fp 2, fp 3 2, fp 307204001759383266071 1 hm3]

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373497.main) := by
  intro h
  let a := 21098708022153807217
  let m := 21215686372601481749 * 21143475556171711811 * 307204001759383266071
  have e : a*m+1 = 293037611418802878 *
      (42431372745202963499 * 42286951112343423623 * 5529672031668898789279) := by norm_num [a,m]
  suffices pN (a*m+1) by
    rw [e] at this
    exact Nat.not_prime_mul (by decide) (by decide) this
  refine h a m (by unfold a; decide) (by dsimp [m]; norm_num) ?_ ?_
  · have hp := Nat.minFac_prime (n := m) (by dsimp [m]; norm_num)
    have hd := Nat.minFac_dvd m
    unfold m at hd hp ⊢
    rw [hp.dvd_mul, hp.dvd_mul, pdp hp hm1,
      pdp hp hm2, pdp hp hm3] at hd
    unfold a
    omega
  · rw [e]
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
    rw [totM (by decide), totM (by decide),
      totP hx1, totP hx2, totP hx3]
    exact ⟨72,by norm_num [m]⟩
