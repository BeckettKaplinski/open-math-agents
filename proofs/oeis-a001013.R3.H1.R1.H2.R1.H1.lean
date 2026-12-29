import OMAReductions.R_oeis_a001013_R3_H1_R1_H2_R1

-- Step oeis-a001013.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a001013.R3.H1.R1.H2.R1
-- Reduction credit: @walterreade (https://lefttosolve.com/r/156306) and @Andachten (PR #177167)
-- Statement credit: @Dugongue (OEIS A001013 / A034878)
-- Credit: @bdolan02

namespace A001013Proof

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def primes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def primesWin : List ℕ :=
  [293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
   397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private def targetList : List ℕ :=
  [72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
   50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
   2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
   85765680, 96049800, 153153000, 15178363200, 37822664880, 401392571580]

private lemma prime_le_24_mem {q : ℕ} (hq : q.Prime) (hle : q ≤ 24) : q ∈ primes23 := by
  interval_cases q <;> first | (simp [primes23]; done) | (exfalso; revert hq; norm_num; done)

private lemma prime_le_31_mem {q : ℕ} (hq : q.Prime) (hle : q ≤ 31) : q ∈ smallPrimes := by
  interval_cases q <;> first | (simp [smallPrimes]; done) | (exfalso; revert hq; norm_num; done)

private lemma smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp [smallPrimes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def isPrime25 (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 625) && primes23.all (fun d => n % d != 0)

private lemma isPrime25_sound {n : ℕ} (h : isPrime25 n = true) : n.Prime := by
  unfold isPrime25 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨h2, h625⟩, hdiv⟩
  by_contra hnp
  have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqsq := Nat.minFac_sq_le_self (by omega) hnp
  have hq24 : n.minFac ≤ 24 := by nlinarith
  have hmem : n.minFac ∈ primes23 := prime_le_24_mem hqp hq24
  exact hdiv n.minFac hmem (Nat.mod_eq_zero_of_dvd hqdvd)

private lemma primesWin_prime {p : ℕ} (hp : p ∈ primesWin) : p.Prime := by
  have hall : primesWin.all isPrime25 = true := by rfl
  exact isPrime25_sound (List.all_eq_true.mp hall p hp)

private lemma dvd_descFactorial_of_lt {k g i : ℕ} (hi : i < g) :
    (k - i) ∣ k.descFactorial g := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i = g
    · subst h; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private lemma not_dvd_descFactorial_of_forall {k g p : ℕ} (hp : p.Prime)
    (h : ∀ i < g, ¬ p ∣ (k - i)) : ¬ p ∣ k.descFactorial g := by
  induction g with
  | zero => simpa [Nat.descFactorial_zero] using hp.not_dvd_one
  | succ g ih =>
    rw [Nat.descFactorial_succ, hp.dvd_mul]
    rintro (h1 | h2)
    · exact h g (by omega) h1
    · exact ih (fun i hi => h i (by omega)) h2

private def stripOne (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % d = 0 then stripOne d fuel (n / d) else n

private lemma stripOne_dvd (d fuel n : ℕ) : stripOne d fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => exact dvd_refl n
  | succ fuel ih =>
    unfold stripOne
    split_ifs with h
    · exact dvd_trans (ih (n / d)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl n

private def stripList : List ℕ → ℕ → ℕ
  | [], n => n
  | d :: ds, n => stripList ds (stripOne d 10 n)

private lemma stripList_dvd (ds : List ℕ) (n : ℕ) : stripList ds n ∣ n := by
  induction ds generalizing n with
  | nil => exact dvd_refl n
  | cons d ds ih => exact dvd_trans (ih _) (stripOne_dvd d 10 n)

private def stripUpTo (p n : ℕ) : ℕ :=
  stripList (smallPrimes.filter (fun d => decide (d ≤ p))) n

private lemma stripUpTo_dvd (p n : ℕ) : stripUpTo p n ∣ n :=
  stripList_dvd _ n

private def allNotDiv (k p : ℕ) : ℕ → Bool
  | 0 => true
  | g + 1 => ((k - g) % p != 0) && allNotDiv k p g

private lemma allNotDiv_sound {k p g : ℕ} (h : allNotDiv k p g = true) :
    ∀ i < g, ¬ p ∣ (k - i) := by
  induction g with
  | zero => intro i hi; omega
  | succ g ih =>
    simp only [allNotDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro i hi
    by_cases heq : i = g
    · subst heq; exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 i (by omega)

private def hasFactorGt (p n : ℕ) : Bool :=
  let r := stripUpTo p n
  decide (1 < r) && smallPrimes.all (fun d => decide (p < d) || (r % d != 0))

private lemma hasFactorGt_sound {p n : ℕ} (hp31 : p ≤ 31) (h : hasFactorGt p n = true) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ n := by
  unfold hasFactorGt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  set r := stripUpTo p n
  have hqp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : r.minFac ∣ r := Nat.minFac_dvd r
  refine ⟨r.minFac, hqp, ?_, dvd_trans hqdvd (stripUpTo_dvd p n)⟩
  by_contra hle
  have hqle : r.minFac ≤ p := by omega
  have hmem : r.minFac ∈ smallPrimes := prime_le_31_mem hqp (le_trans hqle hp31)
  rcases h.2 r.minFac hmem with hgt | hndiv
  · omega
  · exact hndiv (Nat.mod_eq_zero_of_dvd hqdvd)

private def existsFactorGt (k p : ℕ) : ℕ → Bool
  | 0 => false
  | g + 1 => hasFactorGt p (k - g) || existsFactorGt k p g

private lemma existsFactorGt_sound {k p g : ℕ} (hp31 : p ≤ 31)
    (h : existsFactorGt k p g = true) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ k.descFactorial g := by
  induction g with
  | zero => simp [existsFactorGt] at h
  | succ g ih =>
    simp only [existsFactorGt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨q, hqp, hlt, hdvd⟩ := hasFactorGt_sound hp31 h1
      exact ⟨q, hqp, hlt, dvd_trans hdvd (dvd_descFactorial_of_lt (by omega))⟩
    · obtain ⟨q, hqp, hlt, hdvd⟩ := ih h2
      rw [Nat.descFactorial_succ]
      exact ⟨q, hqp, hlt, dvd_mul_of_dvd_right hdvd _⟩

private def isGoodPair (k g : ℕ) : Bool :=
  (k == 352 && g == 3) || (k == 385 && g == 2) ||
  (k == 441 && g == 2) || (k == 442 && g == 3) || (k == 540 && g == 2)

private lemma isGoodPair_sound {k g : ℕ} (h : isGoodPair k g = true) :
    k.descFactorial g ∈ targetList := by
  unfold isGoodPair at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
    decide

private def checkKG (k g : ℕ) : Bool :=
  isGoodPair k g ||
    smallPrimes.any (fun p => allNotDiv k p g && existsFactorGt k p g)

private lemma checkKG_sound {k g : ℕ} (h : checkKG k g = true)
    (hA : ∃ A : ℕ, ∀ p : ℕ, p.Prime → (p ∣ k.descFactorial g ↔ p ≤ A)) :
    k.descFactorial g ∈ targetList := by
  unfold checkKG at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with hgood | ⟨p, hp_mem, hnotdiv, hex⟩
  · exact isGoodPair_sound hgood
  · exfalso
    have hpp : p.Prime := smallPrimes_prime hp_mem
    have hp31 : p ≤ 31 := by
      have hall : smallPrimes.all (fun d => decide (d ≤ 31)) = true := by rfl
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
    obtain ⟨q, hqp, hpq, hqdvd⟩ := existsFactorGt_sound hp31 hex
    obtain ⟨A, hA⟩ := hA
    have hqA : q ≤ A := (hA q hqp).mp hqdvd
    have hpdvd : p ∣ k.descFactorial g := (hA p hpp).mpr (by omega)
    exact not_dvd_descFactorial_of_forall hpp (allNotDiv_sound hnotdiv) hpdvd

private def checkAllG (k : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | g + 2 => checkKG k (g + 2) && checkAllG k (g + 1)

private lemma checkAllG_sound {k gmax g : ℕ} (h : checkAllG k gmax = true)
    (hg2 : 2 ≤ g) (hgle : g ≤ gmax) : checkKG k g = true := by
  induction gmax with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [checkAllG, Bool.and_eq_true] at h
      by_cases heq : g = m + 2
      · subst heq; exact h.1
      · exact ih h.2 (by omega)

private def prevPrime (k : ℕ) : ℕ :=
  primesWin.foldl (fun acc p => if p ≤ k then p else acc) 0

private def checkK (k : ℕ) : Bool :=
  let p := prevPrime k
  decide (p ∈ primesWin) && decide (p ≤ k) && checkAllG k (k - p)

private def checkRangeK (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkK (lo + n) && checkRangeK lo n

private lemma checkRangeK_sound {lo n k : ℕ} (h : checkRangeK lo n = true)
    (hlo : lo ≤ k) (hhi : k < lo + n) : checkK k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRangeK, Bool.and_eq_true] at h
    by_cases heq : k = lo + n
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

private lemma check_301_350 : checkRangeK 301 50 = true := by rfl
private lemma check_351_400 : checkRangeK 351 50 = true := by rfl
private lemma check_401_450 : checkRangeK 401 50 = true := by rfl
private lemma check_451_500 : checkRangeK 451 50 = true := by rfl
private lemma check_501_550 : checkRangeK 501 50 = true := by rfl
private lemma check_551_600 : checkRangeK 551 50 = true := by rfl

end A001013Proof

open A001013Proof in
theorem OMA.solution : OMA.R_oeis_a001013_R3_H1_R1_H2_R1.H1 := by
  intro k g hklo hkhi hg2 hgmax hno_prime hA _
  have hchk : checkK k = true := by
    by_cases h1 : k ≤ 350
    · exact checkRangeK_sound check_301_350 (by omega) (by omega)
    · by_cases h2 : k ≤ 400
      · exact checkRangeK_sound check_351_400 (by omega) (by omega)
      · by_cases h3 : k ≤ 450
        · exact checkRangeK_sound check_401_450 (by omega) (by omega)
        · by_cases h4 : k ≤ 500
          · exact checkRangeK_sound check_451_500 (by omega) (by omega)
          · by_cases h5 : k ≤ 550
            · exact checkRangeK_sound check_501_550 (by omega) (by omega)
            · exact checkRangeK_sound check_551_600 (by omega) (by omega)
  unfold checkK at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hpmem, hple⟩, hallg⟩
  have hpp : (prevPrime k).Prime := primesWin_prime hpmem
  have hg_bound : g ≤ k - prevPrime k := by
    by_contra hgt
    exact hno_prime (prevPrime k) (by omega) hple hpp
  exact checkKG_sound (checkAllG_sound hallg hg2 hg_bound) hA
