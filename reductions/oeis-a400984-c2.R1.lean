import OMAStatements.S_oeis_a400984_c2

-- Reduction oeis-a400984-c2.R1 of A400984: Numbers k > 1 whose trajectory under the Collatz map A014682 contains k+1.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a400984_c2_R1

open OMA.S_oeis_a400984_c2

private lemma oddCount_step (k j : ℕ) :
    (∑ i ∈ Finset.range (j+1), (T^[i] k) % 2) =
      (∑ i ∈ Finset.range j, (T^[i] (T k)) % 2) + k % 2 := by
  rw [Finset.sum_range_succ']
  simp [Function.iterate_succ_apply]

private lemma shift_loss (q : ℕ) : 2 * 2 ^ q ≤ 3 ^ q + 1 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have h : 0 < 3 ^ q := by positivity
    rw [pow_succ, pow_succ]
    omega

-- The loss in the shifted input is at most a power of two dividing k+1.
private lemma shift_bound (k j : ℕ) :
    let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
    ∃ r ≤ q, 2 ^ r ∣ k+1 ∧ 3 ^ q * (k+1) ≤ 2 ^ j * (T^[j] k) + 2 ^ r := by
  induction j generalizing k with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ j ih =>
    dsimp only
    rw [oddCount_step, Function.iterate_succ_apply, pow_succ]
    let q := ∑ i ∈ Finset.range j, (T^[i] (T k)) % 2
    obtain ⟨r, hr, hd, he⟩ := ih (T k)
    change r ≤ q at hr
    change 3 ^ q * (T k+1) ≤ _ at he
    by_cases h : k % 2 = 0
    · rw [h, Nat.add_zero]
      refine ⟨0, Nat.zero_le _, by simp, ?_⟩
      have hT : 2 * T k = k := by simp only [T, if_pos h]; omega
      have hq : 2 * 2 ^ r ≤ 3 ^ q + 1 :=
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) hr)).trans (shift_loss q)
      change 3 ^ q * (k + 1) ≤ _
      rw [pow_zero]
      nlinarith only [he, hq, congrArg (fun a => 3 ^ q * a) hT]
    · have hT : 2 * (T k+1) = 3 * (k+1) := by simp only [T, if_neg h]; omega
      rw [show k % 2 = 1 by omega, pow_succ]
      refine ⟨r+1, Nat.succ_le_succ hr, ?_, ?_⟩
      · apply (Nat.Coprime.pow_left (r+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
        rw [← hT, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
      · change 3 ^ q * 3 * (k + 1) ≤ _
        rw [pow_succ]
        nlinarith only [he, congrArg (fun a => 3 ^ q * a) hT]

private lemma four_dvd_of_dvd_two_pow {n j : ℕ} (hn : 2 < n) (hd : n ∣ 2 ^ j) :
    4 ∣ n := by
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  subst n
  have h : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> norm_num at hn
  exact pow_dvd_pow 2 h

private lemma gap_one {q j : ℕ} (he : 3 ^ q = 2 ^ j + 1) : q ≤ 2 := by
  by_contra! hq
  have h27 : 27 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ q by omega)
  have hj : 3 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at he <;> omega
  have h8 : 8 ∣ 2 ^ j := pow_dvd_pow 2 hj
  have hmod : 3 ^ (2 * (q / 2)) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have heven : q = 2 * (q / 2) := by
    by_contra hn
    have hx : 3 ^ q % 8 = 3 := by
      rw [show q = 2 * (q / 2) + 1 by omega, pow_succ, Nat.mul_mod, hmod]
    omega
  let x := 3 ^ (q / 2)
  have hx : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ q/2 by omega)
  have hsq : x ^ 2 = 2 ^ j + 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm (q/2) 2, ← heven, he]
  have hprod : (x-1)*(x+1) = 2^j := by
    have hp : x-1+1 = x := by omega
    nlinarith [congrArg (fun a => a * (x+1)) hp]
  have h₁ := four_dvd_of_dvd_two_pow (n:=x-1) (j:=j) (by omega) ⟨x+1,hprod.symm⟩
  have h₂ := four_dvd_of_dvd_two_pow (n:=x+1) (j:=j) (by omega)
    ⟨x-1, by rw [mul_comm, hprod]⟩
  omega

-- Elementary proof of the large-start implication of Rozier and Terracol,
-- Paradoxical behavior in Collatz sequences, Appendix B, Lemma B.2.
private lemma contracts {k j : ℕ} (hk : 3 < k) (hit : T^[j] k = k+1) :
    3 ^ (∑ i ∈ Finset.range j, (T^[i] k) % 2) < 2 ^ j := by
  have hj : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at hit
  let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
  obtain ⟨r, hr, hd, h⟩ := shift_bound k j
  change r ≤ q at hr
  rw [hit] at h
  change 3 ^ q * (k+1) ≤ _ at h
  have hl := Nat.le_of_dvd (by omega : 0 < k+1) hd
  have hne : 3 ^ q ≠ 2 ^ j := by
    have hodd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=q))
    have hd2 : 2 ∣ 2 ^ j := dvd_pow_self 2 hj.ne'
    omega
  change 3 ^ q < 2 ^ j
  by_contra! hn
  have hg : 3 ^ q = 2 ^ j + 1 := by
    by_contra hh
    have hbig := Nat.mul_le_mul_right (k+1) (show 2^j + 2 ≤ 3^q by omega)
    nlinarith only [hbig, hl, h, hk]
  have hr4 : 2 ^ r ≤ 4 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hr.trans (gap_one hg))
  rw [hg] at h
  nlinarith only [h, hr4, hk]

-- A one-sided relative loss bound with no division or logarithms.
private lemma orbit_bound (k j m : ℕ)
    (hm : ∀ i < j, m ≤ T^[i] k) :
    let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
    3*m*2^j*T^[j] k ≤ 3*m*3^q*k + q*2^j*T^[j] k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := ih (fun i hi => hm i (by omega))
    dsimp only at hp ⊢
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ]
    let x := T^[j] k
    let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
    change 3*m*2^j*x ≤ 3*m*3^q*k + q*2^j*x at hp
    change 3*m*(2^j*2)*T x ≤ 3*m*3^(q+x%2)*k + (q+x%2)*(2^j*2)*T x
    have hx : m ≤ x := hm j (by omega)
    by_cases he : x % 2 = 0
    · have ht : 2 * T x = x := by simp only [T, if_pos he]; omega
      rw [he, Nat.add_zero]
      nlinarith only [congrArg (fun a => 3*m*2^j*a) ht, congrArg (fun a => q*2^j*a) ht, hp]
    · have ht : 2 * T x = 3*x+1 := by simp only [T, if_neg he]; omega
      rw [show x % 2 = 1 by omega, pow_succ]
      have ha := Nat.mul_le_mul_right (2^j) hx
      have hb : 0 ≤ q * 2^j := Nat.zero_le _
      have hc : 0 ≤ 2^j := Nat.zero_le _
      have hd := congrArg (fun a => 3*m*2^j*a) ht
      have hf := congrArg (fun a => (q+1)*2^j*a) ht
      nlinarith only [ha, hb, hc, hd, hf, hp]

private lemma min_gap {k j m : ℕ} (hk : 3 < k) (hit : T^[j] k = k+1)
    (hm : ∀ i < j, m ≤ T^[i] k) (pos : 0 < m) :
    let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
    3*m*(2^j-3^q) < q*2^j := by
  let q := ∑ i ∈ Finset.range j, (T^[i] k) % 2
  have hq : 3^q < 2^j := contracts hk hit
  have hb := orbit_bound k j m hm
  dsimp only at hb ⊢
  rw [hit] at hb
  change 3*m*2^j*(k+1) ≤ 3*m*3^q*k + q*2^j*(k+1) at hb
  change 3*m*(2^j-3^q) < q*2^j
  apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ k+1)
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
  have he := Nat.mul_le_mul_left (3*m) hq.le
  have hf : 0 < 3*m*3^q := by positivity
  have hd := Nat.mul_le_mul_right (k+1) he
  have hg : 3*m*2^j*(k+1) < 3*m*3^q*(k+1) + q*2^j*(k+1) := by
    nlinarith only [hb, hf]
  omega

private lemma orbit_scale (k i : ℕ) :
    k ≤ 2^i * T^[i] k ∧ T^[i] k ≤ 2^i * k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have step (x : ℕ) : x ≤ 2*T x ∧ T x ≤ 2*x := by
      unfold T
      split <;> omega
    obtain ⟨h₁,h₂⟩ := step (T^[i] k)
    constructor
    · rw [mul_assoc]
      exact ih.1.trans (Nat.mul_le_mul_left _ h₁)
    · exact h₂.trans (by rw [mul_comm (2^i) 2, mul_assoc]; exact Nat.mul_le_mul_left _ ih.2)

private lemma least_distinct {k j : ℕ} (hit : T^[j] k = k+1)
    (first : ∀ i < j, T^[i] k ≠ k+1) :
    ∀ a b, a < b → b ≤ j → T^[a] k ≠ T^[b] k := by
  intro a b hab hbj he
  apply first (j-b+a) (by omega)
  rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hbj, hit]

private lemma minimum_input {k j : ℕ} (hk : 3 < k) (hit : T^[j] k = k+1) :
    ∃ t < j, (T^[t] k) % 2 = 1 ∧ (∀ i ≤ j, T^[t] k ≤ T^[i] k) := by
  let s := (Finset.range (j+1)).image (fun i => T^[i] k)
  have has (i : ℕ) (hi : i ≤ j) : T^[i] k ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hs : s.Nonempty := ⟨_, has 0 (by omega)⟩
  obtain ⟨t,ht,hm⟩ := Finset.mem_image.mp (s.min'_mem hs)
  have hlow : ∀ i ≤ j, T^[t] k ≤ T^[i] k := by
    intro i hi
    rw [show T^[t] k = s.min' hs from hm]
    exact s.min'_le _ (has i hi)
  have hmin : T^[t] k ≤ k := hlow 0 (by omega)
  have htj : t < j := by
    have h := Finset.mem_range.mp ht
    have hne : t ≠ j := by intro h; subst t; omega
    omega
  refine ⟨t, htj, ?_, hlow⟩
  have hle := hlow (t+1) htj
  rw [Function.iterate_succ_apply', T] at hle
  have hpos : T^[t] k ≠ 0 := by
    intro hz
    have h := (orbit_scale k t).1
    rw [hz, mul_zero] at h
    omega
  split at hle <;> omega

-- Check every input up to the first strict crossing below the threshold.
private lemma until_below (m : ℕ) (ok : ℕ → Bool) (fuel x : ℕ)
    (safe : Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ f y => if y < m then true else ok y && f (T y)) fuel x = true)
    (r : ℕ) (hs : ∀ i ≤ r, m ≤ T^[i] x) : ok (T^[r] x) = true := by
  induction fuel generalizing x r with
  | zero => contradiction
  | succ n ih =>
    have hx : m ≤ x := hs 0 (Nat.zero_le _)
    simp only [if_neg (not_lt.mpr hx), Bool.and_eq_true] at safe
    cases r with
    | zero => exact safe.1
    | succ r =>
      rw [Function.iterate_succ_apply]
      apply ih _ safe.2
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hs _ (by omega)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private lemma small_minimum (m s t k : ℕ) (lo : 3 ≤ m) (hi : m ≤ 1205) (odd : m % 2 = 1)
    (up : T^[s] m = k+1) (down : T^[t] k = m)
    (hu : ∀ i ≤ s, m ≤ T^[i] m) (hd : ∀ i ≤ t, m ≤ T^[i] k) :
    k ∈ [3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643] := by
  let known : List ℕ := [3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643]
  let walk := fun (a : ℕ) (ok : ℕ → Bool) (n : ℕ) (x : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ f y => if y < a then true else ok y && f (T y)) n x
  let test := fun (a : ℕ) (z : ℕ) =>
    walk a (fun y => decide (y ≠ a)) 118 (z-1) || known.contains (z-1)
  have cert : (List.range 602).all (fun i =>
      let a := 2*i+3
      walk a (test a) 82 a) = true := by
    unfold test walk known
    decide +kernel
  have h := List.all_eq_true.mp cert ((m-3)/2) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show 2*((m-3)/2)+3 = m by omega] at h
  have htest := until_below m (test m) 82 m h s hu
  rw [up] at htest
  simp only [test, Nat.add_sub_cancel, Bool.or_eq_true] at htest
  rcases htest with hno | hyes
  · have hne := until_below m (fun y => decide (y ≠ m)) 118 k hno t hd
    simp [down] at hne
  · exact List.contains_iff_mem.mp hyes

private lemma count_le (k j : ℕ) : (∑ i ∈ Finset.range j, (T^[i] k) % 2) ≤ j := by
  simpa using Finset.sum_le_card_nsmul (Finset.range j)
    (fun i => (T^[i] k) % 2) 1 (fun _ _ => by omega)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private lemma short_window {q j m : ℕ} (hj : j ≤ 148) (hq : q ≤ j)
    (low : 3^q < 2^j) (gap : 3*m*(2^j-3^q) < q*2^j) : m ≤ 1205 := by
  have cert : (List.range 149).all (fun i => (List.range (i+1)).all fun p =>
      decide (3^p < 2^i → p*2^i ≤ 3*1206*(2^i-3^p))) = true := by
    decide +kernel
  have atj := List.all_eq_true.mp cert j (List.mem_range.mpr (by omega))
  have atq := List.all_eq_true.mp atj q (List.mem_range.mpr (by omega))
  have h := of_decide_eq_true atq low
  by_contra! hm
  have he := Nat.mul_le_mul_right (2^j-3^q) (show 3*1206 ≤ 3*m by omega)
  exact (not_lt_of_ge (h.trans he)) gap

private lemma min_gt_two {m s k : ℕ} (hk : 3 < k) (up : T^[s] m = k+1) : 2 < m := by
  have hc (n : ℕ) (hn : n ≤ 2) (i : ℕ) : T^[i] n ≤ 2 := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply', T]
      split <;> omega
  by_contra! h
  have he := hc m h s
  omega

-- Split a hit at an odd minimum. The second arc runs from m to k+1.
-- A bounded minimum can be tested without an a priori bound on the length.
private lemma pivot {k j : ℕ} (hk : 3 < k) (hit : T^[j] k = k+1) :
    ∃ m s t : ℕ, 2 < m ∧ m % 2 = 1 ∧ 0 < s ∧ s + t = j ∧
      T^[s] m = k+1 ∧ T^[t] k = m ∧
      (∀ i ≤ s, m ≤ T^[i] m) ∧ (∀ i ≤ t, m ≤ T^[i] k) ∧
      (∀ i ≤ j, m ≤ T^[i] k) ∧
      3*m*(2^j-3^(∑ i ∈ Finset.range j, (T^[i] k) % 2)) <
        (∑ i ∈ Finset.range j, (T^[i] k) % 2)*2^j := by
  obtain ⟨t, ht, ho, hm⟩ := minimum_input hk hit
  have hu : T^[j-t] (T^[t] k) = k+1 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht.le, hit]
  have hpos := min_gt_two hk hu
  refine ⟨T^[t] k, j-t, t, hpos, ho, by omega, by omega, hu, rfl, ?_, ?_, hm, ?_⟩
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact hm _ (by omega)
  · exact fun i hi => hm i (by omega)
  · exact min_gap hk hit (fun i hi => hm i hi.le) (by omega)

private lemma short_hits {k j : ℕ} (hk : 3 < k) (hit : T^[j] k = k+1)
    (hj : j ≤ 148) : k ∈ [3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643] := by
  obtain ⟨m,s,t,hm,ho,_,_,up,down,hu,hd,_,gap⟩ := pivot hk hit
  exact small_minimum m s t k hm
    (short_window hj (count_le k j) (contracts hk hit) gap) ho up down hu hd

-- This finite window already realizes every listed start.
set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private lemma window_exact (k : ℕ) :
    (1 < k ∧ ∃ j ≤ 148, T^[j] k = k+1) ↔ k ∈ [3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643] := by
  constructor
  · rintro ⟨hk, j, hj, hit⟩
    rcases lt_or_ge 3 k with h | h
    · exact short_hits h hit hj
    · have h3 : k ≠ 2 := by
        intro he
        subst k
        have hc : ∀ i : ℕ, T^[i] 2 ≤ 2 := by
          intro i
          induction i with
          | zero => simp
          | succ i ih =>
            rw [Function.iterate_succ_apply', T]
            split <;> omega
        have := hc j
        omega
      rw [show k = 3 by omega]
      exact List.mem_cons_self
  · intro h
    have hcert : ([3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643] : List ℕ).all
        (fun x => decide (1 < x) && (List.range 149).any
          (fun j => decide (T^[j] x = x+1))) = true := by decide +kernel
    obtain ⟨hk, hh⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcert k h)
    obtain ⟨i, hi, he⟩ := List.any_eq_true.mp hh
    exact ⟨of_decide_eq_true hk, i, by have := List.mem_range.mp hi; omega, of_decide_eq_true he⟩

-- The minimum bound and power separation put m strictly below j^15.
private lemma poly_min {j q m : ℕ} (hq : q ≤ j)
    (hg : 3*m*(2^j-3^q) < q*2^j)
    (hs : 2^j ≤ j^14 * (2^j-3^q)) : m < j^15 := by
  have e := hg.trans_le (Nat.mul_le_mul hq hs)
  rw [← mul_assoc, ← pow_succ'] at e
  have ht : 3*m < j^15 := lt_of_mul_lt_mul_right e (Nat.zero_le _)
  omega

private lemma scale_est (b : ℕ) (hb : 4096 ≤ b) :
    2*(128*(b+1)^4) ≤ 3*2^b ∧ (128*(b+1)^4 + 2^(b/16) + 2)^15 ≤ 2^b := by
  have hp (n : ℕ) (h : 256 ≤ n) : 128*(16*(n+1))^4+2 ≤ 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right 2 ih)
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      gcongr <;> omega
  have h₀ : 128*(b+1)^4+2 ≤ 2^(b/16) := by
    apply le_trans _ (hp (b/16) (by omega))
    gcongr
    omega
  have h₁ : 128*(b+1)^4 + 2^(b/16) + 2 ≤ 2^(b/16+1) := by rw [pow_succ 2 (b/16)]; omega
  constructor
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b/16 ≤ b by omega)
    omega
  · apply (Nat.pow_le_pow_left h₁ 15).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

-- A segment confined for 128d steps must have more than 80d odd inputs.
-- Otherwise its total growth, even from the top of the interval, is too small.
private lemma many_odds (b x : ℕ) (hb : 4096 ≤ b)
    (stay : ∀ i ≤ 128*(b+1)^4, T^[i] x ∈ Finset.Ioc (2^b) (2^((b+1)^4))) :
    80*(b+1)^4 < ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2 := by
  let q := ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2
  let y := T^[128*(b+1)^4] x
  have hq : q ≤ 128*(b+1)^4 := count_le _ _
  have hx : x ≤ 2^((b+1)^4) := (Finset.mem_Ioc.mp (stay 0 (by omega))).2
  have hy : 2^b < y := (Finset.mem_Ioc.mp (stay _ le_rfl)).1
  have he := orbit_bound x (128*(b+1)^4) (2^b) (fun i hi =>
    (Finset.mem_Ioc.mp (stay i hi.le)).1.le)
  change 3*2^b*2^(128*(b+1)^4)*y ≤ 3*2^b*3^q*x + q*2^(128*(b+1)^4)*y at he
  have hhalf : 2*q ≤ 3*2^b := (Nat.mul_le_mul_left 2 hq).trans (scale_est b hb).1
  have hslow : 2^(128*(b+1)^4)*y ≤ 3^q*(x*2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*2^b)
    nlinarith only [he, Nat.mul_le_mul_right (2^(128*(b+1)^4)*y) hhalf]
  by_contra! hn
  change q ≤ 80*(b+1)^4 at hn
  have hpow := Nat.pow_le_pow_left (by decide : 3^80 * 2 ≤ (2:ℕ)^128) ((b+1)^4)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hx2 : x*2 ≤ 2^((b+1)^4)*2^b :=
    Nat.mul_le_mul hx (Nat.le_self_pow (by omega : b ≠ 0) _)
  have hcon : 2^(128*(b+1)^4)*2^b < 2^(128*(b+1)^4)*2^b := calc
    _ < 2^(128*(b+1)^4)*y := Nat.mul_lt_mul_of_pos_left hy (by positivity)
    _ ≤ 3^q*(x*2) := hslow
    _ ≤ 3^(80*(b+1)^4)*(2^((b+1)^4)*2^b) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn) hx2
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hpow
  exact lt_irrefl _ hcon

-- Every full window supplies a different starting point in the filtered set.
private lemma stay_time {b : ℕ} (hb : 4096 ≤ b)
    (crowd : let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    (I.filter (fun x => (∀ i ∈ Finset.range (128*(b+1)^4+1), T^[i] x ∈ I) ∧
      80*(b+1)^4 < ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2)).card ≤ 2^(b/16))
    {x n : ℕ} (hd : ∀ i j, i < j → j ≤ n → T^[i] x ≠ T^[j] x)
    (h : ∀ i ≤ n, T^[i] x ∈ Finset.Ioc (2^b) (2^((b+1)^4))) :
    n ≤ 128*(b+1)^4 + 2^(b/16) := by
  let R := 128*(b+1)^4
  let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
  let A := I.filter (fun y => (∀ i ∈ Finset.range (R+1), T^[i] y ∈ I) ∧
      80*(b+1)^4 < ∑ i ∈ Finset.range R, (T^[i] y) % 2)
  change A.card ≤ 2^(b/16) at crowd
  have hcard : (Finset.range (n-R)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun i => T^[i] x)
    · intro i hi
      have hil := Finset.mem_range.mp hi
      have stay : ∀ l ≤ R, T^[l] (T^[i] x) ∈ I := by
        intro l hl
        rw [← Function.iterate_add_apply]
        exact h _ (by omega)
      exact Finset.mem_filter.mpr ⟨h i (by omega),
        (fun l hl => stay l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))), many_odds b _ hb stay⟩
    · intro i hi j hj he
      have hil := Finset.mem_range.mp hi
      have hjl := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with he'|he'|he'
      · exact (hd i j he' (by omega) he).elim
      · exact he'
      · exact (hd j i he' (by omega) he.symm).elim
  rw [Finset.card_range] at hcard
  change n ≤ R + 2^(b/16)
  omega

private lemma clip {x n : ℕ}
    (hd : ∀ i j, i < j → j ≤ n → T^[i] x ≠ T^[j] x)
    {a l : ℕ} (hl : l + a ≤ n) :
    ∀ i j, i < j → j ≤ l → T^[i] (T^[a] x) ≠ T^[j] (T^[a] x) := by
  intro i j hij hj
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact hd _ _ (by omega) (by omega)

private lemma high_above {b : ℕ} (hb : 4096 ≤ b) : 2^b + 1 < (2:ℕ)^(b^2) := by
  have h : b+2 ≤ b^2 := by nlinarith
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add] at h₁
  have h₂ : 0 < 2^b := by positivity
  omega

-- Cut at the last low value on the way up and the first low value on the way down.
private lemma no_cross {b : ℕ} (hb : 4096 ≤ b)
    (crowd : let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    (I.filter (fun x => (∀ i ∈ Finset.range (128*(b+1)^4+1), T^[i] x ∈ I) ∧
      80*(b+1)^4 < ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2)).card ≤ 2^(b/16))
    (exc : let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    let L := 128*(b+1)^4 + 2^(b/16) + 2
    ∀ u v r t : ℕ, u ≤ 2^b → 0 < r → r ≤ L → 0 < t → t ≤ L →
      (∀ i, 0 < i → i ≤ r → T^[i] u ∈ I) →
      (∀ i < t, T^[i] v ∈ I) → T^[t] v ≤ 2^b →
      v ≤ T^[r] u → T^[r] u ≤ v+1 → 2^(b^2) ≤ T^[r] u → 2^((b+1)^2) ≤ T^[r] u)
    {x y n w : ℕ} (lo : x ≤ 2^b) (endlo : T^[w] y ≤ 2^b)
    (dx : ∀ i j, i < j → j ≤ n → T^[i] x ≠ T^[j] x)
    (dy : ∀ i j, i < j → j ≤ w → T^[i] y ≠ T^[j] y)
    (ux : ∀ i ≤ n, T^[i] x ≤ 2^((b+1)^4))
    (uy : ∀ i ≤ w, T^[i] y ≤ 2^((b+1)^4))
    (h₁ : y ≤ T^[n] x) (h₂ : T^[n] x ≤ y+1)
    (h₃ : 2^(b^2) ≤ T^[n] x) (h₄ : T^[n] x < 2^((b+1)^2)) : False := by
  let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
  let a := Nat.findGreatest (fun i => T^[i] x ≤ 2^b) n
  have ha : a ≤ n := Nat.findGreatest_le _
  have hlow : T^[a] x ≤ 2^b :=
    Nat.findGreatest_spec (P := fun i => T^[i] x ≤ 2^b) (Nat.zero_le _) lo
  have hhi := high_above hb
  have han : a < n := by
    by_contra! h
    rw [show a = n by omega] at hlow
    omega
  let r := n-a
  have hr : 0 < r := Nat.sub_pos_of_lt han
  have hu : ∀ i, 0 < i → i ≤ r → T^[i] (T^[a] x) ∈ I := by
    intro i ip il
    rw [← Function.iterate_add_apply]
    have hi : i + a ≤ n := by omega
    have hh : ¬ T^[i+a] x ≤ 2^b :=
      Nat.findGreatest_is_greatest (P := fun l => T^[l] x ≤ 2^b)
        (show a < i+a by omega) hi
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hh, ux _ hi⟩
  have hex : ∃ i, T^[i] y ≤ 2^b := ⟨w, endlo⟩
  let t := Nat.find hex
  have ht : t ≤ w := Nat.find_min' hex endlo
  have hty : T^[t] y ≤ 2^b := Nat.find_spec hex
  have htp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, Function.iterate_zero_apply] at hty
    omega
  have hv : ∀ i < t, T^[i] y ∈ I := by
    intro i hi
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (Nat.find_min hex hi), uy _ (by omega)⟩
  have hru : r-1 ≤ 128*(b+1)^4 + 2^(b/16) := by
    apply stay_time hb crowd (x := T^[a+1] x) (clip dx (by omega))
    intro i hi
    have hh := hu (i+1) (by omega) (by omega)
    rw [← Function.iterate_add_apply] at hh ⊢
    rwa [show i+(a+1) = i+1+a by omega]
  have htv : t-1 ≤ 128*(b+1)^4 + 2^(b/16) := by
    exact stay_time hb crowd (x := y)
      (fun i j hij hj => dy i j hij (by omega)) (fun i hi => hv i (by omega))
  have he : T^[r] (T^[a] x) = T^[n] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha]
  have h := exc (T^[a] x) y r t hlow hr (by omega) htp (by omega) hu hv hty
  rw [he] at h
  exact (not_lt_of_ge (h h₁ h₂ h₃)) h₄

private lemma band_for {x a : ℕ} (hx : 2^(a^2) ≤ x) :
    ∃ b ≥ a, 2^(b^2) ≤ x ∧ x < 2^((b+1)^2) := by
  have he : ∃ b : ℕ, x < 2^((b+1)^2) :=
    ⟨x, Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (show x ≤ (x+1)^2 by nlinarith))⟩
  let b := Nat.find he
  have hb : x < 2^((b+1)^2) := Nat.find_spec he
  have ha : a ≤ b := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left (show b+1 ≤ a by omega) 2)
    omega
  refine ⟨b,ha,?_,hb⟩
  by_cases hz : b = 0
  · rw [hz]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left (Nat.zero_le a) 2)).trans hx
  · have h : ¬ x < 2^((b-1+1)^2) := Nat.find_min he (show b-1 < b by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
    exact le_of_not_gt h

private lemma orbit_peak (k j : ℕ) :
    ∃ p ≤ j, ∀ i ≤ j, T^[i] k ≤ T^[p] k := by
  let s := (Finset.range (j+1)).image (fun i => T^[i] k)
  have has (i : ℕ) (hi : i ≤ j) : T^[i] k ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hs : s.Nonempty := ⟨_, has 0 (by omega)⟩
  obtain ⟨p,hp,hm⟩ := Finset.mem_image.mp (s.max'_mem hs)
  refine ⟨p, Nat.le_of_lt_succ (Finset.mem_range.mp hp), fun i hi => ?_⟩
  rw [show T^[p] k = s.max' hs from hm]
  exact s.le_max' _ (has i hi)

-- If the minimum lies above the lower cutoff, use the duration bound.
-- If the maximum escapes the upper cutoff, recenter the interval at the maximum.
private lemma tail {B : ℕ} (hB : 4096 ≤ B)
    (hc : ∀ b : ℕ, B ≤ b → let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    (I.filter (fun x => (∀ i ∈ Finset.range (128*(b+1)^4+1), T^[i] x ∈ I) ∧
      80*(b+1)^4 < ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2)).card ≤ 2^(b/16))
    (he : ∀ b : ℕ, B ≤ b → let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    let L := 128*(b+1)^4 + 2^(b/16) + 2
    ∀ u v r t : ℕ, u ≤ 2^b → 0 < r → r ≤ L → 0 < t → t ≤ L →
      (∀ i, 0 < i → i ≤ r → T^[i] u ∈ I) →
      (∀ i < t, T^[i] v ∈ I) → T^[t] v ≤ 2^b →
      v ≤ T^[r] u → T^[r] u ≤ v+1 → 2^(b^2) ≤ T^[r] u → 2^((b+1)^2) ≤ T^[r] u)
    {k j : ℕ} (hit : T^[j] k = k+1)
    (hd : ∀ i l, i < l → l ≤ j → T^[i] k ≠ T^[l] k)
    {m s t : ℕ} (hst : s+t = j) (up : T^[s] m = k+1)
    (down : T^[t] k = m) (hmin : ∀ i ≤ j, m ≤ T^[i] k)
    (hp : m < j^15) : k+1 < 2^(B^2) := by
  by_contra! hk
  obtain ⟨b,hb,hl,hu⟩ := band_for hk
  obtain ⟨p, hpj, hmax⟩ := orbit_peak k j
  have hb' := hB.trans hb
  by_cases hbig : 2^((b+1)^4) ≤ T^[p] k
  · rw [show (b+1)^4 = ((b+1)^2)^2 by ring] at hbig
    obtain ⟨c,hc',hcl,hcu⟩ := band_for hbig
    have hbc : b ≤ c := (Nat.le_succ b).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) (b+1)).trans hc')
    have hlow : k+1 ≤ 2^c := hu.le.trans (Nat.pow_le_pow_right (by decide) hc')
    have bound : ∀ i ≤ j, T^[i] k ≤ 2^((c+1)^4) := by
      intro i hi
      exact ((hmax i hi).trans hcu.le).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
    have hret : T^[j-p] (T^[p] k) = k+1 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hpj, hit]
    apply no_cross (hb'.trans hbc) (hc c (hb.trans hbc)) (he c (hb.trans hbc))
      (x:=k) (n:=p) (y:=T^[p] k) (w:=j-p) (by omega) (by omega)
      (fun i l hil hlp => hd i l hil (hlp.trans hpj)) (clip hd (by omega))
      (fun i hi => bound i (hi.trans hpj)) _ le_rfl (Nat.le_succ _) hcl hcu
    intro i hi
    rw [← Function.iterate_add_apply]
    exact bound _ (by omega)
  · have bound : ∀ i ≤ j, T^[i] k ≤ 2^((b+1)^4) :=
      fun i hi => (hmax i hi).trans (le_of_not_ge hbig)
    by_cases hlow : m ≤ 2^b
    · subst m
      apply no_cross hb' (hc b hb) (he b hb) (x:=T^[t] k) (n:=s) (y:=k) (w:=t)
        hlow hlow (clip hd hst.le) (fun i l hil hlt => hd i l hil (by omega))
        _ (fun i hi => bound i (by omega)) (by omega) up.le (by omega) (by omega)
      intro i hi
      rw [← Function.iterate_add_apply]
      exact bound _ (by omega)
    · have hdur := stay_time hb' (hc b hb) hd
        (fun i hi => Finset.mem_Ioc.mpr ⟨(lt_of_not_ge hlow).trans_le (hmin i hi), bound i hi⟩)
      have hlen : j ≤ 128*(b+1)^4 + 2^(b/16) + 2 := by omega
      have hm := (Nat.pow_le_pow_left hlen 15).trans (scale_est b hb').2
      omega

-- The large exponent case of a separation estimate for powers of 2 and 3.
-- Compare Rhin as cited in Rozier and Terracol, arXiv:2502.00948, Prop. 6.3.
def H1 : Prop :=
  ∀ j q : ℕ, 149 ≤ j → q ≤ j → 3^q < 2^j →
    2^j ≤ j^14 * (2^j-3^q)

-- Count starts in a finite interval that stay in it for a prescribed time
-- and have more than five odd inputs per eight steps on average.
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    (I.filter (fun x => (∀ i ∈ Finset.range (128*(b+1)^4+1), T^[i] x ∈ I) ∧
      80*(b+1)^4 < ∑ i ∈ Finset.range (128*(b+1)^4), (T^[i] x) % 2)).card ≤ 2^(b/16)

-- A short ascent out of the low range and a short descent back to it
-- cannot meet at equal or consecutive heights in the specified interval.
-- Their two low endpoints are independent.
def H3 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    let I := Finset.Ioc (2^b) (2^((b+1)^4) : ℕ)
    let L := 128*(b+1)^4 + 2^(b/16) + 2
    ∀ u v r t : ℕ, u ≤ 2^b → 0 < r → r ≤ L → 0 < t → t ≤ L →
      (∀ i, 0 < i → i ≤ r → T^[i] u ∈ I) →
      (∀ i < t, T^[i] v ∈ I) → T^[t] v ≤ 2^b →
      v ≤ T^[r] u → T^[r] u ≤ v+1 → 2^(b^2) ≤ T^[r] u → 2^((b+1)^2) ≤ T^[r] u

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a400984_c2.main := by
  intro h1 h2 h3
  obtain ⟨B₂,hc⟩ := h2
  obtain ⟨B₃,he⟩ := h3
  let B := max 4096 (max B₂ B₃)
  have hB : 4096 ≤ B := le_max_left _ _
  have hc' : B₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have he' : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  apply (Set.finite_Iic (3643 + 2^(B^2) : ℕ)).subset
  rintro k ⟨hk, hex⟩
  change k ≤ 3643 + 2^(B^2)
  have hbase : 3643 ≤ 3643 + 2^(B^2) := Nat.le_add_right _ _
  let j := Nat.find hex
  have hit : T^[j] k = k+1 := Nat.find_spec hex
  by_cases hj : j ≤ 148
  · have hm := (window_exact k).mp ⟨hk,j,hj,hit⟩
    have hsmall : ([3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643] : List ℕ).all (fun x => decide (x ≤ 3643)) = true := by decide
    have hx : k ≤ 3643 := of_decide_eq_true (List.all_eq_true.mp hsmall k hm)
    exact hx.trans hbase
  by_cases hsmall : k ≤ 3
  · exact hsmall.trans ((show 3 ≤ 3643 by decide).trans hbase)
  have hbig : 3 < k := by omega
  have hd := least_distinct hit (fun i hi => Nat.find_min hex hi)
  obtain ⟨m,s,t,_,_,_,hst,up,down,_,_,hm,hg⟩ := pivot hbig hit
  have hp := poly_min (count_le k j) hg
    (h1 j _ (by omega) (count_le k j) (contracts hbig hit))
  have hlim := tail hB (fun b hb => hc b (hc'.trans hb))
    (fun b hb => he b (he'.trans hb)) hit hd hst up down hm hp
  omega

end OMA.R_oeis_a400984_c2_R1
