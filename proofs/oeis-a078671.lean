import OMAStatements.S_oeis_a078671



namespace DigitProof

open OMA.S_oeis_a078671 renaming countSublist → hits, a → seqA

lemma hits_finset (p s : List ℕ) :
    hits p s = ((Finset.range (s.length + 1)).filter (fun i => p <+: s.drop i)).card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [List.isPrefixOf_iff_prefix]

lemma window_reverse (p s : List ℕ) (i : ℕ) (hi : i + p.length ≤ s.length) :
    p <+: s.reverse.drop i ↔ p.reverse <+: s.drop (s.length - (i + p.length)) := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.drop_reverse, List.take_reverse]
  have he : (s.take (s.length - i)).length - p.length = s.length - (i + p.length) := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
    omega
  rw [he]
  have htake : (s.take (s.length - i)).drop (s.length - (i + p.length)) =
      (s.drop (s.length - (i + p.length))).take p.length := by
    rw [List.drop_take]
    congr 1
    omega
  rw [htake]
  exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simpa using congrArg List.reverse h⟩

lemma hits_reverse (p s : List ℕ) : hits p s.reverse = hits p.reverse s := by
  rw [hits_finset, hits_finset]
  simp only [List.length_reverse]
  apply Finset.card_bij (fun i _ => s.length - (i + p.length))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hl := hi.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    exact ⟨by omega, (window_reverse p s i (by omega)).1 hi.2⟩
  · intro i hi j hj he
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hli := hi.2.length_le
    have hlj := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hli hlj
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hl := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    let i := s.length - (j + p.length)
    have he : s.length - (i + p.length) = j := by dsimp [i]; omega
    have hi : i + p.length ≤ s.length := by dsimp [i]; omega
    refine ⟨i, ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (window_reverse p s i hi).2 (he ▸ hj.2)⟩

def scan (p : List ℕ) : List ℕ → ℕ
  | [] => if p.isPrefixOf [] then 1 else 0
  | x :: xs => (if p.isPrefixOf (x :: xs) then 1 else 0) + scan p xs

lemma hits_eq_scan (p s : List ℕ) : hits p s = scan p s := by
  induction s with
  | nil => cases p <;> simp [hits, scan, List.range_succ]
  | cons x xs ih =>
    rw [hits, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have step : (List.filter (fun i => p.isPrefixOf (List.drop i (x :: xs)))
        (List.map Nat.succ (List.range (xs.length + 1)))).length = hits p xs := by
      rw [List.filter_map, List.length_map]
      rfl
    split <;> simp_all [scan, Nat.add_comm]



lemma digit_step (w n : ℕ) :
    Nat.digitsAppend 10 (w+1) n = n % 10 :: Nat.digitsAppend 10 w (n / 10) := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.digitsAppend, List.replicate_succ]
  · have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
    simp only [Nat.digitsAppend, he, List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]

def positions (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, n => Nat.add (bif Nat.beq (Nat.mod n m) p then 1 else 0) (positions m p w (Nat.div n 10))

lemma step (m p w n : ℕ) :
    positions m p (w+1) n =
      (if n % m = p then 1 else 0) + positions m p w (n / 10) := by
  simp only [positions, Bool.cond_eq_ite, Nat.beq_eq]
  rfl

lemma scalar_iff_prefix (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: Nat.digitsAppend 10 w n := by
  let s := Nat.digitsAppend 10 w n
  have hlen : s.length = w := Nat.length_digitsAppend (by decide) w hn
  have hd : ∀ x ∈ s, x < 10 := fun x => Nat.lt_of_mem_digitsAppend (by decide) w x
  have hs : Nat.ofDigits 10 s = n := by
    simp only [s, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  change n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: s
  by_cases hw : p.length ≤ w
  · have hl : (s.take p.length).length = p.length := by simp [hlen, min_eq_left hw]
    rw [← hs, Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hd, List.prefix_iff_eq_take]
    constructor
    · intro he
      exact (Nat.ofDigits_inj_of_len_eq (by decide) hl (fun x hx => hd x (List.mem_of_mem_take hx))
        hp he).symm
    · intro he
      conv_rhs => rw [he]
  · have hn' : n < 10 ^ (p.length - 1) :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : n % 10 ^ p.length ≤ n := Nat.mod_le _ _
    exact ⟨fun he => by omega, fun h => (hw (h.length_le.trans_eq hlen)).elim⟩

lemma positions_eq_scan (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digitsAppend 10 w n) := by
  induction w generalizing n with
  | zero =>
    have hne : p ≠ [] := by rintro rfl; simp [Nat.ofDigits] at hpv
    have hz : n = 0 := by simpa using hn
    simp [positions, scan, Nat.digitsAppend, hz, hne]
  | succ w ih =>
    have hd : n / 10 < 10 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    have hprefix := scalar_iff_prefix p hp hpv (w + 1) n hn
    rw [digit_step] at hprefix
    rw [step, ih _ hd, digit_step, scan]
    simp only [List.isPrefixOf_iff_prefix, hprefix]
lemma positions_append (m p k l n : ℕ) :
    positions m p (k + l) n =
      positions m p k n + positions m p l (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp [positions]
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by omega, step, ih, step,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10, Nat.add_assoc]

lemma positions_mod (m p w n : ℕ) :
    positions m p w (n % (10 ^ w * m)) = positions m p w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [step, step, Nat.mod_mul_left_mod, pow_succ, ← Nat.mul_right_comm,
      Nat.mod_mul_left_div_self, ih]

def radix (k : ℕ) := 10 ^ (128 * 2 ^ k)

def blocks (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => positions m p 128 n
  | k + 1, n => blocks m p k (n % (radix k * m)) + blocks m p k (n / radix k)

lemma blocks_eq (m p depth n : ℕ) :
    blocks m p depth n = positions m p (128 * 2 ^ depth) n := by
  induction depth generalizing n with
  | zero => simp [blocks]
  | succ depth ih =>
    have hw : 128 * 2 ^ (depth + 1) = 128 * 2 ^ depth + 128 * 2 ^ depth := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [blocks, ih, ih, hw, positions_append, radix, positions_mod]
def fermat (n : ℕ) : ℕ := ((1 : ℕ) <<< (2 ^ n)) + 1

lemma fermat_eq (n : ℕ) : fermat n = 2 ^ (2 ^ n) + 1 := by
  simp [fermat, Nat.shiftLeft_eq]


def chunkPower (i : ℕ) : ℕ := radix 11 ^ i

lemma chunkPower_eq (i : ℕ) : chunkPower i = 10 ^ (262144 * i) := by
  rw [chunkPower, radix, ← pow_mul, show (128 : ℕ) * 2 ^ 11 = 262144 from rfl]

def window (m i n : ℕ) : ℕ := n / chunkPower i % (radix 11 * m)

def total (m p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total m p n i + blocks m p 11 (window m i n)

lemma total_eq (m p n i : ℕ) : total m p n i = positions m p (262144 * i) n := by
  induction i with
  | zero => simp [total, positions]
  | succ i ih =>
    rw [total, ih, blocks_eq, window, chunkPower_eq, radix, positions_mod, Nat.mul_succ,
      positions_append, show (128 : ℕ) * 2 ^ 11 = 262144 from rfl]

lemma less_decimal (a b c : ℕ) (hc : 0 < c)
    (h1 : a+1 ≤ 93 * c) (h2 : 28 * c ≤ b) : (2 : ℕ) ^ a + 1 < 10 ^ b := by
  have hsmall : (2 : ℕ) ^ 93 < 10 ^ 28 := by decide +kernel
  have h2c : (2 : ℕ) ^ (a+1) ≤ (2 ^ 93) ^ c := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h1
  have h10c : ((10 : ℕ) ^ 28) ^ c ≤ 10 ^ b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_le_of_lt h2c (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hsmall (Nat.ne_of_gt hc)) h10c))
  have := Nat.pow_pos (n := a) (by decide : 0 < 2)
  rw [pow_succ]
  omega

lemma extend {m p k i v : ℕ}
    (old : total m p (fermat k) i = v) (w : ℕ)
    (h : blocks m p 11 (window m i (fermat k)) = w := by decide +kernel) :
    total m p (fermat k) (i+1) = v+w := by rw [total,old,h]

-- Each group reuses its predecessor and checks the new windows individually.
lemma sum25_0 : total 100 97 (fermat 25) 0 = 0 := rfl

set_option maxHeartbeats 0 in
lemma sum25_8 : total 100 97 (fermat 25) 8 = 20857 :=
  extend (extend (extend (extend (extend (extend (extend (extend sum25_0 2581) 2586) 2642) 2596) 2614) 2597) 2702) 2539

lemma sum26_0 : total 1000 101 (fermat 26) 0 = 0 := rfl

set_option maxHeartbeats 0 in
lemma sum26_13 : total 1000 101 (fermat 26) 13 = 3508 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_0 246) 272) 279) 271) 267) 289) 247) 273) 282) 279) 268) 270) 265

set_option maxHeartbeats 0 in
lemma sum26_26 : total 1000 101 (fermat 26) 26 = 6826 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_13 264) 257) 273) 262) 253) 248) 231) 261) 255) 251) 261) 262) 240

set_option maxHeartbeats 0 in
lemma sum26_39 : total 1000 101 (fermat 26) 39 = 10272 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_26 275) 247) 252) 275) 290) 249) 270) 273) 247) 283) 268) 254) 263

set_option maxHeartbeats 0 in
lemma sum26_52 : total 1000 101 (fermat 26) 52 = 13762 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_39 269) 250) 244) 246) 280) 289) 272) 246) 274) 267) 286) 283) 284

set_option maxHeartbeats 0 in
lemma sum26_65 : total 1000 101 (fermat 26) 65 = 17182 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_52 255) 259) 256) 258) 266) 279) 233) 255) 273) 293) 280) 256) 257

set_option maxHeartbeats 0 in
lemma sum26_78 : total 1000 101 (fermat 26) 78 = 20382 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend sum26_65 287) 259) 239) 256) 259) 253) 286) 279) 265) 274) 262) 266) 15

lemma positions_zero_input (m p width : ℕ) (hp : p ≠ 0) : positions m p width 0 = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [step, Ne.symm hp, ih]

lemma positions_standard_digits (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digits 10 n) := by
  let len := (Nat.digits 10 n).length
  have hn' := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have hlen : len ≤ w := (Nat.digits_length_le_iff (by decide) _).2 hn
  have hq : n / 10 ^ len = 0 := Nat.div_eq_of_lt hn'
  have hp0 : Nat.ofDigits 10 p ≠ 0 := ne_of_gt ((by positivity : 0 < 10 ^ (p.length - 1)).trans_le hpv)
  rw [← Nat.add_sub_of_le hlen, positions_append, hq, positions_zero_input _ _ _ hp0, Nat.add_zero,
    positions_eq_scan p hp hpv len n hn']
  simp [len, Nat.digitsAppend]

lemma term_value (n q w : ℕ) (hq : Nat.nth Nat.Prime (n - 1) = q)
    (hpv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ q) (hn : fermat n < 10 ^ w) :
    seqA n = positions (10 ^ (Nat.digits 10 q).length) q w (fermat n) := by
  unfold seqA
  rw [hq, ← fermat_eq]
  rw [hits_reverse, List.reverse_reverse, hits_eq_scan]
  have hv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ Nat.ofDigits 10 (Nat.digits 10 q) := by
    simpa only [Nat.ofDigits_digits] using hpv
  have h := positions_standard_digits (Nat.digits 10 q)
    (fun d hd => Nat.digits_lt_base (by decide) hd) hv w (fermat n) hn
  simpa only [Nat.ofDigits_digits] using h.symm

lemma index25 : Nat.nth Nat.Prime (25 - 1) = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  simpa only [h] using Nat.nth_count (by decide : Nat.Prime 97)

lemma index26 : Nat.nth Nat.Prime (26 - 1) = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  simpa only [h] using Nat.nth_count (by decide : Nat.Prime 101)

lemma threshold25 : fermat 25 < 10 ^ (262144 * 39) := by
  rw [fermat_eq]
  exact less_decimal _ _ 360801 (by norm_num) (by norm_num) (by norm_num)

lemma threshold26 : fermat 26 < 10 ^ (262144 * 78) := by
  rw [fermat_eq]
  exact less_decimal _ _ 721601 (by norm_num) (by norm_num) (by norm_num)

lemma from_counts
    (h25 : total 100 97 (fermat 25) 8 = 20857)
    (h26 : total 1000 101 (fermat 26) 78 = 20382) :
    seqA 26 < seqA 25 := by
  have hlow := term_value 25 97 _ index25 (by exact of_decide_eq_true rfl) threshold25
  have hupp := term_value 26 101 _ index26 (by exact of_decide_eq_true rfl) threshold26
  change seqA 25 = positions 100 97 (262144 * 39) (fermat 25) at hlow
  change seqA 26 = positions 1000 101 (262144 * 78) (fermat 26) at hupp
  rw [total_eq] at h25 h26
  rw [hupp, h26, hlow, show 262144 * 39 = 262144 * 8 + 262144 * 31 by rfl, positions_append, h25]
  omega

end DigitProof

open DigitProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078671.main) := by
  intro h
  exact (not_le_of_gt (from_counts sum25_8 sum26_78)) (h.1 25 (by norm_num))